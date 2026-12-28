"""Compare the source reader for updates of one record with native runs of random functions.

Some functions change local variables, also inside a branch.
The captured model is evaluated in Bend and has to give the record, and the
answer, that the plain Wasm build prints. A fault only loses an answer.
"""
import json
import os
from pathlib import Path
import random
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture
from loop_sources import native

HEADER = """struct Row { key: i64, small: i32, on: bool, byte: u8 }
root struct Book { n: i64, m: i64, seen: bool, k: i32, rows: Row[>..]&, others: Row[>..]&, nums: i32[>..], wide: i64[>..], marks: bool[>..] }
fn note(b: Book&, v: i64) { b.m = v; }
fn mark(b: Book&, i: i64) { b.rows[i].on = true; b.rows[i].key += 1; }
fn add(b: Book&, v: i64, on: bool) -> i64 { b.others.push(Row { key: v, small: v as i32, on: on, byte: 0 }); b.n += 1; return b.others.len; }
fn take(b: Book&, v: i64) -> i64 { let old = b.m; b.m = v; if b.seen { b.rows[0].key = old; return v + 1; } return old; }
fn flip(b: Book&, i: i64) -> bool { let r: const Row& = b.rows[i]; b.seen = !b.seen; b.n = r.key; return r.on; }
fn small(b: Book&, k: i32) -> i32 { let old = b.k; b.k = k; return old; }
fn twice(b: Book&, v: i64) -> i64 { let x = take(b, v); let y = add(b, x, b.seen); note(b, y); return x + b.n; }
"""
ROWS = [[3, 1, 0, 7], [0, 2, 1, 0], [5, 0, 0, 2]]
OTHERS = [[1, 1, 1, 1], [4, 0, 0, 3], [2, 2, 1, 5]]
NUMS, WIDE, MARKS = [4, 0, 2], [1, 5, 3], [1, 0, 1]
# The record that every function gets by value.
GIVEN = [6, 3, 1, 4]
INPUTS = [(0, 0), (1, 2), (2, 1)]


class Gen:
    def __init__(self, rng):
        self.rng, self.fresh = rng, 0

    def name(self):
        self.fresh += 1
        return f"n{self.fresh}"

    def at(self):
        return self.rng.choice(["i", "i", "j", "0", "2"])

    def cell(self, column):
        return f"b.{self.rng.choice(['rows', 'rows', 'others'])}[{self.at()}].{column}"

    def value(self, s):
        r = self.rng
        pick = [str(r.randrange(6)), "i", "j", "b.n", "b.m", "v.key", f"b.wide[{self.at()}]", self.cell("key"), self.cell("key"), *s["num"] * 2]
        a = r.choice(pick)
        return f"{a} + {r.choice(pick)}" if r.random() < 0.3 else a

    def small(self, s):
        return self.rng.choice([str(self.rng.randrange(6)), "b.k", "v.small", f"b.nums[{self.at()}]", self.cell("small"), *s["i32"]])

    def row(self, s):
        """A new row of names, literals and fields."""
        r = self.rng
        nums = [x for x in s["num"] if re.fullmatch(r"n\d+", x)] + ["i", "j"]
        names = lambda of: [x for x in s[of] if re.fullmatch(r"n\d+", x)]
        return (f"Row {{ key: {r.choice([*nums, 'b.n', 'b.m', '0'])}, small: {r.choice([*names('i32'), r.choice(nums) + ' as i32', '0'])}, "
                f"on: {r.choice([*names('flag'), 'true', 'false'])}, byte: {r.choice(['0', r.choice(nums) + ' as u8'])} }}")

    def record(self, s):
        """A local record, or a change of one that a branch may skip."""
        r = self.rng
        names = s.setdefault("changed", [])
        if names and r.random() < 0.7:
            n = r.choice(names)
            return r.choice([f"{n}.key {r.choice(['=', '+='])} {self.value(s)};", f"{n}.small = {self.small(s)};",
                             f"{n}.on = {self.flag(s)};", f"{n}.byte = {self.cell('byte')};"])
        n = self.name()
        start = r.choice([f"b.{r.choice(['rows', 'others'])}[{self.at()}]", "v", self.row(s), *names])
        word = "let" if start.startswith("Row") and r.random() < 0.3 else "var"
        s.setdefault("kept", []).append(n)
        if word == "var":
            names.append(n)
        s["num"] += [f"{n}.key"] * 2
        s["i32"].append(f"{n}.small")
        s["flag"].append(f"{n}.on")
        return f"{word} {n} = {start};"

    def flag(self, s):
        r = self.rng
        k = r.random()
        if k < 0.4:
            return f"{self.value(s)} {r.choice(['==', '!=', '<', '>='])} {self.value(s)}"
        if k < 0.5:
            return f"{self.small(s)} {r.choice(['==', '<'])} {self.small(s)}"
        return r.choice(["", "!"]) + r.choice(["b.seen", "v.on", f"b.marks[{self.at()}]", self.cell("on"), *s["flag"]])

    def store(self, s, rows):
        r = self.rng
        kind = r.choice(["word", "word", "flag", "i32", "low" if r.random() < 0.05 else "word", "call"] + ["key", "key", "cell32", "on", "byte", "mark", "num", "wide", "bit", "whole", "given"] * 2 * rows)
        if kind in ("word", "key"):
            to = r.choice(["b.n", "b.m"]) if kind == "word" else self.cell("key")
            return f"{to} {r.choice(['=', '=', '+='])} {self.value(s)};"
        if kind == "flag":
            return f"b.seen = {self.flag(s)};"
        if kind == "on":
            return f"{self.cell('on')} = {self.flag(s)};"
        if kind == "i32":
            return f"b.k {r.choice(['=', '+='])} {self.small(s)};"
        if kind == "cell32":
            return f"{self.cell('small')} {r.choice(['=', '+='])} {self.small(s)};"
        if kind in ("num", "wide", "bit"):
            field, value = {"num": ("nums", self.small), "wide": ("wide", self.value), "bit": ("marks", self.flag)}[kind]
            return f"b.{field}[{self.at()}] = {value(s)};"
        if kind in ("whole", "given"):
            table = r.choice(["rows", "others"])
            row = (r.choice(["v", f"b.{table}[{self.at()}]", *s.get("kept", []) * 2]) if kind == "given" else self.row(s))
            return f"b.{table}[{self.at()}] = {row};"
        if kind == "low":
            return f"{r.choice(['b.n', 'b.m'])} = {r.choice(['-1', '-2'])};"
        if kind == "byte":
            return f"{self.cell('byte')} = {r.choice(['0', '9', self.cell('byte')])};"
        return f"note(b, {self.value(s)});" if kind == "call" else f"mark(b, {self.at()});"

    def block(self, s, depth, rows, back):
        r, out = self.rng, []
        s = {k: list(v) for k, v in s.items()}
        for _ in range(r.randrange(1, 5)):
            kind = r.choices(["store", "let", "if", "early", "loop"], [6, 4, 3 if depth else 0, 1.5 if back is not None else 0, 1])[0]
            if kind == "store" and r.random() < 0.2:
                # A local that a branch may change and that is read after it.
                if not s["var"] or r.random() < 0.3:
                    n = self.name()
                    out.append(f"var {n}: i64 = {self.value(s)};")
                    s["var"].append(n)
                    s["num"] += [n] * 2
                else:
                    out.append(f"{r.choice(s['var'])} = {self.value(s)};")
            elif kind == "store" and r.random() < 0.3:
                out.append(self.record(s))
            elif kind == "store":
                out.append(self.store(s, rows))
            elif kind == "let" and r.random() < 0.55:
                n = self.name()
                pick = r.choice(["add", "take", "twice", "flip", "small", "row", "row", "push", "push", "len"])
                if pick == "push":
                    where = r.choice(["rows", "others", "nums", "wide"])
                    what = {"nums": lambda: r.choice([*s["i32"], "i as i32"]), "wide": lambda: self.value(s)}.get(
                        where, lambda: r.choice(["v", self.row(s), *s.get("kept", []) * 2]))()
                    out.append(f"b.{where}.push({what});")
                elif pick == "row":
                    out.append(f"let {n}: const Row& = b.{r.choice(['rows', 'others'])}[{self.at()}];")
                    s["num"] += [f"{n}.key"] * 2
                    s["i32"].append(f"{n}.small")
                    s["flag"].append(f"{n}.on")
                elif pick == "len":
                    out.append(f"let {n} = b.{r.choice(['rows', 'others'])}.len;")
                    s["num"].append(n)
                elif pick == "flip":
                    out.append(f"let {n} = flip(b, {self.at()});")
                    s["flag"].append(n)
                elif pick == "small":
                    out.append(f"let {n} = small(b, {self.small(s)});")
                    s["i32"].append(n)
                else:
                    more = f", {self.flag(s)}" if pick == "add" else ""
                    out.append(f"let {n} = {pick}(b, {self.value(s)}{more});")
                    s["num"].append(n)
            elif kind == "loop":
                out.append(self.loop(s, back))
            elif kind == "let":
                n = self.name()
                ty = r.choice(["num", "num", "flag", "i32"])
                out.append(f"let {n} = {({'num': self.value, 'flag': self.flag, 'i32': self.small}[ty])(s)};")
                if re.fullmatch(r"let n\d+ = \d;", out[-1]):
                    ty = "num"
                s[ty].append(n)
            elif kind == "if":
                text = f"if {self.flag(s)} {{ {self.block(s, depth - 1, rows, None if r.random() < .5 else back)} }}"
                if r.random() < 0.5:
                    text += f" else {{ {self.block(s, depth - 1, rows, None)} }}"
                out.append(text)
            else:
                out.append(f"if {self.flag(s)} {{ {self.store(s, rows)} return{' ' + self.answer(s, back) if back else ''}; }}")
        return " ".join([*out, self.store(s, rows)])

    def loop(self, s, back):
        """A loop for a count, for an early return or for changes of the record."""
        r, at, table = self.rng, self.name(), self.rng.choice(["rows", "others"])
        within = {**s, "num": [*s["num"], at, *[f"b.{table}[{at}].key"] * 3], "flag": [*s["flag"], f"b.{table}[{at}].on"]}
        head = f"for {at} in 0..b.{table}.len"
        if back is not None and r.random() < 0.5:
            return f"{head} {{ if {self.flag(within)} {{ return{' ' + self.answer(within, back) if back else ''}; }} }}"
        if r.random() < 0.5:
            return self.edits(within, at, table)
        count, last = self.name(), self.name()
        text = (f"var {count} = {r.randrange(3)}; var {last} = {self.value(s)}; "
                f"{head} {{ if {self.flag(within)} {{ {count} += 1; {last} = {self.value(within)}; }}"
                + (f" else {{ {last} = {at}; }}" if r.random() < 0.5 else "") + " }")
        s["num"] += [count, last]
        return text

    def edits(self, s, at, table):
        """A loop that stores to the record, perhaps with a counter that it also reads."""
        r, count, first = self.rng, self.name(), ""
        cells = [f"b.{table}[{at}].key", f"b.{table}[{at}].key", f"b.{r.choice(['rows', 'others'])}[{self.at()}].key", "b.n", "b.m"]
        if r.random() < 0.4:
            first = f"var {count} = {r.randrange(3)}; "
            s["num"] += [count] * 2
        turns = []
        for _ in range(r.randrange(1, 3)):
            turn = r.choice([
                lambda: f"{r.choice(cells)} {r.choice(['=', '+='])} {self.value(s)};",
                lambda: f"b.{table}[{at}].on = {self.flag(s)};",
                lambda: f"b.{table}[{at}].small = {self.small(s)};",
                lambda: f"b.wide[{at}] = {self.value(s)};",
                lambda: f"b.{table}[{at}] = b.{table}[{self.at()}];",
                lambda: "b.seen = !b.seen;"])()
            turns.append(f"if {self.flag(s)} {{ {turn} }}" if r.random() < 0.5 else turn)
        if first:
            turns.append(f"{count} += {r.choice(['1', 'b.n', at])};")
        if r.random() < 0.3:
            # The same in a loop that counts by itself and can end early.
            head = f"var {at} = 0; while {at} < b.{table}.len && {self.flag(s)}"
            return f"{first}{head} {{ {' '.join(turns)} {at} += 1; }}"
        if r.random() < 0.3:
            # The loop copies each row before the round changes it.
            row = self.name()
            use = r.choice([f"b.n = {row}.key;", f"b.{table}[{at}].key += {row}.key;", f"b.{table}[0] = {row};"])
            return f"{first}for {row}, {at} in b.{table} {{ {' '.join([*turns, use])} }}"
        return f"{first}for {at} in 0..b.{table}.len {{ {' '.join(turns)} }}"

    def answer(self, s, ty):
        return {"i64": self.value, "bool": self.flag, "i32": lambda s: "b.k"}[ty](s)

    def function(self, name):
        ty = self.rng.choice(["", "", "", "", "", "", "i64", "bool", "i32"])
        s = {"num": [], "flag": [], "i32": [], "var": []}
        body = self.block(s, 2, not ty, ty)
        tail = f" return {self.answer(s, ty)};" if ty else ""
        return f"fn {name}(b: Book&, i: i64, j: i64, v: Row){' -> ' + ty if ty else ''} {{ {body}{tail} }}\n", ty


def program(seed, count):
    rng = random.Random(seed)
    made = [Gen(rng).function(f"t{at}") for at in range(count)]
    text = HEADER + "".join(t for t, _ in made)
    fill = "".join(f" b.{n}.push(Row {{ key: {a}, small: {c}, on: {['false', 'true'][o]}, byte: {y} }});"
                   for n, rows in (("rows", ROWS), ("others", OTHERS)) for a, c, o, y in rows)
    fill += "".join(f" b.nums.push({n});" for n in NUMS) + "".join(f" b.wide.push({n});" for n in WIDE)
    fill += "".join(f" b.marks.push({['false', 'true'][n]});" for n in MARKS)
    main = ("fn show(b: Book&) { print(b.n); print(b.m); print(if b.seen { 1 } else { 0 }); print(b.k);"
            + "".join(f" print(b.{n}.len); for r in b.{n} {{ print(r.key); print(r.small); print(if r.on {{ 1 }} else {{ 0 }}); print(r.byte as i64); }}" for n in ("rows", "others"))
            + " print(b.nums.len); for x in b.nums { print(x); } print(b.wide.len); for x in b.wide { print(x); }"
              " print(b.marks.len); for x in b.marks { print(if x { 1 } else { 0 }); }"
            + " }\nfn main() {\n")
    for at, (_, ty) in enumerate(made):
        for i, j in INPUTS:
            call = f"t{at}(b, {i}, {j}, Row {{ key: {GIVEN[0]}, small: {GIVEN[1]}, on: {['false', 'true'][GIVEN[2]]}, byte: {GIVEN[3]} }})"
            show = (f"{call}; print(0);" if not ty else f"let got = {call}; print({'if got { 1 } else { 0 }' if ty == 'bool' else 'got'});")
            main += f"  {{ var x: Row[>..] = []; var y: Row[>..] = []; var b = Book {{ n: 3, m: 1, seen: true, k: 2, rows: x, others: y, nums: [], wide: [], marks: [] }};{fill} {show} show(b); }}\n"
    return text, main + "}\n", [ty for _, ty in made]


def word(n):
    # A negative number has several spellings, some too long for Bend, so it matches anything.
    return f"S.Word{{{n}n}}" if n >= 0 else "S.View{0n,0n,Nil{}}"


def bit(n):
    return f"S.Bit{{{bool(n)}{{}}}}"


def record(values, observed):
    n, m, seen, k, rows, others, *lists = values
    grid = lambda rows: "S.Table{[" + ",".join("[" + ",".join(f"{x}n" for x in row) + "]" for row in rows) + "]}"
    out = "S.EmptyRecord{}"
    items = [("n", word(n)), ("m", word(m)), ("seen", bit(seen)), ("k", word(k)), ("rows", grid(rows)), ("others", grid(others)),
             *((name, grid(rows)) for name, rows in zip(("nums", "wide", "marks"), lists))]
    for at, (name, v) in reversed(list(enumerate(items))):
        if name in observed:
            out = f"S.Field{{{at}n,{v},{out}}}"
    return out


def split(out):
    """The answer and the record that each call printed."""
    at, found = 0, []
    while at < len(out):
        head, at = out[at:at + 5], at + 5
        tables = []
        for _ in range(2):
            size, at = out[at], at + 1
            tables.append([out[at + 4 * i:at + 4 * i + 4] for i in range(size)])
            at += 4 * size
        for _ in range(3):
            size, at = out[at], at + 1
            tables.append([[x] for x in out[at:at + size]])
            at += size
        found.append((head[0], [*head[1:], *tables]))
    return found


def run(seed, count, goosew, library=ROOT / "src"):
    text, main, types = program(seed, count)
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        (work / "p.goose").write_text(text + main)
        out = native(goosew, work / "p.goose", work)
        out = split(out)
        assert len(out) == count * len(INPUTS)
        (work / "l.goose").write_text(text)
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", work / "l.goose"]))
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
        why, parts, terms, wanted, used = {}, [], [], [], 0
        start = [3, 1, 1, 2, ROWS, OTHERS, *([[x] for x in xs] for xs in (NUMS, WIDE, MARKS))]
        for at, ty in enumerate(types):
            try:
                body = capture.capture_root(ir, roots[f"t{at}"])
            except ValueError as error:
                why[str(error)[12:70]] = why.get(str(error)[12:70], 0) + 1
                continue
            used += 1
            PUSHED[0] += 'PushRow' in ' '.join(body.definitions)
            STEPS[0] += '"steps"' in json.dumps(body.evidence) or "'steps'" in str(body.evidence)
            observed = {f["name"] for f in body.projected["observed"]}
            given = [f["ordinal"] for r in body.projected.get("others", []) for f in r["observed"]]
            parts.append(re.sub(r"\b(body\d+|tree|region\d+)\(", rf"p{at}_\1(", "\n".join(body.definitions)))

            for k, (i, j) in enumerate(INPUTS):
                got = out[at * len(INPUTS) + k]
                if min(x for t in got[1][4:] for r in t for x in r) < 0 or max(map(abs, [got[0], *got[1][:4]])) > 300:
                    continue  # Bend's plain numbers cannot spell this row.
                value = "S.EmptyRecord{}"
                for field in reversed(given):
                    value = f"S.Field{{{field}n,{bit(GIVEN[field]) if field == 2 else word(GIVEN[field])},{value}}}"
                env = (f"G.Bind{{3n,S.Good{{{value}}},G.Bind{{2n,S.Good{{S.Word{{{j}n}}}},G.Bind{{1n,S.Good{{S.Word{{{i}n}}}},"
                       f"G.Bind{{0n,S.Good{{{record(start, observed)}}},G.EmptyEnv{{}}}}}}}}}}")
                end = record(got[1], observed)
                if ty:
                    answer = bit(got[0]) if ty == "bool" else word(got[0])
                    # A function that only reads gives its answer alone.
                    end = f"S.Pair{{{answer},{end}}}" if {"receiver", "emission"} & set(body.evidence["functions"][0]) else answer
                terms.append(f"verdict(G.eval(p{at}_tree(),{env},S.Exact{{}}),S.Good{{{end}}})")
                wanted.append((at, k, got))
        for path in library.glob("*.bend"):
            (work / path.name).write_bytes(path.read_bytes())

        def verdicts(some, limit):
            (work / "Sources.bend").write_text(COMPARE + "\n".join(parts) + "\ndef main() -> List<&2,Nat>:\n  [" + ", ".join(some) + "]\n")
            if "KEEP" in os.environ:
                Path(os.environ["KEEP"]).write_text((work / "Sources.bend").read_text())
            run_ = subprocess.run(["bend", "Sources.bend"], cwd=work, capture_output=True, text=True, timeout=limit)
            got = [int(x) for x in re.findall(r"(\d+)n", run_.stdout)]
            assert len(got) == len(some), (run_.stdout + run_.stderr)[:2500]
            return got

        try:
            got = verdicts(terms, 40)
        except subprocess.TimeoutExpired:
            # Bend spells numbers out and runs a long program without sharing.
            # Each program runs alone then, so that only the slow ones are left out.
            got = []
            for at in dict.fromkeys(w[0] for w in wanted):
                own = [t for t, w in zip(terms, wanted) if w[0] == at]
                try:
                    got += verdicts(own, 20)
                except subprocess.TimeoutExpired:
                    LEFT_OUT.append((seed, at))
                    got += [None] * len(own)
                    used -= 1
    wrong = [w for w, g in zip(wanted, got) if g == 2]
    return used, why, got.count(0), wrong, text


STEPS, PUSHED, LEFT_OUT = [0], [0], []

COMPARE = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G

def same_row(a: List<&2,Nat>, b: List<&2,Nat>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case x <> r y <> s: Bool.and(Nat.is_eq(x,y),same_row(r,s))
    case _ _: False{}

def same_rows(a: List<&2,List<&2,Nat>>, b: List<&2,List<&2,Nat>>) -> Bool:
  match a b:
    case Nil{} Nil{}: True{}
    case x <> r y <> s: Bool.and(same_row(x,y),same_rows(r,s))
    case _ _: False{}

def same_bit(a: Bool, b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case _ _: False{}

def same(a: S.Atom, b: S.Atom) -> Bool:
  match a b:
    case _ S.View{0n,0n,Nil{}}: True{}
    case S.Word{x} S.Word{y}: Nat.is_eq(x,y)
    case S.Bit{x} S.Bit{y}: same_bit(x,y)
    case S.Limit{p,x} S.Limit{q,y}: Bool.and(same_bit(p,q),Nat.is_eq(x,y))
    case S.Table{x} S.Table{y}: same_rows(x,y)
    case S.Pair{x,y} S.Pair{z,w}: Bool.and(same(x,z),same(y,w))
    case S.Field{i,x,r} S.Field{j,y,s}: Bool.and(Nat.is_eq(i,j),Bool.and(same(x,y),same(r,s)))
    case S.EmptyRecord{} S.EmptyRecord{}: True{}
    case _ _: False{}

# 0 is a fault, 1 the same record and 2 another one.
def verdict(got: S.Value, want: S.Value) -> Nat:
  match got want:
    case S.Fault{} _: 0n
    case S.Good{x} S.Good{y}: Bool.pick(Nat,same(x,y),1n,2n)
    case _ _: 2n
"""

SHAPES = """struct Row { key: i64, small: i32, on: bool, byte: u8 }
struct Other { x: i64, rows: Row[>..]& }
struct Book { n: i64, m: i64, seen: bool, k: i32, rows: Row[>..]&, others: Row[>..]& }
var glob = 0;
fn bump(b: Book&) -> i64 { b.n += 1; return b.n; }
fn addr(b: Book&) { b.rows.push(Row { key: 0, small: 0, on: true, byte: 0 }); }
fn setrow(b: Book&, i: i64) { b.rows[i].key = 9; }
fn deep(b: Book&, i: i64) { setrow(b, i); b.n = 1; }
fn setx(o: Other&) { o.x = 5; }
fn viax(o: Other&, b: Book&) { setx(o); b.n = 1; }
fn both(b: Book&, c: Book&) { b.n = 1; c.n = 2; }
fn setglob(v: i64) -> i64 { glob = v; return v; }
fn getglob() -> i64 { return glob; }
fn noisy(v: i64) -> i64 { print(v); return v; }
fn setboth(b: Book&, v: i64, w: i64) { b.n = v; b.m = w; }
fn retset(b: Book&) -> i64 { b.rows[0].key += 1; return b.rows[0].key; }
fn rekey(x: Row&) { x.key = 5; }
fn change(x: i64&) { x = 4; }
"""
# Unsupported aliases, effects and changes to borrowed tables.
REFUSED = [
    ("b: Book&", "let r: const Row& = b.rows[0]; setrow(b, 0); b.rows.clear(); b.n = r.key;"),
    ("b: Book&", "both(b, b); addr(b);"),
    ("b: Book&", "b.rows[bump(b)].key = 1; addr(b);"),
    ("b: Book&", "b.rows[0].key = bump(b); addr(b);"),
    ("b: Book&", "b.n += bump(b); addr(b);"),
    ("b: Book&", "b.rows.push(Row { key: bump(b), small: 0, on: true, byte: 0 });"),
    ("b: Book&", "let r: const Row& = b.rows[0]; addr(b); b.m = r.key;"),
    ("b: Book&", "let r: Row& = b.rows[0]; let s: const Row& = r; r.key = 3; b.m = s.key; addr(b);"),
    ("b: Book&", "let c: Book& = b; c.n = 3; addr(b); b.m = b.n;"),
    ("b: Book&", "let p: i64& = b.n; p = 3; addr(b); b.m = b.n;"),
    ("b: Book&", "change(b.n); addr(b); b.m = b.n;"),
    ("b: Book&", "change(b.rows[0].key); addr(b); b.m = b.n;"),
    ("b: Book&", "let v = 1; change(v); addr(b); b.m = v;"),
    ("b: Book&", "glob = 3; addr(b); b.m = 1;"),
    ("b: Book&", "b.m = glob; addr(b);"),
    ("b: Book&", "let z = setglob(4); addr(b); b.m = z;"),
    ("b: Book&", "let z = getglob(); addr(b); b.m = z;"),
    ("b: Book&", "let z = noisy(4); addr(b); b.m = z;"),
    ("b: Book&", "defer { b.n = 7; } addr(b); b.m = b.n;"),
    ("b: Book&", "b.rows.pop(); b.n = 1;"),
    ("b: Book&", "b.rows.push(b.rows[0]); b.n = 1;"),
    ("b: Book&", "while b.n > 0 { b.n -= 1; } addr(b);"),
    ("b: Book&", "for i in 0..b.rows.len { b.rows[i].key = bump(b); } addr(b);"),
    ("b: Book&", "for i in 0..b.rows.len { b.rows.push(b.rows[i]); } addr(b);"),
    ("b: Book&", "for i in 0..b.rows.len { let k: i64& = b.rows[i].key; k = 3; } addr(b);"),
    ("o: Other&, b: Book&", "for i in 0..b.rows.len { b.rows[i].key = 1; o.x = i; } addr(b);"),
    ("b: Book&", "for i in 0..b.rows.len { addr(b); }"),
    ("b: Book&", "var z = 0; for i in 0..b.rows.len { z += bump(b); } addr(b); b.m = z;"),
    ("b: Book&", "var z = 0; change(z); addr(b); b.m = z;"),
    ("b: Book&", "b.rows[0].byte += 200; addr(b);"),
    ("b: Book&", "var x = b.rows[0]; change(x.key); b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; rekey(x); b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; let y: Row& = x; y.key = 3; b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; let y: i64& = x.key; y = 3; b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; let y: const Row& = x; x.key = 3; b.n = y.key;"),
    ("b: Book&", "var x = b.rows[0]; for i in 0..b.rows.len { x.key += 1; } b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; x.key += bump(b); b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; x = b.rows[1]; b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; defer { x.key = 3; } b.rows.push(x);"),
]
# Their order of evaluation was read in the model once.
ACCEPTED = [
    # These stores keep the row. Its name must follow the live table.
    ("b: Book&", "let r: const Row& = b.rows[0]; setrow(b, 0); b.n = r.key;"),
    ("b: Book&", "let r: const Row& = b.rows[0]; deep(b, 0); b.m = r.key;"),
    ("b: Book&", "let r: const Row& = b.rows[0]; b.rows[0].key = 3; b.m = r.key;"),
    ("b: Book&", "if b.seen { let r: const Row& = b.rows[0]; setrow(b, 0); b.n = r.key; } addr(b);"),
    ("b: Book&", "let r: Row& = b.rows[0]; r.key = 3; b.m = b.rows[0].key; addr(b);"),
    ("b: Book&", "for i in 0..b.rows.len { let r: const Row& = b.rows[i]; b.rows[0].key = 3; b.m = r.key; } addr(b);"),
    # The call updates two distinct records before the row edit and append.
    ("o: Other&, b: Book&", "viax(o, b); b.rows[0].key = 1; addr(b);"),
    ("o: Other&, b: Book&", "b.n = 1; b.rows.push(Row { key: 0, small: 0, on: true, byte: 0 }); o.x = 2;"),
    ("b: Book&", "b.rows.push(Row { key: b.rows.len, small: 0, on: true, byte: 0 }); b.n = b.rows.len;"),
    ("b: Book&", "let z = b.n + bump(b); addr(b); b.m = z;"),
    ("b: Book&", "let z = bump(b) - bump(b); addr(b); b.m = z;"),
    ("b: Book&", "if b.n < bump(b) { addr(b); } b.m = 1;"),
    ("b: Book&", "if b.seen && bump(b) > 1 { addr(b); } b.m = 1;"),
    ("b: Book&", "if b.rows[0].key > bump(b) { addr(b); } b.m = 1;"),
    ("b: Book&", "setboth(b, b.n, bump(b)); addr(b);"),
    ("b: Book&", "setboth(b, b.rows[0].key, retset(b)); addr(b);"),
    ("b: Book&", "let z = retset(b) + b.rows[0].key; addr(b); b.m = z;"),
    ("b: Book&", "let z = b.rows[0].key + retset(b); addr(b); b.m = z;"),
    ("o: Other&, b: Book&", "b.n = 1; setx(o); b.rows[0].key = 1; b.n += 1;"),
    ("o: const Other&, b: Book&", "b.n = o.x; addr(b); b.rows[0].key = o.rows[0].key;"),
    ("b: Book&", "if bump(b) > 1 { b.m = 1; } addr(b);"),
    ("b: Book&", "addr(b); let z = bump(b) + b.n; b.m = z;"),
    ("b: Book&", "addr(b); setrow(b, bump(b));"),
    ("b: Book&", "b.rows.clear(); addr(b);"),
    ("b: Book&", "b.rows[0] = b.rows[1]; addr(b);"),
    ("b: Book&", "for i in 0..b.rows.len { b.rows[i].key = b.n; b.n += 1; } addr(b);"),
    ("b: Book&", "for i in 0..b.rows.len { if b.rows[i].on { b.rows[i] = b.rows[0]; return; } } addr(b);"),
    ("b: Book&", "for r, i in b.rows { b.rows[i].key = 7; b.m = r.key; } addr(b);"),
    ("b: Book&", "var i = 0; while i < b.rows.len && !b.rows[i].on { b.rows[i].on = true; i += 1; } b.m = i;"),
    ("b: Book&", "var z = 1; z = 2; addr(b); b.m = z;"),
    ("b: Book&", "var z = 1; if b.seen { z = 3; } addr(b); b.m = z;"),
    ("b: Book&", "var z = 0; for i in 0..b.rows.len { if b.rows[i].on { z += 1; } } addr(b); b.m = z;"),
    ("b: Book&", "for i in 0..b.rows.len { if b.rows[i].on { return; } } addr(b);"),
    ("b: Book&", "b.rows[0].byte = b.n as u8; b.rows[0].small = b.m as i32; addr(b);"),
    ("b: Book&", "let r = b.rows[0]; b.rows[0].key = 3; b.m = r.key;"),
    ("b: Book&", "var x = b.rows[0]; x.key = 3; b.rows.push(x); b.m = b.rows[0].key;"),
    ("b: Book&", "var x = b.rows[0]; var y = x; x.key = 3; b.rows.push(y); b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; if b.seen { x.key = 3; } b.rows.push(x);"),
    ("b: Book&", "let x = Row { key: b.n, small: 0, on: true, byte: 0 }; b.n = 2; b.rows[0] = x; b.rows.push(x);"),
    ("b: Book&", "var x = b.rows[0]; x.key = bump(b); b.rows.push(x);"),
]


FILL = """struct Entry { node: i32 = -1, index: i32 = -1, pos: i32 = 0, on: bool = false }
root struct Trail { rows: Entry[>..] = [] }
fn defaults(t: Trail&, n: i64) { t.rows.resize(n, Entry {}); }
fn overwritten(t: Trail&, n: i64) { t.rows.resize(n, Entry { index: 0, on: true }); }
fn variable(t: Trail&, n: i64, v: i32) { t.rows.resize(n, Entry { index: v }); }
fn boolean(t: Trail&, n: i64, v: bool) { t.rows.resize(n, Entry { on: v }); }
fn converted(t: Trail&, n: i64) { t.rows.resize(n, Entry { index: n as i32 }); }
"""


def fills(goosew):
    """The constant constructor may override a default. Run both readers on the same sources."""
    from changes import reject_ir
    from trusted import kernel
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "trail.goose"
        path.write_text(FILL)
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        nodes = {n["id"]: n for n in ir["nodes"]}
        roots = {words[n["token"]]: n["id"] for n in nodes.values() if n["kind"] == 3}
        for name in ("defaults", "overwritten", "variable", "boolean", "converted"):
            root = roots[name]
            result = subprocess.run([ROOT / "gooxedo", "model", "--library", path, name], capture_output=True, text=True)
            try:
                cap = capture.capture_root(ir, root)
            except ValueError as error:
                assert name in ("variable", "boolean", "converted") and result.returncode, name
                assert "expected a constant record field for resize" in str(error), error
                continue
            assert name in ("defaults", "overwritten") and result.returncode == 0, (name, result.stderr)
            entry = cap.evidence["functions"][0]
            assert entry["emission"]["fits"] == [0]
            observed = kernel.projected_fields(cap.evidence, entry["projected"])
            columns = observed[0]["table"]["columns"]
            assert [(c["name"], c["offset"]) for c in columns] == [("node", 0), ("index", 4), ("pos", 8), ("on", 12)]
            count = 2 if name == "defaults" else 1
            assert cap.definitions[0].count("G.MaskWord{32n}") == result.stdout.count("R.minus_one32()") == count
            flag = int(name == "overwritten")
            assert f"G.Integer{{{flag}n}}, G.EmptyRow" in cap.definitions[0]
            assert f"S.word({flag}n), R.empty()" in result.stdout
        root = roots["overwritten"]
        evidence = capture.capture_root(ir, root).evidence
        item, = (nodes[n["id"]] for n in evidence["nodes"] if n["kind"] == 26)
        first = nodes[item["first"]]
        second = nodes[first["next"]]
        minus = nodes[first["right"]]
        reject_ir(ir, root, [(first, "symbol", second["symbol"]), (second, "next", -1),
                              (first, "right", second["right"]), (minus, "integer", 23),
                              (nodes[minus["left"]], "integer", 2), (item, "type_id", 5)])
        # Independently derive the columns from the archived field declarations.
        saved = {n["id"]: n for n in evidence["nodes"]}
        record = evidence["functions"][0]["projected"]
        for node, key, wrong in ((first, "symbol", second["symbol"]), (second, "next", -1),
                                 (item, "type_id", 5), (minus, "kind", 17)):
            claim = saved[node["id"]]
            prior = claim[key]
            assert prior != wrong
            claim[key] = wrong
            try:
                kernel.projected_fields(evidence, record)
            except ValueError as exc:
                assert "invalid row fill" in str(exc), exc
            else:
                raise AssertionError(f"accepted altered row fill at {node['id']}.{key}")
            finally:
                claim[key] = prior
        record["observed"][0]["table"]["columns"].pop()
        try:
            kernel.projected_fields(evidence, record)
        except ValueError as exc:
            assert "inconsistent projected record fields" in str(exc), exc
        else:
            raise AssertionError("accepted a missing fill column")


# Local records with a packed u16 and a final record field. Distinct
# column widths make both a wrong offset and a reordered field observable.
LOCALS = """struct Label { kind: u8, source: u16, start: i32 }
struct Mark { trail: i64, open: bool, stamp: i32 }
struct Active { node: i64, mark: Mark }
struct Middle { mark: Mark, node: i64 }
struct Twice { node: i64, pair: Active }
root struct Book {
    labels: Label[>..] = [], active: Active[>..] = [], at: i64 = 0,
    middle: Middle[>..] = [], twice: Twice[>..] = [],
}
fn copy_label(b: Book&, i: i64) {
    var label = b.labels[i]; label.kind = 4 as u8; b.labels.push(label);
}
fn put_active(b: Book&, id: i64, mark: Mark) {
    let a = Active { node: id, mark: mark };
    if b.at == b.active.len { b.active.push(a); } else { b.active[b.at] = a; }
    b.at += 1;
}
fn not_last(b: Book&, id: i64, mark: Mark) {
    let a = Middle { mark: mark, node: id }; b.middle.push(a);
}
fn too_deep(b: Book&, id: i64, pair: Active) {
    let a = Twice { node: id, pair: pair }; b.twice.push(a);
}
fn change(b: Book&, id: i64, mark: Mark) {
    var a = Active { node: id, mark: mark }; a.node = 0; b.active.push(a);
}
"""


def local_records(goosew):
    """Check both readers, the declaration audit and concrete results of whole-row stores."""
    import row_push
    from changes import reject_ir
    from tools import extractor
    from trusted import kernel

    cases = {
        "copy_label": ([
            ("kind", 0, 6), ("source", 1, 7), ("start", 3, 4),
        ], """
def kept() -> {M.run([[9n,65535n,42n]],0n)
  == S.put(0n,S.table([[9n,65535n,42n],[4n,65535n,42n]]),S.blank()) : S.Value}:
  {==}

def missing() -> {M.run([],0n) == S.Fault{} : S.Value}:
  {==}
"""),
        "put_active": ([
            ("node", 0, 5), ("mark.trail", 8, 5), ("mark.open", 16, 1), ("mark.stamp", 17, 4),
        ], """
def pushed() -> {M.run([],0n,6n,True{},3n,8n)
  == S.put(1n,S.table([[8n,6n,1n,3n]]),S.put(2n,S.word(1n),S.blank())) : S.Value}:
  {==}

def replaced() -> {M.run([[1n,2n,1n,4n],[3n,4n]],0n,7n,False{},5n,9n)
  == S.put(1n,S.table([[9n,7n,0n,5n],[3n,4n]]),S.put(2n,S.word(1n),S.blank())) : S.Value}:
  {==}

def gap() -> {M.run([],1n,6n,True{},3n,8n) == S.Fault{} : S.Value}:
  {==}
"""),
    }
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "locals.goose"
        path.write_text(LOCALS)
        raw = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path])
        ir = json.loads(raw)
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
        for name, root in roots.items():
            run = subprocess.run([*extractor.command(len(raw)), name, f"={root}"], input=raw, capture_output=True)
            if name in ("not_last", "too_deep", "change"):
                assert run.returncode == 1, (name, run.stderr)
                try:
                    capture.capture_root(ir, root)
                except ValueError as exc:
                    assert "record" in str(exc), exc
                    continue
                raise AssertionError(f"accepted unsupported local in {name}")
            assert run.returncode == 0, run.stderr
            expected, answers = cases[name]
            cap = capture.capture_root(ir, root)
            assert cap.reading == "="
            observed = kernel.projected_fields(cap.evidence, cap.projected)
            columns = observed[0]["table"]["columns"]
            assert [(f["ordinal"], f["name"], f["offset"], f["type"]) for f in columns] == [
                (i, *spec) for i, spec in enumerate(expected)]
            folder = Path(work) / name
            folder.mkdir()
            for f in (ROOT / "src").glob("*.bend"):
                shutil.copy(f, folder)
            row_push.translation(folder, ir, root, run.stdout)
            (folder / "Answers.bend").write_text(
                "import Base\nimport ./Semantics.bend as S\nimport ./Model.bend as M\n" + answers)
            subprocess.run(["bend", "Answers.bend", "--verdict"], check=True, cwd=folder)
            saved = cap.projected["observed"][0]["table"]["columns"]
            saved[-1]["offset"] -= 1
            try:
                kernel.projected_fields(cap.evidence, cap.projected)
            except ValueError as exc:
                assert "inconsistent projected record fields" in str(exc), exc
            else:
                raise AssertionError(f"accepted a changed column in {name}")
        root = roots["put_active"]
        cap = capture.capture_root(ir, root)
        mark = cap.projected["others"][0]
        field = ir["nodes"][mark["fields"][1]]
        typ = ir["types"][mark["id"]]
        reject_ir(ir, root, [(typ, "size", typ["size"] + 1), (field, "integer", 0),
                             (field, "next", -1), (typ, "storage", 1)])


def shapes(goosew):
    """Whether each function above is read, with one checked module for all."""
    cases = [*REFUSED, *ACCEPTED]
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "shapes.goose"
        path.write_text(SHAPES + "".join(f"fn t{k}({params}) {{ {body} }}\n" for k, (params, body) in enumerate(cases)))
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for k, (_, body) in enumerate(cases):
        try:
            capture.capture_root(ir, roots[f"t{k}"])
            read = True
        except ValueError:
            read = False
        assert read == (k >= len(REFUSED)), f"{'read' if read else 'refused'}: {body}"


def check(goosew):
    shapes(goosew)
    fills(goosew)
    local_records(goosew)
    seeds = [run(seed, 20, goosew) for seed in range(1, 4)]
    for _, _, _, wrong, text in seeds:
        assert not wrong, f"{wrong[:2]} in\n{text}"
    assert sum(used for used, *_ in seeds) >= 40 and PUSHED[0] >= 6 and STEPS[0] >= 40, "too few functions were read"
    assert len(LEFT_OUT) <= 1, f"too many functions take Bend too long: {LEFT_OUT}"
    print("Functions read one statement at a time agree with native runs")


if __name__ == "__main__":
    first, last, count = (int(x) for x in (sys.argv[1:] or ["1", "2", "20"]))
    for seed in range(first, last):
        used, why, faults, wrong, text = run(seed, count, os.environ.get("GOOSEW", "goosew"))
        print("seed", seed, "with pushes", PUSHED[0], "steps", STEPS[0], "read", used, "of", count, "faults", faults, "left out", LEFT_OUT, why, "WRONG" if wrong else "ALL OK", wrong[:2], flush=True)
        if wrong:
            print(next(l for l in text.splitlines() if l.startswith(f"fn t{wrong[0][0]}(")))
            break
