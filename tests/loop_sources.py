"""Compare the source reader for general loops with native runs of random functions.

Each function reads one record, a slice and a number. The captured model is
evaluated in Bend and has to give the answer of the plain Wasm build, or a
fault. A fault only loses an answer.
"""
import copy
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, kernel  # noqa: E402

HEADER = """struct Row { a: i64, b: i32 }
root struct Tab { depth: i64, rows: Row[>..], nums: i64[>..] }
fn many(t: const Tab&, x: i64) -> i64 { var n = 0; for r in t.rows { if r.a < x { n += 1; } } return n; }
fn has(t: const Tab&, x: i64) -> bool { for i in 0..t.nums.len { if t.nums[i] == x { return true; } } return false; }
"""
ROWS = [[3, 1], [0, 2], [5, 0], [1, 1]]
NUMS, XS = [2, 0, 4, 1], [1, 3, 0]
INPUTS = [0, 1, 2, 4]


class Gen:
    def __init__(self, rng):
        self.rng, self.fresh = rng, 0

    def name(self):
        self.fresh += 1
        return f"n{self.fresh}"

    def value(self, s, small=False):
        """An expression. A small one names no local, so sums stay short enough for Bend's natural numbers."""
        r = self.rng
        if small:
            s = {**s, "num": []}
        pick = ["x", str(r.randrange(5)), "t.depth", *s["num"] * 2]
        for i in s["at"]:  # An index below four.
            pick += [i, f"t.nums[{i}]", f"t.rows[{i}].a", f"t.nums[{i}] + 1"]
        for i in s["small"]:  # An index below three.
            pick += [f"xs[{i}]"]
        for row in s["row"]:
            pick += [f"{row}.a", f"({row}.b as i64)"]
        if s["num"]:
            pick.append(f"{r.choice(s['num'])} + {self.value(s, True)}")
        if r.random() < 0.08:
            return f"many(t, {r.choice(pick)})"
        return r.choice(pick)

    def cond(self, s):
        r = self.rng
        out = f"{self.value(s)} {r.choice(['==', '!=', '<', '>='])} {self.value(s)}"
        if r.random() < 0.15:
            out += f" {r.choice(['&&', '||'])} {self.value(s)} < {self.value(s)}"
        if r.random() < 0.06:
            out = f"has(t, {self.value(s)})"
        if s["flag"] and r.random() < 0.3:
            out = r.choice(["", "!"]) + r.choice(s["flag"])
        return out

    def change(self, s):
        r = self.rng
        if s["flags"] and r.random() < 0.3:
            return f"{r.choice(s['flags'])} = {r.choice(['true', 'false', self.cond(s)])};"
        if s["vars"]:
            plus = r.random() < 0.5
            return f"{r.choice(s['vars'])} {'+=' if plus else '='} {self.value(s, plus)};"
        return ""

    def block(self, s, depth, loop, jump=True):
        r, out = self.rng, []
        s = {k: list(v) for k, v in s.items()}
        for _ in range(r.randrange(1, 4)):
            kind = r.choices(["change", "let", "var", "flag", "if", "jump", "loop"],
                             [5, 2, 2, 1, 3 if depth else 0, 2 if loop or jump else 0, 4 if depth else 0])[0]
            if kind == "change":
                out.append(self.change(s))
            elif kind in ("let", "var"):
                n = self.name()
                out.append(f"{kind} {n} = {self.value(s)};")
                s["num"].append(n)
                if kind == "var":
                    s["vars"].append(n)
            elif kind == "flag":
                n = self.name()
                out.append(f"var {n} = {r.choice(['true', 'false', self.cond(s)])};")
                s["flag"].append(n)
                s["flags"].append(n)
            elif kind == "if":
                text = f"if {self.cond(s)} {{ {self.block(s, depth - 1, loop)} }}"
                if r.random() < 0.4:
                    text += f" else {{ {self.block(s, depth - 1, loop)} }}"
                out.append(text)
            elif kind == "jump":
                back = [f"return {self.value(s)};"] + ["break;", "continue;"] * bool(loop)
                out.append(f"if {self.cond(s)} {{ {self.change(s)} {r.choice(back)} }}")
            else:
                out.append(self.loop(s, depth - 1))
        return " ".join(out)

    def loop(self, s, depth):
        r = self.rng
        n = self.name()
        inner = {k: list(v) for k, v in s.items()}
        kind = r.choice(["range", "part", "rows", "nums", "xs", "indexed", "while", "short", "plain", "search"])
        if kind in ("range", "part"):
            inner["at"].append(n)
            low = r.choice(["0", "0", "1", "x", *s["at"]])
            head = f"for {n} in {low}..{r.choice(['t.nums.len', 't.rows.len']) if kind == 'range' else r.choice(['x', '3', *s['at']])}"
            first = f"let {self.name()} = t.nums[{n}];"
        elif kind == "short":
            inner["small"].append(n)
            head, first = f"for {n} in 0..xs.len", f"let {self.name()} = xs[{n}];"
        elif kind == "while":
            inner["at"].append(n)
            step = f"{n}++;" if self.fresh % 2 else f"{n} += 1;"
            body = self.block(inner, depth, False).replace("continue;", "break;")
            test = f"{n} < t.nums.len" + (f" && ({self.cond(s)})" if r.random() < 0.3 else "")
            return f"var {n} = {r.choice(['0', '1'])}; while {test} {{ let {self.name()} = t.nums[{n}]; {body} {step} }}"
        elif kind == "search":
            # A binary search. Its index is a name that each round sets.
            low, high = self.name(), self.name()
            inner["at"].append(n)
            table = r.choice(["t.rows", "t.nums"])
            test = f"{table}[{n}]{'.a' if table == 't.rows' else ''} {r.choice(['<', '<=', '>', '=='])} {self.value(s)}"
            text = f"let {n} = ({low} + {high}) / 2; {self.block(inner, depth, False)} if {test} {{ {low} = {n} + 1; }} else {{ {high} = {n}; }}"
            s["num"] += [low, high]
            return f"var {low} = 0; var {high} = {table}.len; while {low} < {high} {{ {text} }}"
        elif kind == "plain":
            # Without a test, only a jump leaves the loop. A return as its only way out ends the block.
            inner["at"].append(n)
            body = self.block(inner, depth, False)
            leave = "break;" if r.random() < 0.7 else f"return {self.value(s)};"
            return f"var {n} = 0; loop {{ let {self.name()} = t.nums[{n}]; {body} {n} += 1; if {n} >= t.nums.len {{ {leave} }} }}"
        else:
            source = {"rows": "t.rows", "nums": "t.nums", "xs": "xs"}.get(kind) or r.choice(["t.rows", "t.nums", "xs"])
            inner["row" if source == "t.rows" else "num"].append(n)
            head, first = f"for {n} in {source}", ""
            if kind == "indexed":
                m = self.name()
                inner["small" if source == "xs" else "at"].append(m)
                head = f"for {n}, {m} in {source}"
        return f"{head} {{ {first} {self.block(inner, depth, True)} }}"

    def function(self, name):
        s = {"num": ["acc"], "vars": ["acc"], "at": [], "small": [], "row": [], "flag": [], "flags": []}
        body = self.block(s, 2, False) + " " + self.loop(s, 2)
        if self.rng.random() < 0.5:
            body += " " + self.block(s, 1, False)
        return f"fn {name}(t: const Tab&, xs: const i64[:], x: i64) -> i64 {{ var acc = 0; {body} return {self.value(s)}; }}\n"


def program(seed, count):
    rng = random.Random(seed)
    names = [f"t{at}" for at in range(count)]
    text = HEADER + "".join(Gen(rng).function(n) for n in names)
    main = ("fn main() { var t = Tab { depth: 2, rows: [], nums: [] };"
            + "".join(f" t.rows.push(Row {{ a: {a}, b: {b} }});" for a, b in ROWS) + "".join(f" t.nums.push({n});" for n in NUMS)
            + f" let xs: i64[..] = {XS};\n" + "".join(f" print({n}(t, xs[..], {x}));\n" for n in names for x in INPUTS) + "}\n")
    return text, main, names


def native(goosew, source, work):
    compiler = Path(goosew).resolve()
    subprocess.run([compiler, "--no-daemon", "--stdlib", compiler.parent / "stdlib", "-O0", source, "-o", work / "p.wasm"],
                   check=True, stdout=subprocess.DEVNULL)
    out = subprocess.run(["node", compiler.parents[2] / "scripts/run_wasm.mjs", work / "p.wasm"], stdin=subprocess.DEVNULL,
                         capture_output=True, text=True, timeout=60)
    assert out.returncode == 0, (out.stdout + out.stderr)[-1500:]
    return [int(v) for v in out.stdout.split()]


def table(rows):
    return "S.Table{[" + ", ".join("[" + ", ".join(f"{x}n" for x in row) + "]" for row in rows) + "]}"


def run(goosew, text, main, names, inputs=INPUTS, library=ROOT / "src"):
    """Compare the captured functions with their native answers, or without `main` expect only faults."""
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        answers = [None] * (len(names) * len(inputs))
        if main:
            (work / "p.goose").write_text(text + main)
            answers = native(goosew, work / "p.goose", work)
        (work / "l.goose").write_text(text)
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", work / "l.goose"]))
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
        why, parts, terms, wanted = {}, [], [], []
        for at, name in enumerate(names):
            try:
                body = capture.capture_root(ir, roots[name], general=True)
            except ValueError as error:
                why[str(error)[:60]] = why.get(str(error)[:60], 0) + 1
                continue
            observed = {f["name"] for f in body.projected["observed"]} if body.projected else set()
            parts.append(re.sub(r"\b(body\d+|tree|region\d+)\(", rf"p{at}_\1(", "\n".join(body.definitions)))
            record = "S.EmptyRecord{}"
            for o, (n, v) in reversed(list(enumerate([("depth", "S.Word{2n}"), ("rows", table(ROWS)), ("nums", table([[n] for n in NUMS]))]))):
                if n in observed:
                    record = f"S.Field{{{o}n, {v}, {record}}}"
            for k, x in enumerate(inputs):
                env = (f"G.Bind{{2n, S.Good{{S.Word{{{x}n}}}}, G.Bind{{1n, S.Good{{{table([[n] for n in XS])}}}, "
                       f"G.Bind{{0n, S.Good{{{record}}}, G.EmptyEnv{{}}}}}}}}")
                terms.append(f"verdict(G.eval(p{at}_tree(), {env}, S.Exact{{}}))")
                wanted.append((name, x, answers[at * len(inputs) + k]))
        for path in library.glob("*.bend"):
            (work / path.name).write_bytes(path.read_bytes())
        (work / "Sources.bend").write_text(
            "import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\n"
            "def verdict(v: S.Value) -> Nat:\n  match v:\n    case S.Good{S.Word{n}}: 2n+n\n    case S.Fault{}: 0n\n    case _: 1n\n"
            + "\n".join(parts) + "\ndef main() -> List<&2,Nat>:\n  [" + ", ".join(terms) + "]\n")
        out = subprocess.run(["bend", "Sources.bend"], cwd=work, capture_output=True, text=True, timeout=500)
        got = [int(x) for x in re.findall(r"(\d+)n", out.stdout)]
        assert len(got) == len(terms), (out.stdout + out.stderr)[:1500]
    wrong = [(*w, g - 2) for w, g in zip(wanted, got) if g != 0 and (w[2] is None or g != w[2] + 2)]
    return len(terms) // len(inputs), why, got.count(0), wrong


# Each function reads out of range for x = 5, also where nothing uses the value.
FAULTS = [
    "for i in 0..x { let n = t.nums[i]; } return 1;",
    "var v = 0; for i in 0..x { v = t.nums[i]; v = 2; } return v;",
    "for r in t.rows { for i in 0..x { let n = t.nums[i]; } } return 1;",
    "for r in t.rows { var v = 0; for i in 0..x { v = t.nums[i]; } } return 1;",
    "var v = 0; for r in t.rows { v = t.nums[x]; break; } for r in xs { v = 0; } return v;",
    "for i in 0..4 { let n = t.nums[i]; for j in 0..x { let m = t.rows[j].a; if j == 9 { return 5; } } } return 1;",
    "for i in t.nums[x]..4 { let n = t.nums[i]; } return 1;",
    "for i in 0..t.nums[x] { let n = t.nums[i]; } return 1;",
    "var i = 0; while i < x { let n = t.nums[i]; i += 1; } return 1;",
    "for r in t.rows { let n = xs[x]; continue; } return 1;",
    "for r in t.rows { } return t.nums[x];",
]


# Loops over a text, which is a parameter before or after the record. In `prefix`
# the callee loops over a part of the text that is longer in every round.
BYTES = """let NOTHING: i64 = -1;
fn find(s: const u8[:], x: i64) -> i64 { for c, i in s { if (c as i64) == x { return i; } } return NOTHING; }
fn sum(s: const u8[:], x: i64) -> i64 { var n = x; for c in s { n += c as i64; } return n; }
fn runs(s: const u8[:], x: i64) -> i64 { var n = 0; for c, i in s { for d, j in s { if j >= i { break; } if c == d { n += 1; } } } return n + x; }
fn both(s: const u8[:], u: const u8[:], x: i64) -> i64 { var n = 0; for c, i in s { for d, j in u { if c == d { n += i + j; } } } return n + x; }
fn after(s: const u8[:], x: i64) -> i64 { var n = 0; for c, i in s { if i < x { continue; } n += c as i64; } return n; }
fn at(s: const u8[:], x: i64) -> i64 { for c, i in s { if (c as i64) == x { return i; } } return s.len; }
fn part(s: const u8[:], x: i64) -> i64 { var n = 0; for c, i in s { if (c as i64) == x { continue; } n += at(s[i..s.len], 97) + i; } return n + x; }
fn last(s: const u8[:], x: i64) -> i64 { var n = 0; for c, i in s { n = i; if n > x { break; } } return n + x; }
fn three(s: const u8[:], x: i64) -> i64 {
    var n = 0;
    for c, i in s { for d, j in s { if j == i { continue; } for e, k in s { if k > j { break; } if e == d { continue; } n += k + i; } } }
    return n + x;
}
fn early(s: const u8[:], x: i64) -> i64 { for c, i in s { for d, j in s { if j > i && c == d { return i + j; } } } return x; }
fn again(s: const u8[:], x: i64) -> i64 { var n = 0; for c, i in s { n += i; } for d, j in s { if j < x { continue; } n += j + 1; } return n; }
fn back(s: const u8[:], x: i64) -> i64 { var n = 0; for c, i in s { n += s[s.len - i - 1] as i64; if i == x { break; } } return n + x; }
fn same(a: const u8[:], b: const u8[:]) -> bool { if a.len != b.len { return false; } for c, i in a { if c != b[i] { return false; } } return true; }
fn prefix(s: const u8[:], u: const u8[:], x: i64) -> i64 { for c, i in s { if same(s[0..i], u) { return i; } } return x; }
fn main() {
"""
TEXTS = ["", "a", "abca", "zz a"]


def verify_bytes(goosew):
    """The model of a loop over the bytes of a text gives the native answer."""
    names = {"find": 1, "sum": 1, "runs": 1, "both": 2, "after": 1,
             "part": 1, "last": 1, "three": 1, "early": 1, "again": 1, "back": 1, "prefix": 2}
    calls = [(n, texts, x) for n, count in names.items() for texts in ([(t,) for t in TEXTS] if count == 1 else
             [(t, u) for t in TEXTS for u in TEXTS]) for x in (0, 2, 97)]
    main = "".join(f" print({n}({', '.join(json.dumps(t) for t in texts)}, {x}));\n" for n, texts, x in calls) + "}\n"
    library = BYTES[:BYTES.index("fn main")]
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        (work / "p.goose").write_text(BYTES + main)
        answers = native(goosew, work / "p.goose", work)
        (work / "l.goose").write_text(library)
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", work / "l.goose"]))
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
        parts, terms = [], []
        for name in names:
            body = "\n".join(capture.capture_root(ir, roots[name], general=True).definitions)
            parts.append(re.sub(r"\b(body\d+|tree|region\d+)\(", rf"{name}_\1(", body))
        for name, texts, x in calls:
            values = [*(f"S.Good{{S.View{{0n, {len(t)}n, [" + ", ".join(f"{b}n" for b in t.encode()) + "]}}" for t in texts), f"S.word({x}n)"]
            env = "G.EmptyEnv{}"
            for slot, value in enumerate(values):
                env = f"G.Bind{{{slot}n, {value}, {env}}}"
            terms.append(f"verdict(G.eval({name}_tree(), {env}, S.Exact{{}}))")
        for path in (ROOT / "src").glob("*.bend"):
            (work / path.name).write_bytes(path.read_bytes())
        (work / "Bytes.bend").write_text(
            "import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\n"
            "def verdict(v: S.Value) -> Nat:\n  match v:\n    case S.Good{S.Word{n}}: 2n+n\n    case S.Fault{}: 0n\n    case _: 1n\n"
            + "\n".join(parts) + "\ndef main() -> List<&2,Nat>:\n  [" + ", ".join(terms) + "]\n")
        out = subprocess.run(["bend", "Bytes.bend"], cwd=work, capture_output=True, text=True, timeout=500)
    got = [int(x) for x in re.findall(r"(\d+)n", out.stdout)]
    assert len(got) == len(answers), (out.stdout + out.stderr)[:1500]
    # The word -1 has a form of its own, which `verdict` reports as 1.
    wrong = [(c, a, g - 2) for c, a, g in zip(calls, answers, got) if g != (1 if a == -1 else a + 2)]
    assert not wrong, f"(call, native, model) {wrong[:3]}"
    print(f"Compared {len(got)} runs of loops over texts with their native runs")


def verify_items(goosew):
    """The audit reads the columns of a slice through the rows that a loop binds."""
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "l.goose"
        path.write_text("struct Row { a: i64, b: i32, c: i64 }\nfn seek(rows: const Row[:], x: i64) -> i64 "
                        "{ for r, i in rows { if r.c == x { return i; } } return -1; }\n")
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
    root, = (n["id"] for n in ir["nodes"] if n["kind"] == 3)
    original = capture.capture_root(ir, root, general=True).evidence
    listed, = original["functions"][0]["row_slices"]
    assert [c["name"] for c in listed["table"]["columns"]] == ["c"] and kernel.row_slice(original, listed["id"]) == listed

    def refuse(label, change):
        archive = copy.deepcopy(original)
        nodes = {n["id"]: n for n in archive["nodes"]}
        item = nodes[next(n for n in nodes.values() if n["kind"] == 29)["first"]]
        use = next(nodes[n["left"]] for n in nodes.values() if n["kind"] == 21 and nodes[n["left"]].get("symbol") == item["symbol"])
        change(item, nodes[item["next"]], use)
        try:
            same = kernel.row_slice(archive, listed["id"]) == listed
        except ValueError as error:
            assert "slice iteration" in str(error), (label, error)
        else:
            assert not same, f"accepted {label}"

    refuse("an item of another type", lambda item, at, use: item.update(type_id=5))
    refuse("an item that is no loop variable", lambda item, at, use: item.update(kind=10))
    refuse("an item with a flag", lambda item, at, use: item.update(flags=1))
    refuse("a narrow position", lambda item, at, use: at.update(type_id=4))
    refuse("a third name", lambda item, at, use: at.update(next=item["id"]))
    refuse("one name for both", lambda item, at, use: at.update(symbol=item["symbol"]))
    refuse("a use with another type", lambda item, at, use: use.update(type_id=5))
    refuse("a use of another name", lambda item, at, use: use.update(symbol=at["symbol"]))


ROW_RESULTS = """struct Row { a: i64, b: i32 }
root struct Tab { depth: i64, rows: Row[>..], nums: i64[>..], other: Row[>..] }
fn at(t: const Tab&, i: i64) -> const Row& { if i < t.rows.len && i != 2 { return t.rows[i]; } return t.rows[3]; }
fn again(t: const Tab&, i: i64) -> const Row& { if i == 1 { return t.rows[2]; } return at(t, i); }
"""
SEARCH = "for r in t.rows { if r.a == 9 { return 0; } }"
ROW_BODIES = [
    "return at(t, x).a + 1;",
    "return at(t, 1).a + (at(t, x).b as i64);",
    "if again(t, x).a == 3 { return 7; } return again(t, x).b as i64;",
    "var n = 0; for r, i in t.rows { n += again(t, i).a + r.a; } return n;",
    "for v, i in xs { if at(t, i).a == x { return i; } } return 9;",
]
ROW_REFUSED = {
    "rows of two tables": "fn bad(t: const Tab&, i: i64) -> const Row& { if i == 0 { return t.other[0]; } return t.rows[i]; }",
    "a row beside a number": "fn bad2(t: const Tab&, i: i64) -> const Row&, i64 { return t.rows[i], i; }",
    "a recursive query": "recursive fn bad3(t: const Tab&, i: i64) -> const Row& { if i == 0 { return t.rows[0]; } return bad3(t, i - 1); }",
}


def verify_row_results(goosew):
    """A field of the row that a query returns is read as the field of that row."""
    names = [f"t{i}" for i in range(len(ROW_BODIES))]
    signature = "(t: const Tab&, xs: const i64[:], x: i64) -> i64"
    text = ROW_RESULTS + "".join(f"fn {n}{signature} {{ {SEARCH} {b} }}\n" for n, b in zip(names, ROW_BODIES))
    main = ("fn main() { var t = Tab { depth: 2, rows: [], nums: [], other: [] };"
            + "".join(f" t.rows.push(Row {{ a: {a}, b: {b} }});" for a, b in ROWS)
            + f" let xs: i64[..] = {XS};\n" + "".join(f" print({n}(t, xs[..], {x}));\n" for n in names for x in INPUTS) + "}\n")
    read, why, faults, wrong = run(goosew, text, main, names)
    assert read == len(names) and not faults and not wrong, (read, why, faults, wrong)
    helper = "fn raw(t: const Tab&, i: i64) -> const Row& { return t.rows[i]; }\n"
    read, why, faults, _ = run(goosew, ROW_RESULTS + helper + f"fn t0{signature} {{ {SEARCH} let n = raw(t, x).a; return 1; }}\n", "", ["t0"], [5])
    assert (read, faults) == (1, 1), f"a row out of range has a value: {why}"
    for label, helper in ROW_REFUSED.items():
        name = re.search(r"(\w+)\(", helper)[1]
        use = f"let r, n = {name}(t, x); return r.a + n;" if ", i64 {" in helper else f"return {name}(t, x).a;"
        read, *_ = run(goosew, ROW_RESULTS + f"{helper}\nfn t0{signature} {{ {SEARCH} {use} }}\n", "", ["t0"], [1])
        assert not read, f"accepted {label}"

    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "l.goose"
        path.write_text(text)
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    original = capture.capture_root(ir, roots["t2"], general=True).evidence

    def base(change):
        archive = copy.deepcopy(original)
        nodes, types = ({n["id"]: n for n in archive[k]} for k in ("nodes", "components"))
        member = next(n for n in nodes.values() if n["kind"] == 21 and nodes[n["left"]]["kind"] == 18
                      and nodes[nodes[n["left"]]["left"]]["kind"] == 20)
        returns = [nodes[n["first"]] for n in nodes.values() if n["kind"] == 33 and nodes[n["first"]]["kind"] == 18]
        change(member, returns, nodes, types)
        return kernel.indexed_base(member, nodes, {}, types)

    index = base(lambda *_: None)
    assert index["kind"] == 22
    changes = {
        "a returned value that borrows nothing": lambda m, rs, ns, ts: rs[0].update(integer=23),
        "a returned row that is no element": lambda m, rs, ns, ts: rs[0].update(left=m["id"]),
        "a writable row": lambda m, rs, ns, ts: ts[rs[0]["type_id"]].update(flags=0),
        "a second result": lambda m, rs, ns, ts: rs[0].update(next=rs[1]["id"]),
        "a result of another type": lambda m, rs, ns, ts: rs[0].update(type_id=5),
        "a row of another table": lambda m, rs, ns, ts: ns[ns[rs[0]["left"]]["left"]].update(symbol=m["symbol"]),
    }
    for label, change in changes.items():
        try:
            base(change)
        except ValueError as error:
            assert "row" in str(error), (label, error)
        else:
            raise AssertionError(f"accepted {label}")
    print("Compared functions that return a row with their native runs")


def verify(goosew, seeds=(1,), count=40):
    verify_row_results(goosew)
    verify_items(goosew)
    verify_bytes(goosew)
    names = [f"t{i}" for i in range(len(FAULTS))]
    text = HEADER + "".join(f"fn {n}(t: const Tab&, xs: const i64[:], x: i64) -> i64 {{ {b} }}\n" for n, b in zip(names, FAULTS))
    read, why, faults, _ = run(goosew, text, "", names, [5])
    assert read == faults == len(FAULTS), f"a read out of range has a value: {read} read, {faults} faults, {why}"
    for seed in seeds:
        text, main, names = program(seed, count)
        read, why, faults, wrong = run(goosew, text, main, names)
        if wrong:
            source = next(line for line in text.splitlines() if line.startswith(f"fn {wrong[0][0]}("))
            raise AssertionError(f"seed {seed}: (function, input, native, model) {wrong[:3]}\n{source}")
        # Refusals and faults are allowed, but the test must keep its subject.
        assert read >= count * 9 // 10 and faults == 0, f"seed {seed}: {read} of {count} read, {faults} faults, {why}"
        print(f"Compared {read} functions with loops with their native runs (seed {seed})")


if __name__ == "__main__":
    first, last, count = (int(x) for x in (sys.argv[1:] or ["1", "2", "40"]))
    verify(os.environ.get("GOOSEW", "goosew"), range(first, last), count)
