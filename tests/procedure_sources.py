"""Compare both source readers for writer procedures with native runs of random programs.

Each function edits one record and may read another one beside it. The
captured model is evaluated in Bend and has to give the record that the
compiled program prints. The generated model has to agree with it, and
both readers have to accept the same functions.
"""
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
from trusted import capture
from tools import extractor

HEADER = """struct Event { start: i32 = 0, operand: i32 = 0, opcode: u8 = 0 }
struct Body { events: Event[>..]&, record_events: bool, code: u8[>..]&, spare: u8[>..]&, labels: i64[>..]&, depth: i64 }
struct Prog { limit: i64, unused: i64, sizes: i64[>..]&, wide: bool }
inline fn byte(out: u8[>..]&, value: i64) { out.push((value & 255) as u8); }
inline fn record(f: Body&, opcode: i64, operand: i64) {
    if f.record_events { f.events.push(Event { start: f.code.len as i32, operand: operand as i32, opcode: opcode as u8 }); }
}
inline fn control(f: Body&, opcode: i64) { record(f, opcode, 0); byte(f.code, opcode); }
inline fn local(f: Body&, value: i64) -> i64 { let at = f.labels.len; f.labels.push(value); return at; }
inline fn saved(f: Body&, value: i64) -> i64 { let at = local(f, value); record(f, 33, at); byte(f.code, at); return at; }
inline fn choice(f: Body&, value: i64) { if value > 2 { byte(f.code, 9); byte(f.code, value); return; } byte(f.code, 7); byte(f.code, value); }
inline fn bump(f: Body&, value: i64) -> i64 { f.depth = f.depth + value; control(f, 13); return f.depth; }
inline fn small(f: Body&, value: i64) -> bool { byte(f.code, 14); if value > 2 { return false; } f.depth = value; return true; }
inline fn size(p: const Prog&, f: Body&, value: i64) -> i64 { control(f, value); return p.sizes[0] + f.depth; }
inline fn note(f: Body&, dest: i64[>..]&, text: const u8[:], value: i64) { let at = f.code.len; f.code.append(text); dest.push(at + value); }
inline fn mark(f: Body&, dest: Event[>..]&, value: i64) { f.depth = dest.len; dest.push(Event { start: f.labels.len as i32, operand: value as i32 }); }
inline fn title(f: Body&, text: const u8[:]) -> i64 { note(f, f.labels, text, 1); return f.labels.len; }
"""
TEXT = b"hey"
COLUMNS = [("start", "i32"), ("operand", "i32"), ("opcode", "u8")]
# An operand with an effect of its own is finished before the next effect.
FIXED = ["f.depth = (bump(f, 1) + f.depth) + bump(f, 1);",
         "if bump(f, 1) + f.depth < bump(f, 2) { control(f, 3); }",
         "if (bump(f, 1) > 0 && f.depth < 3) == small(f, 1) { control(f, 3); }",
         "f.labels.push(bump(f, kind) + (f.depth + bump(f, 1)) + f.depth);",
         "let c = f.events[1]; f.events[1] = Event { start: kind as i32, operand: 9 }; f.events[0].opcode = 8;"
         " f.depth = c.start as i64 * 100 + c.operand as i64 * 10 + c.opcode as i64; f.labels.push(f.events[1].start as i64 + f.depth);",
         # An i64 parameter takes a shorter number as it is.
         "control(f, f.events[1].opcode); f.depth = bump(f, f.events[0].operand); let n = saved(f, f.events[0].opcode); f.labels.push(n);",
         # A table can grow after a loop over it.
         "for e in f.events { if e.start == kind { return; } } f.events.push(Event { start: kind as i32, operand: kind as i32 });"]
INPUTS = [(rec, kind) for rec in (False, True) for kind in (0, 1, 3, 4)]


class Gen:
    def __init__(self, rng, callees, beside, worded):
        """The record that is only read comes before the edited one, after it, or not at all.

        A worded function also gets a slice of bytes, which it can append
        or hand on, and calls helpers that take a table of the record.
        """
        self.rng, self.beside, self.fresh, self.worded = rng, beside, 0, worded
        self.callees = [c for c in callees if (beside or not c[2]) and (worded or not c[3])]
        # Half of the functions also build, change and read whole rows.
        self.rows = rng.choice([(0, 0, 0, 0), (3, 3, 2, 2)])

    def call(self, callee, names):
        name, _, beside, worded = callee
        return f"{name}({arguments(beside)}, {self.value(names, not self.rows[0])}{', text' if worded else ''})"

    def value(self, names, simple=False):
        r = self.rng
        pick = [str(r.randrange(7)), "kind", *names]
        if simple:
            return r.choice(pick)
        pick += ["f.depth", "f.labels[0]", "f.code.len", "f.labels.len", "f.events.len", "kind + 2", "f.depth + 1",
                 *(f"{n} + f.depth" for n in names)]
        if self.beside:
            pick += ["p.limit", "p.sizes[1]", "p.sizes.len", "p.sizes[0] + f.depth"]
        if r.random() < 0.25:
            made = f"{r.choice(['bump(', 'saved(', 'size(p, '] if self.beside else ['bump(', 'saved('])}f, {self.value(names, True)})"
            return r.choice([made, f"{made} + {r.choice(pick)}", f"{r.choice(pick)} + {made}", f"{made} + bump(f, 1)",
                             f"({made} + {r.choice(pick)}) + bump(f, 1)"])
        return r.choice(pick)

    def cond(self, names):
        r = self.rng
        a, b = self.value(names), self.value(names)
        test = f"{a} {r.choice(['==', '<', '>=', '!='])} {b}"
        if r.random() < 0.3:
            right = ["f.record_events", f"{self.value(names)} < 3", f"small(f, {self.value(names, True)})"]
            test += r.choice([" && ", " || "]) + r.choice(right + ["p.wide"] * bool(self.beside))
        return test

    def block(self, names, depth, final, results):
        """Statements. A final list may return early."""
        r, out, names = self.rng, [], list(names)
        for _ in range(r.randrange(1, 5)):
            kind = r.choices(["control", "byte", "push", "pop", "depth", "flag", "let", "if", "early", "local", "whole", "row", "cell", "view", "copy", "word"],
                             [5, 3, 3, 2, 3, 1, 3, 4 if depth else 0, 2 if final and depth else 0, 2, 2, *self.rows, 6 * self.worded])[0]
            if kind == "control":
                out.append(f"control(f, {self.value(names, True)});")
            elif kind == "byte":
                out.append(f"{r.choice(['byte(f.code', 'choice(f'])}, {self.value(names, True)});")
            elif kind == "push":
                out.append(f"f.labels.push({self.value(names)});")
            elif kind == "word":
                self.fresh += 1
                step = r.choice(["f.code.append(text)", f"note(f, f.labels, text, {self.value(names, True)})",
                                 f"mark(f, f.events, {self.value(names, True)})", f"let n{self.fresh} = title(f, text)"])
                if step.startswith("let"):
                    names.append(f"n{self.fresh}")
                out.append(step + ";")
            elif kind == "pop":
                out.append("f.labels.pop();")
            elif kind == "depth":
                out.append(f"f.depth {r.choice(['=', '=', '+='])} {self.value(names)};")
            elif kind == "flag":
                out.append(f"f.record_events = {r.choice(['true', 'false', self.cond(names)])};")
            elif kind in ("let", "local"):
                self.fresh += 1
                right = self.value(names) if kind == "let" else f"{r.choice(['local', 'saved'])}(f, {self.value(names, True)})"
                out.append(f"let n{self.fresh} = {right};")
                names.append(f"n{self.fresh}")
            elif kind == "row":
                parts = [f"{field}: ({self.value(names)}) as {width}" for field, width in COLUMNS]
                out.append(f"f.events.push(Event {{ {', '.join(p for p in parts if r.random() < 0.8)} }});")
            elif kind == "cell":
                field, width = r.choice(COLUMNS)
                if r.random() < 0.2:
                    out.append(f"f.labels[{r.randrange(4)}] = {self.value(names)};")
                else:
                    out.append(f"f.events[{r.randrange(2)}].{field} = ({self.value(names)}) as {width};")
            elif kind == "view":
                self.fresh += 1
                out.append(f"let v{self.fresh}: const Event& = f.events[{r.randrange(2)}];")
                out.append(f"let n{self.fresh} = v{self.fresh}.{r.choice(COLUMNS)[0]} as i64 + {self.value(names)};")
                names.append(f"n{self.fresh}")
            elif kind == "copy":
                # The row changes after the copy, which keeps the old values.
                self.fresh += 1
                at, (field, width) = r.randrange(2), r.choice(COLUMNS)
                out.append(f"let c{self.fresh} = f.events[{at}]; f.events[{at}].{field} = ({self.value(names, True)}) as {width};")
                out.append(f"let n{self.fresh} = c{self.fresh}.{r.choice([field, r.choice(COLUMNS)[0]])} as i64 + {self.value(names)};")
                names.append(f"n{self.fresh}")
            elif kind == "whole" and self.callees:
                callee = r.choice(self.callees)
                call = self.call(callee, names)
                if callee[1]:
                    self.fresh += 1
                    call = f"let n{self.fresh} = {call}"
                    names.append(f"n{self.fresh}")
                out.append(call + ";")
            elif kind == "if":
                text = f"if {self.cond(names)} {{ {self.block(names, depth - 1, final, results)} }}"
                if r.random() < 0.5:
                    text += f" else {{ {self.block(names, depth - 1, final, results)} }}"
                out.append(text)
            elif kind == "early":
                inner = self.block(names, 0, False, False)
                back = f"return {self.value(names)};" if results else "return;"
                text = f"{{ {inner} {back} }}"
                if r.random() < 0.5:
                    pair = [text, f"{{ {self.block(names, 0, False, False)} }}"]
                    r.shuffle(pair)
                    text = " else ".join(pair)
                out.append(f"if {self.cond(names)} {text}")
        return " ".join(out)

    def function(self, name, results):
        first = self.rng.choice(["control(f, 11)", "control(f, 11)", "control(f, 11)", "byte(f.code, 11)"])
        body = self.block([], 2, True, results)
        tail = f" return {self.value([])};" if results else ""
        giving = [c for c in self.callees if c[1]]
        if results and giving and self.rng.random() < 0.3:
            tail = f" return {self.call(self.rng.choice(giving), [])};"
        taken = arguments(self.beside).replace("p", "p: const Prog&").replace("f", "f: Body&")
        taken += ", kind: i64" + ", text: const u8[:]" * self.worded
        return f"fn {name}({taken}){' -> i64' if results else ''} {{ {first}; {body}{tail} }}\n"


def arguments(beside):
    return {None: "f", "before": "p, f", "after": "f, p"}[beside]


def program(seed, count):
    rng, text, names = random.Random(seed), HEADER, []
    for at, body in enumerate(FIXED):
        text += f"fn t{at}(f: Body&, kind: i64) {{ control(f, 11); {body} }}\n"
        names.append((f"t{at}", False, None, False))
    for at in range(len(FIXED), count):
        results = rng.random() < 0.4
        beside = rng.choice([None, "before", "after"])
        worded = rng.random() < 0.3
        text += Gen(rng, names[-3:], beside, worded).function(f"t{at}", results)
        names.append((f"t{at}", results, beside, worded))
    runs = "fn show(f: Body&, got: i64) { print(\"R\"); print(got); print(f.record_events); print(f.depth);" \
           " for e in f.events { print(\"E\"); print(e.start); print(e.operand); print(e.opcode); }" \
           " for c in f.code { print(\"C\"); print(c); } for l in f.labels { print(\"L\"); print(l); } }\n"
    main = "fn main() {\n"
    for at, (name, results, beside, worded) in enumerate(names):
        given = arguments(beside) + ", kind" + f', "{TEXT.decode()}"' * worded
        for rec, kind in INPUTS:
            main += (f"  run{at}({str(rec).lower()}, {kind});\n")
        runs += (f"fn run{at}(rec: bool, kind: i64) {{ var ev: Event[>..] = [Event {{ start: 1, operand: 2, opcode: 3 }}, Event {{ start: 4, operand: 5, opcode: 6 }}]; var co: u8[>..] = [65]; var sp: u8[>..] = [];"
                 " var la: i64[>..] = [2, 5, 1, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3];"
                 " var f = Body { events: ev, record_events: rec, code: co, spare: sp, labels: la, depth: 4 };"
                 " var si: i64[>..] = [6, 1]; var p = Prog { limit: 3, unused: 8, sizes: si, wide: true };"
                 + (f" let got = {name}({given}); show(f, got); }}\n" if results else
                    f" {name}({given}); show(f, 0); }}\n"))
    return text, runs + main + "}\n", names


def parse(out):
    found = []
    words = out.split()
    at = 0
    while at < len(words):
        w = words[at]
        if w == "R":
            found.append({"got": int(words[at + 1]), "rec": words[at + 2] in ("true", "1"), "depth": int(words[at + 3]),
                          "E": [], "C": [], "L": []})
            at += 4
        elif w == "E":
            found[-1]["E"].append([int(x) for x in words[at + 1:at + 4]])
            at += 4
        else:
            found[-1][w].append(int(words[at + 1]))
            at += 2
    return found


def native_run(goosew, work):
    """Run the plain Wasm build of the program."""
    compiler = Path(goosew).resolve()
    subprocess.run([compiler, "--no-daemon", "--stdlib", compiler.parent / "stdlib", "-O0", work / "p.goose", "-o", work / "p.wasm"],
                   check=True, stdout=subprocess.DEVNULL)
    return subprocess.run(["node", compiler.parents[2] / "scripts/run_wasm.mjs", work / "p.wasm"], stdin=subprocess.DEVNULL,
                          capture_output=True, text=True, timeout=60)


def fields(observed, items):
    """A record's observed fields as one term, and as separate inputs of the generated model."""
    tree, inputs = "S.EmptyRecord{}", []
    for ordinal, (name, value) in reversed(list(enumerate(items))):
        if name in observed:
            tree = f"S.Field{{{ordinal}n, {value}, {tree}}}"
            inputs.insert(0, re.fullmatch(r"S\.\w+\{(.*?)(?:, \[\])?\}", value)[1])
    return tree, inputs


def state(observed, rec, depth, events, code, labels):
    rows = ", ".join("[" + ", ".join(f"{x}n" for x in e) + "]" for e in events)
    return fields(observed, [
        ("events", f"S.Table{{[{rows}]}}"), ("record_events", f"S.Bit{{{rec}{{}}}}"),
        ("code", f"S.Buffer{{[{', '.join(f'{c}n' for c in code)}], []}}"), ("spare", "S.Nope"),
        ("labels", f"S.Table{{[{', '.join(f'[{x}n]' for x in labels)}]}}"), ("depth", f"S.Word{{{depth}n}}")])


def generated(ir, name, root, steps):
    """The model of a function from the other reader, or None if it refuses."""
    raw = json.dumps(ir).encode()
    out = subprocess.run([*extractor.command(len(raw)), name, f"{'=' if steps else ''}{root}"], input=raw, capture_output=True)
    return out.stdout.decode() if out.returncode == 0 else None


def run(seed, count, goosew):
    text, main, names = program(seed, count)
    with tempfile.TemporaryDirectory() as work:
        work = Path(work)
        (work / "p.goose").write_text(text + main)
        out = native_run(goosew, work)
        assert out.returncode == 0, (out.stdout + out.stderr)[-2000:]
        native = parse(out.stdout)
        assert len(native) == count * len(INPUTS), out.stdout[:500]
        (work / "l.goose").write_text(text)
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", work / "l.goose"]))
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
        why, used, parts, errors = {}, 0, [], []
        for at, (name, results, beside, worded) in enumerate(names):
            try:
                body = capture.capture_root(ir, roots[name])
            except ValueError as error:
                why[str(error)[:60]] = why.get(str(error)[:60], 0) + 1
                continue
            except Exception as error:
                errors.append((name, repr(error)))
                continue
            if not body.emission.get("procedure"):
                # A writer of one byte field, which gives only that field.
                why["byte field"] = why.get("byte field", 0) + 1
                continue
            model = generated(ir, name, roots[name], body.emission.get("steps"))
            if model is None:
                errors.append((name, "refused by the generator"))
                continue
            used += 1
            (work / f"Model{at}.bend").write_text(model)
            observed = {f["name"] for record in [body.projected, *body.projected.get("others", [])]
                        for f in record["observed"]}
            defs = "\n".join(body.definitions)
            defs = re.sub(r"\b(body\d+|tree|region\d+)\(", rf"p{at}_\1(", defs)
            parts.append(defs)
            for k, (rec, kind) in enumerate(INPUTS):
                got = native[at * len(INPUTS) + k]
                start, given = state(observed, rec, 4, [[1, 2, 3], [4, 5, 6]], [65], [2, 5, 1, 0] + [3] * 16)
                end, _ = state(observed, got["rec"], got["depth"], got["E"], got["C"], got["L"])
                if results:
                    end = f"S.Pair{{S.Word{{{got['got']}n}}, {end}}}"
                read, others = fields(observed, [("limit", "S.Word{3n}"), ("unused", "S.Nope"), ("sizes", "S.Table{[[6n], [1n]]}"),
                                                 ("wide", "S.Bit{True{}}")])
                inputs = {None: given, "before": others + given, "after": given + others}[beside] + [f"{kind}n"]
                slots = {None: [start], "before": [read, start], "after": [start, read]}[beside] + [f"S.Word{{{kind}n}}"]
                if worded:
                    letters = "[" + ", ".join(f"{c}n" for c in TEXT) + "]"
                    inputs.append(letters)
                    slots.append(f"S.View{{0n, {len(TEXT)}n, {letters}}}")
                env = "G.EmptyEnv{}"
                for slot, term in enumerate(slots):
                    env = f"G.Bind{{{slot}n, S.Good{{{term}}}, {env}}}"
                parts.append(f"def p{at}_case{k}() -> {{G.eval(p{at}_tree(), {env}, S.Exact{{}}) == S.Good{{{end}}} : S.Value}}:\n  {{==}}")
                parts.append(f"def p{at}_model{k}() -> {{M{at}.run({', '.join(inputs)}) == S.Good{{{end}}} : S.Value}}:\n  {{==}}")
        for path in (ROOT / "src").glob("*.bend"):
            (work / path.name).write_bytes(path.read_bytes())
        head = ["import Base", "import ./Semantics.bend as S", "import ./Goose.bend as G",
                *(f"import ./{path.name} as M{path.stem[5:]}" for path in work.glob("Model*.bend"))]
        (work / "Sources.bend").write_text("\n".join([*head, *parts]) + "\n")
        out = subprocess.run(["bend", "Sources.bend"], cwd=work, capture_output=True, text=True)
        good = "ALL PROOFS CHECK" in out.stdout
        return used, why, errors, good, out.stdout + out.stderr


def check(goosew, seeds=(1, 2), count=30):
    for seed in seeds:
        used, why, errors, good, out = run(seed, count, goosew)
        assert not errors, (seed, errors)
        assert good, (seed, out[:2000])
        assert used > count // 3, (seed, used, why)
        print("Read", used, "of", count, "random procedures. Both readers agree with native runs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    first, last, count = (int(x) for x in (sys.argv[1:] or ["1", "3", "30"]))
    check(os.environ.get("GOOSEW", "goosew"), range(first, last), count)
