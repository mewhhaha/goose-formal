"""Compare the source reader for writer procedures with native runs of random programs.

Each function edits one record. The captured model is evaluated in Bend and
has to give the record that the compiled program prints.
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

HEADER = """struct Event { start: i32, operand: i32, opcode: u8 }
struct Body { events: Event[>..]&, record_events: bool, code: u8[>..]&, spare: u8[>..]&, labels: i64[>..]&, depth: i64 }
inline fn byte(out: u8[>..]&, value: i64) { out.push((value & 255) as u8); }
inline fn record(f: Body&, opcode: i64, operand: i64) {
    if f.record_events { f.events.push(Event { start: f.code.len as i32, operand: operand as i32, opcode: opcode as u8 }); }
}
inline fn control(f: Body&, opcode: i64) { record(f, opcode, 0); byte(f.code, opcode); }
inline fn local(f: Body&, value: i64) -> i64 { let at = f.labels.len; f.labels.push(value); return at; }
inline fn saved(f: Body&, value: i64) -> i64 { let at = local(f, value); record(f, 33, at); byte(f.code, at); return at; }
inline fn choice(f: Body&, value: i64) { if value > 2 { byte(f.code, 9); byte(f.code, value); return; } byte(f.code, 7); byte(f.code, value); }
"""
INPUTS = [(rec, kind) for rec in (False, True) for kind in (0, 1, 3, 4)]


class Gen:
    def __init__(self, rng, callees):
        self.rng, self.callees, self.fresh = rng, callees, 0

    def value(self, names, simple=False):
        r = self.rng
        pick = [str(r.randrange(7)), "kind", *names]
        if simple:
            return r.choice(pick)
        pick += ["f.depth", "f.labels[0]", "f.code.len", "f.labels.len", "f.events.len", "kind + 2", "f.depth + 1",
                 *(f"{n} + f.depth" for n in names)]
        return r.choice(pick)

    def cond(self, names):
        r = self.rng
        a, b = self.value(names), self.value(names)
        test = f"{a} {r.choice(['==', '<', '>=', '!='])} {b}"
        if r.random() < 0.3:
            test += r.choice([" && ", " || "]) + r.choice(["f.record_events", f"{self.value(names)} < 3"])
        return test

    def block(self, names, depth, final, results):
        """Statements. A final list may return early."""
        r, out, names = self.rng, [], list(names)
        for _ in range(r.randrange(1, 5)):
            kind = r.choices(["control", "byte", "push", "pop", "depth", "flag", "let", "if", "early", "local", "whole"],
                             [5, 3, 3, 2, 3, 1, 3, 4 if depth else 0, 2 if final and depth else 0, 2, 2])[0]
            if kind == "control":
                out.append(f"control(f, {self.value(names, True)});")
            elif kind == "byte":
                out.append(f"{r.choice(['byte(f.code', 'choice(f'])}, {self.value(names, True)});")
            elif kind == "push":
                out.append(f"f.labels.push({self.value(names)});")
            elif kind == "pop":
                out.append("f.labels.pop();")
            elif kind == "depth":
                out.append(f"f.depth = {self.value(names)};")
            elif kind == "flag":
                out.append(f"f.record_events = {r.choice(['true', 'false', self.cond(names)])};")
            elif kind in ("let", "local"):
                self.fresh += 1
                right = self.value(names) if kind == "let" else f"{r.choice(['local', 'saved'])}(f, {self.value(names, True)})"
                out.append(f"let n{self.fresh} = {right};")
                names.append(f"n{self.fresh}")
            elif kind == "whole" and self.callees:
                name, gives = r.choice(self.callees)
                call = f"{name}(f, {self.value(names, True)})"
                if gives:
                    self.fresh += 1
                    call = f"let n{self.fresh} = {call}"
                    names.append(f"n{self.fresh}")
                out.append(call + ";")
            elif kind == "if":
                text = f"if {self.cond(names)} {{ {self.block(names, depth - 1, False, False)} }}"
                if r.random() < 0.5:
                    text += f" else {{ {self.block(names, depth - 1, False, False)} }}"
                out.append(text)
            elif kind == "early":
                inner = self.block(names, 0, False, False)
                back = f"return {self.value(names)};" if results else "return;"
                text = f"{{ {inner} {back} }}"
                if r.random() < 0.5:
                    other = self.block(names, 0, False, False)
                    if "let " not in other:
                        pair = [text, f"{{ {other} }}"]
                        r.shuffle(pair)
                        text = " else ".join(pair)
                out.append(f"if {self.cond(names)} {text}")
        return " ".join(out)

    def function(self, name, results):
        first = self.rng.choice(["control(f, 11)", "control(f, 11)", "control(f, 11)", "byte(f.code, 11)"])
        body = self.block([], 2, True, results)
        tail = f" return {self.value([])};" if results else ""
        giving = [n for n, gives in self.callees if gives]
        if results and giving and self.rng.random() < 0.3:
            tail = f" return {self.rng.choice(giving)}(f, {self.value([], True)});"
        return f"fn {name}(f: Body&, kind: i64){' -> i64' if results else ''} {{ {first}; {body}{tail} }}\n"


def program(seed, count):
    rng, text, names = random.Random(seed), HEADER, []
    for at in range(count):
        results = rng.random() < 0.4
        text += Gen(rng, names[-3:]).function(f"t{at}", results)
        names.append((f"t{at}", results))
    runs = "fn show(f: Body&, got: i64) { print(\"R\"); print(got); print(f.record_events); print(f.depth);" \
           " for e in f.events { print(\"E\"); print(e.start); print(e.operand); print(e.opcode); }" \
           " for c in f.code { print(\"C\"); print(c); } for l in f.labels { print(\"L\"); print(l); } }\n"
    main = "fn main() {\n"
    for at, (name, results) in enumerate(names):
        for rec, kind in INPUTS:
            main += (f"  run{at}({str(rec).lower()}, {kind});\n")
        runs += (f"fn run{at}(rec: bool, kind: i64) {{ var ev: Event[>..] = []; var co: u8[>..] = [65]; var sp: u8[>..] = [];"
                 " var la: i64[>..] = [2, 5, 1, 0, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3];"
                 " var f = Body { events: ev, record_events: rec, code: co, spare: sp, labels: la, depth: 4 };"
                 + (f" let got = {name}(f, kind); show(f, got); }}\n" if results else f" {name}(f, kind); show(f, 0); }}\n"))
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
        for at, (name, results) in enumerate(names):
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
            used += 1
            observed = {f["name"] for f in body.projected["observed"]}
            defs = "\n".join(body.definitions)
            defs = re.sub(r"\b(body\d+|tree|region\d+)\(", rf"p{at}_\1(", defs)
            parts.append(defs)
            for k, (rec, kind) in enumerate(INPUTS):
                got = native[at * len(INPUTS) + k]
                def value(rec, depth, events, code, labels):
                    items = [("events", f"S.Table{{[{', '.join('[' + ', '.join(f'{x}n' for x in e) + ']' for e in events)}]}}"),
                             ("record_events", f"S.Bit{{{rec}{{}}}}"), ("code", f"S.Buffer{{[{', '.join(f'{c}n' for c in code)}], []}}"),
                             ("spare", "S.Nope"), ("labels", f"S.Table{{[{', '.join(f'[{x}n]' for x in labels)}]}}"),
                             ("depth", f"S.Word{{{depth}n}}")]
                    tree = "S.EmptyRecord{}"
                    for o, (n, v) in reversed(list(enumerate(items))):
                        if n in observed:
                            tree = f"S.Field{{{o}n, {v}, {tree}}}"
                    return tree
                start = value(rec, 4, [], [65], [2, 5, 1, 0] + [3] * 16)
                end = value(got["rec"], got["depth"], got["E"], got["C"], got["L"])
                if results:
                    end = f"S.Pair{{S.Word{{{got['got']}n}}, {end}}}"
                parts.append(f"def p{at}_case{k}() -> {{G.eval(p{at}_tree(), G.Bind{{1n, S.Good{{S.Word{{{kind}n}}}}, "
                             f"G.Bind{{0n, S.Good{{{start}}}, G.EmptyEnv{{}}}}}}, S.Exact{{}}) == S.Good{{{end}}} : S.Value}}:\n  {{==}}")
        for path in (ROOT / "src").glob("*.bend"):
            (work / path.name).write_bytes(path.read_bytes())
        (work / "Sources.bend").write_text("import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\n" + "\n".join(parts) + "\n")
        out = subprocess.run(["bend", "Sources.bend"], cwd=work, capture_output=True, text=True)
        good = "ALL PROOFS CHECK" in out.stdout
        return used, why, errors, good, out.stdout + out.stderr


def check(goosew, seeds=(1, 2), count=30):
    for seed in seeds:
        used, why, errors, good, out = run(seed, count, goosew)
        assert not errors, (seed, errors)
        assert good, (seed, out[:2000])
        assert used > count // 3, (seed, used, why)
        print("Read", used, "of", count, "random procedures. All agree with native runs.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    first, last, count = (int(x) for x in (sys.argv[1:] or ["1", "3", "30"]))
    check(os.environ.get("GOOSEW", "goosew"), range(first, last), count)
