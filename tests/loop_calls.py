"""Compare loops that call a recursive query with native runs, as source and as compiled code."""
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

from loop_sources import native
from trusted import loops

TEXT = """struct Mark { x: i64, y: i64 }
struct Edge { a: i64, b: i64 }
struct State { marks: Mark[:], edges: Edge[:], used: i64, count: i64 }

// Long enough that the compiler does not copy it into its callers.
recursive fn reach(s: State&, a: i64, b: i64, seen: i64) -> bool {
    if a == b { return true; }
    for i in 0..s.count {
        let bit = 1 << i;
        if (seen & bit) != 0 { continue; }
        let e: const Edge& = s.edges[i];
        if e.a == a && e.a != e.b && reach(s, e.b, b, seen | bit) { return true; }
        if e.a > 5 && e.b == a && e.b != b && reach(s, e.a, b, seen | bit) { return true; }
        if e.a > 7 && e.b > 7 && e.a != b && reach(s, e.b, b, seen | bit) { return true; }
    }
    return false;
}

fn first(s: State&, y: i64, goal: i64) -> bool {
    if goal < 0 { return false; }
    for i in 0..s.used {
        let m: const Mark& = s.marks[i];
        if m.y >= y && (m.x == goal || s.count > 0 && reach(s, m.x, goal, 0)) { return true; }
    }
    return false;
}

// The loop that calls the query is inside another one.
fn pairs(s: State&, y: i64, goal: i64) -> bool {
    for i in 0..s.used {
        if s.marks[i].y == goal { continue; }
        var found = false;
        for j in 0..s.used { if reach(s, s.marks[i].x, s.marks[j].x + y, 0) { found = true; break; } }
        if !found { return false; }
    }
    return true;
}

// One loop after another, and a call without a loop around it.
fn twice(s: State&, y: i64, goal: i64) -> bool {
    if reach(s, goal, y, 0) { return true; }
    for m in s.marks { if m.y == y && reach(s, m.x, goal, 0) { return true; } }
    for e in s.edges { if !reach(s, e.b, goal, 0) { return false; } }
    return reach(s, y, goal, 0);
}
"""
NAMES = "first", "pairs", "twice"
MARKS = [[1, 5], [4, 2], [2, 7]]
EDGES = [[1, 2], [2, 3], [3, 1], [4, 3], [6, 7]]
INPUTS = [(y, goal) for y in (0, 2, 5, 8) for goal in (3, 7, 4, 2)]
VERDICT = """
# Zero is a fault, one the right answer and two another answer.
def verdict(got: S.Value, want: Bool) -> Nat:
  match got want:
    case S.Good{S.Bit{True{}}} True{}: 1n
    case S.Good{S.Bit{False{}}} False{}: 1n
    case S.Fault{} _: 0n
    case _ _: 2n
"""


def tool():
    loader = SourceFileLoader("loop_calls_gooxedo", str(ROOT / "gooxedo"))
    module = module_from_spec(spec_from_loader(loader.name, loader))
    sys.modules[loader.name] = module
    loader.exec_module(module)
    return module


def rows(items):
    return "[" + ", ".join("[" + ", ".join(f"{x}n" for x in row) + "]" for row in items) + "]"


def verify(goosew):
    main = ("fn main() {\n var marks: Mark[>..] = []; var edges: Edge[>..] = [];\n"
            + "".join(f" marks.push(Mark {{ x: {a}, y: {b} }});\n" for a, b in MARKS)
            + "".join(f" edges.push(Edge {{ a: {a}, b: {b} }});\n" for a, b in EDGES)
            + " var s = State { marks: marks, edges: edges, used: 3, count: 5 };\n"
            + "".join(f" print(if {n}(s, {y}, {goal}) {{ 1 }} else {{ 0 }});\n" for n in NAMES for y, goal in INPUTS) + "}\n")
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        (work / "p.goose").write_text(TEXT + main)
        answers = native(goosew, work / "p.goose", work)
        (work / "l.goose").write_text(TEXT)
        gooxedo = tool()
        found = gooxedo.extract_many(work / "l.goose", [gooxedo.Request(n, None) for n in NAMES], 2, library=True)
        for path in (ROOT / "src").glob("*.bend"):
            (work / path.name).write_bytes(path.read_bytes())
        parts, terms = ["import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\nimport ./Wasm.bend as W\n", VERDICT], []
        for name, (_, body, (quoted, _), _) in zip(NAMES, found):
            assert [f for f in body.evidence["functions"] if "deep" in f and "walk" in f], name
            target = quoted.modules(body, True)[0]
            law = target[target.index("law execution:"):]
            assert "W.looped_calling(" in law, name
            kinds = [k for k, _ in re.findall(r"  for (\w+): (.*)", law[:law.index("  {")])]
            machine, source = re.search(r"\{(.*\)) == (G\.eval\(.*\)) : S\.Value\}", law).groups()
            (work / f"C{name}.bend").write_text(body.modules()["Capture.bend"])
            code = target[:target.index("law encoding:")]
            if "def inputs(" not in code:
                code += target[target.index("def inputs("):target.index("law linkage:")]
            code = re.sub(r"import \./(Model|Refine)\.bend as \w+\n", "", code)
            (work / f"T{name}.bend").write_text(code.replace("./Capture.bend", f"./C{name}.bend"))
            parts[0] += f"import ./C{name}.bend as C{name}\nimport ./T{name}.bend as T{name}\n"
            observed = [f["name"] for f in body.projected["observed"]]
            start = {"marks": rows(MARKS), "edges": rows(EDGES), "used": "3n", "count": "5n"}
            for at, (y, goal) in enumerate(INPUTS):
                values = [*(start[f] for f in observed), f"{y}n", f"{goal}n"]
                values += ["65536n" if k == "m" else f"{4096 * (i + 1)}n" for i, k in enumerate(kinds[len(values):])]
                there = dict(zip(kinds, values, strict=True))
                want = "True{}" if answers[NAMES.index(name) * len(INPUTS) + at] else "False{}"
                for term in (source, machine):
                    term = re.sub(r"\b(" + "|".join(kinds) + r")\b", lambda m: there[m[1]], term)
                    term = re.sub(r"(?<![\w.])(code|inputs|target\d+|callee\d+)(?=\()", rf"T{name}.\1", term)
                    term = re.sub(r"(?<![\w.])C\.", f"C{name}.", term)
                    terms.append((name, y, goal, f"verdict({term}, {want})"))
        (work / "Run.bend").write_text("\n".join(parts) + "\ndef main() -> List<&2,Nat>:\n  [" + ", ".join(t for *_, t in terms) + "]\n")
        out = subprocess.run(["bend", "Run.bend"], cwd=work, capture_output=True, text=True, timeout=300)
        got = [int(x) for x in re.findall(r"(\d+)n", out.stdout)]
        assert len(got) == len(terms), (out.stdout + out.stderr)[-2500:]
        wrong = [(*t[:3], ("source", "compiled")[i % 2], v) for i, (t, v) in enumerate(zip(terms, got)) if v != 1]
        assert not wrong, wrong
        assert {0, 1} == {*answers}, "only one answer"
    print(f"Ran {len(NAMES)} loops with recursive queries on {len(INPUTS)} inputs each, as source and as compiled code")


if __name__ == "__main__":
    verify(os.environ["GOOSEW"])
