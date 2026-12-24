"""Compare loops that call a recursive query with native runs, as source and as compiled code."""
from concurrent.futures import ThreadPoolExecutor
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path[:0] = [str(ROOT), str(ROOT / "tests")]

from loop_sources import native
from trusted import capture

QUERY = """struct Mark { x: i64, y: i64 }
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
"""
TEXT = """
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
STORES = {  # a line in the query, a line in the loop that calls it
    "a store of a field": ("s.used += 1;", ""),
    "a store of a cell": ("s.edges[i].a = 5;", ""),
    "a store beside the call": ("", "s.count = 1;"),
    "a store of a cell beside the call": ("", "s.marks[i].x = 1;"),
    "a loop inside the query's loop": ("var k = 0; while k < 3 { k += 1; if s.marks[k].x == b { return true; } }", ""),
}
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


def caller(name, choices):
    """A random loop, or two, around calls of the query."""
    pick, chance = choices.choice, choices.random

    def value(names):
        return pick([*names, *names, str(choices.randrange(8)), "s.used", "s.count"])

    def test(names, depth=1):
        kind = choices.randrange(4)
        if kind == 0 and depth:
            return f"({test(names, 0)} {pick(['&&', '||'])} {test(names, 0)})"
        if kind < 3:
            return f"{pick(['', '', '!'])}reach(s, {value(names)}, {value(names)}, {pick([0, 0, 0, 1, 4])})"
        return f"{value(names)} {pick(['<', '==', '!=', '>='])} {value(names)}"

    def loop(names, k, depth):
        head, new = pick([(f"for i{k} in 0..s.used", [f"i{k}", f"s.marks[i{k}].x", f"s.marks[i{k}].y"]),
                          (f"for m{k} in s.marks", [f"m{k}.x", f"m{k}.y"]), (f"for e{k} in s.edges", [f"e{k}.a", f"e{k}.b"])])
        inner = names + new * 2
        parts = [f"if {test(inner, 0)} {{ {pick(['continue', 'break'])}; }}"] if chance() < .3 else []
        if depth and chance() < .5:
            parts.append(loop(inner, k + 1, depth - 1))
        return " ".join([f"{head} {{", *parts, f"if {test(inner)} {{ return {pick(['true', 'false'])}; }} }}"])

    parts = [f"if {test(['y', 'goal'])} {{ return {pick(['true', 'false'])}; }}"] if chance() < .4 else []
    parts += [loop(["y", "goal"], 10 * k, 1) for k in range(pick([1, 1, 2]))]
    return f"fn {name}(s: State&, y: i64, goal: i64) -> bool {{ {' '.join(parts)} return {pick(['true', 'false'])}; }}\n"


def compare(goosew, text, names, marks, edges, count, inputs, some=False):
    """The verdicts (caller, y, goal, side, verdict), and the native answers. With some, leave out the callers that the rule refuses."""
    main = ("fn main() {\n var marks: Mark[>..] = []; var edges: Edge[>..] = [];\n"
            + "".join(f" marks.push(Mark {{ x: {a}, y: {b} }});\n" for a, b in marks)
            + "".join(f" edges.push(Edge {{ a: {a}, b: {b} }});\n" for a, b in edges)
            + f" var s = State {{ marks: marks, edges: edges, used: 3, count: {count} }};\n"
            + "".join(f" print(if {n}(s, {y}, {goal}) {{ 1 }} else {{ 0 }});\n" for n in names for y, goal in inputs) + "}\n")
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder)
        (work / "p.goose").write_text(text + main)
        answers = native(goosew, work / "p.goose", work)
        (work / "l.goose").write_text(text)
        gooxedo = tool()

        def extract(name):
            try:
                found, = gooxedo.extract_many(work / "l.goose", [gooxedo.Request(name, None)], 2, library=True)
                return name, found
            except (ValueError, SystemExit):
                if some:
                    return None
                raise

        with ThreadPoolExecutor(3) as pool:
            found = [f for f in pool.map(extract, names) if f]
        for path in (ROOT / "src").glob("*.bend"):
            (work / path.name).write_bytes(path.read_bytes())
        parts, terms = ["import Base\nimport ./Semantics.bend as S\nimport ./Goose.bend as G\nimport ./Wasm.bend as W\n", VERDICT], []
        for name, (_, body, (quoted, _), _) in found:
            target = quoted.modules(body, True)[0]
            law = target[target.index("law execution:"):]
            if some and "W.looped_calling(" not in law:
                continue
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
            start = {"marks": rows(marks), "edges": rows(edges), "used": "3n", "count": f"{count}n"}
            for at, (y, goal) in enumerate(inputs):
                values = [*(start[f] for f in observed), f"{y}n", f"{goal}n"]
                values += ["65536n" if k == "m" else f"{4096 * (i + 1)}n" for i, k in enumerate(kinds[len(values):])]
                there = dict(zip(kinds, values, strict=True))
                want = "True{}" if answers[names.index(name) * len(inputs) + at] else "False{}"
                for term in (source, machine):
                    term = re.sub(r"\b(" + "|".join(kinds) + r")\b", lambda m: there[m[1]], term)
                    term = re.sub(r"(?<![\w.])(code|inputs|target\d+|callee\d+)(?=\()", rf"T{name}.\1", term)
                    term = re.sub(r"(?<![\w.])C\.", f"C{name}.", term)
                    terms.append((name, y, goal, f"verdict({term}, {want})"))
        (work / "Run.bend").write_text("\n".join(parts) + "\ndef main() -> List<&2,Nat>:\n  [" + ", ".join(t for *_, t in terms) + "]\n")
        out = subprocess.run(["bend", "Run.bend"], cwd=work, capture_output=True, text=True, timeout=300)
        got = [int(x) for x in re.findall(r"(\d+)n", out.stdout)]
        assert len(got) == len(terms), (out.stdout + out.stderr)[-2500:]
        return [(*t[:3], ("source", "compiled")[i % 2], v) for i, (t, v) in enumerate(zip(terms, got))], answers


def refused(goosew):
    """The rule must not accept a query or a loop that also writes, or that has another loop inside."""
    for name, (query, loop) in STORES.items():
        text = QUERY.replace("        if e.a > 5", f"        {query}\n        if e.a > 5")
        text += f"fn t(s: State&, goal: i64) -> bool {{ for i in 0..s.used {{ {loop} if reach(s, s.marks[i].x, goal, 0) {{ return true; }} }} return false; }}\n"
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "p.goose"
            path.write_text(text)
            ir = json.loads(subprocess.run([goosew, "--library", "-O2", "--check", "--dump-ir", str(path)],
                                           check=True, capture_output=True, text=True).stdout)
        words = {t["id"]: t["text"] for t in ir["tokens"]}
        root = [n["id"] for n in ir["nodes"] if n["kind"] == 3 and words[n["token"]] == "t"][-1]
        try:
            capture.capture_root(ir, root, general=True)
        except ValueError:
            continue
        raise AssertionError(f"accepted {name}")


def verify(goosew, seed=11):
    found, answers = compare(goosew, QUERY + TEXT, NAMES, MARKS, EDGES, 5, INPUTS)
    wrong = [f for f in found if f[-1] != 1]
    assert not wrong, wrong
    assert {0, 1} == {*answers}, "only one answer"
    # A random caller may fault, which only loses its answer.
    choices = random.Random(seed)
    names = [f"t{k}" for k in range(8)]
    lines = [caller(n, choices) for n in names]
    pairs = lambda n: [[choices.randrange(9), choices.randrange(9)] for _ in range(n)]
    found, _ = compare(goosew, QUERY + "".join(lines), names, pairs(3), pairs(4), 4, [(1, 3), (2, 7), (5, 0)], some=True)
    ran = {f[0] for f in found}
    assert len(ran) > 3, f"the rule read only {len(ran)} random callers"
    wrong = [(f, lines[names.index(f[0])]) for f in found if f[-1] == 2 or f[-1] == 0 and f[-2] == "source"]
    assert not wrong, wrong
    refused(goosew)
    print(f"Ran {len(NAMES)} loops with recursive queries on {len(INPUTS)} inputs each, as source and as compiled code, "
          f"and {len(ran)} random ones, and refused {len(STORES)} with stores or another loop")


if __name__ == "__main__":
    verify(os.environ["GOOSEW"])
