"""Check a fold over a table prefix that keeps one i64 accumulator."""
import json
from pathlib import Path
import subprocess
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from tools import extractor
from trusted import capture

ROOT = Path(__file__).resolve().parents[1]
# The general rule for loops cannot read these two either.
REFUSED = {"first", "changed"}
LOOP = "var best: i64 = -1; for i in {range} {{ let g: const Guard& = s.guards[{row}]; {body} }} return best;"
# The body of the loop, its range and row, and the two rejections.
UNSUPPORTED = {
    "otherwise": ("if g.sym == sym { best = g.size; } else { best = 0; }", "0..s.glen", "i",
                  "expected a guarded accumulator update", "expected a guarded accumulator update"),
    "twice": ("if g.sym == sym { best = g.size; } best = best + 1;", "0..s.glen", "i",
              "expected an immutable scalar in a fold", "expected one final accumulator update"),
    "later": ("if g.sym == sym { best = g.size; }", "1..s.glen", "i",
              "expected a range from zero to a record field", "expected a range from zero to a record field"),
    "early": ("if g.sym == sym { return g.size; }", "0..s.glen", "i",
              "expected a guarded accumulator update", "unexpected expression in table search"),
    "first": ("if g.sym == sym { best = g.size; }", "0..s.glen", "0",
              "expected row at the scan index", "expected current index"),
    "known": ("if g.sym == sym { best = g.size; }", "0..sym", "i",
              "expected a range from zero to a record field", "expected a range from zero to a record field"),
    "compound": ("if g.sym == sym { best += g.size; }", "0..s.glen", "i",
                 "expected an assignment to the loop accumulator", "expected an assignment to the loop accumulator"),
    "changed": ("if g.sym == sym { s.glen = 0; }", "0..s.glen", "i",
                "expected assignment to a local name", "expected an assignment to the loop accumulator"),
    "local": ("if g.sym == sym { var up = g.size; best = up; }", "0..s.glen", "i",
              "expected an immutable scalar in a fold", "expected an immutable scalar in a fold"),
}
FOLD = "for i in 0..s.glen { let g: const Guard& = s.guards[i]; if g.sym == sym { best = g.size; } }"
# Whole bodies: a statement that must not be dropped, an update of
# another local, a result of another type and a second row.
BODIES = {
    "dropped": ("i64", f"var best: i64 = -1; {FOLD} if best < 0 {{ return 7; }} return best;"),
    "redirected": ("i64", "var n: i64 = 3; n = n + 1; var best: i64 = -1; "
                   + FOLD.replace("best = g.size", "n = g.size") + " return best;"),
    "tested": ("bool", f"var best: i64 = -1; {FOLD} return best > 0;"),
    "copied": ("i64", "var best: i64 = -1; " + FOLD.replace("if g", "let o: const Guard& = s.guards[i]; if o") + " return best;"),
    "empty": ("i64", "var best: i64 = -1; " + FOLD.replace("best = g.size;", "") + " return best;"),
    "unused": ("i64", "var best: i64 = -1; " + FOLD.replace("if g.sym == sym { best = g.size; }", "") + " return best;"),
}


def unsupported(compiler):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "folds.goose"
        source.write_text("struct Guard { sym: i64, size: i64 }\nroot struct State { guards: Guard[>..], glen: i64 }\n" + "".join(
            f"fn {name}(s: {'' if name == 'changed' else 'const '}State&, sym: i64) -> i64 "
            f"{{ {LOOP.format(range=limit, row=row, body=body)} }}\n"
            for name, (body, limit, row, _, _) in UNSUPPORTED.items())
            + "".join(f"fn {name}(s: const State&, sym: i64) -> {result} {{ {body} }}\n" for name, (result, body) in BODIES.items()))
        checked = subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source])
        ir = json.loads(checked)
        command = extractor.command(len(checked))
        lookup = capture.Selector(ir)
        cases = {name: case[3:] for name, case in UNSUPPORTED.items()} | {name: ("", "") for name in BODIES}
        for name, (why, reason) in cases.items():
            root, = [n for n in ir["nodes"] if n["kind"] == 3 and ir["tokens"][n["token"]]["text"] == name]
            try:
                capture.capture_root(ir, root["id"])
            except ValueError as exc:
                assert why in str(exc), (name, exc)
            else:
                raise AssertionError(f"accepted {name}")
            run = subprocess.run([*command, name, str(root["id"])], input=checked, capture_output=True)
            assert run.returncode and reason in run.stderr.decode(), (name, run)
            # The general rule for loops may read such a program. Then both
            # readers have to read it.
            try:
                lookup.read(name)
            except ValueError:
                read = False
            else:
                read = True
            run = subprocess.run([ROOT / "gooxedo", "model", source, name, "--library"], capture_output=True, text=True)
            assert read == (run.returncode == 0) == (name not in REFUSED), (name, read, run)
    print(f"Both projections rejected {len(cases)} unsupported folds as this shape, and {len(REFUSED)} in every way")


def source_changes(folder):
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    loop, = (n for n in nodes.values() if n["kind"] == 29)
    best, = (n for n in nodes.values() if n["next"] == loop["id"])
    source, item = nodes[loop["left"]], nodes[loop["first"]]
    local = nodes[nodes[loop["right"]]["first"]]
    guard = nodes[local["next"]]
    bound = nodes[nodes[guard["right"]]["first"]]
    smaller = nodes[bound["next"]]
    change = nodes[nodes[smaller["right"]]["first"]]
    index = next(n for n in nodes.values() if n["kind"] == 22)
    reject_ir(ir, root, [
        (best, "type_id", 4), (best, "third", source["id"]), (source, "flags", 1024), (source, "integer", 18), (source, "left", source["right"]), (source, "right", source["left"]),
        (item, "type_id", 4), (nodes[index["right"]], "symbol", -1), (local, "flags", local["flags"] | 1),
        (bound, "flags", bound["flags"] | 1), (guard, "third", guard["right"]), (smaller, "third", smaller["right"]),
        (change, "integer", 26), (nodes[change["left"]], "symbol", bound["symbol"]), (change, "next", change["id"]),
        (loop, "next", -1),
    ])


def check(folder, compiler):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    source_changes(folder)
    unsupported(compiler)
    row = lambda key, size: f"[{key}n,Z.mask(64n),0n,(Z.mask(64n)-1n : Nat),{size}n]"
    none = "S.Good{S.Limit{True{}, 0n}}"
    check_examples(folder, [("[],0n,1n", True, none), ("[[1n,0n,0n,0n,9n]],1n,1n", True, none),
                            (f"[{row(1, 9)},{row(1, 5)},{row(2, 2)},{row(1, 7)},{row(1, 2)}],4n,1n", True, "S.Good{S.Word{4n}}"),
                            ("[[1n]],2n,1n", False, "S.Fault{}"), ("[[1n]],1n,Z.mask(64n)", True, none)])
    reject_wasm(folder, receipt, [
        ("ignore a positive count", "290300420052", "290300420051"),
        ("start from zero", "427f21034200", "420021034200"),
    ], "enter")
    reject_wasm(folder, receipt, [
        ("keep the largest bound", "20062003590d01", "20062003570d01"),
        ("return the size", "42017d2106", "42007d2106"),
        ("another array marker", "427e520d00", "427f520d00"),
        ("accept an empty array", "290300420057", "290300420053"),
    ], "exhausted")
    reject_wasm(folder, receipt, [
        ("lose the bound", "200621030b0b", "200321030b0b"),
        ("skip a guard", "200442017c2104", "200442027c2104"),
    ], "advance")
