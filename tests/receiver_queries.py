"""Check skipped calls, aliasing and the order of writes through a receiver."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm

ROOT = Path(__file__).resolve().parents[1]


def compare(path):
    verify = (path / "Verify.bend").read_text()
    goal = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model

""" + verify[verify.index("law translation:"):verify.index("law preservation:")]
    (path / "Compare.bend").write_text(goal)


def predicates(source):
    # Also put the effect in the test of a local assignment, in a
    # setter's condition, and in a compound return. Check both models.
    with tempfile.TemporaryDirectory() as work:
        goose = Path(work) / "predicates.goose"
        goose.write_text(source.read_text() + """
fn predicates(c: Cache&, key: i64, other: i64, enabled: bool) -> bool {
    var answer = false;
    if enabled && classify(c, key, 1) == 1 { answer = true; }
    else { answer = false; }
    if !remember(c, other, 2, answer) { put(c, key, 3); }
    else { put(c, other, 4); }
    return answer || remember(c, key, 5, enabled);
}
""")
        out = subprocess.check_output([ROOT / "gooxedo", "goals", goose, "predicates", "--library"], text=True)
        path = Path(out.splitlines()[-1])
        compare(path)
        subprocess.run(["bend", "Compare.bend", "--verdict"], check=True, cwd=path)


def reject_translation(folder):
    # Isolate translation so a change cannot fail solely on the user law.
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "proof"
        shutil.copytree(folder, path)
        compare(path)
        model = path / "Model.bend"
        original = model.read_text()
        cases = [
            ("eager second lookup", "S.choose(S.first(v4),", "S.choose(S.bit(False{}),"),
            ("stale receiver", "(v5, v2, S.word(2n)", "(v0, v2, S.word(2n)"),
            ("wrong first key", "(v0, v1, S.word(1n)", "(v0, v2, S.word(1n)"),
            ("swapped calls", "v1, S.word(1n), v3)", "v2, S.word(2n), S.bit(False{}))"),
        ]
        for label, old, new in cases:
            assert original.count(old) == (2 if label == "eager second lookup" else 1), label
            if label == "swapped calls":
                assert original.count(new) == 1
                altered = original.replace(old, "TEMP").replace(new, old).replace("TEMP", new)
            else:
                altered = original.replace(old, new, 1)
            model.write_text(altered)
            run = subprocess.run(["bend", "Compare.bend", "--verdict"], cwd=path, text=True, capture_output=True)
            diagnostic = run.stdout + run.stderr
            if not run.returncode or "Location: translation\n" not in diagnostic:
                raise AssertionError(f"unexpected {label} verdict: {diagnostic[-430:]}")
        print("Bend rejected eager evaluation, a stale receiver, a wrong key and swapped calls")


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    assert {"translation", "preservation", "total", "satisfiable", "execution", "compiled", "certified"} <= record["checks"].keys()
    if name not in ("select_key", "update_key"):
        return
    assert "calls" in record["checks"]
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    predicate, = [n for n in nodes.values() if n["kind"] == 19]
    call = nodes[predicate["left"]]
    owner = nodes[call["first"]]
    at = nodes[owner["next"]]
    reject_ir(ir, root, [
        (predicate, "symbol", call["symbol"]), (predicate, "type_id", 5),
        (predicate, "integer", 52), (call, "type_id", 4),
        (owner, "symbol", at["symbol"]), (owner, "kind", 12),
        (at, "coerced_type", 4), (at, "type_id", 1),
    ])
    if name == "select_key":
        reject_translation(folder)
        changes = [
            ("force both calls", "20050d00", "41000d00"),
            ("dropped first write", "20093703000b2007", "1a4100451a0b2007"),
            ("second key", "20022109", "20012109"),
            ("replace second value", "42022109", "42012109"),
        ]
    else:
        changes = [
            ("disabled class lookup", "2006450d00", "4100450d00"),
            ("reversed comparison", "42015141", "42015241"),
            ("stale class result", "20072105", "41002105"),
            ("wrong final key", "200221084203", "200121084203"),
        ]
    reject_wasm(folder, record, changes)


def verify():
    cli = ROOT / "gooxedo"
    source = ROOT / "examples/receiver_queries"
    predicates(source / "query.goose")
    output = subprocess.check_output(
        [cli, "batch", source / "query.goose", source / "plan.json", "--wasm", "-O2",
         "--complete", "--check-calls"], text=True)
    module = Path(output.splitlines()[-1])
    subprocess.run([cli, "replay", module, "--require-current", "--check-calls"], check=True)
    for row in json.loads(module.read_bytes())["functions"]:
        check(module.parent / f"function-{row['root']}")


if __name__ == "__main__":
    verify()
