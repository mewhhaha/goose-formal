"""Cross-check the general loop readers on fixed local arrays and a changed rotation."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import extractor
from trusted import bend, capture, kernel, layout, syntax, wasm

SOURCE = Path(__file__).with_suffix(".goose")


def invocation(raw, root):
    return subprocess.run([*extractor.command(len(raw)), "fixed_rows", "+" + str(root)], input=raw, capture_output=True)


def refuse(raw, root):
    try:
        capture.capture_root(json.loads(raw), root, general=True)
    except ValueError:
        pass
    else:
        raise AssertionError("Python reader accepted a malformed fixed array")
    result = invocation(raw, root)
    assert result.returncode == 1 and b"gooxedo:" in result.stderr, (result.returncode, result.stderr[:300])


def changes(ir, root):
    nodes = ir["nodes"]
    first = next(n for n in nodes if n["kind"] == 10)
    shape = ir["types"][first["type_id"]]
    label, repeat = (nodes[first[k]] for k in ("left", "right"))
    store = next(n for n in nodes if n["kind"] == 36)
    target = nodes[store["left"]]
    read = next(n for n in nodes if n["kind"] == 22 and n["id"] < store["id"])
    bad = [
        (first, "flags", first["flags"] & ~1), (first, "coerced_type", 5),
        (ir["symbols"][first["symbol"]], "flags", 0),
        (shape, "element", 4), (shape, "count", 2), (shape, "storage", 1),
        (shape, "size", 32), (shape, "first", 1), (shape, "array_kind", 3),
        (nodes[label["right"]], "integer", 2), (label, "coerced_type", 5),
        (nodes[label["left"]], "next", 16), (nodes[label["right"]], "captures", 2),
        (repeat, "next", 16), (repeat, "integer", 1), (repeat, "symbol", 0),
        (nodes[repeat["first"]], "integer", 1), (nodes[repeat["right"]], "integer", 2),
        (target, "flags", target["flags"] | (1 << 29)),
        (target, "integer", 1), (target, "aux", 5), (store, "coerced_type", 5),
        (store, "integer", 26), (nodes[target["right"]], "type_id", 4),
        (read, "flags", read["flags"] | (1 << 29)), (read, "integer", 1),
        (read, "aux", 5), (read, "first", 16), (read, "captures", 8),
        (nodes[read["right"]], "type_id", 4),
    ]
    for row, key, wrong in bad:
        prior = row[key]
        assert prior != wrong
        row[key] = wrong
        try:
            refuse(json.dumps(ir, separators=(",", ":")).encode(), root)
        except AssertionError as error:
            raise AssertionError(f"unexpected verdict on {row['id']}.{key} = {wrong}") from error
        finally:
            row[key] = prior
    print("Both readers rejected", len(bad), "changed fixed-array declarations, repeats, reads and writes")


def dump(compiler, source):
    return subprocess.check_output([compiler, "--no-daemon", "--library", "-O2", "--check", "--dump-ir", source])


def optimized(compiler, work, source, ir, root, cap):
    stats, module = work / "Stats.json", work / "Library.wasm"
    subprocess.run([compiler, "--no-daemon", "--library", "-O2", source, "--wasm-stats", stats, "-o", module],
                   check=True, stdout=subprocess.DEVNULL)
    data = module.read_bytes()
    binary = layout.layout(data)
    indices = layout.checked_indices(ir, binary, json.loads(stats.read_bytes()))
    target = wasm.decode(ir, cap, source, indices, binary)
    assert target.metadata["function_index"] == indices[root]
    assert target.metadata["scratch_bytes"] == 96
    syntax.check_syntax(cap.evidence, cap.checked_rows, {0: source.read_bytes()}, target.metadata)
    kernel.audit_layout(data, target.metadata, cap.evidence["functions"])
    return target.metadata


def replay(folder, projection):
    capture.replay_rows(folder)
    # Keep the same checked rows but change the last read in the tree.
    key = "G.Pair{G.Integer{2n}, G.Integer{0n}}"
    assert projection.count(key) == 1
    tree = folder / "Capture.bend"
    tree.write_text(projection.replace(key, key.replace("2n", "1n")))
    try:
        capture.replay_rows(folder)
    except ValueError as error:
        assert "Capture.bend differs from checked rows" in str(error), error
    else:
        raise AssertionError("Replayed a changed last-cell read")
    finally:
        tree.write_text(projection)


def native(compiler, work, source):
    main, binary = work / "main.goose", work / "Main.wasm"
    main.write_text(source.read_text() + "\nfn main() { for n in 0..4 { print(fixed_rows(n)); } }\n")
    subprocess.run([compiler, "--no-daemon", "-O2", main, "-o", binary], check=True, stdout=subprocess.DEVNULL)
    got = subprocess.check_output(["node", compiler.parents[2] / "scripts/run_wasm.mjs", binary], stdin=subprocess.DEVNULL)
    return list(map(int, got.split()))


def check(compiler, work, source, expected, controls=False):
    raw = dump(compiler, source)
    ir = json.loads(raw)
    root = capture.Selector(ir).select("fixed_rows")["id"]
    cap = capture.capture_root(ir, root, general=True)
    metadata = optimized(compiler, work, source, ir, root, cap)
    if not controls:
        try:
            syntax.check_syntax(cap.evidence, cap.checked_rows, {0: SOURCE.read_bytes()}, metadata)
        except ValueError as error:
            assert "differs from source" in str(error), error
        else:
            raise AssertionError("A changed rotation matched the original source")
    model = invocation(raw, root)
    assert model.returncode == 0, model.stderr.decode()
    assert native(compiler, work, source) == expected
    if controls:
        changes(ir, root)
        longer = work / "longer.goose"
        longer.write_text(source.read_text().replace("[3]", "[66]").replace("[0; 3]", "[0; 66]"))
        raw = dump(compiler, longer)
        refuse(raw, capture.Selector(json.loads(raw)).select("fixed_rows")["id"])

    folder = work / source.stem
    folder.mkdir()
    modules = cap.modules()
    for name in ("Capture.bend", "capture.json"):
        (folder / name).write_text(modules[name])
    (folder / "CheckedRows.json").write_text(cap.rows_json())
    replay(folder, modules["Capture.bend"])
    (folder / "Model.bend").write_bytes(model.stdout)
    for stem in ("Bits", "Goose", "Semantics", "Signed"):
        shutil.copyfile(ROOT / "src" / f"{stem}.bend", folder / f"{stem}.bend")
    # At n=4 the first loop attempts an out-of-range write. At n=5
    # the explicit return tries a bad read before running any loop.
    goals = []
    for n, value in enumerate([*expected, None, None]):
        answer = "S.Fault{}" if value is None else f"S.word({value}n)"
        goals.extend((f"def source{n}() -> {{G.eval(C.tree(), C.inputs({n}n), S.Exact{{}}) == {answer} : S.Value}}: {{==}}",
                      f"def model{n}() -> {{M.run({n}n) == {answer} : S.Value}}: {{==}}"))
    (folder / "Verify.bend").write_text(
        "import Base\nimport ./Goose.bend as G\nimport ./Semantics.bend as S\n"
        "import ./Capture.bend as C\nimport ./Model.bend as M\n\n" + "\n".join(goals) + "\n")
    env = dict(os.environ)
    command = bend.command("bend", folder, env)
    subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=folder, env=env, check=True)
    kernel.kernel_check(folder)
    kernel.audit_tree((folder / "Proof.bendtt").read_text(), modules["Capture.bend"], cap.evidence["functions"])
    print(source.name, "checked both readers against -O2 for", expected, "and rejected a bad read and write")


def fixture(goosew):
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    compiler = Path(shutil.which(goosew) or goosew).resolve()
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        check(compiler, work, SOURCE, [0, 1, 2, 4], controls=True)
        changed = work / "changed.goose"
        changed.write_text(SOURCE.read_text().replace("prev[j] = curr[j]", "prev[j] = curr[0]"))
        check(compiler, work, changed, [0, 1, 2, 6])


if __name__ == "__main__":
    fixture(os.environ["GOOSEW"])
