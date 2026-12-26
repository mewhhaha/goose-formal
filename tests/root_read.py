"""The root mark can use the class frame and can enlarge its table before the store."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

from changes import checked_rows, reached, reject_ir, reject_stale_source, reject_wasm, tell_apart
from trusted import kernel, reference

ROOT = Path(__file__).resolve().parents[1]


def changed_source(folder):
    ir, root, captured = checked_rows(folder)
    nodes = ir["nodes"]
    by_text = {}
    for shown in captured.evidence["nodes"]:
        if not root <= shown["id"] < nodes[root]["next"]:
            continue
        word = ir["tokens"][shown["token"]]["text"]
        by_text.setdefault(word, []).append(nodes[shown["id"]])
    frame, = by_text["frame"]
    second, = by_text["class_frame"]
    either, = by_text["||"]
    limit, = by_text["<="]
    resize, = by_text["resize"]
    assignment, = by_text["="]
    guard, = [n for n in by_text["if"] if n["left"] == limit["id"]]
    block, = [n for n in by_text["{"] if n["first"] == guard["id"]]
    before, = [n for n in by_text["len"] if n["next"] != -1]
    fill = nodes[before["next"]]
    table, = [n for n in by_text["root_read_act"] if n["next"] == before["id"]]
    target, = [n for n in by_text["roots"] if n["id"] > limit["id"]]
    index = nodes[assignment["left"]]
    reject_ir(ir, root, [
        (second, "symbol", frame["symbol"]), (either, "integer", 52),
        (limit, "integer", 39), (resize, "symbol", -1),
        (target, "symbol", table["symbol"]), (fill, "integer", 1),
        (nodes[table["symbol"]], "integer", 0), (index, "right", limit["right"]),
    ])
    # Omitting the guarded resize gives the single-row update reader a
    # different program. The other changes still use the procedure reader.
    tell_apart(ir, root, captured, [(block, "first", assignment["id"])])
    reject_stale_source(folder, ir, root, captured, [
        (before, "next", -1), (guard, "next", -1),
    ])


def backend_choice(folder, receipt):
    """Replay can regenerate the absent proof, but must respect a supplied one."""
    request = runpy.run_path(str(ROOT / "gooxedo"))["original_request"]
    script = folder / "BACKEND.bend"
    assert script.is_file() and not (Path(receipt["proofs"]) / script.name).exists()
    with tempfile.TemporaryDirectory() as work:
        proofs = Path(work) / "proofs"
        shutil.copytree(receipt["proofs"], proofs)
        saved = {**receipt, "proofs": str(proofs)}
        assert request(saved).proofs == proofs
        # A writer without a resize must still supply its missing script.
        emission = {**receipt["signature"]["emission"], "fits": []}
        try:
            request({**saved, "signature": {**receipt["signature"], "emission": emission}})
        except FileNotFoundError as exc:
            assert Path(exc.filename) == proofs / script.name
        else:
            raise AssertionError("ignored missing backend of another procedure")
        supplied = proofs / script.name
        shutil.copyfile(script, supplied)
        assert request(saved).proofs == proofs
        supplied.write_text("def Target.execution():\n  {==}\n")
        try:
            request(saved)
        except ValueError as exc:
            assert "BACKEND.bend mismatch" in str(exc), exc
        else:
            raise AssertionError("ignored a changed manual backend")


def wrong_result(folder, old, new):
    """Keep the code intact, changing only a generated result after growth."""
    proof = reference.declarations((folder / "Proof.bendtt").read_text())
    target = next(name for name, body in proof.items() if name.startswith("BACKEND_3a_turn")
                  and "Semantics_3a_replaced (Semantics_3a_join__rows " in body)
    assert proof[target].count(old) == 1
    names = reached(proof, [target])
    with tempfile.TemporaryDirectory() as work:
        case = Path(work)
        path = case / "Proof.bendtt"
        program = "\n\n".join(body for name, body in proof.items() if name in names) + "\n"
        path.write_text(program)
        kernel.kernel_check(case)
        path.write_text(program.replace(proof[target], proof[target].replace(old, new)))
        try:
            kernel.kernel_check(case)
        except ValueError as exc:
            assert f"In {target}:\nexpected: " in str(exc) and "\nobserved: " in str(exc), exc
        else:
            raise AssertionError("accepted the wrong result after growth")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert set(receipt["claims"]) == {"marked"} and "partial" not in receipt
    assert receipt["contracts"]["entry"] and {"satisfiable", "total", "execution"} <= receipt["checks"].keys()
    backend_choice(folder, receipt)
    changed_source(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    # Store the root index in place of its mark.
    wrong_result(folder, " x5 (.Zero, ()) x3)", " x5 (.Zero, ()) x5)")
    # Keep the staged code and re-encode each new executable body.
    reject_wasm(folder, receipt, [
        ("mark root zero", "200142005505", "200142005905"),
        ("test the same frame twice", "41346a410410", "41046a410410"),
        ("skip growth at equality", "200157450d", "200153450d"),
        ("fill with one", "410021032002280214", "410121032002280214"),
        ("overwrite the header base", "20022005360204", "20022005360200"),
    ], "same")
