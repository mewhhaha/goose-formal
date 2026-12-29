"""Both page allocations and the read that decides whether to store."""
import json
import shutil
import subprocess
import sys
from pathlib import Path
import tempfile

from changes import checked_rows, reached, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome
from trusted import kernel, reference


NONE = (1 << 32) - 1
PAGE = 1024


def cells(values):
    return table(*[(v,) for v in values])


def result(keys, generations, cur, marked):
    state = wrap("Semantics_3a_Field", 15, wrap("Semantics_3a_Word", cur), wrap("Semantics_3a_EmptyRecord"))
    for ordinal, data in ((14, generations), (13, keys)):
        state = wrap("Semantics_3a_Field", ordinal, wrap("Semantics_3a_Table", cells(data)), state)
    return wrap("Semantics_3a_Good", wrap("Semantics_3a_Pair", wrap("Semantics_3a_Bit", wrap(str(marked))), state))


def examples(book):
    # Results are full states, so zero generation still requires allocation.
    empty = [0] * PAGE
    fault = wrap("Semantics_3a_Fault")
    cases = [
        ([0], [1], 1, 0, False, [0], [1]),
        ([1], [9, 2], 7, 0, True, [1], [9, 7]),
        ([0, 1], [1, 0], 1, 1024, True, [0, 1], [1, 1]),
        ([0], [4, 7, 0], 3, 2, True, [0], [4, 7, 3]),
        ([0], [1], 2, 1 << 64, True, [0], [2]),
        ([], [], 1, -1, None, [], []),
        ([0], [], 7, 0, None, [], []),
        ([4], [0, 1], 1, 1, None, [], []),
        ([0], [0], 1, 1, None, [], []),
        ([], [], 1, (1 << 63) - 1, None, [], []),
        ([], [], 1, ((1 << 32) - 64) * PAGE, None, [], []),
        ([], [], 1, 0, True, [0] + [NONE] * 63, [1] + empty[1:]),
        ([], [], 0, 0, False, [0] + [NONE] * 63, empty),
        ([NONE], [4], 3, 1023, True, [1], [4] + empty[1:] + [3]),
        ([0, 1], [4, 7], 7, 2048, True, [0, 1, 2] + [NONE] * 63, [4, 7, 7] + empty[1:]),
        ([1 << 31], [9], NONE, 2, True, [1], [9, 0, 0, NONE] + empty[3:]),
        ([0], empty, 3, 1023, True, [0], empty[1:] + [3]),
        ([0], empty[1:] + [3], 3, 1023, False, [0], empty[1:] + [3]),
    ]
    limit = sys.getrecursionlimit()
    fuel, size = book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 50000))
        # Check the u32 resize and signed i32 base limits without
        # materializing multi-gigabyte tables.
        for chunk, valid in ((NONE - 64, True), (NONE - 63, False)):
            book.fuel, book.nodes = fuel, size
            args = cells([]), cells([]), 1, chunk * PAGE + 1023
            want = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(valid))))
            assert outcome(book, args, "Requires_3a_entry") == book.quote(want)
        for length, valid in (((1 << 31) - 1, True), (1 << 31, False), ((1 << 63) - 1, False)):
            book.fuel, book.nodes = fuel, size
            want = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(valid))))
            assert book.quote(book.invoke("PROOF_3a_fresh", (length, 1023))) == book.quote(want)
        for i, (keys, gen, cur, node, marked, after, seen) in enumerate(cases):
            args = cells(keys), cells(gen), cur, node % (1 << 64) if node < 0 else node
            flag = wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(marked is not None))))
            value = fault if marked is None else result(after, seen, cur, marked)
            for fn, want in (("Requires_3a_entry", flag), ("Capture_3a_tree", value)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(want), (i, fn)
            book.fuel, book.nodes = fuel, size
            model = book.quote(book.invoke("Model_3a_run", args))
            assert model == book.quote(value), (i, "Model.run")
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", len(cases), "page guards, answers and returned tables")


def controls(folder):
    ir, root, original = checked_rows(folder)
    assert original.reading == "="
    entry, = original.evidence["functions"]
    assert entry["emission"]["revises"] == [13, 14] and entry["emission"]["fits"] == [13, 14]
    nodes = ir["nodes"].values()
    edits = [(n, "integer", n["integer"] + 1) for n in nodes if n["kind"] in (12, 19)]
    assert len(edits) == 15
    tokens = ir["tokens"]
    fields = [n for n in nodes if n["kind"] == 21 and tokens[n["token"]]["text"] in
              ("vis_keys", "vis_gen", "vis_cur")]
    assert len(fields) == 9
    keys = next(n["symbol"] for n in fields if tokens[n["token"]]["text"] == "vis_keys")
    gen = next(n["symbol"] for n in fields if tokens[n["token"]]["text"] == "vis_gen")
    edits += [(n, "symbol", gen if n["symbol"] == keys else keys) for n in fields]
    reject_ir(ir, root, edits)


def wrong_results(folder):
    """The source proof must use the exact Boolean and offset, even with unchanged Wasm."""
    proof = reference.declarations((folder / "Proof.bendtt").read_text())
    target = "PROOF_3a_first"
    needed = reached(proof, [target])
    intact = "\n\n".join(body for name, body in proof.items() if name in needed) + "\n"
    with tempfile.TemporaryDirectory() as work:
        case = Path(work)
        path = case / "Proof.bendtt"
        path.write_text(intact)
        kernel.kernel_check(case)
        for name, old, new, failed in [
            ("mark", "(Bool.not x4)", "x4", "visited"),
            ("mark", "Semantics_3a_replaced x1 x3", "Semantics_3a_replaced x1 x2", "visited"),
            ("first", " x5 x4))", " x5 (.Succ, (x4, ()))))", "first"),
        ]:
            original = proof["LAWS_3a_" + name]
            assert original.count(old) == 1 and intact.count(original) == 1
            path.write_text(intact.replace(original, original.replace(old, new)))
            try:
                kernel.kernel_check(case)
            except ValueError as exc:
                assert f"In PROOF_3a_{failed}:\nexpected: " in str(exc) and "\nobserved: " in str(exc), exc
            else:
                raise AssertionError(f"accepted the wrong {name} result")
    print("Rejected changes to the Boolean, written index and allocated page offset")


def changed_visits(folder, receipt, edits):
    """Run each changed body against the same table and return-value oracle."""
    runner = Path(__file__).with_name("wasm.mjs")
    target = receipt["wasm"]
    start, end = target["instruction_offset"], target["end_offset"]
    with tempfile.TemporaryDirectory() as work:
        scratch = Path(work)
        # Give the harness just its layout and signature. The proof and
        # its hashes describe the original code only.
        metadata = {k: receipt[k] for k in ("function", "signature", "wasm")}
        (scratch / "receipt.json").write_text(json.dumps({"scratch": True, **metadata}))
        module = scratch / "Module.wasm"
        shutil.copyfile(folder / "Module.wasm", module)
        with module.open("r+b") as data:
            data.seek(start)
            body = data.read(end - start)
            for label, old, new in edits:
                before, after = bytes.fromhex(old), bytes.fromhex(new)
                assert len(before) == len(after) and body.count(before) == 1, label
                offset = start + body.index(before)
                data.seek(offset)
                data.write(after)
                data.flush()
                run = subprocess.run(["node", runner, scratch], text=True, capture_output=True)
                data.seek(offset)
                data.write(before)
                mismatch = ("[ERR_ASSERTION]: life_par_vis_mark(" in run.stderr
                            or "Error: unexpected import call abort" in run.stderr)
                assert run.returncode == 1 and "step_writers.mjs" in run.stderr and mismatch, (label, run.stderr[-500:])
    print("Detected", len(edits), "changed page visits in Wasm")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "execution"} <= set(receipt["checks"]) and "partial" not in receipt
    assert "visit" in receipt["claims"] and "BACKEND.bend" in receipt["artifacts_sha256"]
    controls(folder)
    wrong_results(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()))
    edits = [
        ("use smaller chunks", "2001420a87210e", "2001420987210e"),
        ("skip growth at equality", "42208859450d00", "42208855450d00"),
        ("request more keys", "200e42c0007c", "200e42c1007c"),
        ("fill keys with zero", "427fa72104", "4200a72104"),
        ("zero-extend a negative base", "280200ac210f", "280200ad210f"),
        ("reserve fewer generation slots", "200f4280087c", "200f42ff077c"),
        ("store the chunk as the base", "200fa721042003410410fd17", "200ea721042003410410fd17"),
        ("drop the low node bit", "200142ff07837c", "200142fe07837c"),
        ("invert the mark test", "280200200346450d00", "280200200347450d00"),
        ("write the address as the mark", "200336020041012102", "200436020041012102"),
    ]
    reject_wasm(folder, receipt, edits, goal="same")
    changed_visits(folder, receipt, edits)
