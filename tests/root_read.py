"""Read marks grow on demand. Only roots can also match the class frame."""
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

from changes import checked_rows, reached, reject_ir, reject_stale_source, reject_wasm, tell_apart
from trusted import kernel, reference

ROOT = Path(__file__).resolve().parents[1]


def changed_source(folder, cell):
    ir, root, captured = checked_rows(folder)
    nodes = ir["nodes"]
    by_text = {}
    for shown in captured.evidence["nodes"]:
        if not root <= shown["id"] < nodes[root]["next"]:
            continue
        word = ir["tokens"][shown["token"]]["text"]
        by_text.setdefault(word, []).append(nodes[shown["id"]])
    if cell:
        nonnegative, = by_text[">="]
        changed_guard = [(nonnegative, "integer", 40)]
    else:
        frame, = by_text["frame"]
        second, = by_text["class_frame"]
        either, = by_text["||"]
        changed_guard = [(second, "symbol", frame["symbol"]), (either, "integer", 52)]
    limit, = by_text["<="]
    resize, = by_text["resize"]
    assignment, = by_text["="]
    guard, = [n for n in by_text["if"] if n["left"] == limit["id"]]
    block, = [n for n in by_text["{"] if n["first"] == guard["id"]]
    before, = [n for n in by_text["len"] if n["next"] != -1]
    fill = nodes[before["next"]]
    table, = [n for n in by_text["cell_read_act" if cell else "root_read_act"] if n["next"] == before["id"]]
    target, = [n for n in by_text["cells" if cell else "roots"] if n["id"] > limit["id"]]
    index = nodes[assignment["left"]]
    reject_ir(ir, root, [
        *changed_guard,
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


def cell_cases(folder):
    """Check the complete returned record, including old and new marks."""
    limit = sys.getrecursionlimit()
    try:
        # The last field's unary ordinal alone needs 258 constructor visits.
        sys.setrecursionlimit(max(limit, 20_000))
        check_cells(folder)
    finally:
        sys.setrecursionlimit(limit)


def check_cells(folder):
    from closed_terms import ClosedBook
    from proof_terms import wrap
    from step_entries import outcome, rows

    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    book = ClosedBook((folder / "Proof.bendtt").read_text())
    fuel, nodes = book.fuel, book.nodes

    def expected(cells, island, data, activity, bit):
        values = rows(*(rows(x) for x in data))
        fields = [(7, atom("Table", cells)), (155, atom("Word", island)), (256, atom("Table", values)),
                  (257, atom("Word", activity)), (258, atom("Bit", bit))]
        want = atom("EmptyRecord")
        for key, value in reversed(fields):
            want = atom("Field", key, value, want)
        return book.quote(atom("Good", want))

    table = rows(rows(10, 7), rows(20, 8), rows(30, 7))
    for data in ([], [15, 16], [15, 16, 17, 18]):
        marks = rows(*(rows(x) for x in data))
        for index in (0, 1, 2, 3, (1 << 64) - 1):
            for activity, dirty in ((3, False), (0, False), (0xffffffff, False), (3, True)):
                bit = wrap(str(dirty))
                args = table, 7, marks, activity, bit, index
                book.fuel, book.nodes = fuel, nodes
                entry = outcome(book, args, "Requires_3a_entry")
                assert entry == book.quote(atom("Good", atom("Bit", wrap(str(index < 3)))))
                if index >= 3:
                    continue
                final = data.copy()
                if activity == 3 and not dirty and index != 1:
                    if index >= len(final):
                        final.extend([0] * (3 - len(final)))
                    final[index] = activity
                book.fuel, book.nodes = fuel, nodes
                got = outcome(book, args, "Capture_3a_tree")
                assert got == expected(table, 7, final, activity, bit), (index, data, activity, dirty)

    # A negative frame must be sign extended when compared with an i64 island.
    table = rows(rows(10, 0xffffffff))
    for island, marked in (((1 << 64) - 1, True), (0xffffffff, False)):
        book.fuel, book.nodes = fuel, nodes
        bit = wrap("False")
        got = outcome(book, (table, island, rows(), 1, bit, 0), "Capture_3a_tree")
        assert got == expected(table, island, [1] if marked else [], 1, bit), island


def cell_stores(folder, receipt):
    """Change one offset each in the table header and the last i32 store."""
    target = receipt["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    body = data[target["instruction_offset"]:target["end_offset"]]
    edits = []
    for label, offset in (("overwrite the base instead of the count", 4), ("write the next cell", 0)):
        at = body.rindex(bytes((0x36, 2, offset)))
        altered = bytearray(body)
        altered[at + 2] ^= 4
        edits.append((label, body.hex(), altered.hex()))
    reject_wasm(folder, receipt, edits, "same")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert set(receipt["claims"]) == {"marked"} and "partial" not in receipt
    assert receipt["contracts"]["entry"] and {"satisfiable", "total", "execution"} <= receipt["checks"].keys()
    backend_choice(folder, receipt)
    cell = receipt["function"] == "life_mark_cell_read"
    changed_source(folder, cell)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    # Store the index in place of its mark.
    wrong_result(folder, " x5 (.Zero, ()) x3)", " x5 (.Zero, ()) x5)")
    if cell:
        cell_cases(folder)
        cell_stores(folder, receipt)
        return
    # Keep the staged code and re-encode each new executable body.
    reject_wasm(folder, receipt, [
        ("mark root zero", "200142005505", "200142005905"),
        ("test the same frame twice", "41346a410410", "41046a410410"),
        ("skip growth at equality", "200157450d", "200153450d"),
        ("fill with one", "410021032002280214", "410121032002280214"),
        ("overwrite the header base", "20022005360204", "20022005360200"),
    ], "same")
