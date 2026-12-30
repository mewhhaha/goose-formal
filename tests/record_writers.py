"""Functions that update the fields and rows of one record, in any order."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from branch_walks import check_examples
from changes import changed_steps, checked_rows, reject_ir, reject_stale_source, reject_wasm
from row_slices import refuse
from trusted import capture, contracts, kernel


SOURCE = Path(__file__).with_suffix(".goose")
CHANGES = {"cg_close_constructor": [
    ("count up", "42017d", "42017c"), ("another row", "2001a74103", "2003a74103"),
    ("wrong stride", "a74103746a", "a74102746a"),
    ("another field", "1741a9026a", "1741a1026a"), ("another value", "20032107", "20042107"),
], "watch_chk_clear_syn_cache": [
    ("one table twice", "4188a001", "41f09f01"),
    ("one row left", "4188a001411810fd1721004100", "4188a001411810fd1721004101"),
    ("cursor at the header", "20002802082001360200" "0b0b", "20002802082000360200" "0b0b"),
], "ws_life_clear": [
    ("leave capture on", "41e08d0121004100", "41e08d0121004101"),
    ("use function zero as the sentinel", "41c492012100427f", "41c4920121004200"),
    ("overwrite the last cursor with its header", "200028020820013602000b0b", "200028020820003602000b0b"),
], "watch_chk_end_build": [
    ("clear replay twice", "41d0a001", "41d1a001"),
    ("leave one operation slot", "41d4a701411810fd1721004100", "41d4a701411810fd1721004101"),
    ("mark the hash table synced", "41f0a70121004200", "41f0a70121004201"),
], "watch_chk_save_replay_marks": [
    ("save tuple count as type count", "41f099014118", "41d09a014118"),
    ("overwrite the edge mark", "4188b1012100", "4180b1012100"),
], "life_isl_watch_clear": [
    ("leave a delta byte", "4188950121004200", "4188950121004201"),
    # Replace the zero-argument call by i32.const 0 followed by drop.
    ("skip the decision table clears", "109f0c", "41001a"),
    ("reset only one generation in the inlined helper", "41e88c01", "41888c01"),
], "cg_ws_push_ext_line": [
    ("compare the original line", "2802002000470d00", "2802002001470d00"),
    ("skip alternate rows", "42017c210b0c00", "42027c210b0c00"),
    ("store sid as the original line", "2001210720064104", "2002210720064104"),
    ("leave the cursor", "2007200936020020042006360204", "2007200836020020042006360204"),
], "life_set_refs": [
    ("return on a changed count", "280200200346450d00", "280200200347450d00"),
    ("dirty a different observer", "280200460541000b450d00", "280200470541000b450d00"),
    ("advance the reference epoch twice", "42017c210a2004410810fd17200a3703000b0240",
     "42027c210a2004410810fd17200a3703000b0240"),
    ("advance the frame version twice", "42017c210a2004410810fd17200a3703000b2000",
     "42027c210a2004410810fd17200a3703000b2000"),
    ("mark equal live and new reference counts", "280200470541000b45", "280200460541000b45"),
    ("leave the arena cursor", "2007200936020020032006360204", "2007200836020020032006360204"),
], "watch_chk_note_call": [
    ("another table", "4194a301", "41fca201"), ("another value", "2001a72106", "2000a72106"),
    ("the free row to itself", "2004410810fd17290000", "2007410810fd17290000"),
    ("cursor not moved", "20062008360200", "20062007360200"),
    ("another length", "20032005360204", "20032002360204"),
], "check_defer_pointee": [
    ("another value", "2003210b", "2002210b"), ("half a row", "174118fc0a", "174110fc0a"),
    ("cursor not moved", "2008200a360200", "20082009360200"),
    ("another length", "20052007360204", "20052004360204"),
]}


def book(*fields):
    """A record from its kept fields: ordinal, constructor and argument."""
    record = "S.blank()"
    for at, kind, value in reversed(fields):
        record = f"S.put({at}n,S.{kind}({value}),{record})"
    return record


def rows(value, m=None, n=None):
    fields = [(at, "word", x) for at, x in ((0, n), (1, m)) if x is not None]
    return book(*fields, (3, "table", value))


def layouts():
    """Evaluate the source and the model of small functions."""
    goals = {
        # The last sum is the last statement, so m misses it.
        "twice": [("1n,9n,3n", book((0, "word", "7n"), (1, "word", "4n")))],
        "row_twice": [("0n,[[4n],[5n]],1n,8n", rows("[[4n],[9n]]", n="9n")),
                      ("0n,[[4n]],1n,8n", "S.Fault{}")],
        "answered": [("7n,[[4n],[5n]],1n", f"S.apply(~S.pair,S.word(7n),{book((0, 'word', '7n'), (3, 'table', '[[4n],[1n]]'))})"),
                     ("7n,[[4n]],1n", "S.Fault{}")],
        "alias": [("0n,[[4n],[5n]],0n,1n", rows("[[1n],[2n]]", n="1n")),
                  ("0n,[[4n],[5n]],1n,1n", rows("[[4n],[2n]]", n="2n")),
                  ("0n,[[4n]],0n,1n", "S.Fault{}")],
        "before": [("5n,6n", f"S.apply(~S.pair,S.word(5n),{book((0, 'word', '6n'))})")],
        "row_before": [("0n,[[4n],[5n]],1n", rows("[[4n],[7n]]", m="5n"))],
        "joined": [("3n,4n,False{},[[4n]],0n,False{}",
                    book((0, "word", "3n"), (1, "word", "3n"), (2, "bit", "False{}"), (3, "table", "[[4n]]")))],
        "early": [("False{},[[9n,0n,1n]],1n", book((2, "bit", "True{}"), (3, "table", "[[9n,0n,1n]]"))),
                  ("False{},[[9n,0n,1n]],0n", book((2, "bit", "True{}"), (3, "table", "[[9n,5n,0n]]")))],
        "looped": [("6n,[[4n],[5n],[9n]],2n", rows("[[6n],[7n],[9n]]", n="8n")),
                   ("6n,[[4n]],0n", rows("[[4n]]", n="6n")),
                   ("6n,[[4n]],2n", "S.Fault{}")],
    }
    for name, cases in goals.items():
        folder = Path(subprocess.check_output([ROOT / "gooxedo", "goals", SOURCE, name], text=True).splitlines()[-1])
        check_examples(folder, [(args, True, answer) for args, answer in cases], model=True, evaluate=True)
    print("Evaluated", sum(map(len, goals.values())), "calls that update one record")


def refused():
    """Both readers must refuse the shapes that the rule leaves out."""
    dump = subprocess.check_output([os.environ.get("GOOSEW", "goosew"), "--library", "-O2", "--check", "--dump-ir", SOURCE])
    ir = json.loads(dump)
    roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    names = ("two_books", "held")
    for name in names:
        refuse(name, lambda: capture.capture_root(ir, roots[name]), "IR capture: ")
        run = subprocess.run([ROOT / "gooxedo", "goals", SOURCE, name], capture_output=True, text=True)
        assert run.returncode == 1 and "Traceback" not in run.stderr, run.stderr
    print("Rejected", len(names), "functions outside the rule")


def in_range(table, index):
    return ["<", index, ["len", ["field", "b", table]]]


CONDITIONS = {
    "before": None,
    "early": None,
    "row_before": in_range("rows", "i"),
    "alias": ["&&", in_range("rows", "i"), in_range("rows", "j")],
    "two_tables": ["&&", in_range("rows", "i"), in_range("others", "i")],
}


def prove(name, condition):
    """Let the generator write the proof and check the optimized code with it."""
    command = [ROOT / "gooxedo", "verify", SOURCE, name, "--auto", "--wasm", "-O2"]
    with tempfile.TemporaryDirectory() as work:
        if condition is not None:
            path = Path(work) / "conditions.json"
            path.write_text(json.dumps([{"function": name, "requires": condition}]))
            command += ["--contracts", path]
        run = subprocess.run(command, capture_output=True, text=True)
    output = run.stdout + run.stderr
    assert run.returncode == 0 and f"ALL PROOFS CHECK  {name}" in output, output


def proofs():
    for name, condition in CONDITIONS.items():
        prove(name, condition)
    print("Proved", len(CONDITIONS), "functions that update one record")


def widths():
    """A store covers exactly the field at its address, or it is refused."""
    with tempfile.TemporaryDirectory() as work:
        for file in [*(ROOT / "src").glob("*.bend"), ROOT / "tests/StoreWidths.bend"]:
            shutil.copy(file, work)
        result = subprocess.run(["bend", "StoreWidths.bend"], cwd=work, capture_output=True, text=True)
    assert result.returncode == 0 and "ALL PROOFS CHECK" in result.stdout + result.stderr, result.stdout + result.stderr
    print("Checked the stores in tests/StoreWidths.bend")


def module_fields(folder):
    """Redirect one scalar and one array to a different variable of the same type."""
    ir, root, original = checked_rows(folder)
    assert original.reading == "$="
    fields = original.projected["observed"]
    uses = {n["symbol"]: ir["nodes"][n["id"]] for n in original.evidence["nodes"] if n["kind"] == 21}
    declarations = original.projected["fields"]
    assert set(uses) == {declarations[f["ordinal"]] for f in fields}
    edits = []
    for array in (False, True):
        first, other = next((a, b) for a in fields for b in reversed(fields)
                            if a != b and ("table" in a) == array and a["type"] == b["type"])
        edits.append((uses[declarations[first["ordinal"]]], "symbol", declarations[other["ordinal"]]))
    reject_ir(ir, root, edits)


def reference_fields(folder):
    """Keep the epoch, clock and dirty-list helper tied to the checked statements."""
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    call, = (n for n in nodes.values() if n["kind"] == 20
             and ir["tokens"][n["token"]]["text"] == "life_mark_dirty_gcell")
    store, = (n for n in nodes.values() if n["next"] == call["id"])
    epoch, = (n for n in nodes.values() if n["kind"] == 36 and nodes[n["left"]]["kind"] == 21
              and ir["tokens"][nodes[n["left"]]["token"]]["text"] == "global_epoch")
    clock = nodes[call["next"]]
    reject_ir(ir, root, [(nodes[clock["right"]], "integer", 2), (call, "symbol", -1)])
    reject_stale_source(folder, ir, root, original, [
        (epoch, "next", -1), (store, "next", clock["id"]), (call, "next", -1),
    ], reading="")


def line_fields(folder):
    """Use a different i32 argument both in the search and in the appended row."""
    ir, root, original = checked_rows(folder)
    assert original.reading == "$="
    symbols = {info["name"]: key for key, info in original.evidence["symbols"].items()}
    nodes = original.evidence["nodes"]
    comparison, = (n for n in nodes if n["kind"] == 19)
    line, = (n for n in nodes if n["kind"] == 17 and n["symbol"] == symbols["orig_line"])
    sid, = (n for n in nodes if n["kind"] == 17 and n["symbol"] == symbols["sid"])
    field, = (n for n in nodes if n["kind"] == 48 and n["right"] == sid["id"])
    # Give the replacement its own node so each changed program is still a tree.
    fresh = max(ir["nodes"]) + 1
    ir["nodes"][fresh] = dict(ir["nodes"][line["id"]], id=fresh)
    edits = [(ir["nodes"][n["id"]], "right", fresh) for n in (comparison, field)]
    reject_stale_source(folder, ir, root, original, edits)


def line_execution(folder, record):
    """The local holding the token cannot stand for the module, and a miss needs the exit test."""
    data = json.loads((folder / "capture.json").read_bytes())
    rules = contracts.read_contracts(folder / "contracts.json", data)
    assert rules.scope["entry"]["requires"] == ["signed>=", ["len", ["field", "module", "cg_ws_ext_lines"]], 0]
    limits = capture.query_loops(data["functions"])

    def audit(text):
        return kernel.exact_checks(text, record["signature"], record["wasm"], rules, None, limits=limits)

    book = (folder / "Proof.bendtt").read_text()
    goal = "Target_3a_execution : " + audit(book)["execution"]
    slots = "(Target_3a_inputs x0 x1 x2 x3 x4 x5)"
    rows = "(Semantics_3a_rows x0)"
    for correct, wrong in (
        (f"(Wasm_3a_module__record {slots})", f"(Wasm_3a_get {slots} +{kernel.nat(0)})"),
        (kernel.constructor("Succ", rows), rows),
    ):
        assert goal.count(correct) == 1
        try:
            audit(book.replace(goal, goal.replace(correct, wrong)))
        except ValueError as exc:
            assert "unexpected Target_3a_execution statement" in str(exc), exc
        else:
            raise AssertionError("accepted a different module scan")


def compiled(folder, name):
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    record = json.loads((folder / "receipt.json").read_bytes())
    # The generated proof of a longer function follows the run in a lemma of its own.
    goal = "Target.execution" if name == "cg_close_constructor" else "ran"
    if name in ("ws_life_clear", "watch_chk_end_build", "watch_chk_save_replay_marks", "life_isl_watch_clear"):
        assert record["proofs"] is None and set(record["claims"]) == {"defined"}
        assert {"translation", "preservation", "total", "execution", "compiled", "certified"} <= set(record["checks"])
        assert not {"partial", "contracts", "assumes"}.intersection(record)
        if name == "life_isl_watch_clear":
            helper, = (c["function_index"] for c in record["wasm"]["callees"] if c["name"] == "life_isl_clear_dec_tables")
            assert record["wasm"]["calls"].count([helper, 0]) == 1
        module_fields(folder)
        changed_steps(folder, record, CHANGES[name])
        # A staged run first relates the code used by the turns to the root quotation.
        goal = "BACKEND.same"
    elif name == "cg_ws_push_ext_line":
        import step_entries
        assert record["proofs"] is None and set(record["claims"]) == {"defined"}
        checks = {"translation", "preservation", "total", "satisfiable", "execution", "compiled", "certified"}
        assert checks <= set(record["checks"])
        assert not {"partial", "assumes"}.intersection(record)
        assert record["wasm"]["procedure"]["rows"] == [[23420, 1]]
        assert record["wasm"]["scratch_bytes"] == 48
        step_entries.check(name, folder)
        line_fields(folder)
        line_execution(folder, record)
        changed_steps(folder, record, CHANGES[name])
        goal = "runs*"
    elif name == "life_set_refs":
        import step_entries
        assert record["proofs"] is None and set(record["claims"]) == {"defined"}
        checks = {"translation", "preservation", "total", "satisfiable", "calls", "execution", "compiled", "certified"}
        assert checks <= set(record["checks"])
        assert not {"partial", "assumes"}.intersection(record)
        entry, _ = json.loads((ROOT / "examples/lifetimes/set-refs.json").read_bytes())
        helper, = json.loads((ROOT / "examples/lifetimes/dirty-cell/conditions.json").read_bytes())
        assert record["contracts"]["entry"] == entry
        assert record["contracts"]["calls"] == [{"index": 1, **helper}]
        reference_fields(folder)
        step_entries.check(name, folder)
        changed_steps(folder, record, CHANGES[name], oracle="pair_writes.mjs")
        goal = "runs*"
    reject_wasm(folder, record, CHANGES[name], goal)


def check():
    widths()
    layouts()
    refused()
    proofs()


if __name__ == "__main__":
    check()
