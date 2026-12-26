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
from changes import reject_wasm
from row_slices import refuse
from trusted import capture


SOURCE = Path(__file__).with_suffix(".goose")
CHANGES = {"cg_close_constructor": [
    ("count up", "42017d", "42017c"), ("another row", "2001a74103", "2003a74103"),
    ("wrong stride", "a74103746a", "a74102746a"),
    ("another field", "1741a9026a", "1741a1026a"), ("another value", "20032107", "20042107"),
], "watch_chk_clear_syn_cache": [
    ("one table twice", "4188a001", "41f09f01"),
    ("one row left", "4188a001411810fd1721004100", "4188a001411810fd1721004101"),
    ("cursor at the header", "20002802082001360200" "0b0b", "20002802082000360200" "0b0b"),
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


def compiled(folder, name):
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    # The generated proof of a longer function follows the run in a lemma of its own.
    goal = "Target.execution" if name == "cg_close_constructor" else "ran"
    reject_wasm(folder, json.loads((folder / "receipt.json").read_bytes()), CHANGES[name], goal)


def check():
    widths()
    layouts()
    refused()
    proofs()


if __name__ == "__main__":
    check()
