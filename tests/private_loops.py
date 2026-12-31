"""Fault when a loop or an array update does what the interpreter cannot model."""
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel, reference
from forged_operands import code


REPEATED = {"Get", "Set", "Count64", "Const64", "Shr64", "Add64", "GeS64", "Ge64", "Wrap64", "Add32", "Load8",
            "False32", "Eq32", "Br", "BrIf"}
SAMPLES = {"Nat": "0n", "Bool": "True{}", "Immediate": "W.Groups{0n, 0n}", "List<&2,Nat>": "Nil{}",
           "Passed": "W.Given{W.AsNumber{}, 0n, W.Complete{}}", "S.Shape": "S.Numeral{}", "Needs": "W.Needed{Nil{}, Nil{}, Nil{}, 0n, 0n}"}
CELLS = "W.Column{0n, 0n, W.Dword{}, W.Unknown{}}"
STATEFUL = ("W.Long{0n}", "W.Frame{0n}", "W.Saved{}", "W.Record{0n, 0n, W.Unknown{}}",
            "W.Mutable{0n, 0n, W.Unknown{}}", f"W.RowBase{{0n, 4n, {CELLS}, Nil{{}}}}",
            f"W.Existing{{0n, {CELLS}, 0n}}", f"W.Rows{{0n, 4n, {CELLS}, Nil{{}}}}")


def shortcut():
    """List the outcome for each instruction, so a new one needs a decision."""
    text = (ROOT / "src/Wasm.bend").read_text().split("\ntype Instr is Data:\n")[1].split("\n\n")[0]
    found = re.findall(r"^  (\w+)\{(.*)\}$", text, re.M)
    assert REPEATED < {tag for tag, _ in found}
    for tag, fields in found:
        # Local one changes. Local zero is fixed and has no settled value.
        types = [re.sub(r"^\w+: ", "", f) for f in re.findall(r"\w+: (?:[^,<]|<[^>]*>)+", fields)]
        term = f"W.{tag}{{{', '.join('1n' if tag in ('Get', 'Set') else SAMPLES[t] for t in types)}}}"
        kept = term.replace("1n", "0n") if tag in ("Get", "Set") else term
        result = f"W.Do{{{kept}, W.Finish{{}}}}" if tag in REPEATED else "W.Invalid{}"
        yield f"W.resolve_op({term}, W.Finish{{}}, 1n, W.BaseLocals{{}})", result, "W.Line"
    yield "W.resolve_op(W.Set{0n}, W.Finish{}, 1n, W.BaseLocals{})", "W.Invalid{}", "W.Line"
    for value in STATEFUL:
        yield f"W.settled({value}, W.Finish{{}})", "W.Invalid{}", "W.Line"


ROW = [("Wrap64",), ("Const64", 0), ("Wrap64",)]


def stale():
    """A loop reads a row after a store. Its private state still has the old row."""
    address = [("Const64", 0), ("Wrap64",), ("Small32", 8), ("Mul32",), ("Add32",)]
    loop = [("Get", 1), ("Get", 3), ("Drop",), ("Drop",), ("Get", 2), *address, ("LoadField", True, (0, 0)),
            ("Const64", 0), ("Eq64",), ("BrIf", 1), ("Unreachable",)]
    steps = [("Get", 0), ("Wrap64",), ("Tee", 2), *address, ("Const64", 5), ("Store64",),
             ("EmptyView", 0, 64, 0), ("Wrap64",), ("Extend32",), ("Const64", 0), ("Count64",), ("Shl64",), ("Or64",),
             ("Set", 3), ("Const64", 0), ("Set", 1)]
    rows = "W.SetAt{0n, W.Rows{0n, 8n, W.Column{0n, 0n, W.Word{}, W.Unknown{}}, [[0n]]}, W.BaseLocals{}}"
    run = lambda ops: f"W.run_edits({code(*ops)}, {rows}, 0n, [[0n]])"
    yield run(steps), "S.table([[5n]])", "S.Value"
    yield run([*steps, ("Block", [("Loop", loop)])]), "S.Fault{}", "S.Value"


def array(rows):
    return (f"W.Mutable{{0n, 0n, W.Entry{{0n, 0n, W.Inline{{W.Rows{{0n, 4n, W.Growable{{0n, {CELLS}}}, {rows}}}}}, "
            "W.Unknown{}}}")


def filled():
    """A fill loop restores the stack pointer that the caller changed."""
    def program(changed, restored):
        zero = [("Const64", 0), ("Wrap64",)]
        restore = [("Get", 10), ("WriteSP",)]
        visit = [("Get", 7), ("Get", 2), ("Ge32",), ("BrIf", 1), ("Get", 4), ("Get", 7), ("Small32", 2), ("Shl32",),
                 ("Add32",), ("Set", 8), ("Const64", 7), ("Wrap64",), ("Set", 9), ("Get", 8), ("Get", 9),
                 ("Store32", 0), *(restore if restored else []), ("Get", 7), ("True32",), ("Add32",), ("Set", 7), ("Br", 0)]
        return code(
            ("ReadSP",), ("Set", 10), *([*zero, ("WriteSP",)] if changed else []),
            ("Get", 0), ("Load32", 4), ("Set", 1), ("Const64", 2), ("Wrap64",), ("Get", 1), ("Sub32",), ("Set", 2),
            ("Get", 0), ("Load32", 8), ("Tee", 3), ("Load32", 0), ("Set", 4), ("Get", 2), ("Extend32",), ("Const64", 4),
            ("Mul64",), ("Tee", 5), ("Get", 3), ("Get", 4), ("Sub32",), ("Extend32",), ("Gt64",), ("Drop",),
            ("Get", 4), ("Get", 5), ("Wrap64",), ("Add32",), ("Set", 6), ("False32",), ("Set", 7),
            ("Block", [("Loop", visit)]), ("Get", 3), ("Get", 6), ("Store32", 0),
            ("Get", 0), ("Const64", 2), ("Wrap64",), ("Store32", 4),
            ("Get", 0), ("Load64",), *ROW, ("Small32", 4), ("Mul32",), ("Add32",),
            *([("ReadSP",)] if changed else zero), ("Store32", 0), *restore)
    run = lambda ops: f"W.run_resizes({ops}, W.SetAt{{0n, {array('[[5n]]')}, W.BaseLocals{{}}}}, 0n)"
    # Restoring the entry value in each visit does nothing by itself.
    for restored in (False, True):
        yield run(program(False, restored)), "S.put(0n, S.table([[0n], [7n]]), S.blank())", "S.Value"
    yield run(program(True, True)), "S.Fault{}", "S.Value"


def unproved():
    """A query or a list visit tests for space that no later append claims."""
    def space(pool, at):
        return [("Get", 0), ("Load32", 8), ("Tee", pool), ("Load32", 0), ("Set", at), ("Const64", 63), ("Wrap64",),
                ("Get", 0), ("Load32", 4), ("Sub32",), ("Extend32",), ("Const64", 4), ("Mul64",), ("Get", pool), ("Get", at),
                ("Sub32",), ("Extend32",), ("Gt64",)]
    cell = [("Get", 0), ("Load64",), *ROW, ("Small32", 4), ("Mul32",), ("Add32",), ("Set", 3)]

    def query(callee):
        text = code(*cell, ("Get", 0), ("Get", 1), ("Call", 9, 2), ("Set", 2), ("Get", 3), ("Get", 2), ("Wrap64",),
                    ("Store32", 0))
        return text.replace("callee9()", code(*callee))

    def visit(test):
        body = [("Get", 1), ("Const64", 0), ("LtS64",), ("BrIf", 1), *test, ("Br", 1)]
        return code(*cell, ("Const64", 5), ("Wrap64",), ("Set", 4),
                    ("Block", [("Block", [("Loop", body)]), ("Const64", 6), ("Wrap64",), ("Set", 4)]),
                    ("Get", 3), ("Get", 4), ("Store32", 0))
    run = lambda ops: (f"W.run_lists({ops}, W.SetAt{{1n, W.Long{{7n}}, W.SetAt{{0n, {array('[[1n]]')}, "
                       "W.BaseLocals{}}}, 0n, 0n)")
    result = lambda x: f"S.put(0n, S.table([[{x}n]]), S.blank())"
    yield run(query([("Get", 1)])), result(7), "S.Value"
    yield run(query([*space(2, 3), ("If64", [("Const64", 5)], [("Get", 1)])])), "S.Fault{}", "S.Value"
    yield run(visit([])), result(6), "S.Value"
    yield run(visit([*space(5, 6), ("BrIf", 2)])), "S.Fault{}", "S.Value"


def resize_code(width, shift, value, owner=("Get", 0)):
    visit = [("Get", 7), ("Get", 2), ("Ge32",), ("BrIf", 1), ("Get", 4), ("Get", 7), ("Small32", shift), ("Shl32",),
             ("Add32",), ("Set", 8), ("Const64", value), ("Wrap64",), ("Set", 9), ("Get", 8), ("Get", 9),
             ("Store32", 0), ("Get", 7), ("True32",), ("Add32",), ("Set", 7), ("Br", 0)]
    return code(
        owner, ("Load32", 4), ("Set", 1), ("Const64", 2), ("Wrap64",), ("Get", 1), ("Sub32",), ("Set", 2),
        owner, ("Load32", 8), ("Tee", 3), ("Load32", 0), ("Set", 4), ("Get", 2), ("Extend32",),
        ("Const64", width), ("Mul64",), ("Tee", 5), ("Get", 3), ("Get", 4), ("Sub32",), ("Extend32",), ("Gt64",),
        ("Drop",), ("Get", 4), ("Get", 5), ("Wrap64",), ("Add32",), ("Set", 6), ("False32",), ("Set", 7),
        ("Block", [("Loop", visit)]), ("Get", 3), ("Get", 6), ("Store32", 0), owner, ("Const64", 2), ("Wrap64",),
        ("Store32", 4))


def module_resizes():
    """The first argument can be an index. A module array still needs its own writable address."""
    data = array("Nil{}")
    slot = ("Variable32", 76, 9, 1)
    places = "W.Place{76n, 9n, 1n, 0n, W.NoPlace{}}"
    owner = f"W.VariablesAt{{{places}, {data}, W.BaseLocals{{}}}}"
    scalar = lambda rest: f"W.SetAt{{0n, W.Long{{5n}}, {rest}}}"
    args = scalar(owner)
    result = "S.put(0n, S.table([[7n], [7n]]), S.blank())"
    for access, locals_, expected in (
            (slot, args, result),
            (("Variable32", 77, 9, 1), args, "S.Fault{}"),
            (slot, args.replace("W.Mutable", "W.Record"), "S.Fault{}"),
            (slot, scalar("W.BaseLocals{}"), "S.Fault{}"),
            (("Get", 10), f"W.SetAt{{10n, {data}, {scalar('W.BaseLocals{}')}}}", result)):
        program = resize_code(4, 2, 7, access)
        yield f"W.run_resizes({program}, {locals_}, 0n)", expected, "S.Value"


def layouts():
    """A fill loop writes one i32 per visit, so an element must be exactly that."""
    column = lambda at, key, kind, rest="W.Unknown{}": f"W.Column{{{at}n, {key}n, W.{kind}{{}}, {rest}}}"
    filled = "S.put(0n, S.table([[7n], [7n]]), S.blank())"
    for width, shift, columns, result in (
            (4, 2, column(0, 0, "Dword"), filled), (1, 0, column(0, 0, "Byte"), "S.Fault{}"),
            (2, 1, column(0, 0, "Halfword"), "S.Fault{}"), (8, 3, column(0, 0, "Word"), "S.Fault{}"),
            (8, 3, column(0, 0, "Dword", column(4, 1, "Dword")), "S.Fault{}")):
        rows = array("Nil{}").replace("0n, 4n,", f"0n, {width}n,").replace(CELLS, columns)
        yield (f"W.run_resizes({resize_code(width, shift, 7)}, W.SetAt{{0n, {rows}, W.BaseLocals{{}}}}, 0n)", result, "S.Value")


def pending():
    """A row read after a space check must not see a missing array."""
    look = [("Get", 3), ("Load32", 0), ("Eqz32",),
            ("IfElse", [("Const64", 1), ("Wrap64",), ("Set", 7)], [("Const64", 9), ("Wrap64",), ("Set", 7)])]
    test = [("Const64", 4), ("Get", 2), ("Get", 4), ("Sub32",), ("Extend32",), ("Gt64",), ("Drop",)]
    for middle, result in ((look + test, "S.put(0n, S.table([[5n], [9n]]), S.blank())"), (test + look, "S.Fault{}")):
        steps = [("Get", 0), ("Load64",), *ROW, ("Small32", 4), ("Mul32",), ("Add32",), ("Set", 3),
                 ("Get", 0), ("Load32", 4), ("Set", 8), ("Get", 0), ("Load32", 8), ("Tee", 2), ("Load32", 0), ("Set", 4),
                 *middle, ("ReadFrame",), ("Tee", 6), ("Small32", 16), ("Add32",), ("WriteFrame",),
                 ("Get", 6), ("Get", 7), ("Store32", 0), ("Get", 4), ("Get", 6), ("Small32", 4), ("Copy",),
                 ("Get", 2), ("Get", 4), ("Const64", 4), ("Wrap64",), ("Add32",), ("Store32", 0),
                 ("Get", 0), ("Get", 8), ("True32",), ("Add32",), ("Store32", 4), ("Get", 6), ("WriteFrame",)]
        yield (f"W.run_lists({code(*steps)}, W.SetAt{{0n, {array('[[5n]]')}, W.BaseLocals{{}}}}, 0n, 0n)", result, "S.Value")


def dropped():
    """A call that faults must not count as one without an effect."""
    record = "W.Mutable{0n, 0n, W.Entry{0n, 0n, W.Long{5n}, W.Unknown{}}}"
    text = code(("Get", 0), ("Get", 1), ("Call", 9, 2)).replace("callee9()", code(("Get", 0), ("Get", 1), ("Store64",)))
    yield (f"W.run_index({text}, W.SetAt{{1n, W.Long{{7n}}, W.SetAt{{0n, {record}, W.BaseLocals{{}}}}}}, 0n, Nil{{}})",
           "S.Fault{}", "S.Value")


def verify(library=ROOT / "src"):
    cases = [case for group in (shortcut, stale, filled, module_resizes, unproved, layouts, pending, dropped) for case in group()]
    laws = "".join(f"def law{i}() -> {{{term} == {value} : {kind}}}:\n  {{==}}\n\n"
                   for i, (term, value, kind) in enumerate(cases))
    with tempfile.TemporaryDirectory() as work:
        for name in {*reference.LIBRARIES["source"], *reference.LIBRARIES["wasm"]}:
            shutil.copyfile(library / f"{name}.bend", Path(work) / f"{name}.bend")
        (Path(work) / "Loops.bend").write_text(
            "import Base\nimport ./Semantics.bend as S\nimport ./Wasm.bend as W\n\n" + laws)
        result = subprocess.run(["bend", "Loops.bend", "--verdict"], cwd=work, capture_output=True, text=True)
        if result.returncode or result.stdout.strip() != kernel.VERDICT:
            raise AssertionError(result.stdout[-1500:] + result.stderr[-1500:])
    print(f"Loops and array updates gave the expected result or fault in {len(cases)} cases")


if __name__ == "__main__":
    verify()
