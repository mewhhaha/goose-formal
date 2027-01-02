"""Check the byte machine against its laws, an engine and small receipts."""
from concurrent.futures import ThreadPoolExecutor
from functools import partial
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import wasm_rules

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))

from trusted import byte_machine  # noqa: E402
from trusted.kernel import kernel_path  # noqa: E402

SOURCES = HERE.parent / "src"

ENTRY = """import ./Bits.bend as B
import ./ByteMachine.bend as C
import ./Encode.bend as E
import ./Wasm.bend as W

def main(+code: W.Code, +fuel: Nat, +f: C.Flow) -> C.Outcome:
  C.outcome(C.run(fuel,code,f))

def encoded(code: W.Code) -> List<&2,Nat>:
  E.bytes(code)

def extended(+top: Nat, extra: Nat, +x: Nat) -> Nat:
  B.extend(top,extra,x)
"""

# Each changed definition and the law of ByteModel that has to fail.
MUTANTS = [
    ("ByteMachine", "case W.Load8{} Push{I32{a},s}: load(False{},T.One{},",
     "case W.Load8{} Push{I32{a},s}: load(False{},T.Two{},", "here_step"),
    ("ByteMachine", "case F.Loaded{x} False{}: Run{env,Push{I32{x},s},memory,sp}",
     "case F.Loaded{x} False{}: Run{env,Push{I32{x},s},memory,0n}", "read_back"),
    ("ByteMachine", "Some{I64{S.difference(64n,a,b)}}", "Some{I64{S.difference(64n,b,a)}}", "numbers"),
    ("ByteMachine", "case W.Tee{n} Push{+v,s}: Run{Bind{n,v,env},Push{v,s},memory,sp}",
     "case W.Tee{n} Push{+v,s}: Run{Bind{n,v,env},s,memory,sp}", "steps_tee"),
    ("ByteMachine", "    case Jump{0n,env,memory,sp}: Run{env,saved,memory,sp}\n    case Jump{1n+d,env,memory,sp}: Jump{d,env,memory,sp}\n    case other: other\n\n# The end of an arm",
     "    case Jump{0n,env,memory,sp}: Run{env,Empty{},memory,sp}\n    case Jump{1n+d,env,memory,sp}: Jump{d,env,memory,sp}\n    case other: other\n\n# The end of an arm", "closes"),
    ("ByteMachine", "case Run{_,s,memory,sp}: Run{env,append(s,saved),memory,sp}",
     "case Run{e,s,memory,sp}: Run{e,append(s,saved),memory,sp}", "goes_back"),
    ("ByteMachine", "Nat.is_eq(x,0n),no,yes)", "Nat.is_eq(x,0n),yes,no)", "branches"),
    ("ByteMachine", "enter(k,rest,Bind{k,v,env},memory,sp)", "enter(k,rest,Bind{0n,v,env},memory,sp)", "enters_bytes"),
    ("ByteMachine", "I32{B.low(32n,x)}", "I32{B.low(31n,x)}", "steps_wrap"),
    ("ByteMachine", "I64{B.high(B.low(6n,b),a)}", "I64{B.high(B.low(5n,b),a)}", "steps_shift64"),
    ("ByteMachine", "I64{B.extend(31n,32n,x)}", "I64{x}", "steps_widen"),
    ("ByteMachine", "case W.GeS32{}: Some{truth(Cmp.is_ge(Z.compare32(a,b)))}",
     "case W.GeS32{}: Some{truth(Nat.is_ge(a,b))}", "orders"),
    ("ByteMachine", "load(False{},T.Four{},Nat.add(a,o)", "load(False{},T.Four{},a", "steps_word"),
    ("ByteMachine", "Z.weight(B.low(5n,b))", "Z.weight(B.low(4n,b))", "steps_shift32"),
    # Loops: another round, the end of the last one, and what a round keeps.
    ("ByteMachine", "case Jump{0n,env,memory,sp}: Run{env,saved,memory,sp}\n    case _: Stuck{}",
     "case Jump{0n,env,memory,sp}: Run{env,saved,memory,0n}\n    case _: Stuck{}", "rounds_carry"),
    ("ByteMachine", "    case Jump{0n,_,_,_}: again\n    case _: rest", "    case Jump{0n,_,_,_}: rest\n    case _: again", "carries_by"),
    ("ByteModel", "    case 0n Jump{0n,_}: Trap{}\n    case 1n+q Jump{0n,env}: turns(",
     "    case 0n Jump{0n,env}: Run{env,Empty{}}\n    case 1n+q Jump{0n,env}: turns(", "turned"),
    ("ByteModel", "    case Knobs{_,limit,_,_,_}: {Nat.is_le(limit,1n+z) == True{} : Bool}",
     "    case Knobs{_,limit,_,_,_}: {Nat.is_le(z,limit) == True{} : Bool}", "rounds_carry"),
    # The checker: loops, joins, branches, operands and the result.
    ("ByteCheck", "    case True{}: guarded(covers_frame(inv,e),left_loop(o))", "    case True{}: left_loop(o)", "judge_fine"),
    ("ByteCheck", "    case Some{Ends{_,Way{Some{f},_}}}: covers_frame(e,f)", "    case Some{Ends{_,Way{Some{f},_}}}: True{}", "loop_frame"),
    ("ByteCheck", "Some{At{join(f,e),NoSorts{}}}", "Some{At{e,NoSorts{}}}", "left_fine"),
    ("ByteCheck", "    case Way{e,r} Way{f,s}: Way{join_frames(e,f),join_exits(r,s)}", "    case Way{e,r} Way{f,s}: Way{e,join_exits(r,s)}", "exits_left"),
    ("ByteCheck", "guarded(is_size(wide(k)),guarded(is_pointer(j),", "guarded(True{},guarded(is_pointer(j),", "pass_on"),
    ("ByteCheck", "    case Some{LongField{}} True{}: Some{AnyLong{}}", "    case Some{LongField{}} True{}: Some{AnyWord{}}", "fetches"),
    ("ByteCheck", "    case AnyLong{}: wide", "    case AnyLong{}: True{}", "result_whole"),
    # The premises about memory: records, headers and rows.
    ("ByteModel", "+Sigma<M.Placed(r,a,memory), _ => Behind(r,memory)>", "+Sigma<Unit, _ => Behind(r,memory)>", "stored"),
    ("ByteModel", "+Sigma<M.Placed(r,a,memory), _ => Behind(r,memory)>", "+Sigma<M.Placed(r,a,memory), _ => Unit>", "steps_word"),
    ("ByteModel", "_ => L.Rows(xs,cs,st,p,memory)>", "_ => Unit>", "steps_add"),
    ("ByteModel", "+Sigma<{F.low(T.Four{},p) == p : Nat},", "+Sigma<Unit,", "steps_wrap"),
    # The two comparisons of the model that guard the address of a row.
    ("Wasm", "    Fork{Nat.is_lt(index, S.rows(rows)), Run{ls, Push{addr, s}, state}, Trap{}},",
     "    Run{ls, Push{addr, s}, state},", "indexed"),
    ("Wasm", "Run{ls,Push{Flag{Nat.is_eq(x,0n)},s},state}", "Run{ls,Push{Flag{Nat.is_eq(x,1n)},s},state}", "models_zero64"),
]

# Changes to the statements, and whether Bend accepts them. Then the command must not.
EXTRA = ("D.Base{}", "D.Bind{9n, D.Place{0n, 0n, M.End{}}, D.Base{}}")
STATEMENTS = [
    (False, [("D.Long{p1}", "D.Long{1n+p1}")]),
    # No run reads this local, but the premise about memory does.
    (False, [EXTRA]),
    (True, [EXTRA, ("== Target.inputs(p0, p1, record) :", "== D.locals(arguments(p0, p1, record)) :")]),
    (True, [("  for +sp: Nat\n", "  for +sp: Nat\n  for no: Empty\n"), ("memory, sp, room, placed):", "memory, sp, no, room, placed):")]),
]

# The theorem for `before` on a real memory: a record at address 8 whose
# `stop` is 3. So the premises can hold, and the answer is the number 1.
WITNESS = """import Base
import ./ByteMachine.bend as Y
import ./ByteModel.bend as D
import ./Target.bend as Target
import ./Bytes.bend as Bytes

def memory() -> List<&2,Nat>:
  [0n,0n,0n,0n,0n,0n,0n,0n,3n,0n,0n,0n,0n,0n,0n,0n]

def placed() -> D.Framed(Bytes.arguments(3n,2n,8n),memory()):
  (Unit{},(((((({==},Unit{}),{==}),Unit{}),(Unit{},Unit{})),Unit{})))

def result() -> {Y.outcome(Y.run(10n,Target.code(),Y.Run{D.frame(Bytes.arguments(3n,2n,8n),5n),Y.Empty{},memory(),5n})) ==
                 Y.Returned{Y.Push{Y.I32{1n},Y.Empty{}},memory(),5n} : Y.Outcome}:
  Bytes.on_bytes(3n,2n,8n,9n,0n,memory(),5n,{==},placed())
"""


def bend(folder, name, *flags):
    return subprocess.run(["bend", name, *flags], cwd=folder, stdin=subprocess.DEVNULL, capture_output=True, text=True)


def copy(folder):
    folder.mkdir()
    for path in SOURCES.glob("*.bend"):
        shutil.copyfile(path, folder / path.name)
    return folder


def reject(work, number, name, old, new, law):
    """Break one definition and expect its law to fail."""
    top = "ByteCheck.bend" if name == "ByteCheck" else "ByteModel.bend"
    folder = copy(work / str(number))
    source = (folder / f"{name}.bend").read_text()
    assert source.count(old) == 1, old
    (folder / f"{name}.bend").write_text(source.replace(old, new))
    result = bend(folder, top)
    output = result.stdout + result.stderr
    assert result.returncode, old
    if "Maximum call stack size exceeded" not in output:
        assert f"Location: {law}\n" in output, (old, output)
        return
    # Bend writes out 2^32 to print some errors and gives up. Then the law
    # is the first definition with which the file no longer checks.
    model = (folder / top).read_text()
    start = model.index(f"\ndef {law}(") + 1
    end = model.find("\n\n", start)
    for text, fails in ((model[:start], False), (model[:end + 1], True)):
        (folder / top).write_text(text)
        assert bool(bend(folder, top).returncode) == fails, (old, law, fails)


def engine(folder):
    """Compile the machine to JavaScript and run it beside Node's engine."""
    (folder / "Machine.bend").write_text(ENTRY)
    result = bend(folder, "Machine.bend", "-o", "machine.mjs")
    assert not result.returncode, result
    # These recurse once per bit pair, unit or byte, which is too deep or
    # slow for large numbers and a whole page of memory.
    compiled = (folder / "machine.mjs").read_text()
    count = "function $Semantics_count(_data_0) {"
    loop = 'let n = 0; for (; _data_0.$ === "Con"; _data_0 = _data_0.tail) n++;'

    # Keep the bounded evaluator too. Only the test copy uses BigInts.
    # The exported fuel argument still goes through Bend's host check.
    wide = wasm_rules.unbounded(compiled)
    wide = wasm_rules.replace(wide, r"nat_in\(a\d+\)", r"BigInt(\g<0>)")
    wide = wasm_rules.replace(wide, re.escape(count), r"\g<0> " + loop + " return BigInt(n);")
    (folder / "wide.mjs").write_text(wide)

    for head, body in (("function $Bits_half(_x_0) {", "return Math.floor(_x_0 / 2);"),
                       ("function $Bits_odd($0) {", "return $0 % 2 === 1;"),
                       ("function $Semantics_difference($0, $1, $2) {",
                        "return nat_chk($1 < $2 ? 2 ** $0 + $1 - $2 : $1 - $2);"),
                       (count, loop + " return n;")):
        assert compiled.count(head) == 1, head
        compiled = compiled.replace(head, f"{head}\n  {body}")
    (folder / "machine.mjs").write_text(compiled)
    subprocess.run(["node", HERE / "byte_machine.mjs", folder / "machine.mjs", folder / "wide.mjs"], check=True)


def receipts():
    """Prove two of three small functions on bytes from their receipts."""
    env = dict(os.environ, GOOXEDO_JOBS=os.environ.get("GOOXEDO_JOBS", "3"))
    built = subprocess.run(["./gooxedo", "batch", HERE / "byte_results.goose", HERE / "byte_results.json", "--wasm", "-O2"],
                           cwd=HERE.parent, env=env, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    assert not built.returncode, built
    paths = re.findall(r"^\S+/receipt\.json$", built.stdout, re.M)
    assert len(paths) == 3, built
    result = subprocess.run(["./gooxedo", "bytes", *paths], cwd=HERE.parent, env=env, stdin=subprocess.DEVNULL,
                            capture_output=True, text=True)
    assert not result.returncode and result.stdout.splitlines() == [
        "is_open: proved on bytes", "before: proved on bytes", "half: not covered, instruction DivS64",
        "Proved 2 of 3 functions on bytes of memory", "  1 not covered, instruction DivS64"], result
    # Statements that differ from the receipt's law, although a proof may exist.
    before = next(Path(path).parent for path in paths if json.loads(Path(path).read_text())["function"] == "before")
    record = json.loads((before / "receipt.json").read_text())
    with tempfile.TemporaryDirectory() as directory:
        folder = Path(directory)
        byte_machine.assemble(SOURCES, before, folder, record)
        written = (folder / "Bytes.bend").read_text()
        (folder / "Witness.bend").write_text(WITNESS)
        result = bend(folder, "Witness.bend", "--verdict")
        assert not result.returncode, result
        for number, (accepted, changes) in enumerate(STATEMENTS):
            changed = written
            for old, new in changes:
                assert changed.count(old) == 1, old
                changed = changed.replace(old, new)
            (folder / "Bytes.bend").write_text(changed)
            output = Path(directory) / f"{number}.bendtt"
            env = dict(os.environ, BENDTT=str(HERE.parent / "trusted/record.py"), GOOXEDO_KERNEL=str(kernel_path()),
                       GOOXEDO_PROOF=str(output))
            result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=folder, env=env, stdin=subprocess.DEVNULL,
                                    capture_output=True, text=True)
            if accepted:
                assert not result.returncode, result
                try:
                    byte_machine.check_statement(output.read_text(), "False{}")
                except ValueError as error:
                    assert "unexpected statement about bytes" in str(error), error
                else:
                    raise AssertionError(changes)
            else:
                assert result.returncode, changes
    # A changed archive is rejected before anything is proved from it.
    with tempfile.TemporaryDirectory() as directory:
        copied = Path(directory) / "receipt"
        shutil.copytree(Path(paths[0]).parent, copied)
        target = copied / "Target.bend"
        target.write_text(target.read_text() + "\n")
        result = subprocess.run(["./gooxedo", "bytes", copied / "receipt.json"], cwd=HERE.parent, stdin=subprocess.DEVNULL,
                                capture_output=True, text=True)
        assert result.returncode and "artifact" in result.stderr, result


def compiled():
    """Prove functions of the compiler: two read a table, through a record and from a slice, and three have loops."""
    built = subprocess.run(["./gooxedo", "batch", Path(os.environ["SELFHOST"]) / "main.goose", HERE / "byte_compiled.json",
                            "--wasm", "-O2"], cwd=HERE.parent, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    assert not built.returncode, built
    paths = re.findall(r"^\S+/receipt\.json$", built.stdout, re.M)
    result = subprocess.run(["./gooxedo", "bytes", *paths], cwd=HERE.parent, stdin=subprocess.DEVNULL, capture_output=True, text=True)
    assert not result.returncode and result.stdout.splitlines() == [
        f"{name}: proved on bytes" for name in ("cg_type_kind", "life_fn_owned_by", "operation_value_type",
                                                 "check_reference_kind", "life_storage_path")] + [
        "Proved 5 of 5 functions on bytes of memory"], result


with tempfile.TemporaryDirectory() as work:
    folder = copy(Path(work) / "good")
    result = bend(folder, "ByteCheck.bend", "--verdict")
    assert not result.returncode and result.stdout.strip() == "ALL PROOFS CHECK", result
    # The slowest checks first. None of them depends on another one.
    jobs = [compiled, receipts, lambda: engine(folder),
            *(partial(reject, Path(work), number, *mutant) for number, mutant in enumerate(MUTANTS))]
    with ThreadPoolExecutor(4) as pool:
        list(pool.map(lambda job: job(), jobs))
print(f"Checked the byte machine and rejected {len(MUTANTS)} broken variants.")
print("Proved two small functions and five of the compiler on bytes from their receipts, three of them with loops.")
