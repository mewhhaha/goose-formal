"""Check the byte machine against its laws, an engine and small receipts."""
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SOURCES = HERE.parent / "src"

ENTRY = """import ./ByteMachine.bend as C
import ./Encode.bend as E
import ./Wasm.bend as W

def main(+code: W.Code, +fuel: Nat, +f: C.Flow) -> C.Outcome:
  C.outcome(C.run(code,fuel,f))

def encoded(code: W.Code) -> List<&2,Nat>:
  E.bytes(code)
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
    ("ByteModel", "case Place{+a,_,r}: M.Placed(r,a,memory)", "case Place{+a,_,r}: Unit", "displaced"),
    ("Wasm", "Run{ls,Push{Flag{Nat.is_eq(x,0n)},s},state}", "Run{ls,Push{Flag{Nat.is_eq(x,1n)},s},state}", "models_zero64"),
]


def bend(folder, name, *flags):
    return subprocess.run(["bend", name, *flags], cwd=folder, stdin=subprocess.DEVNULL, capture_output=True, text=True)


def copy(folder):
    folder.mkdir()
    for path in SOURCES.glob("*.bend"):
        shutil.copyfile(path, folder / path.name)
    return folder


def reject(work, number, name, old, new, law):
    """Break one definition and expect its law to fail."""
    folder = copy(work / str(number))
    source = (folder / f"{name}.bend").read_text()
    assert source.count(old) == 1, old
    (folder / f"{name}.bend").write_text(source.replace(old, new))
    result = bend(folder, "ByteModel.bend")
    output = result.stdout + result.stderr
    assert result.returncode and f"Location: {law}\n" in output, (old, output)


def engine(folder):
    """Compile the machine to JavaScript and run it beside Node's engine."""
    (folder / "Machine.bend").write_text(ENTRY)
    result = bend(folder, "Machine.bend", "-o", "machine.mjs")
    assert not result.returncode, result
    # These recurse once per bit pair, unit or byte, which is too deep or
    # slow for large numbers and a whole page of memory.
    compiled = (folder / "machine.mjs").read_text()
    for head, body in (("function $Bits_half(_x_0) {", "return Math.floor(_x_0 / 2);"),
                       ("function $Bits_odd($0) {", "return $0 % 2 === 1;"),
                       ("function $Semantics_difference($0, $1, $2) {",
                        "return nat_chk($1 < $2 ? 2 ** $0 + $1 - $2 : $1 - $2);"),
                       ("function $Semantics_count(_data_0) {",
                        "let n = 0; for (; _data_0.$ === \"Con\"; _data_0 = _data_0.tail) n++; return n;")):
        assert compiled.count(head) == 1, head
        compiled = compiled.replace(head, f"{head}\n  {body}")
    (folder / "machine.mjs").write_text(compiled)
    subprocess.run(["node", HERE / "byte_machine.mjs", folder / "machine.mjs"], check=True)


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
        "Proved 2 of 3 functions on bytes of memory", "  1 without instruction DivS64"], result
    # A changed archive is rejected before anything is proved from it.
    with tempfile.TemporaryDirectory() as directory:
        copied = Path(directory) / "receipt"
        shutil.copytree(Path(paths[0]).parent, copied)
        target = copied / "Target.bend"
        target.write_text(target.read_text() + "\n")
        result = subprocess.run(["./gooxedo", "bytes", copied / "receipt.json"], cwd=HERE.parent, stdin=subprocess.DEVNULL,
                                capture_output=True, text=True)
        assert result.returncode and "artifact" in result.stderr, result


with tempfile.TemporaryDirectory() as work:
    folder = copy(Path(work) / "good")
    result = bend(folder, "ByteModel.bend", "--verdict")
    assert not result.returncode and result.stdout.strip() == "ALL PROOFS CHECK", result
    engine(folder)
    with ThreadPoolExecutor(3) as pool:
        list(pool.map(lambda job: reject(Path(work), job[0], *job[1]), enumerate(MUTANTS)))
    print(f"Checked the byte machine and rejected {len(MUTANTS)} broken variants.")
receipts()
print("Proved two small functions on bytes from their receipts.")
