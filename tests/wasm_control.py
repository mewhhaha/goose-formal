"""Exercise nested void branches in both the Wasm engine and Bend."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted.layout import Reader
from trusted.wasm import byte_list, sequence


# Save the address below the conditional. One branch changes the local
# before the shared store. One writes immediately and jumps out of the
# enclosing block. The third traps. An empty else retains the initial 7.
BODY = bytes.fromhex("""
  02 40 42 07 21 03 20 00 20 01 04 40
    20 02 04 40 42 0b 21 03 0c 00 05 0b
  05
    20 02 04 40 00 05 20 00 42 0d 37 03 00 0c 02 0b
  0b 20 03 37 03 00 0b 0b
""")


def simulate(data):
    # One function (i32,i32,i32)->(), one i64 local and one memory page.
    module = bytes.fromhex("""
      0061736d 01000000 01070160037f7f7f00 03020100 0503010001
      07090201660000016d0200
    """) + bytes([10, len(data) + 5, 1, len(data) + 3, 1, 1, 126]) + data
    result = subprocess.check_output(["node", "-e", """
const {f,m} = new WebAssembly.Instance(new WebAssembly.Module(require('fs').readFileSync(0))).exports;
const view = new DataView(m.buffer);
for (const a of [0,1]) for (const b of [0,1]) {
  view.setBigInt64(17, 91n, true);
  try { f(17,a,b); console.log(Number(view.getBigInt64(17,true))); }
  catch (err) { if (!(err instanceof WebAssembly.RuntimeError)) throw err; console.log("trap"); }
}
"""], input=module)
    return result.decode().splitlines()


def quote(data, expected):
    reader = Reader(data)
    ops = sequence(reader, lambda _: None)
    reader.done()
    text = f"""import Base
import ./Encode.bend as E
import ./Semantics.bend as S
import ./Wasm.bend as W

def ops() -> W.Code:
  {ops}

def encoding() -> {{E.bytes(ops()) == {byte_list(data)} : List<&2,Nat>}}:
  {{==}}

def run(a: Bool, b: Bool) -> S.Value:
  owner : W.Slot = W.Mutable{{17n,0n,W.Entry{{0n,0n,W.Long{{91n}},W.Unknown{{}}}}}}
  W.run(ops(),W.SetAt{{2n,W.Flag{{b}},W.SetAt{{1n,W.Flag{{a}},W.SetAt{{0n,owner,W.BaseLocals{{}}}}}}}},0n)
"""
    for k, result in enumerate(expected):
        a, b = ("True{}" if k & mask else "False{}" for mask in (2, 1))
        value = "S.Fault{}" if result == "trap" else f"S.put(0n,S.word({result}n),S.blank())"
        text += f"\ndef path{k}() -> {{run({a},{b}) == {value} : S.Value}}:\n  {{==}}\n"
    return text


def check(work):
    folder = work / "branches"
    folder.mkdir()
    for name in ("Encode", "Semantics", "Signed", "Bits", "Wasm"):
        shutil.copy(ROOT / "src" / f"{name}.bend", folder)
    results = simulate(BODY)
    assert results == ["13", "trap", "7", "11"]
    source = folder / "Branches.bend"
    source.write_text(quote(BODY, results))
    subprocess.run(["bend", source.name, "--verdict"], check=True, cwd=folder)
    for old, new in (("42 0b", "42 0c"), ("20 01 04", "20 02 04"), ("0c 02", "0c 00")):
        bad = BODY.replace(bytes.fromhex(old), bytes.fromhex(new))
        assert simulate(bad) != results
        source.write_text(quote(bad, results))
        p = subprocess.run(["bend", source.name, "--verdict"], capture_output=True, text=True, cwd=folder)
        if not p.returncode or "Location: path" not in p.stdout + p.stderr:
            raise AssertionError((p.stdout + p.stderr)[-570:])
    for malformed in ("050b", "044005050b0b", "0440050b", "047f0440050c010b41000541010b0b"):
        try:
            sequence(Reader(bytes.fromhex(malformed)), lambda _: None)
        except ValueError:
            continue
        raise AssertionError(f"accepted invalid branch delimiter or target in {malformed}")
    print("All four void branch paths matched Wasm. Changed values, conditions and branch depths failed.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
