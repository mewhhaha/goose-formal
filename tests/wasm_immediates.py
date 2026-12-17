"""Compare interpreted i32 literals and re-encoded bytes to real Wasm constants."""
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted.layout import Reader
from trusted.wasm import Static, byte_list, instruction, sequence


def sleb(n):
    if -64 <= n < 64:
        return bytes([n & 127])
    return bytes([128 | (n & 127)]) + sleb(n >> 7)


def check(work):
    folder = work / "immediates"
    folder.mkdir()
    for name in ("Encode", "Semantics", "Signed", "Bits", "Wasm"):
        shutil.copy(ROOT / "src" / f"{name}.bend", folder)
    checks = ["import Base", "import ./Encode.bend as E", "import ./Semantics.bend as S",
              "import ./Wasm.bend as W"]
    values = (8191, 8192, 16383, 16384, 20481, 23118, 32768, 65535, 65536, 1048575, 1048576,
              -1, -2, -4, -64, -65, -8192, -8193, -1048576, -1048577, -134217728, -134217729, -(1 << 31))
    for i, n in enumerate(values):
        raw = b"\x41" + sleb(n) + b"\x0b"
        reader = Reader(raw)
        tree = sequence(reader, lambda _: None)
        reader.done()
        checks.append(f"def code{i}() -> W.Code:\n  {tree}")
        checks.append(f"def bytes{i}() -> {{E.bytes(code{i}()) == {byte_list(raw)} : List<&2,Nat>}}:\n  {{==}}")
        if "W.Literal32" in tree or "W.Negative32" in tree:
            bits = ", ".join("True{}" if (n >> k) & 1 else "False{}" for k in range(32))
            checks.append(f"def bits{i}() -> {{W.run(code{i}(),W.BaseLocals{{}},0n) == "
                          f"S.Good{{S.Flags{{[{bits}]}}}} : S.Value}}:\n  {{==}}")
    # Identical bytes can name a verified static flag, but integer constants
    # cannot authorize a copy from an arbitrary address.
    address = 23118
    image = Static({address}, set())
    assert instruction(Reader(sleb(address)), 0x41, image).startswith("Static32{")
    assert instruction(Reader(sleb(address)), 0x41).startswith("Literal32{")
    for raw in (b"\x80\x80", b"\x80\x80\x80\x80\x08", b"\x80\x80\x80\x80\x80"):
        try:
            instruction(Reader(raw), 0x41)
        except ValueError:
            continue
        raise AssertionError(f"accepted malformed i32 immediate {raw.hex()}")
    (folder / "Constants.bend").write_text("\n\n".join(checks) + "\n")
    subprocess.run(["bend", "Constants.bend", "--verdict"], check=True, cwd=folder)
    print("Bend checked encoding and literal bits across", len(values), "i32 sign boundaries")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
