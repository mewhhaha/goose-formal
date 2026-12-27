"""Bind the diagnostic frame proof to the pinned optimized compiler body."""
import hashlib
import os
from pathlib import Path
import resource
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel, reference, wasm
from trusted.layout import Reader, layout
from wasm_immediates import sleb


def reject(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise AssertionError(f"{fn.__name__} accepted an invalid frame")


def control(immediate):
    # Allocate, restore the saved base, return 7. One local of type i32.
    data = bytes.fromhex("2300220041") + immediate + bytes.fromhex("6a24002000240042070b")
    return wasm.Body.read(Reader(data), None, [])


def engine(data):
    # () -> i64, one i32 local, global zero initially 1024.
    header = bytes.fromhex("0061736d01000000 0105016000017e 03020100 0607017f014180080b"
                           "0709020166000001670300")
    code = bytes([10, len(data) + 5, 1, len(data) + 3, 1, 1, 0x7f]) + data
    subprocess.run(["node", "-e", """
const m = new WebAssembly.Module(require("fs").readFileSync(0))
const {f, g} = new WebAssembly.Instance(m).exports
if (f() !== 7n || g.value !== 1024) throw Error("bad frame restoration")
"""], input=header + code, check=True)


def controls():
    cases = []
    bodies = {}
    for size in (56, 256, 3120, 8184, 8288):
        body = bodies[size] = control(sleb(size))
        engine(body.instructions)
        assert wasm.frame_reservation({0: body}, 0) == size
        cases.append(f"""{body.declaration(size)}

def peak{size}() -> {{E.scratch(callee{size}()) == {wasm.scratch_literal(size)} : Nat}}:
  {{==}}

def exact{size}() -> {{W.run_with(callee{size}(),W.BaseLocals{{}},0n,10n) == S.word(7n) : S.Value}}:
  {{==}}

def short{size}() -> {{W.run_in(callee{size}(),W.BaseLocals{{}},0n,10n,{size-1}n) == S.Fault{{}} : S.Value}}:
  {{==}}""")
    # Two sibling calls with 56 bytes live share the maximum child
    # region. This checks accounting separately from the entry limit.
    base = bodies[56].instructions
    shared = base[:9] + bytes.fromhex("108002210110b0182101") + base[9:]
    bodies[2] = wasm.Body.read(Reader(shared), lambda i: 0, [])
    peak = wasm.frame_reservation(bodies, 2)
    assert peak == 56 + 3120
    cases.append(f"""{bodies[2].declaration(2)}

def shared() -> {{E.scratch(callee2()) == {wasm.scratch_literal(peak)} : Nat}}:
  {{==}}""")
    for n in (-8192, -3120, -1, 255, 257, 3119, 8191, 8289, 16384, 1 << 31):
        reject(control, sleb(n))
    for raw in ("b0 98 00", "80 80 80 80 08", "80 80 80 80 80"):
        reject(control, bytes.fromhex(raw))
    reject(wasm.Body.read, Reader(bytes.fromhex("2300220041b0")), None, [])
    reject(wasm.Body.read, Reader(bytes.fromhex("230022800141b0186a0b")), None, [])
    # Existing single-bit views and ordinary/nested additions stay unchanged.
    for size, view in ((0, "False32"), (1, "True32")):
        small = control(sleb(size))
        assert f"W.{view}{{}}" in small.code and "W.Add32{}" in small.code
    for raw in ("200041b0186a0b", "02402300220041b0186a24000b0b"):
        other = wasm.Body.read(Reader(bytes.fromhex(raw)), None, [])
        assert "W.Large32{" in other.code and "W.FrameAdd{" not in other.code
    return "\n\n".join(cases)


def bend_digest(folder):
    # Resolve relative PATH entries from the child's working directory.
    search = os.pathsep.join(str(folder / item) for item in os.get_exec_path())
    exe = shutil.which("bend", path=search)
    if exe is None:
        return "unresolved"
    digest = hashlib.sha256()
    try:
        with open(exe, "rb") as binary:
            while block := binary.read(1024 * 1024):
                digest.update(block)
    except OSError:
        return "unreadable"
    return digest.hexdigest()


def check(path):
    raw = path.read_bytes()
    module = layout(raw)
    reader, sig, entry = module.body(595)  # checker.goose, diag_edit_distance
    assert sig == (b"\x7e" * 3, b"\x7e") and entry["instruction_offset"] == 1502916
    resolve, abi, child = module.body(3069)
    assert abi == (b"\x7f\x7f", b"\x7f")
    resolver = wasm.Body.read(resolve, None, [])
    calls = []

    def link(index):
        assert index == 3069
        calls.append([index, len(abi[0])])
        return calls[-1][1]

    body = wasm.Body.read(reader, link, calls)
    assert len(calls) == 45 and len(body.instructions) == 1979
    assert body.instructions[:8] == bytes.fromhex("23 00 22 15 41 b0 18 6a")
    assert body.instructions.index(b"\x24\0") + 2 == 77  # first global.set 0
    prefix = wasm.Body.read(Reader(body.instructions[:77] + b"\x0b"), None, [])
    rest = wasm.Body.read(Reader(body.instructions[77:]), lambda i: len(abi[0]), [])
    peak = wasm.frame_reservation({595: body, 3069: resolver}, 595)
    assert peak == 3120
    links = ", ".join(f"E.Link{{{wasm.groups(i)},{a}n,callee{i}()}}" for i, a in calls)
    target = f"""import Base
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Encode.bend as E
import ./CodeJoin.bend as J

{resolver.declaration(3069)}

{body.declaration(None)}

def linkage() -> {{E.calls(code()) == [{links}] : List<&2,E.Binding>}}:
  {{==}}

def scratch() -> {{E.scratch(code()) == {wasm.scratch_literal(peak)} : Nat}}:
  {{==}}

def allowance() -> {{W.allowance(code()) == 3120n : Nat}}:
  {{==}}

def limits() -> {{E.limits(code()) == 1n : Nat}}:
  {{==}}

def prefix() -> W.Code:
  {prefix.code}

def rest() -> W.Code:
  {rest.code}

def same_body() -> {{J.emit(J.prefix(prefix()),rest()) == code() : W.Code}}:
  {{==}}

{controls()}
"""
    with tempfile.TemporaryDirectory() as tmp:
        folder = Path(tmp)
        for name in ("Bits", "Encode", "Goose", "Semantics", "Signed", "Wasm", "SelectedFlow", "CodeJoin"):
            shutil.copy(ROOT / "src" / f"{name}.bend", folder)
        (folder / "Target.bend").write_text(target)
        shutil.copy(ROOT / "tests/frame_allocation.bend", folder)
        shutil.copy(ROOT / "tests/writer_row.bend", folder)
        # Other frame tests also load frame_allocation.bend on its own.
        (folder / "Verify.bend").write_text(
            "import Base\nimport ./frame_allocation.bend as A\nimport ./writer_row.bend as R\n"
        )
        soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
        print("frame_allocation phase=bend start", f"module_sha256={kernel.digest(raw)}",
              f"target_sha256={kernel.digest((folder / 'Target.bend').read_bytes())}",
              f"bend_sha256={bend_digest(folder)}", f"stack_soft={soft} stack_hard={hard}", flush=True)
        try:
            subprocess.run(["bend", "Verify.bend", "-o", "Proof.bendtt"], check=True, cwd=folder)
        except subprocess.CalledProcessError as error:
            print(f"frame_allocation phase=bend returncode={error.returncode}", flush=True)
            raise
        print("frame_allocation phase=bend returncode=0 next=bendtt", flush=True)
        kernel.kernel_check(folder)
        book = (folder / "Proof.bendtt").read_text()
        reference.audit(folder, book, target=True, contracts=False)
        kernel.audit_encoding(book, raw, entry)
        kernel.audit_links(book, raw, dict(entry, calls=calls, index_encoding="uleb2",
                                           callees=[dict(child, parameters=["i32", "i32"])]))
        kernel.audit_scratch(book, peak)
        for size in (0, 48, 256, 3112, 3119, 3128, 3248, 8184, 8192, 16384, -1, True, 3120.0):
            reject(kernel.audit_scratch, book, size)
        for size in (-1, 257, 8191, 16384, True, 3120.0):
            reject(wasm.scratch_literal, size)
        reject(kernel.nat, 256)
        changed = bytearray(raw)
        changed[entry["instruction_offset"] + 5] = 0xb8  # aligned 3128
        reject(kernel.audit_encoding, book, changed, entry)
    print("diag_edit_distance frame verified through global.set 0, 3120 bytes, short budget rejected")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
