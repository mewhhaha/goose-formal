"""Independent byte oracle for signed constants and composed compiler writers."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def leb(x):
    out = []
    while True:
        b, x = x & 127, x >> 7
        if x == -(b >> 6):
            return out + [b]
        out.append(128 | b)


def check_constants(work):
    case = work / "signed-groups"
    case.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, case / path.name)
    source = """import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./CompactGroups.bend as C
"""
    # Signs, one- and two-byte boundaries, sign extension and truncation.
    values = [-(1 << 63), -8193, -8192, -8191, -65, -64, -63, -8, -1, 0,
              1, 63, 64, 65, 8191, 8192, 8193, 65535, (1 << 31) - 1, 1 << 31,
              (1 << 32) + 64, (1 << 52) - 1, 1 << 52, (1 << 63) - 1]
    for i, x in enumerate(values):
        def quoted(xs):
            return "[" + ",".join(f"{b}n" for b in xs) + "]"

        groups = [(x >> n) & (1 if n == 63 else 127) for n in range(0, 64, 7)]
        narrowed = (x + (1 << 31)) % (1 << 32) - (1 << 31)
        source += f"""
def bits{i}() -> List<&2,Bool>:
  B.expand({quoted(groups)},64n)

def groups{i}() -> {{B.signed_groups(bits{i}()) == {quoted(leb(x))} : List<&2,Nat>}}:
  {{==}}

def short{i}() -> {{B.fits_above(6n,bits{i}()) == {x >= -64}{{}} : Bool}} &
  {{B.fits_below(63n,6n,bits{i}()) == {x < 64}{{}} : Bool}}:
  ({{==}},{{==}})

def cast{i}() ->
  {{S.widen32(S.narrow(S.Word{{32n}},S.Flags{{bits{i}()}})) ==
   S.magnitude({quoted([(narrowed >> n) & (1 if n == 63 else 127) for n in range(0, 64, 7)])}) : S.Value}}:
  {{==}}
"""
    (case / "Cases.bend").write_text(source)
    subprocess.run(["bend", "Cases.bend", "--verdict"], cwd=case, check=True)
    print(f"Checked {len(values)} signed LEB encodings, range flags and wrapped i32 constants")


def mutations(work, folder):
    # Change the expression and its proof hint together. The original byte
    # law must still catch the different immediate at the affected call.
    cases = [
        (("Capture", "WriterTrace"), "G.Boundary{False{}, 52n}", "G.Boundary{False{}, 51n}", "narrow_step29"),
        (("Requires",), "G.Integer{9n}", "G.Integer{10n}", "checked_narrow_step29"),
    ]
    for names, old, new, goal in cases:
        target = work / goal
        target.mkdir()
        for path in folder.glob("*.bend"):
            shutil.copyfile(path, target / path.name)
        for name in names:
            path = target / (name + ".bend")
            original = path.read_text()
            assert original.count(old) == 1
            path.write_text(original.replace(old, new))
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=target,
                                capture_output=True, text=True)
        if not result.returncode or f"Location: {goal}" not in result.stdout + result.stderr:
            raise AssertionError((result.stdout + result.stderr)[-600:])
    print("The 67-call writer rejected a changed mantissa mask and a stronger nested precondition")


if __name__ == "__main__":
    # Use the module.json from the fixed writer plan or a compiler batch.
    module = Path(sys.argv[1]).resolve()
    root, = (r["root"] for r in json.loads(module.read_text())["functions"]
             if r["function"] == "cg_float_wrap_body")
    with tempfile.TemporaryDirectory() as work:
        check_constants(Path(work))
        mutations(Path(work), module.parent / f"function-{root}")
