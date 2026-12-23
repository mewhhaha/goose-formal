"""Compare the bit-level binary32 and binary64 conversions with the hardware."""
import ctypes
from pathlib import Path
from random import Random
import re
import shutil
import struct
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
INF64, INF32 = 2047 << 52, 255 << 23


# Relate the conversions of values to the tests on bits below. Both
# directions refuse a NaN and an operand of the wrong width.
HEADER = "import Base\nimport ./Bits.bend as B\nimport ./Semantics.bend as S\nimport ./FloatCast.bend as F\n" + "".join(f"""
def ordered{n}(+bits: List<&2,Bool>,wide: {{B.width(bits) == {n}n : Nat}}) ->
  {{S.ordered{n}(B.value(bits)) == Bool.not(S.nan_bits({frac}n,{exp}n,bits)) : Bool}}:
  %wide : {{Bool.not(S.nan_bits({frac}n,{exp}n,B.digits(_,B.value(bits)))) == Bool.not(S.nan_bits({frac}n,{exp}n,bits)) : Bool}}
  %Equal.sym(List<&2,Bool>,B.digits(B.width(bits),B.value(bits)),bits,F.reread(bits)) :
    {{Bool.not(S.nan_bits({frac}n,{exp}n,_)) == Bool.not(S.nan_bits({frac}n,{exp}n,bits)) : Bool}}
  {{==}}

def guarded{n}(+x: Nat) ->
  {{S.{convert}(S.f{n}(x)) == S.choose(S.bit(S.ordered{n}(x)),S.f{96-n}(S.{result}(x)),S.Fault{{}}) : S.Value}}:
  {{==}}

def width{n}(+x: Nat) -> {{S.{other}(S.f{n}(x)) == S.Fault{{}} : S.Value}}:
  {{==}}
""" for n, frac, exp, convert, result, other in [
    (64, 52, 11, "demote", "demoted64", "promote"), (32, 23, 8, "promote", "promoted32", "demote")])


def narrow(x):
    value, = struct.unpack("<d", x.to_bytes(8, "little"))
    return int.from_bytes(struct.pack("<I", struct.unpack("<I", ctypes.c_float(value))[0]), "little")


def widen(x):
    value, = struct.unpack("<f", x.to_bytes(4, "little"))
    return int.from_bytes(struct.pack("<d", value), "little")


def inputs():
    """Every rounding case around each exponent where the formula changes."""
    random = Random(228)
    top, last = 1 << 52, 1 << 28
    fractions = [0, 1, top >> 1, (top >> 1) + 1, top - 1, last - 1, last, last + 1, 3*last, top - last - 1, top - last]
    exponents = [0, 1, 871, 872, 873, 874, 875, 895, 896, 897, 898, 1023, 1149, 1150, 1151, 1152, 2046]
    doubles = [e << 52 | f for e in exponents for f in fractions] + [INF64]
    doubles += [random.randint(868, 1155) << 52 | random.getrandbits(52) for _ in range(120)]
    singles = [e << 23 | f for e in (0, 1, 2, 127, 253, 254)
               for f in (0, 1, 2, 3, 5 << 10, 1 << 22, (1 << 22) + 1, (1 << 23) - 1)] + [INF32]
    singles += [random.getrandbits(23) for _ in range(40)]
    singles += [random.randrange(INF32) for _ in range(40)]
    return ([x | random.getrandbits(1) << 63 for x in doubles],
            [x | random.getrandbits(1) << 31 for x in singles])


def bits(n, x):
    return "[" + ",".join("True{}" if x >> i & 1 else "False{}" for i in range(n)) + "]"


def compare(doubles, singles):
    """Return the number of claims and the first one that Bend does not accept."""
    claims = [(f"narrow{i}", "demote_bits", bits(64, x), bits(32, y)) for i, (x, y) in enumerate(doubles)]
    claims += [(f"widen{i}", "promote_bits", bits(32, x), bits(64, y)) for i, (x, y) in enumerate(singles)]
    # An infinity is ordered and any larger magnitude is not.
    for n, inf in (64, INF64), (32, INF32):
        for i, (x, ok) in enumerate([(0, True), (inf - 1, True), (inf, True), (inf + 1, False), (2*inf - 1 | inf, False)]):
            x &= (1 << (n-1)) - 1
            claims += [(f"nan{n}_{i}{s}", f"nan_bits({'52n,11n' if n == 64 else '23n,8n'},", bits(n, x | s << (n-1)), not ok)
                       for s in (0, 1)]
    source = HEADER
    for name, function, given, wanted in claims:
        if isinstance(wanted, bool):
            left, right, kind = f"S.{function}{given})", f"{wanted}{{}}", "Bool"
        else:
            left, right, kind = f"S.{function}({given})", wanted, "List<&2,Bool>"
        source += f"\ndef {name}() -> {{{left} == {right} : {kind}}}:\n  {{==}}\n"
    with tempfile.TemporaryDirectory() as work:
        for path in (ROOT / "src").glob("*.bend"):
            shutil.copy(path, work)
        (Path(work) / "Cases.bend").write_text(source)
        run = subprocess.run(["bend", "Cases.bend", "--check-only"], cwd=work, capture_output=True, text=True)
    output = run.stdout + run.stderr
    if run.returncode == 0:
        assert "ALL PROOFS CHECK" in output, output
        return len(claims), None
    failed = re.search(r"^Location: (\w+)", output, re.M)
    assert failed, output
    return len(claims), failed.group(1)


def check():
    doubles, singles = inputs()
    doubles = [(x, narrow(x)) for x in doubles]
    singles = [(x, widen(x)) for x in singles]
    count, failed = compare(doubles, singles)
    assert failed is None, failed
    # One wrong bit in either direction must be noticed.
    x, y = doubles[5]
    assert compare([(x, y ^ 1)], [])[1] == "narrow0"
    x, y = singles[5]
    assert compare([], [(x, y ^ 1)])[1] == "widen0"
    print("Checked", len(doubles), "narrowings,", len(singles), "widenings against the hardware and",
          count - len(doubles) - len(singles), "NaN cases")


if __name__ == "__main__":
    check()
