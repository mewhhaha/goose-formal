"""Audit opt_fold_binary in the pinned compiler against an exact quotient and Wasm."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
import json
from pathlib import Path
from random import Random
import shutil
import struct
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import float_fold as fold, frontend
from trusted.layout import layout

SIGN = 1 << 63
INF = 0x7ff0000000000000
NAN = INF + 1
LIMIT = 0x7fe1ccf385ebc8a0


def value(bits):
    exponent, low = divmod(bits, 1 << 52)
    if exponent == 2047:
        return None  # infinity or NaN
    sig = low + ((1 << 52) if exponent else 0)
    return sig * Fraction(2)**(max(exponent, 1)-1075)


def rounded(x, narrow=False):
    """Round a nonnegative rational once and return the promoted magnitude bits."""
    if not x:
        return 0
    low, high, width = (-126, 127, 23) if narrow else (-1022, 1023, 52)
    exponent = x.numerator.bit_length() - x.denominator.bit_length()
    exponent -= x < Fraction(2)**exponent
    if exponent > high:
        return INF
    unit = max(low, exponent) - width
    scaled = x / Fraction(2)**unit
    q, remainder = divmod(scaled.numerator, scaled.denominator)
    twice = 2*remainder
    q += twice > scaled.denominator or (twice == scaled.denominator and q % 2)
    if q == 1 << (width+1) and exponent == high:
        return INF
    if not q:
        return 0
    # Re-encode the selected grid point as an exact binary64 value.
    top = q.bit_length()-1
    if top + unit < -1022:
        return q
    return ((top+unit+1022) << 52) + (q << (52-top))


def raw32(m):
    # m is already a finite promoted single, so this conversion is exact.
    x = struct.unpack(">I", struct.pack(">f", struct.unpack(">d", m.to_bytes(8, "big"))[0]))[0]
    e, f = divmod(x, 1 << 23)
    return max(1, e), f + ((1 << 23) if e else 0)


def grid(a, b, exact, wide, direct, stats):
    # Work in integer units of the actual binary32 spacing. Select
    # the lower rank using integer division, including the end bins.
    ea, u = raw32(a)
    eb, v = raw32(b)
    e = exact.numerator.bit_length() - exact.denominator.bit_length()
    e -= exact < Fraction(2)**e
    et = max(1, min(254, e + 127))
    rank = min((1 << 24)-1, exact // Fraction(2)**(et-150))
    n = u << max(0, ea + 150 - eb - et)
    d = v << max(0, eb + et - ea - 150)
    assert Fraction(n, d) * Fraction(2)**(et-150) == exact
    mid = (2*rank+1)*d
    ey, y = divmod(wide, 1 << 52)
    y += (1 << 52) if ey else 0
    extra = et + 898 - max(ey, 1)
    if extra < 0:
        assert rank == 2**24-1 and et == 254
        assert n >= (rank+1)*d and value(wide) >= 2**128
        assert direct == INF
        stats["far overflow"] += 1
        return
    k = 1 << (26+extra)
    x, z = 2*n*k, y*d
    assert 2*abs(x-z) <= d
    assert d <= k or 4*n <= d
    if 2*n == mid:
        assert x == z
        stats["tie odd" if rank % 2 else "tie even"] += 1
    else:
        assert abs(x-z) < abs(x-mid*k)
        assert (z < mid*k) == (x < mid*k)
        if abs(2*n-mid) == 1 and d > 2**23:
            stats["near below" if 2*n < mid else "near above"] += 1
    assert rounded(value(wide), True) == direct
    if d > 1 << 26:
        # Even with just the minimum precision, the small-value bound
        # would keep the quotient strictly below the first midpoint.
        assert 4*n <= d and 2*n*(1 << 26)+d <= mid*(1 << 26)
        stats["large denominator"] += 1
    if not direct:
        stats["zero"] += 1
    elif direct == INF:
        stats["overflow"] += 1
    elif direct < bits(2.0**-126):
        stats["subnormal"] += 1
    stats["fine grid"] += 1


def reference(t, a, b, stats):
    sign = (a ^ b) & SIGN
    a, b = a % SIGN, b % SIGN
    if t == 10:
        a, b = [m if m >= INF else rounded(value(m), True) for m in (a, b)]
    if not b or a >= INF or b > INF:
        return None
    if b == INF:
        return str(sign)
    exact = value(a) / value(b)
    wide = rounded(exact)
    if wide >= LIMIT:
        return None
    # Use one rounding of the exact rational, even for the binary32 result.
    direct = rounded(exact, t == 10)
    if t == 10:
        grid(a, b, exact, wide, direct, stats)
    return str(sign | direct)


def bits(x):
    return int.from_bytes(struct.pack(">d", x), "big")


def cases(stats):
    rng = Random(773)
    limits = [0, SIGN, 1, (1 << 52)-1, 1 << 52, bits(1), bits(-1), bits(2), bits(3), bits(-3),
              bits(2.0**-150), bits(2.0**-149), bits(3 * 2.0**-149), bits(2.0**-126),
              bits(1+2.0**-24), bits(1-2.0**-25), bits(2.0**128-2.0**104), bits(2.0**128),
              LIMIT-1, LIMIT, LIMIT+1, SIGN+LIMIT, INF-1, INF, SIGN+INF, NAN, NAN+(1 << 51)]
    for t in (10, 11):
        pairs = [(a, b) for a in limits for b in limits]
        for _ in range(1200):
            pairs.append((rng.getrandbits(64), rng.getrandbits(64)))
        if t == 10:
            def single():
                return bits(struct.unpack(">f", rng.randbytes(4))[0])
            pairs.extend((single(), single()) for _ in range(2000))
            # Every possible normal exponent, both sides of an input rounding
            # midpoint and exact ties to even and odd subnormal significands.
            for e in range(-126, 128):
                tie = bits((1 + 2.0**-24)*2.0**e)
                pairs.extend((tie + d, bits(3)) for d in (-1, 0, 1))
            for n in range(1, 257, 2):
                pairs.extend((bits(n*2.0**-149) | sign, bits(2)) for sign in (0, SIGN))
            # The cleared numerator is one unit to either side of a
            # midpoint with a denominator near 2**24.
            for u, v in ((10576926, 16777193), (8388608, 16777215)):
                for sign in (0, SIGN):
                    pairs.append((bits(u) | sign, bits(v)))
        for a, b in pairs:
            yield [t, str(a), str(b), reference(t, a, b, stats)]


def changed_wasm(raw, site):
    def edit(at, before, after):
        assert raw[at:at+len(before)] == before and len(before) == len(after)
        changed = raw[:at] + after + raw[at+len(before):]
        subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                       input=changed, check=True)
        try:
            fold.operation(layout(changed), site["indices"])
        except ValueError:
            return
        raise AssertionError(f"changed floating instruction at {at} passed")

    edit(site["division"], b"\xa3", b"\xa2")  # f64.mul
    edit(site["guard"], b"\x62", b"\x61")     # b == 0
    for pos in [*site["operands"], site["output"]]:
        edit(pos, b"\xb6\xbb", b"\x01\x01")   # remove demote / promote
    for limit in (LIMIT, SIGN | LIMIT):
        old = limit.to_bytes(8, "little")
        edit(raw.index(old, site["division"]), old, (limit+1).to_bytes(8, "little"))
    check = raw.index(b"\x61\x45\x0d\x00", site["division"])
    edit(check, b"\x61", b"\x62")  # value != value
    print("Rejected eight type-correct floating instruction edits.")


def changed_ir(goosew, receipt):
    raw = subprocess.check_output([goosew, "--library", "-O2", "--check", "--dump-ir", receipt["source"]])
    assert sha256(raw).hexdigest() == receipt["ir_sha256"]
    ir = json.loads(raw)
    del raw
    tree = Path(receipt["tree"])
    files, deps = {}, {}
    owners = {ir["tokens"][n["token"]]["source"] for n in ir["nodes"] if n["kind"] == 5}
    for i, name in enumerate(ir["sources"]):
        path = Path(name)
        if path.is_relative_to(tree):
            files[i] = path.read_bytes()
        elif i in owners:
            deps[i] = path.read_bytes()
    a = frontend.Interfaces(ir, tree, files, deps)
    a.check()
    site, roots = receipt["fold"]["site"], receipt["fold"]["roots"]

    def verify():
        assert fold.Site(a, roots).check() == site

    def reject(item, key, wrong):
        old = item[key]
        assert old != wrong
        item[key] = wrong
        try:
            verify()
        except ValueError:
            return
        finally:
            item[key] = old
        raise AssertionError((item, key, wrong))

    verify()
    nodes = a.nodes
    quotient = nodes[site]
    reject(quotient, "integer", 23)  # multiplication
    reject(quotient, "right", quotient["left"])
    reject(quotient, "type_id", 10)
    reject(nodes[quotient["left"]], "symbol", nodes[quotient["right"]]["symbol"])
    branch = [v for v in nodes[site-100:site+50] if v["kind"] == 19 and v["integer"] == 38]
    guard, = [v for v in branch if nodes[v["right"]]["kind"] == 13]
    reject(guard, "integer", 37)
    reject(guard, "left", quotient["left"])
    casts = [v for v in nodes[site-64:site] if v["kind"] == 45 and v["type_id"] == 10]
    assert len(casts) == 2
    for cast in casts:
        reject(cast, "flags", cast["flags"] & ~512)
    condition, = [v for v in nodes[site:site+40] if v["kind"] == 19 and v["integer"] == 39]
    reject(condition, "integer", 41)
    reject(nodes[condition["right"]], "integer", 0)
    helper = roots["opt_float_value"]
    cast, = [v for v in nodes[helper:helper+25] if v["kind"] == 45 and v["type_id"] == 10]
    reject(cast, "type_id", 11)
    idx, start, end = a.bodies[roots[fold.FOLD]]
    src = a.sources[idx]
    for word, wrong in (("/", "*"), ("!=", "=="), ("<", "<="), ("as", "is")):
        pos = max(i for i in range(start, end) if src.tokens[i][1] == word)
        reject(src.tokens, pos, (src.tokens[pos][0], wrong))
    print("Rejected changed IR division, operands, guards, rounding and four source edits.")


def changed_rules(folder):
    # Work in a copy so a failed run cannot alter a replayable receipt.
    with tempfile.TemporaryDirectory() as work:
        for path in folder.glob("*.bend"):
            shutil.copyfile(path, Path(work) / path.name)
        for file, old, new, goal in (
            ("FloatQuotient", "Nat.mul(y,denominator(", "Nat.mul(1n+y,denominator(", "decision"),
            ("GridBounds", "case 0n: fraction", "case 0n: Nat.add(Z.weight(width),fraction)", "magnitude"),
            ("FloatFold", "Bool.not(zero),Bool.and(ordered(q)", "zero,Bool.and(ordered(q)", "gate"),
        ):
            src = Path(work) / f"{file}.bend"
            valid = src.read_text()
            assert valid.count(old) == 1
            src.write_text(valid.replace(old, new))
            check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=work, text=True, capture_output=True)
            out = check.stdout + check.stderr
            assert check.returncode and f"Location: {goal}" in out, out[-600:]
            src.write_text(valid)
    print("Bend rejected a changed quotient unit, subnormal significand and zero guard.")


if __name__ == "__main__":
    receipt = json.loads(Path(sys.argv[1]).read_bytes())
    binary = Path(sys.argv[2])
    raw = binary.read_bytes()
    assert sha256(raw).hexdigest() == receipt["wasm_sha256"]
    assert not receipt["other"] and len(receipt["sites"]) == 147
    site = receipt["fold"]
    assert site["inline"] == (receipt["optimization"] == 2)
    assert ["float", "grid"] in receipt["shapes"]
    stats = Counter()
    subprocess.run(["node", ROOT / "tests/float_fold.mjs", binary, str(site["index"])],
                   input=json.dumps(list(cases(stats))).encode(), check=True)
    assert all(stats[k] for k in ("far overflow", "near above", "near below", "tie even", "tie odd",
                                  "large denominator", "zero", "subnormal", "overflow")), stats
    print(dict(stats))
    changed_wasm(raw, site)
    if site["inline"]:
        changed_rules(Path(sys.argv[1]).parent)
        changed_ir(sys.argv[3], receipt)
