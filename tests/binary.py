"""Damage real modules and compare the module checker with Node."""

from collections import Counter
from pathlib import Path
import random
import struct
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from trusted import binary
from trusted.layout import layout


# Node reads all cases in one process, each behind its length.
NODE = """const all = require('node:fs').readFileSync(0); let out = '';
for (let i = 0; i < all.length;) {
  const n = all.readUInt32LE(i); i += 4;
  out += Number(WebAssembly.validate(all.subarray(i, i + n))); i += n;
}
process.stdout.write(out);"""


def node(cases):
    data = b"".join(struct.pack("<I", len(case)) + case for case in cases)
    verdicts = subprocess.run(["node", "-e", NODE], input=data, capture_output=True, check=True).stdout.decode()
    assert len(verdicts) == len(cases)
    return [v == "1" for v in verdicts]


def problem(data):
    """Check a whole module. The proofs only type the bodies they use."""
    try:
        module = binary.read(data)
        for rank in range(len(module.bodies)):
            binary.validate(module, rank + len(module.imports))
    except ValueError as error:
        return str(error)
    return None


def damage(data, module, choose):
    """Change a few bytes of one function body or of the sections before the code."""
    out = bytearray(data)
    body = choose.choice(module.bodies)
    low, high = (body.start, body.end) if choose.random() < 0.8 else (8, module.bodies[0].start)
    for _ in range(choose.choice((1, 1, 2, 3))):
        at = choose.randrange(low, high)
        kind = choose.random()
        if kind < 0.4:
            out[at] = choose.randrange(256)
        elif kind < 0.7:
            out[at] = out[at] + choose.choice((-1, 1, 2, 16)) & 255
        else:
            out[at] = out[choose.randrange(low, high)]
    return bytes(out)


def check(work, compiler):
    refused = Counter()
    totals = Counter()
    for level in (0, 2):
        path = Path(tempfile.mkdtemp(dir=work)) / "Module.wasm"
        subprocess.run([compiler, "--library", f"-O{level}", HERE / "linkage.goose", "-o", path],
                       check=True, stdout=subprocess.DEVNULL)
        data = path.read_bytes()
        assert problem(data) is None
        module = binary.read(data)
        choose = random.Random(level)
        cases = [damage(data, module, choose) for _ in range(800)]
        for case, valid in zip(cases, node(cases), strict=True):
            error = problem(case)
            totals[valid] += 1
            if error is None:
                assert valid, f"accepted a module that Node rejects at -O{level}"
                layout(case)
            elif valid:
                # Newer instructions and padded integers are refused on purpose.
                refused[error] += 1
    assert totals[True] > 100 and totals[False] > 1000, totals
    assert sum(refused.values()) < totals[True] / 20, refused

    # Both readers must refuse what Node refuses here.
    parsed = binary.read(data)
    section = data.index(b"\x0a", parsed.bodies[0].start - 12)
    for label, broken in (("a missing end", data[:parsed.bodies[0].end - 1] + b"\x01" + data[parsed.bodies[0].end:]),
                          ("trailing bytes", data + b"\x00"),
                          ("a second code section", data + data[section:])):
        assert node([broken]) == [False], label
        try:
            layout(broken)
        except ValueError:
            continue
        raise AssertionError(f"accepted {label}")
    # Any disagreement between the readers must stop a proof.
    first = layout(data)
    for change in ("signatures", "exports", "bodies", "imported", "code", "globals"):
        # The cached layout is shared and nothing else changes one.
        wrong = layout.__wrapped__(data)
        value = getattr(wrong, change)
        if change == "signatures":
            value[0] = value[0][1], value[0][0] + b"\x7f"
        elif change == "exports":
            value.pop(next(iter(value)))
        elif change == "bodies":
            base, offset, length = value[1]
            value[1] = base, offset, length - 1
        else:
            setattr(wrong, change, value + 1 if change == "imported" else bytes(len(value)))
        try:
            binary.compare(parsed, wrong)
        except ValueError as error:
            assert "readers disagree" in str(error)
        else:
            raise AssertionError(f"readers may disagree on {change}")
    binary.compare(parsed, first)
    # Asking for a body types it. Here an operand of drop has gone missing.
    body = parsed.bodies[0]
    wrong = layout(data[:body.code] + b"\x1a" + data[body.code + 1:])
    wrong.body(wrong.imported + 1)
    try:
        wrong.body(wrong.imported)
    except ValueError as error:
        assert "missing operand" in str(error), error
    else:
        raise AssertionError("handed out an ill-typed body")
    print(f"Node and the module checker agree on {sum(totals.values())} damaged modules, "
          f"{totals[True]} of them valid. {sum(refused.values())} valid ones use features outside the profile")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), sys.argv[1])
