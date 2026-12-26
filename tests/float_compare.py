"""Cross-check binary32 and binary64 comparison results and their proof boundary."""
import json
from pathlib import Path
import shutil
import struct
import subprocess

from changes import checked_rows, elaborate_bodies, quoting, reject_ir, reject_wasm, shaped_model
from trusted import capture
from float_casts import bits

ROOT = Path(__file__).resolve().parents[1]


def pairs(width, frac):
    sign = 1 << (width - 1)
    first = 1 << frac
    infinity = sign - first
    signaling, quiet = infinity + 1, infinity + first // 2
    # Compare zeros with each other and subnormals, both sides of the
    # normal boundary, and infinities with the largest finite numbers.
    for a, b in ((0, 0), (0, sign), (sign, sign), (0, 1), (sign + 1, 0), (2, 1), (sign + 2, sign + 1),
                 (first - 1, first), (sign + first - 1, sign + first), (sign + first, first),
                 (infinity - 1, infinity), (sign + infinity - 1, sign + infinity),
                 (infinity, infinity), (sign + infinity, infinity),
                 (signaling, signaling), (quiet, quiet), (signaling, quiet),
                 (quiet, quiet + 1), (quiet, sign + quiet), (sign + signaling, 0), (quiet, infinity)):
        yield a, b
        if a != b:
            yield b, a


def laws(work):
    """Check all six answers on the bit lists directly, independently of generated Wasm."""
    folder = work / "float-comparisons"
    folder.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copy(path, folder)
    source = Path(__file__).with_suffix(".bend").read_text()
    count = 0
    for width, frac, fmt in ((32, 23, "<f"), (64, 52, "<d")):
        exp = width - frac - 1
        for a, b in pairs(width, frac):
            x, y = [struct.unpack(fmt, word.to_bytes(width // 8, "little"))[0] for word in (a, b)]
            expected = (x == y, x != y, x < y, x > y, x <= y, x >= y)
            values = ",".join(f"S.bit({value}{{}})" for value in expected)
            given = f"{frac}n,{exp}n,{bits(width,a)},{bits(width,b)}"
            source += f"\ndef pair{count}() -> {{answers({given}) == [{values}] : List<&2,S.Value>}}:\n  {{==}}\n"
            count += 1
    (folder / "Comparisons.bend").write_text(source)
    subprocess.run(["bend", "Comparisons.bend", "--verdict"], cwd=folder, check=True)
    print("Checked the magnitude order and", 6 * count, "comparison answers in Bend")


def unsupported(work, goosew):
    """The compiler accepts mixed precision and arithmetic. Both readers must refuse them."""
    source = work / "float-unsupported.goose"
    source.write_text("""fn mixed(a: f32, b: f64) -> bool { return a < b; }
fn reverse(a: f64, b: f32) -> bool { return a == b; }
fn sum(a: f64, b: f64) -> f64 { return a + b; }
""")
    dump = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", source])
    ir = json.loads(dump)
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    assert set(roots) == {"mixed", "reverse", "sum"}
    for name, root in roots.items():
        try:
            capture.capture_root(ir, root)
        except ValueError as exc:
            assert ("unsupported node" if name == "sum" else "equal-width") in str(exc), exc
        else:
            raise AssertionError(f"captured {name}")
        model = shaped_model(dump, name, root)
        assert model.returncode and b"unsupported binary operator" in model.stderr, model
    print("Both readers rejected mixed widths and floating-point addition")


def check_all(work, folders):
    # Every mutated comparison is also an original of the same width.
    # Requote each compiler body before elaborating the group together.
    folders = list(folders)
    sources = []
    for folder in folders:
        record = json.loads((folder / "receipt.json").read_bytes())
        body, quote = quoting(folder, record, record["wasm"])
        source = (folder / "Target.bend").read_text()
        assert source.count(quote(body)) == 1
        sources.append(source)
    assert len(set(sources)) == len(sources) == 12
    case = work / "comparison-bodies"
    shutil.copytree(folders[0], case)
    group = elaborate_bodies(case, sources)
    for folder in folders:
        check(folder, group)


def check(folder, group):
    record = json.loads((folder / "receipt.json").read_bytes())
    op, ty = record["function"].split("_")
    index = ("eq", "ne", "lt", "gt", "le", "ge").index(op)
    other = 11 if ty == "f32" else 10
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    node, = [n for n in nodes.values() if n["kind"] == 19]
    changes = [(node, "integer", 37 + (index ^ 1)), (node, "aux", other),
               (node, "type_id", 5), (node, "symbol", nodes[root]["symbol"])]
    for side in ("left", "right"):
        changes.extend([(nodes[node[side]], "type_id", other), (nodes[node[side]], "coerced_type", other)])
    reject_ir(ir, root, changes)
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), folder], check=True)

    # Replace each opcode by another comparison of the same type.
    start = 0x5b if ty == "f32" else 0x61
    prefix = "20002001"
    code = f"{start + index:02x}"
    replacement = f"{start + (index ^ 1):02x}"
    cases = [("opposite comparison", prefix + code, prefix + replacement)]
    if index >= 2:
        swapped = index + 2 if index < 4 else index - 2
        cases.append(("change strictness", prefix + code, prefix + f"{start + swapped:02x}"))
    reject_wasm(folder, record, cases, "execution", group=group)
