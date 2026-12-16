"""Check the binding from the call's default and literal to actual module bytes."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, layout, syntax
from integer_slices import reject_code


NAMES = ("parse_coro", "parse_from", "parse_linear_qual", "parse_checkfree", "parse_inline")


def change_byte(module, address):
    sections = layout.Reader(module)
    pos = None
    sections.take(8)
    while sections.i < len(module):
        kind = sections.byte()
        reader = sections.part()
        if kind != 11:
            continue
        for _ in range(reader.u32()):
            mode = reader.u32()
            if mode == 1:
                reader.vector()
                continue
            assert mode == 0 or mode == 2 and reader.u32() == 0
            assert reader.byte() == 0x41
            base = reader.u32()
            assert reader.byte() == 11
            contents = reader.part()
            if base <= address < base + len(contents.data):
                # If two segments overlap, mutate the last initialization.
                pos = contents.base + address - base
    assert pos is not None, "no active segment for the literal"
    changed = bytearray(module)
    changed[pos] ^= 1
    return bytes(changed)


def check(directory):
    receipt = json.loads((directory / "receipt.json").read_bytes())
    name = receipt["function"]
    capture.replay_rows(directory)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", directory], check=True)
    evidence = json.loads((directory / "capture.json").read_bytes())
    rows = json.loads((directory / "CheckedRows.json").read_bytes())
    target = receipt["wasm"]
    module = (directory / "Module.wasm").read_bytes()
    layout.audit_layout(module, target, evidence["functions"])
    assert len(target["static_views"]) == (2 if name == "parse_inline" else 1)
    for view in target["static_views"]:
        changed = change_byte(module, view["address"] + len(view["bytes"]) - 1)
        try:
            layout.audit_layout(changed, target, evidence["functions"])
        except ValueError as exc:
            assert "saved byte view differs" in str(exc), exc
        else:
            raise AssertionError("accepted a different keyword in the module")
    sources = {int(i): text.encode() for i, text in json.loads((directory / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(evidence, rows, sources, target)
    defaults = [n for n in evidence["nodes"] if n["kind"] == 4 and n["right"] >= 0]
    assert len(defaults) == 1
    default = next(n for n in evidence["nodes"] if n["id"] == defaults[0]["right"])
    actual = next(n for n in evidence["nodes"] if n["token"] == default["token"] and n["id"] != default["id"])
    actual["integer"] += 1
    try:
        syntax.check_syntax(evidence, rows, sources, target)
    except ValueError as exc:
        assert "wrong omitted argument" in str(exc), exc
    else:
        raise AssertionError("accepted the wrong lookahead default")
    print(f"{name} rejected a byte change in each literal and a wrong default")
    if name == "parse_coro":
        # The fifth seven-bit payload stores the low three length bits.
        # Keep the address and the initialized four bytes, request five.
        view = target["static_views"][0]
        assert len(view["bytes"]) == 4
        address = view["address"]
        prefix = bytes([0x42, 128 | (address & 127), 128 | ((address >> 7) & 127),
                        128 | (address >> 14), 128]).hex()
        reject_code(directory, receipt, [(prefix + "c000", prefix + "d000")], "Target.execution")


if __name__ == "__main__":
    module = Path(sys.argv[1])
    members = {r["function"]: r["root"] for r in json.loads(module.read_bytes())["functions"]}
    for name in NAMES:
        check(module.parent / f"function-{members[name]}")
