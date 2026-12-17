"""Check literal reads, returned byte views and expanded parser defaults."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import capture, layout, syntax
from integer_slices import reject_code


LABELS = {"check_const_what": 2, "check_const_kind_name": 4, "cg_host_name": 18,
          "cc_physical_load_name": 2}
NAMES = ("parse_coro", "parse_from", "parse_linear_qual", "parse_checkfree", "parse_inline", *LABELS)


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


def packed_view(address, length):
    """Encode the positive i64.const for a literal slice."""
    value = (length << 32) | address
    data = bytearray([0x42])
    while value >= 64:
        data.append(128 | (value & 127))
        value >>= 7
    data.append(value)
    return data.hex()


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
    assert len(target["static_views"]) == LABELS.get(name, 2 if name == "parse_inline" else 1)
    for view in target["static_views"]:
        changed = change_byte(module, view["address"] + len(view["bytes"]) - 1)
        try:
            layout.audit_layout(changed, target, evidence["functions"])
        except ValueError as exc:
            assert "saved byte view differs" in str(exc), exc
        else:
            raise AssertionError("accepted a different literal in the module")
    if name in LABELS:
        assert "exact_text" in receipt["claims"]
        print(f"{name} rejected {LABELS[name]} changed literals")
        if name == "cc_physical_load_name":
            images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
            reject_code(directory, receipt, [
                ("420751", "420551"),  # wrong storage kind
                ("420051", "420052"),  # nonzero length storage
                (packed_view(images[b"g_packed_load_"], 14), packed_view(images[b"g_load_"], 7)),
            ], "Target.execution")
        if name == "cg_host_name":
            # Redirect "write" to an existing, equally long literal.
            images = {bytes(v["bytes"]): v["address"] for v in target["static_views"]}
            wrong = (packed_view(images[b"write"], 5), packed_view(images[b"abort"], 5))
            reject_code(directory, receipt, [wrong], "execution")
        return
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
        # Keep the address and the initialized four bytes, request five.
        view = target["static_views"][0]
        assert len(view["bytes"]) == 4
        address = view["address"]
        wrong = (packed_view(address, 4), packed_view(address, 5))
        reject_code(directory, receipt, [wrong], "Target.execution")


if __name__ == "__main__":
    module = Path(sys.argv[1])
    members = {r["function"]: r["root"] for r in json.loads(module.read_bytes())["functions"]}
    for name in NAMES:
        check(module.parent / f"function-{members[name]}")
