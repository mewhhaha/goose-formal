"""Exercise the same_bytes link on a fully replayed compiler archive."""

import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.coverage_queue import load_build
from tools.specializations import inspect_calls
from trusted.specializations import compare_variant
from trusted.layout import layout


def check(report, module):
    build = load_build(report, module)
    archive, ir, binary, indices = build
    links = inspect_calls(report, module, *build)
    assert len(links) == 2 and all(r["function"] == "same_bytes" for r in links)
    print(json.dumps(links))
    raw = (module.parent / "Module.wasm").read_bytes()
    members = {r["root"]: r for r in archive["functions"]}
    for link in links:
        # Reverse the length equality, preserving the function type,
        # instruction sizes, declaration and source location.
        _, _, meta = binary.body(link["wasm_index"])
        start, end = meta["instruction_offset"], meta["end_offset"]
        pattern = bytes.fromhex("422088510d00")
        assert raw.count(pattern, start, end) == 1
        edited = bytearray(raw)
        edited[raw.index(pattern, start, end) + 3] = 0x52
        try:
            compare_variant(ir, layout(bytes(edited)), indices, archive, members, module.parent, link["root"])
        except ValueError as exc:
            assert "specialization Wasm body" in str(exc), exc
        else:
            raise AssertionError("an altered specialization inherited the original proof")
    print("Both changed length comparisons were rejected")


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
