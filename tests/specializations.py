"""Exercise specialization proofs on a fully replayed compiler archive."""

import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.coverage_queue import load_build
from tools.specializations import inspect_calls
from trusted.specializations import check_variant, compare_variant
from trusted.layout import layout


def minimum(link, module, archive, ir, binary, indices):
    root = link["root"]
    saved = module.parent
    assert link["origin"] not in {f["root"] for f in archive["functions"]}
    assert link["type_args"] == [["T", 5]] and link["proof_sha256"]

    def reject(reason, target=binary, folder=saved):
        try:
            check_variant(ir, target, indices, archive, {}, folder, root)
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError(f"accepted specialization after {reason}")

    # Break the checked source binding without changing the generated function.
    template = ir["nodes"][link["origin"]]
    original = template["token"]
    try:
        template["token"] = ir["nodes"][template["first"]]["token"]
        reject("wrong generic declaration")
    finally:
        template["token"] = original

    # Reverse the actual signed comparison. This leaves an equally well
    # typed function, still selected through the ordinary function order.
    _, _, meta = binary.body(link["wasm_index"])
    start, end = meta["instruction_offset"], meta["end_offset"]
    raw = bytearray((saved / "Module.wasm").read_bytes())
    pattern = bytes.fromhex("20012000590d00")
    assert raw.count(pattern, start, end) == 1
    raw[raw.index(pattern, start, end) + 4] = 0x53
    reject("scalar specialization proof failed", layout(bytes(raw)))
    with tempfile.TemporaryDirectory() as work:
        reject("missing or changed scalar specialization", folder=Path(work))
    print("Bend rejected a reversed signed minimum. A wrong template and missing leaf proof failed replay.")


def check(report, module):
    build = load_build(report, module)
    archive, ir, binary, indices = build
    links = inspect_calls(report, module, *build)
    if any(f["function"] == "cg_ws_pack_hflags" for f in archive["functions"]):
        leaf, = (r for r in links if r["function"] == "min")
        minimum(leaf, module, *build)
        links.remove(leaf)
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
