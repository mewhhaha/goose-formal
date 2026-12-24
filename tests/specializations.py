"""Exercise specialization proofs on a fully replayed compiler archive."""

import json
from pathlib import Path
import sys
import tempfile
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))

from tools.coverage_queue import load_build
from tools.specializations import inspect_calls
from trusted import modulecheck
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


def group(module, archive):
    names = {"same_bytes", "token_is", "source_shader_stage", "cc_parallel_range_name"}
    members = [r for r in archive["functions"] if r["function"] in names]
    with patch("trusted.syntax.collect", side_effect=AssertionError("used checkout during transfer")):
        lines = modulecheck.group_obligations(module.parent, members, transfer=archive)
        expected = 2 + sum(f["function"] in ("source_shader_stage", "cc_parallel_range_name")
                           for f in members)
        assert any(f"Matched {expected} generated" in line for line in lines), lines
    try:
        missing = [m for m in members if m["function"] != "same_bytes"]
        modulecheck.group_obligations(module.parent, missing, transfer=archive)
    except ValueError as exc:
        assert "has no member proof" in str(exc), exc
    else:
        raise AssertionError("transferred a proof outside the group")


def check(report, module):
    build = load_build(report, module)
    archive, ir, binary, indices = build
    links = inspect_calls(report, module, *build)
    if any(f["function"] == "cg_ws_pack_hflags" for f in archive["functions"]):
        leaf, = (r for r in links if r["function"] == "min")
        minimum(leaf, module, *build)
        links.remove(leaf)
    writes = any(f["function"] == "wb_f64" for f in archive["functions"])
    assert sorted(r["function"] for r in links) == ["same_bytes"] * 2 + ["wb_raw"] * writes
    print(json.dumps(links))
    raw = (module.parent / "Module.wasm").read_bytes()
    members = {r["root"]: r for r in archive["functions"]}
    group(module, archive)
    for link in links:
        root = link["root"]
        origin = ir["nodes"][root]["origin"]
        conditional = {**members, origin: {**members[origin], "requires": ["<", "x", 1]}}
        try:
            compare_variant(ir, binary, indices, archive, conditional, module.parent, root)
        except ValueError as exc:
            assert "unconditional origin" in str(exc), exc
        else:
            raise AssertionError("transferred a conditional origin proof")
        try:
            ir["nodes"][root]["origin"] = next(i for i, member in members.items()
                                               if member["function"] == "token_is")
            compare_variant(ir, binary, indices, archive, members, module.parent, root)
        except ValueError as exc:
            assert "unconditional origin" in str(exc) or "specialization declaration" in str(exc), exc
        else:
            raise AssertionError("accepted a different declaration")
        finally:
            ir["nodes"][root]["origin"] = origin
        # Reverse the length equality, or copy as many bytes as the address
        # says. Both keep the function type, instruction sizes, declaration
        # and source location.
        _, _, meta = binary.body(link["wasm_index"])
        start, end = meta["instruction_offset"], meta["end_offset"]
        pattern, at, wrong = {"same_bytes": ("422088510d00", 3, 0x52), "wb_raw": ("2003fc0a0000", 1, 0x02)}[link["function"]]
        pattern = bytes.fromhex(pattern)
        assert raw.count(pattern, start, end) == 1
        edited = bytearray(raw)
        edited[raw.index(pattern, start, end) + at] = wrong
        try:
            compare_variant(ir, layout(bytes(edited)), indices, archive, members, module.parent, link["root"])
        except ValueError as exc:
            assert "specialization Wasm body" in str(exc), exc
        else:
            raise AssertionError("an altered specialization inherited the original proof")
    print(f"{len(links)} changed bodies were rejected")


if __name__ == "__main__":
    check(Path(sys.argv[1]), Path(sys.argv[2]))
