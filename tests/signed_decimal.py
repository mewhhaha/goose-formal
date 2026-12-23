"""Opt-in cc_number output checks on the two pinned optimized compiler modules."""
import argparse
from pathlib import Path
import subprocess

from prefix_frames import HERE, MODULE_SHA, manifest
from trusted import capture, kernel, layout
from trusted.specializations import checked_json

PAGES = "573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7"


def check(archive, page_wasm):
    coverage, _ = manifest(archive / "module.json", None)
    ir = checked_json(archive / "Checked.json", coverage["ir_sha256"])
    stats = checked_json(archive / "Stats.json", coverage["stats_sha256"])
    src = str(Path(coverage["tree"]) / "codegen_c.goose")
    assert coverage["sources_sha256"][src] == "f8a7a059e8112ed027c222c59e4ddfdbefc5713d0a6849939a03d9f2b9d14946"
    module = ir["sources"].index(src)
    root = capture.Selector(ir).select("cc_number", None, module)
    out, value = capture.chain(ir["nodes"], root["first"])
    assert root["id"] == 641126 and (out["type_id"], value["type_id"]) == (379, 5)
    for path, digest in ((archive / "Module.wasm", MODULE_SHA), (page_wasm, PAGES)):
        raw = path.read_bytes()
        assert kernel.digest(raw) == digest
        binary = layout.layout(raw)
        index = layout.checked_indices(ir, binary, stats)[root["id"]]
        reader, sig, entry = binary.body(index)
        assert index == 2581 and sig == (b"\x7f\x7e", b"")
        assert kernel.digest(reader.data) == "9d7df2f27416097cff6d6ea5f30f2f0299efd84aeec32667bb609ef3247a8739"
        print("cc_number", index, digest, flush=True)
        subprocess.run(["node", HERE / "signed_decimal.mjs", str(index), str(entry["instruction_offset"])],
                       input=raw, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive", type=Path)
    parser.add_argument("--page-wasm", required=True, type=Path)
    args = parser.parse_args()
    check(args.archive, args.page_wasm)
