"""Run the three private scans from a Gooxedo compiler or batch archive in Node."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import layout
from trusted.capture import Projection
from trusted.kernel import digest

SCANS = {
    "life_next_live": "live",
    "life_next_holder": "live_holder",
    "life_next_local_holder": "local_holder",
}


def bindings(ir, stats, wasm):
    """Obtain the array header locations from the declaration, never from the loads."""
    binary = layout.layout(wasm)
    indices = layout.checked_indices(ir, binary, stats)
    projection = Projection(ir)
    record, = (n for n in ir["nodes"] if n["kind"] == 5 and projection.record(n)["text"] == "Lifetimes")
    assert record["flags"] & (1 << 43)
    _, fields, _, offsets, size, _ = projection.record_layout(ir["types"][record["type_id"]])
    headers = {}
    for field, offset in zip(fields, offsets, strict=True):
        ty = ir["types"][field["type_id"]]
        if ty["kind"] == 5 and ty["array_kind"] == 3 and ty["element"] == 9:
            assert ty["size"] == 24
            headers[projection.record(field)["text"]] = offset

    scans = []
    for name, prefix in SCANS.items():
        entry, = (f for f in stats["function_names"] if f["name"] == name)
        assert Path(entry["source"]).name == "checker_lifetimes.goose"
        index = indices[entry["id"]]
        _, signature, body = binary.body(index)
        assert signature == (b"\x7f\x7e", b"\x7e")
        scans.append(dict(name=name, index=index, bits=headers[prefix + "_bits"],
                          words=headers[prefix + "_words"], start=body["instruction_offset"],
                          end=body["end_offset"]))
    return dict(size=size, scans=scans, wasm_sha256=digest(wasm))


def check(path):
    folder = path if path.is_dir() else path.parent
    manifest = folder / "module.json"
    archive = json.loads(manifest.read_bytes()) if manifest.exists() else None

    def read(name, key):
        data = (folder / name).read_bytes()
        if archive is not None:
            assert archive["optimization"] == 2 and digest(data) == archive[key], name
        return data

    config = bindings(json.loads(read("Checked.json", "ir_sha256")),
                      json.loads(read("Stats.json", "stats_sha256")), read("Module.wasm", "wasm_sha256"))
    # Bound the test runner if a regressed back edge stops advancing.
    subprocess.run(["node", Path(__file__).with_name("bitmap.mjs"), folder / "Module.wasm"],
                   input=json.dumps(config), text=True, check=True, timeout=90)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
