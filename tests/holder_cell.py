"""Opt-in single-root verification and full replay for both -O2 memory profiles."""
import json
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(ROOT))
from recursive_wasm import reject
from tools.ci_compiler import GOOSE, cli, modulecheck
from trusted import capture, kernel, layout, syntax

PIN = "2ac92981326333b71a1e6b3c911c69171c149cca"
NAME, ROOT_ID, INDEX = "life_is_holder_cell", 243098, 1155
BODY = "dc55f6f4fc88a82dd9abd6e00d25ca34b7b2a47a9d86c028d799063143336993"
RESOLVER = "559adee83d43705d672b8dfd71a99cbb10b75bd4a0df5aa5ebefe36464573e6e"
PROFILES = (
    (None, "a988dda4a74e39ffaa13650d9797d09d93a3e5e07f955a4fba3d4cee7f698e74"),
    (32768, "573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7"),
)


def controls(cap, record, path):
    raw = (path.parent / "Module.wasm").read_bytes()
    book = (path.parent / "Proof.bendtt").read_text()
    meta = record["wasm"]
    start, end = meta["instruction_offset"], meta["end_offset"]
    instructions = raw[start:end]
    files = syntax.collect(cap.checked_rows, list(record["sources_sha256"]))
    rows = cap.checked_rows
    ir = {k: {n["id"]: n for n in rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    syntax.check_syntax(cap.evidence, rows, files, meta)
    kernel.audit_tree(book, cap.modules()["Capture.bend"], cap.evidence["functions"])
    kernel.audit_encoding(book, raw, meta)
    edits = []
    # Change each literal in isolation. A consistent token and IR edit
    # must still disagree with the original source and checked book.
    for node, old, new, op in ((243110, 6, 5, 0x87), (243131, 63, 31, 0x83)):
        n = ir["nodes"][node]
        t = ir["tokens"][n["token"]]
        assert n["integer"] == old and t["text"] == str(old)
        altered = {**ir, "nodes": {**ir["nodes"], node: {**n, "integer": new}}}
        reject("signed integer differs from its token", capture.capture_root, altered, ROOT_ID)
        altered["tokens"] = {**ir["tokens"], n["token"]: {**t, "text": str(new)}}
        other = capture.capture_root(altered, ROOT_ID)
        reject("differs from source", syntax.check_syntax, other.evidence, other.checked_rows, files, meta)
        reject("captured tree differs from BendTT", kernel.audit_tree, book,
               other.modules()["Capture.bend"], other.evidence["functions"])

        pattern = bytes((0x42, old, op))
        assert instructions.count(pattern) == 1
        at = start + instructions.index(pattern) + 1
        changed = raw[:at] + bytes([new]) + raw[at+1:]
        reject("Wasm instructions differ from the BendTT encoding theorem",
               kernel.audit_encoding, book, changed, meta)
        edits.append((at, old, new))
    print("Rejected both word and mask changes in IR, source correspondence, tree and encoding")
    field, = cap.projected["observed"]
    assert (field["name"], field["ordinal"], field["table"]["stride"]) == ("holder_bits", 87, 8)
    config = dict(index=INDEX, digest=kernel.digest(raw), size=cap.projected["bytes"],
                  offset=field["offset"], edits=edits)
    subprocess.run(["node", HERE / "holder_cell.mjs", path.parent / "Module.wasm"],
                   input=json.dumps(config), text=True, timeout=120, check=True)


def verify(pages, digest):
    src = GOOSE / "selfhost/main.goose"
    directory = ROOT / "examples/bitmap/holder"
    req = cli.Request(NAME, module=src.with_name("checker_lifetimes.goose"),
                      proofs=directory, contracts=directory / "conditions.json")
    ext, = cli.extract_many(src, [req], 2, hosted_pages=pages)
    model, cap, (target, raw), receipt = ext
    assert cap.evidence["root"] == ROOT_ID and len(cap.evidence["functions"]) == 1
    assert target.metadata["function_index"] == INDEX and kernel.digest(raw) == digest
    reader, signature, _ = layout.layout(raw).body(INDEX)
    assert signature == (b"\x7f\x7e", b"\x7f") and kernel.digest(reader.data) == BODY
    assert receipt["flags"] == ["--library", "-O2", *modulecheck.hosted_flags(pages), "--check", "--dump-ir"]
    path, record = cli.verify(*ext, req.proofs, req.contracts)
    assert set(record["claims"]) == {"lookup", "outside"}
    assert record["checks"]["encoded_callees_sha256"] == {"3069": RESOLVER}
    assert record["wasm"]["calls"] == [[3069, 2]] * 7
    controls(cap, record, path)
    cli.replay(path, False, True)
    print("Profile", pages, "receipt", path, kernel.digest(path.read_bytes()))
    print("Wasm", digest, "IR", receipt["ir_sha256"], "book", record["artifacts_sha256"]["Proof.bendtt"])
    return model, receipt["ir_sha256"], record["artifacts_sha256"]["Proof.bendtt"]


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    assert subprocess.check_output(["git", "-C", GOOSE, "rev-parse", "HEAD"], text=True).strip() == PIN
    assert modulecheck.SELFHOST_PAGES == 32768
    ROOT.joinpath("build").mkdir(exist_ok=True)
    ordinary, hosted = [verify(*profile) for profile in PROFILES]
    assert ordinary == hosted
