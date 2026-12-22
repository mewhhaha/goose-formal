"""Opt-in guard and effect checks for opt_add_nonneg. No caller proof is produced."""
import argparse
from pathlib import Path
import subprocess

from prefix_frames import HERE, manifest, sources
from trusted import capture, kernel, layout, modulecheck
from trusted.specializations import checked_json


def receiver(ir, idx, record):
    nodes = ir["nodes"]
    select = capture.Selector(ir)
    add = select.select("opt_add_nonneg", None, idx)
    has = select.select("opt_has_nonneg", None, idx)
    assert (add["id"], has["id"]) == (441001, 440933)
    bs, sym = capture.chain(nodes, add["first"])
    projected = record["signature"]["projected"]
    assert bs["type_id"] == projected["id"] and projected["bytes"] == 272
    assert [(f["name"], f["ordinal"], f["offset"]) for f in projected["observed"]] == [
        ("nonneg", 1, 4), ("nlen", 14, 60)]
    guard, put = capture.chain(nodes, nodes[add["right"]]["first"])
    ret, = capture.chain(nodes, nodes[guard["right"]]["first"])
    assert guard["kind"] == 27 and guard["third"] == -1 and ret["kind"] == 33 and ret["first"] == -1
    test = nodes[guard["left"]]
    bounds, scan = nodes[test["left"]], nodes[test["right"]]
    sign, cap = nodes[bounds["left"]], nodes[bounds["right"]]
    assert [n["integer"] for n in (test, bounds, sign, cap)] == [53, 53, 39, 42]  # ||, ||, <, >=
    assert [nodes[n["right"]]["integer"] for n in (sign, cap)] == [0, 32]
    assert scan["kind"] == put["kind"] == 20 and scan["symbol"] == has["symbol"]
    owner, query = capture.chain(nodes, scan["first"])
    arr, ref, value = capture.chain(nodes, put["first"])
    assert ref["kind"] == 18 and ref["integer"] == 49  # borrow the counter
    count = nodes[ref["left"]]
    assert owner["symbol"] == bs["symbol"]
    assert nodes[sign["left"]]["symbol"] == query["symbol"] == value["symbol"] == sym["symbol"]
    for field, ordinal, offset in [(nodes[cap["left"]], 14, 60), (count, 14, 60), (arr, 1, 4)]:
        assert field["symbol"] == projected["fields"][ordinal]
        deref = nodes[field["left"]]
        assert field["kind"] == 21 and nodes[field["symbol"]]["integer"] == offset
        assert deref["kind"] == 18 and deref["integer"] == 23
        assert nodes[deref["left"]]["symbol"] == bs["symbol"]
    helper = nodes[ir["symbols"][put["symbol"]]["node"]]
    assert (helper["id"], helper["origin"]) == (822738, 440968)
    assert [x["type_id"] for x in capture.chain(nodes, helper["first"])] == [400, 541, 5]
    assert (arr["type_id"], ref["type_id"], value["type_id"]) == (400, 541, 5)


def guard_prefix(binary):
    add, sig, _ = binary.body(1774)
    has, ret, _ = binary.body(1773)
    assert sig == (b"\x7f\x7e", b"") and ret == (sig[0], b"\x7f")
    code = add.data[add.i:]
    search = has.data[has.i:]
    # Same incoming local 0 and same resolver as the independently replayed
    # search. Check the entire prefix to exclude any intervening operation.
    assert code[:13] == bytes.fromhex("0240 0240 0240 2001 4200 53 0d00")  # sym < 0
    assert code[13:37] == search[6:30]  # load bs.nlen
    assert code[37:42] == bytes.fromhex("4220 59 0d00")  # nlen >= 32
    assert code[42:56] == bytes.fromhex("2000 2001 10ed0d 45 0d01 0b 0c01 0b")  # !has(bs,sym)
    assert code[56:80] == search[48:72]  # load bs.nonneg on a miss
    assert code[80:82] == bytes.fromhex("2102")
    assert code[82:98] == code[13:29]  # same bs.nlen address for opt_vec_put
    assert code[98:104] == bytes.fromhex("2103 2001 2108")


def check(path, checkout, expected):
    archive, original = manifest(path, expected)
    files = sources(archive, checkout)
    ir_path = str(Path(archive["tree"]) / "optimizer.goose")
    idx = list(archive["sources_sha256"]).index(ir_path)
    assert kernel.digest(files[idx]) == "95ec69677c76042e19f9a74aae0991ed4a87e3750354fc5009de47112e60c446"
    folder = path.parent
    ir = checked_json(folder / "Checked.json", archive["ir_sha256"])
    assert ir["pointer_bytes"] == 4 and ir["sources"] == list(archive["sources_sha256"])
    data = (folder / "Module.wasm").read_bytes()
    assert kernel.digest(data) == archive["wasm_sha256"]
    binary = layout.layout(data)
    stats = checked_json(folder / "Stats.json", archive["stats_sha256"])
    indices = layout.checked_indices(ir, binary, stats)
    assert (indices[441001], indices[440933]) == (1774, 1773)
    # Reuse the search member only. Its receipt does not cover the caller.
    member, = (m for m in archive["functions"] if m["root"] == 440933)
    receipt = modulecheck.member(folder, 440933)
    record = checked_json(receipt, member["receipt_sha256"])
    assert record["function"] == "opt_has_nonneg"
    receiver(ir, idx, record)
    book = receipt.with_name("Proof.bendtt").read_bytes()
    assert kernel.digest(book) == record["artifacts_sha256"]["Proof.bendtt"]
    target = record["wasm"]
    assert target["empty_channels"] and binary.body(1773)[2].items() <= target.items()
    terms = book.decode()
    kernel.audit_encoding(terms, data, target)
    kernel.audit_links(terms, data, target)
    guard_prefix(binary)
    assert path.read_bytes() == original
    subprocess.run(["node", HERE / "nonneg_guard.mjs"], input=data, check=True)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--expect-manifest", required=True)
    args = parser.parse_args()
    check(args.module.resolve(), args.checkout, args.expect_manifest)
