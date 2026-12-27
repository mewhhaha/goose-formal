"""One private text passed to a final, separately named error reporter."""
import copy
import json
import tempfile
from pathlib import Path
import runpy
import subprocess

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from trusted import capture, kernel, wasm
from trusted.layout import Reader, layout


def cases():
    """Run these alongside the report controls in open_calls.py."""
    from local_lists import steps

    def get(i):
        return f"Get{{{i}n}}"

    groups = "[1n], W.Groups{1n,0n}, W.Groups{2n,0n}, W.Groups{3n,0n}"
    begin = ["ReadFrame{}", "Tee{3n}", "Small32{24n}", "Add32{}", "WriteFrame{}", "ReadChannels{}", "Set{4n}",
             f"OpenList{{3n,3n,5n,6n,7n,8n,0n,{groups}}}", "ListReady{3n,7n,5n}"]
    add = f"AppendText{{32n,2n,3n,6n,8n,5n,7n,9n,10n,{groups}}}"
    value = [get(3), "Load64{}"]
    length = [get(3), "Load32{4n}"]
    if_nonempty = ("Block", [*length, "Extend32{}", "Eqz64{}", "BrIf{0n}", add])
    send = ["DeadCall{W.Groups{6n,1n}}"]
    close = [get(4), "WriteChannels{}", get(3), "WriteFrame{}"]
    ready = [*begin, add]
    args = [get(0), get(1), *value]
    saved = [*ready, *args, *send]
    bodies = {
        "open_without_append": [*begin, *args, *send, *close],
        "skip_empty": [*begin, if_nonempty, add, *args, *send, *close],
        "append_nonempty": [*ready, if_nonempty, add, *args, *send, *close],
        "send_length": [*ready, add, get(0), *length, "Extend32{}", *value, *send, *close],
        "wrong_header": [*begin, add.replace("2n,3n", "2n,0n"), *args, *send, *close],
        "wrong_frame": ["Small32{48n}" if s == "Small32{24n}" else s for s in saved] + close,
        "stale_view": [*ready, *value, "Set{11n}", add, get(0), get(1), get(11), *send, *close],
        "stale_length": [*ready, *length, "Set{11n}", add, get(0), get(11), "Extend32{}", *value, *send, *close],
        "live_mark": [*ready, "ReadChannels{}", "Set{11n}", add, get(11), "WriteChannels{}", *args, *send, *close],
        "early_release": [*ready, *close[:2], *args, *send, *close],
        "bad_release": [*ready, "ReadChannels{}", "Set{4n}", *args, *send, *close],
        "missing_release": [*saved, *close[2:]],
        "missing_restore": [*saved, *close[:2]],
        "append_after_report": [*saved, add, *close],
        "second_report": [*saved, *args, *send, *close],
        "input_after_report": [*saved, get(0), "Load64{}", "Drop{}", *close],
        "store_beside_append": [*ready, get(3), "Small32{2n}", "Store32{4n}", *args, *send, *close],
    }
    answers = {"open_without_append": (7, "0n,0n,Nil{}"), "send_length": (2, "0n,2n,[65n,65n]"),
               "skip_empty": (7, "0n,1n,[65n]"), "append_nonempty": (7, "0n,3n,[65n,65n,65n]"),
               "live_mark": (7, "0n,2n,[65n,65n]")}
    for label, body in bodies.items():
        result = "S.Fault{}"
        if label in answers:
            token, view = answers[label]
            result = f"S.Good{{S.Pair{{S.Pair{{S.Word{{{token}n}},S.View{{{view}}}}},S.Bit{{True{{}}}}}}}}"
        yield label, f"W.run_text_report({steps(*body)},inputs(9n,7n,[65n],100n,8n),4096n,134n)", result


def sources(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    entry = original.evidence["functions"][0]["local_text"]
    local = nodes[entry["node"]]
    first, middle, last = (nodes[i] for i in entry["appends"])
    recv = nodes[first["first"]]
    arg = nodes[recv["next"]]
    helper = nodes[nodes[middle["first"]]["next"]]
    report = nodes[last["next"]]
    token = nodes[nodes[report["first"]]["next"]]
    msg = nodes[token["next"]]
    ty = ir["types"][local["type_id"]]
    reject_ir(ir, root, [
        (ty, "size", 16), (ty, "element", 5), (ty, "storage", 1), (ty, "count", 1),
        (local, "flags", local["flags"] & ~1), (nodes[local["right"]], "first", arg["id"]),
        (first, "symbol", report["symbol"]), (first, "right", arg["id"]), (arg, "next", msg["id"]),
        (recv, "symbol", arg["symbol"]), (msg, "symbol", arg["symbol"]), (msg, "type_id", arg["type_id"]),
        (helper, "type_id", arg["type_id"]), (last, "next", -1),
    ])
    reject_stale_source(folder, ir, root, original, [(first, "next", last["id"]), (local, "next", middle["id"])], reading="")


def channel(folder, receipt):
    cli = runpy.run_path(str(Path(__file__).resolve().parents[1] / "gooxedo"))
    captured = cli["replay_rows"](folder)
    target = receipt["wasm"]
    main = target["function_index"]
    sig = receipt["signature"]
    tags = {"OpenList", "AppendText"}
    assert target["local_text"] and sig["local_text"] and target["empty_channels"]
    assert "total" in receipt["checks"] and receipt["assumes"] == ["diagnose"]
    kernel.audit_profile(None, target, {main: (tags, set())}, sig)
    for change, ops in (({"local_text": None}, tags), ({"scratch_bytes": 24}, tags), ({}, {"AppendText"})):
        try:
            kernel.audit_profile(None, target | change, {main: (ops, set())}, sig)
        except ValueError as error:
            assert "local text" in str(error)
        else:
            raise AssertionError("accepted wrong local text reservation")
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / "receipt.json"
        path.write_text(json.dumps({**receipt, "format": 7}))
        try:
            cli["audit_archive"](path, True, False)
        except ValueError as error:
            assert "a local text requires a format 8 receipt" in str(error)
        else:
            raise AssertionError("downgraded local text reservation")
    check = cli["audit_growth_scope"]
    check(receipt, captured)
    for key in ("assumptions", "excluded"):
        changed = copy.deepcopy(receipt)
        changed[key].pop(next(i for i, s in enumerate(changed[key]) if "fresh channel" in s) if key == "assumptions" else 0)
        try:
            check(changed, captured)
        except ValueError as error:
            assert f"growth {key}" in str(error)
        else:
            raise AssertionError(f"accepted missing {key}")


def appends(body):
    matches = list(wasm.APPEND_TEXT.finditer(body))
    assert len(matches) == 3
    for hit in matches:
        raw = hit.group()
        r = Reader(raw)
        r.byte()
        assert "W.AppendText{" in wasm.open_list(r, True) and r.i == len(raw)
        # No fallback to a local append with another stride, guard,
        # source of the bytes, cursor update or published length.
        for old, new in [("42017e", "42027e"), ("28021445", "28021045"), ("56720440", "54720440"),
                         ("a7200efc", "a7200ffc"), ("2012360200", "2012360204"), ("200f360204", "200f36020c")]:
            before = bytes.fromhex(old)
            assert raw.count(before) == 1
            r = Reader(raw.replace(before, bytes.fromhex(new)))
            r.byte()
            assert wasm.open_list(r, True) is None
    # A zero-length copy may read at the end of memory, but no farther.
    images = wasm.Static(set(), set(), True, empty_limit=65536)
    assert wasm.instruction(Reader(bytes.fromhex("808004")), 0x42, images) == "EmptyView{0n, 0n, 4n}"
    try:
        wasm.instruction(Reader(bytes.fromhex("818004")), 0x42, images)
    except ValueError as exc:
        assert "empty text source" in str(exc)
    else:
        raise AssertionError("an empty copy from beyond memory")


def conditional_sources(folder):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    fn = original.evidence["functions"][0]
    entry = fn["local_text"]
    first, name, label, param, sep, reason = (nodes[i] for i in entry["appends"])
    branch = nodes[name["next"]]
    block = nodes[branch["right"]]
    test = nodes[branch["left"]]
    helper = nodes[nodes[param["first"]]["next"]]
    arg = nodes[nodes[reason["first"]]["next"]]
    reject_ir(ir, root, [
        (branch, "type_id", 1), (branch, "captures", first["id"]), (branch, "third", block["id"]),
        (branch, "right", label["id"]), (block, "next", reason["id"]), (block, "right", test["id"]),
        (block, "first", branch["id"]), (test, "type_id", 5), (test, "next", first["id"]),
        (label, "symbol", helper["symbol"]), (helper, "type_id", arg["type_id"]),
        (nodes[label["first"]], "symbol", arg["symbol"]), (param, "right", test["id"]),
    ])
    reject_stale_source(folder, ir, root, original, [
        (name, "next", sep["id"]), (block, "first", param["id"]), (label, "next", -1),
    ], reading="")
    # A u8[:] may alias the receiver. Only the six private appends
    # are accounted for. A write in a helper is still forbidden.
    text = original.modules()["Capture.bend"]
    assert "slice_id" in fn and capture.slices_unchanged(fn, text)
    for op in ("Append", "StoreByte", "Update", "Resize"):
        assert not capture.slices_unchanged(fn, text + "\nG." + op + "{")
    assert not capture.slices_unchanged({**fn, "local_text": {**entry, "appends": entry["appends"][:-1]}}, text)
    assert not capture.slices_unchanged({**fn, "integer_slices": {88: 5}}, text)


def conditional(folder, receipt):
    target = receipt["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    body = data[target["instruction_offset"]:target["end_offset"]]
    assert len(list(wasm.APPEND_TEXT.finditer(body))) == 6 and len(target["static_views"]) == 3
    conditional_sources(folder)
    channel(folder, receipt)
    runtime(receipt, data)
    reject_wasm(folder, receipt, [
        ("guard excludes parameter zero", "20024200530d00", "20024200570d00"),
        ("name from function instead of parameter", "2002a74106746a41c0", "2001a74106746a41c0"),
        ("shifted label in static data", "428ec48480c001", "428fc48480c001"),
        ("parameter instead of reason", "20032204422088", "20022204422088"),
    ])


def runtime(receipt, data):
    target = receipt["wasm"]
    _, _, reporter = layout(data).body(target["report"])
    subprocess.run(["node", Path(__file__).with_suffix(".mjs"), str(target["function_index"]),
                    str(reporter["instruction_offset"]), str(reporter["end_offset"]), receipt["function"]], input=data, check=True)


def check(folder, receipt):
    target = receipt["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    appends(data[target["instruction_offset"]:target["end_offset"]])
    sources(folder)
    channel(folder, receipt)
    runtime(receipt, data)
    reject_wasm(folder, receipt, [
        ("suffix instead of prefix", "20022206422088", "20042206422088"),
        ("name token instead of error token", "20002001200b4118", "20002003200b4118"),
        ("report to another procedure", "108601200c2403", "108801200c2403"),
        ("wrong saved channel", "200c24030b200a2403", "200924030b200a2403"),
        ("wrong saved frame", "200924000b", "200a24000b"),
    ])
