"""Check source bindings and both Wasm paths of a signed opcode writer."""
from copy import deepcopy
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import checked_rows, reject_ir, reject_wasm, tell_apart
from trusted import capture


def slice_size(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if record["function"] == "ws_count":
        cases = [
            ("wide lane", "410121042003280214", "410021042003280214"),
            ("shift amount", "412021082007", "411f21082007"),
            ("shift opcode", "4188012103", "4187012103"),
        ]
    else:
        target = record["wasm"]
        code = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]
        call, tail = bytes.fromhex("200010fb0e"), bytes.fromhex("2002240b0c000b0b0b")
        assert code[2:].startswith(call) and code.endswith(tail)
        swapped = code[:2] + code[2 + len(call):-len(tail)] + call + tail
        reject_wasm(folder, record, [("wrap before count", code.hex(), swapped.hex())], goal="linkage")
        cases = [
            ("wrap opcode", "41a7012103", "41a6012103"),
            ("skip narrow wrap", "2d00000d00", "2d00000c00"),
        ]
    reject_wasm(folder, record, cases, goal="execution")


def short_frame(folder, record):
    with tempfile.TemporaryDirectory() as tmp:
        case = Path(tmp) / "short"
        shutil.copytree(folder, case)
        path = case / "receipt.json"
        short = json.loads(path.read_bytes())
        assert record["wasm"]["scratch_bytes"] == short["checks"]["scratch_bytes"] == 56
        short["wasm"]["scratch_bytes"] = short["checks"]["scratch_bytes"] = 48
        path.write_text(json.dumps(short))
        run = subprocess.run([Path(__file__).resolve().parents[1] / "gooxedo",
                              "replay", path, "--kernel-only"], capture_output=True, text=True)
        assert run.returncode and "scratch reservation differs" in run.stderr, run
        print(record["function"], "rejected a 48-byte reservation for two live frames")


def constant(folder, record, ir, root):
    i32 = record["function"] == "wb_i32"
    nodes = ir["nodes"]
    first = nodes[nodes[root]["right"]]
    entry = nodes[first["first"]]
    result = nodes[entry["next"]] if i32 else entry
    branch = nodes[result["first"]]
    bounds = nodes[branch["left"]]
    negative = nodes[nodes[bounds["left"]]["right"]]
    fast = nodes[nodes[branch["right"]]["first"]]
    tag = nodes[nodes[fast["first"]]["next"]]
    low = nodes[nodes[tag["next"]]["left"]]
    with tempfile.TemporaryDirectory() as tmp:
        case = Path(tmp) / "changed"
        shutil.copytree(folder, case)
        capture.replay_rows(case)
        path = case / "CheckedRows.json"
        saved = (folder / "Capture.bend").read_text()
        for node, value in [(nodes[negative["left"]], 65), (tag, 66 if i32 else 65), (nodes[low["right"]], 63)]:
            changed = deepcopy(ir)
            literal = changed["nodes"][node["id"]]
            token = changed["tokens"][literal["token"]]
            literal["integer"] = value
            if node is tag:
                token["text"] = hex(value)
            else:
                # The bound and mask are signed. Capture must reject a
                # changed value while its token still spells the old one.
                try:
                    capture.capture_root(changed, root)
                except ValueError as exc:
                    assert str(exc).startswith("IR capture: signed integer differs from its token"), exc
                else:
                    raise AssertionError("captured a stale signed literal")
                token["text"] = str(value).zfill(len(token["text"]))

            # Matching spellings preserve token widths and reach replay.
            edited = capture.capture_root(changed, root)
            assert edited.modules()["Capture.bend"] != saved
            path.write_text(edited.rows_json())
            try:
                capture.replay_rows(case)
            except ValueError as exc:
                assert str(exc) == "IR capture: Capture.bend differs from checked rows", exc
            else:
                raise AssertionError("replayed changed constant")
    print(record["function"], "rejected changes to the lower bound, opcode and mask")
    if i32:
        cast = nodes[entry["right"]]
        reject_ir(ir, root, [(cast, "flags", cast["flags"] & ~512),
                             (nodes[negative["left"]], "integer", (1 << 31) + 1)])
    short_frame(folder, record)
    cases = [
        ("short opcode", "41c100210a", "41c200210a"),
        ("upper branch", "41c0004e0d00", "41c0004a0d00"),
        ("sign extension", "2004ac10d613", "2004ad10d613"),
        ("long opcode", "41c1002004ac", "41c2002004ac"),
    ] if i32 else [
        ("short opcode", "41c2002109", "41c1002109"),
        ("lower branch", "4240530d00", "4240570d00"),
        ("long opcode", "41c200200110", "41c100200110"),
    ]
    reject_wasm(folder, record, cases, goal="matched", isolated=True)


def address(folder, record):
    short_frame(folder, record)
    if record["function"] == "wa_const":
        cases = [
            ("ignore wide flag", "2d0000450d00", "2d0000450c00"),
            ("narrow opcode", "41c100210c", "41c200210c"),
            ("narrow sign extension", "2006ac10d613", "2006ad10d613"),
            ("wide opcode", "41c200210c", "41c100210c"),
        ]
    else:
        cases = [
            ("invert zero test", "20014200510d00", "20014200520d00"),
            ("subtract instead of add", "42ea0010eb0e", "42eb0010eb0e"),
            ("drop both operands and return", "42ea0010eb0e", "42ea001a1a0f"),
        ]
    reject_wasm(folder, record, cases, goal="matched", isolated=True)


def field_constant(folder, record, ir, root, cap):
    nodes = ir["nodes"]
    test = nodes[nodes[nodes[nodes[root]["right"]]["first"]]["first"]]
    a, b = [nodes[nodes[nodes[test[k]]["first"]]["first"]] for k in ("right", "third")]
    value = nodes[a["next"]]
    assert cap.emission["code"] == 2 and cap.fields[0]["offset"] == 5
    assert a["symbol"] == b["symbol"]
    reject_ir(ir, root, [
        (ir["types"][cap.projected["id"]], "flags", 4),
        (ir["types"][a["type_id"]], "flags", 4),
        (b, "symbol", cap.projected["fields"][0]),
        (nodes[nodes[a["left"]]["left"]], "symbol", value["symbol"]),
    ])
    reject_wasm(folder, record, [
        ("width selector", "200142fe00520d00", "200142fd00520d00"),
        ("test value instead of type", "200142fe00520d00", "200242fe00520d00"),
        ("wide destination", "520d00200041e90210fd1741056a", "520d00200041e90210fd1741096a"),
        ("narrow destination", "0c010b200041e90210fd1741056a", "0c010b200041e90210fd1741046a"),
        ("wrong wide value", "21062002210e230b", "21062001210e230b"),
        ("wrong narrow value", "21042002210e230b", "21042001210e230b"),
    ], goal="matched", isolated=True)


def scale_index(folder, record, ir, root, cap):
    nodes = capture.ReadTable(ir["nodes"])
    statements = list(capture.chain(nodes, nodes[nodes[root]["right"]]["first"]))
    a, b, ret = capture.chain(nodes, nodes[statements[1]["right"]]["first"])
    _, _, final = capture.chain(nodes, nodes[statements[-3]["right"]]["first"])
    dest = nodes[b["first"]]
    assert cap.emission["capacity"] == record["wasm"]["spare_bytes"] == 12
    # Without the second field, or without the early return, this is a valid
    # program that the general rule can read.
    tell_apart(ir, root, cap, [(a, "next", ret["id"]), (b, "next", -1)])
    reject_ir(ir, root, [
        (final, "symbol", a["symbol"]),
        (dest, "symbol", cap.projected["fields"][0]),
        (nodes[nodes[dest["left"]]["left"]], "symbol", nodes[nodes[nodes[root]["first"]]["next"]]["symbol"]),
    ])
    reject_wasm(folder, record, [
        ("fall through at one", "4201520d000c01", "4201520d000c00"),
        ("wrong shift exponent", "00420310ea0e", "00420210ea0e"),
        ("shift above 256", "2001428002520d00", "2001428102520d00"),
        ("different second field", "420810ea0e200041e90210fd1741056a", "420810ea0e200041e90210fd1741096a"),
        ("add instead of multiply", "42ec0010eb0e", "42ea0010eb0e"),
    ], goal="matched", isolated=True)


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    if record["function"] in ("wa_const", "wa_add"):
        return address(folder, record)
    ir, root, cap = checked_rows(folder)
    if record["function"] == "cg_scale_index":
        return scale_index(folder, record, ir, root, cap)
    if record["function"] == "cg_const_integer":
        return field_constant(folder, record, ir, root, cap)
    nodes = ir["nodes"]
    if record["function"] in ("wb_i32", "wb_i64"):
        return constant(folder, record, ir, root)
    block, = cap.writer["scratch_blocks"]
    local = nodes[nodes[block]["first"]]
    init = nodes[local["right"]]
    store = nodes[local["next"]]
    index = nodes[store["left"]]
    pos = nodes[store["next"]]
    call = nodes[pos["next"]]
    borrow = nodes[nodes[call["first"]]["next"]]
    append = nodes[call["next"]]
    part = nodes[nodes[append["first"]]["next"]]
    reject_ir(ir, root, [
        (nodes[init["first"]], "integer", 1),
        (nodes[init["right"]], "integer", 10),
        (nodes[index["right"]], "integer", 1),
        (nodes[pos["right"]], "integer", 0),
        (nodes[borrow["left"]], "symbol", local["symbol"]),
        (borrow, "integer", 23),
        (part, "right", index["right"]),
        (part, "third", pos["right"]),
    ])
    reject_wasm(folder, record, [
        ("lower threshold", "428040530d00", "428140530d00"),
        ("upper threshold", "4280c000590d00", "4281c000590d00"),
        ("fast opcode order", "20093a0000200d", "200a3a0000200d"),
        ("scratch index", "20073a00002005", "20073a00012005"),
        ("cursor initializer", "4201210f2006", "4202210f2006"),
        ("continuation bit", "201042ff008342800184", "201042ff008342810184"),
        ("last cursor increment", "42017c210f", "42027c210f"),
        ("copied length", "200fa72004fc0a", "200fa72005fc0a"),
    ], goal="matched", isolated=True)
