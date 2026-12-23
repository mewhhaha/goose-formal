"""Check the i64 cursor readers against memory and reject changed source and Wasm bodies."""
import json
from pathlib import Path
import subprocess

from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture


NAMES = ("cache_get_u8", "cache_get_u32", "cache_get_i32", "cache_get_u64")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    step, = [n for n in nodes.values() if n["kind"] == 36 and n["integer"] == 26]
    cell = nodes[step["left"]]
    reference = ir["types"][cell["type_id"]]
    # A shared or resized reference is not an exclusive eight-byte cell.
    changes = [
        (step, "integer", 33), (step, "type_id", 5), (nodes[step["right"]], "type_id", 8),
        (cell, "type_id", 5), (reference, "flags", 1), (reference, "size", 8), (reference, "element", 9),
    ]
    if name != "cache_get_u8":
        ors = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 50]
        shifts = [nodes[n["right"]] for n in ors]
        changes += [(nodes[shift["right"]], "integer", 12) for shift in shifts]
        changes += [(shifts[0], "integer", 44), (nodes[shifts[0]["left"]], "flags", 512)]
        # A caller must pass its own cursor, not another word or a cast of it.
        calls = [n for n in nodes.values() if n["kind"] == 20 and ir["symbols"][n["symbol"]]["node"] >= 0]
        for call in calls:
            data = nodes[call["first"]]
            passed = nodes[data["next"]]
            changes += [(passed, "symbol", data["symbol"]), (passed, "coerced_type", 9)]
        assert len(calls) == {"cache_get_u32": 0, "cache_get_i32": 1, "cache_get_u64": 2}[name]
    reject_ir(ir, root, changes)
    if name == "cache_get_u8":
        reject_wasm(folder, receipt, [
            ("cursor increment", "42017c2104", "42027c2104"),
            ("lost cursor update", "42017c2104", "42007c2104"),
            ("cursor field offset", "290300200042", "290308200042"),
            ("wrong stored word", "2004370300", "2003370300"),
        ])
    elif name == "cache_get_u32":
        reject_wasm(folder, receipt, [
            ("cursor increment", "42047c2106", "42037c2106"),
            ("second byte offset", "42017c2207", "42027c2207"),
            ("byte order", "4208a774", "4210a774"),
        ], isolated=True)


def match(folder):
    """Check the literal comparison at a cursor, whose slice ends at a computed word."""
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    window, = [n for n in nodes.values() if n["kind"] == 23]
    end, start = nodes[window["third"]], nodes[window["right"]]
    step, = [n for n in nodes.values() if n["kind"] == 36]
    cell = nodes[step["left"]]
    reference = ir["types"][cell["type_id"]]
    reject_ir(ir, root, [
        (end, "integer", 50), (end, "type_id", 8), (nodes[end["left"]], "type_id", 8),
        (nodes[end["right"]], "type_id", 8), (start, "type_id", 8), (window, "type_id", 541),
        (step, "integer", 33), (step, "type_id", 5), (cell, "type_id", 5),
        (reference, "flags", 1), (reference, "size", 8), (reference, "element", 9),
    ])
    reject_wasm(folder, receipt, [
        ("strict end test", "2000422088570d00", "2000422088530d00"),
        ("window end", "20024220887c2109", "20024220887d2109"),
        ("window start", "2007a72008a76aad", "2007a72009a76aad"),
        ("dropped slice check", "56720440", "56710440"),
        ("length test", "510d0041002104", "520d0041002104"),
    ], goal="entry", isolated=True)
    # The exits run the rest of the function, so one trip covers them too.
    reject_wasm(folder, receipt, [
        ("byte equality", "460d0041002104", "470d0041002104"),
        ("skipped byte", "200942017c2109", "200942027c2109"),
        ("other byte index", "2008a72007a76a", "2008a7200aa76a"),
        ("cursor moved back", "20024220887c2107", "20024220887d2107"),
        ("reported mismatch", "20040d0041002103", "20040d0041012103"),
        ("lost result", "410121030c000b20030b", "410021030c000b20030b"),
    ], goal="step", isolated=True)


PROGRAMS = """fn small(pos: i64&, x: i16) -> i16 { pos = 1; return x; }
fn leaf(pos: i64&, x: i32) -> i32 { pos = 1; return x; }
fn exact(pos: i64&, x: i32) -> i32 { return leaf(pos, x); }
fn read(pos: i64&) -> i64 { return pos; }
fn from_small(pos: i64&, x: i16) -> i64 { return small(pos, x); }
fn from_leaf(pos: i64&, x: i32) -> i64 { return leaf(pos, x); }
"""


def tail_calls(goosew, work):
    """A tail call returns its callee's pair, so it cannot also widen the result."""
    path = work / "cursor_calls.goose"
    path.write_text(PROGRAMS)
    result = subprocess.run([goosew, "--library", "--check", "--dump-ir", path], check=True, capture_output=True)
    ir = json.loads(result.stdout)
    for name in ("small", "leaf", "exact", "read"):
        capture.capture(ir, name)
    for name in ("from_small", "from_leaf"):
        # Call the trusted capture itself. The native extractor also rejects these.
        try:
            capture.capture(ir, name)
        except ValueError as error:
            if "wrong return types" not in str(error):
                raise
        else:
            raise AssertionError(f"accepted a widened cursor call in {name}")
    print("Cursor calls passed as tails and widened results were rejected")
