"""Exercise option updates which report an unsupported value to stderr."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import kernel
from trusted.capture import capture_root
from trusted.layout import audit_layout

TESTS = Path(__file__).resolve().parent


def chain(nodes, i):
    while i >= 0:
        yield nodes[i]
        i = nodes[i]["next"]


def ladder(nodes, root):
    """Return each branch in order and the actions for an unknown name."""
    *_, last = chain(nodes, nodes[nodes[root]["right"]]["first"])
    n = nodes[last["first"]] if last["kind"] == 33 else last
    branches = []
    while n["kind"] == 27:
        branches.append(n)
        n = nodes[n["third"]]
    return branches, list(chain(nodes, n["first"]))


def source(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]
    assert body.trace == len(body.evidence["functions"][0]["projected"]["fields"])
    branches, (report, mark) = ladder(nodes, root)
    stores = [nodes[nodes[b["right"]]["first"]] for b in branches]
    message = nodes[report["first"]]
    field, bad = nodes[stores[0]["left"]], nodes[mark["left"]]
    reject_ir(ir, root, [
        (report, "type_id", 5), (report, "first", -1), (nodes[report["left"]], "symbol", field["symbol"]),
        (message, "type_id", 5), (message, "coerced_type", 12), (message, "symbol", field["symbol"]),
        (bad, "type_id", 5), (mark, "type_id", 1),
        # Report twice, or never reach the flag.
        (mark, "kind", 20), (report, "next", report["id"]),
    ])
    # Another field, value, message or order is a legal program, but its
    # captured tree differs from the one in the theorem.
    tree = body.modules()["Capture.bend"]
    value, other = nodes[stores[0]["right"]], nodes[stores[1]["right"]]
    actions = nodes[branches[-1]["third"]]
    literal = nodes[branches[0]["left"]]
    while literal["kind"] != 20:
        literal = nodes[literal["left"]]
    literal = nodes[nodes[literal["first"]]["next"]]
    changes = [
        [(value, "token", other["token"])], [(message, "token", literal["token"])],
        [(literal, "token", message["token"])], [(report, "next", -1)], [(actions, "first", mark["id"])],
        [(actions, "first", mark["id"]), (mark, "next", report["id"]), (report, "next", -1)],
    ]
    for change in changes:
        saved = [(n, key, n[key]) for n, key, _ in change]
        for n, key, new in change:
            assert n[key] != new
            n[key] = new
        try:
            changed = capture_root(ir, root).modules()["Capture.bend"]
        except ValueError:
            changed = None
        assert changed != tree
        for n, key, prior in saved:
            n[key] = prior
    assert capture_root(ir, root).modules()["Capture.bend"] == tree
    print("Distinguished", len(changes), "changed updates and messages")
    return message


def signature(folder, receipt):
    """The kernel derives the place of the trace again from the declaration."""
    raw = (folder / "capture.json").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()

    def audit(change=None, text=proof):
        cap, sig = json.loads(raw), json.loads(json.dumps(receipt["signature"]))
        target = json.loads(json.dumps(receipt["wasm"]))
        if change:
            change(cap["functions"], sig, target)
        kernel.audit_inputs(text, sig, cap, receipt["function"], target)

    def place(value):
        def change(functions, sig, _):
            functions[0]["trace"] = sig["trace"] = value
        return change

    def omit(functions, sig, _):
        del functions[0]["trace"], sig["trace"]

    audit()
    trace = receipt["signature"]["trace"]
    bad = next(f["ordinal"] for f in receipt["signature"]["projected"]["observed"] if f["name"] == "bad")
    changes = [
        ("omitted trace", omit),
        ("trace missing from the receipt", lambda f, s, t: s.pop("trace")),
        ("trace missing from the capture", lambda f, s, t: f[0].pop("trace")),
        ("trace over a field", place(bad)), ("trace over the last field", place(trace - 1)),
        ("trace beyond the next field", place(trace + 1)), ("Boolean trace", place(True)),
        ("trace in a callee", lambda f, s, t: f[1].update(trace=trace)),
        ("missing writer", lambda f, s, t: [g.pop("output", None) for g in f]),
    ]
    for label, change in changes:
        try:
            audit(change)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the stream trace")
    layout(folder, receipt)


def layout(folder, receipt):
    """The streams and the message bytes must be those of the module."""
    data = (folder / "Module.wasm").read_bytes()
    functions = json.loads((folder / "capture.json").read_bytes())["functions"]
    audit_layout(data, receipt["wasm"], functions)
    changes = [
        ("missing streams", lambda f, t: t.pop("streams")), ("swapped streams", lambda f, t: t["streams"].reverse()),
        ("missing trace", lambda f, t: f[0].pop("trace")),
        ("changed bytes", lambda f, t: t["static_views"][-1]["bytes"].reverse()),
        ("changed address", lambda f, t: t["static_views"][-1].update(address=t["static_views"][-1]["address"] + 1)),
    ]
    for label, change in changes:
        target, captured = json.loads(json.dumps([receipt["wasm"], functions]))
        change(captured, target)
        try:
            audit_layout(data, target, captured)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted {label}")
    print("Rejected", len(changes), "changes to the module layout")


SMALL = """import os;
struct State { n: i64, bad: bool }
fn tell(text: const u8[:]) { write_stderr(text); }
fn nested(s: State&) { tell("x"); s.n = 1; }
"""
SHAPES = [
    ('tell("x"); s.n = 1;', None),
    ('tell("x"); tell("y"); s.n = 1;', "expected one output call"),
    ('if s.bad { tell("x"); } else { tell("y"); } s.n = 1;', "expected one output call"),
    ('nested(s); s.bad = true;', "expected one output call"),
]


def shapes():
    """A trace holds the events of one call in the entry."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "shapes.goose"
        for body, reason in SHAPES:
            path.write_text(f"{SMALL}fn edit(s: State&) {{ {body} }}\n")
            run = subprocess.run([TESTS.parent / "gooxedo", "model", "--library", path, "edit"],
                                 capture_output=True, text=True)
            if (run.returncode == 0) != (reason is None) or (reason and reason not in run.stderr):
                raise AssertionError(f"{body}: {run.stdout[-300:]}{run.stderr[-600:]}")
    print("Rejected", len(SHAPES) - 1, "unsupported traces")


def signed(value):
    out = bytearray()
    while True:
        byte, value = value & 127, value >> 7
        if (value == 0 and not byte & 64) or (value == -1 and byte & 64):
            return bytes([0x42, *out, byte]).hex()
        out.append(byte | 128)


def mutations(folder, receipt, message):
    images = receipt["wasm"]["static_views"]

    def view(text, shift=0, cut=0):
        image, = [i for i in images if bytes(i["bytes"]) == text]
        return signed((len(text) - cut) << 32 | image["address"] + shift)

    text = message.encode()
    hello, line = view(b"goosew: "), view(b"\n")
    # Saved stream indices start at one.
    out, err = (f"10{i - 1:02x}" for i in receipt["wasm"]["streams"])
    # An accepted name, its option and the register which holds the option.
    name = receipt["function"]
    alias, value, register = {
        "driver_set_error_format": (b"json", 1, 6), "driver_set_color": (b"never", 2, 7),
        "driver_set_runner": (b"wtime-aot-fast", 4, 11), "driver_set_target": (b"wtime-aot-aarch64", 3, 13)}[name]
    given = [("lost target_set", "4101210c200b", "4100210c200b")] if name == "driver_set_target" else []
    reject_wasm(folder, receipt, [
        *given,
        ("wrong option", f"42{value:02x}21{register:02x}2002", f"42{value + 1:02x}21{register:02x}2002"),
        ("changed alias", view(alias), view(alias, shift=1)),
        ("shortened message", view(text), view(text, cut=1)),
        ("changed message", view(text), view(text, shift=1)),
        ("message on stdout", hello + err, hello + out),
        ("wrong ending", line + err, view(b"\n", shift=1) + err),
        # The byte 196 is `bad`. The byte before it is another option.
        ("wrong flag", "41c4016a", "41c3016a"), ("lost rejection", "410121032002", "410021032002"),
    ], goal="checked", isolated=True)


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    message = source(folder)
    text = json.loads((folder / "CheckedRows.json").read_bytes())["tokens"]
    spelling = next(t["text"] for t in text if t["id"] == message["token"])
    signature(folder, receipt)
    if receipt["function"] == "driver_set_error_format":
        shapes()
    subprocess.run(["node", TESTS / "option_setters.mjs", folder], check=True)
    mutations(folder, receipt, spelling[1:-1])


if __name__ == "__main__":
    path = Path(sys.argv[1])
    check(path if path.is_dir() else path.parent)
