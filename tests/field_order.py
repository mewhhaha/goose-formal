"""Reject field writers whose appends cannot be stated one after another.

Both extractors see the same checked program. The text of one record field
changes with every append while the captured record keeps its first text, so
neither may accept an operand that reads that field. The machine has the
same problem with a length it read before a call, so DeferredCalls.bend
checks where it may set a call aside.
"""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import extractor
from trusted import capture

PRELUDE = """
struct Writer { out: u8[>..]&, other: u8[>..]&, live: i64 = 0, text: u8[>..]& }
fn text(out: u8[>..]&, value: const u8[:]) { out.append(value); }
fn number(out: u8[>..]&, value: i64) {
    if value >= 0 && value < 10 { out.push(('0' + value) as u8); return; }
    out.push(48 as u8);
}
fn size(f: Writer&) -> i64 { return f.out.len; }
"""

# Each accepted writer shows that the rejections below it are about one
# operand or statement and not about the shape of the program.
ACCEPTED = {
    "plain": 'text(f.out, "a"); text(f.out, "b");',
    "other_field": 'text(f.out, "a"); number(f.out, f.live - n);',
    "condition": 'text(f.out, "a"); if f.live > n { text(f.out, "b"); }',
    "early_return": 'if f.live <= n { return; } text(f.out, "a"); text(f.out, "b"); text(f.out, "c");',
}
REJECTED = {
    "a read of the output field": {
        "length_argument": 'text(f.out, "a"); number(f.out, f.out.len);',
        "length_inside": 'text(f.out, "a"); number(f.out, n + f.out.len * 2);',
        "byte_argument": 'text(f.out, "a"); number(f.out, f.out[0] as i64);',
        "helper_argument": 'text(f.out, "a"); number(f.out, size(f));',
        "first_argument": 'number(f.out, f.out.len); text(f.out, "a");',
        "length_condition": 'text(f.out, "a"); if f.out.len > n { text(f.out, "b"); }',
        "byte_condition": 'text(f.out, "a"); if n > 0 && f.out[0] == 97 { text(f.out, "b"); }',
        "helper_condition": 'text(f.out, "a"); if size(f) > n { text(f.out, "b"); }',
        "early_condition": 'if f.out.len > n { return; } text(f.out, "a"); text(f.out, "b"); text(f.out, "c");',
    },
    "another output or order": {
        "text_argument": 'text(f.out, "a"); text(f.out, f.out[..n]);',
        "early_pair": 'if n > 0 { return; } number(f.out, n); number(f.out, f.out.len);',
        "nested_return": 'text(f.out, "a"); if n > 0 { if n > 1 { return; } text(f.out, "b"); } text(f.out, "c");',
        "two_outputs": 'text(f.out, "a"); text(f.other, "b");',
        "field_store": 'text(f.out, "a"); f.live = n; text(f.out, "b");',
    },
}
READS = ("read of the output field between appends", "record used between appends")


def capture_accepts(ir, node):
    try:
        capture.capture_root(ir, node)
    except ValueError as error:
        return False, str(error)
    return True, ""


def lower_accepts(data, name, node):
    result = subprocess.run([*map(str, extractor.command(len(data))), name, str(node)], input=data, capture_output=True)
    return result.returncode == 0, result.stderr.decode()


def machine():
    """The caller's machine sets a call aside only where nothing stays behind."""
    with tempfile.TemporaryDirectory() as folder:
        for path in (*(ROOT / "src").glob("*.bend"), ROOT / "tests/DeferredCalls.bend"):
            shutil.copy(path, folder)
        subprocess.run(["bend", "DeferredCalls.bend", "--verdict"], check=True, cwd=folder)


def check():
    machine()
    goosew = os.environ.get("GOOSEW", ROOT / ".tools/goose-to-wasm/build/bin/goosew")
    reads, others = REJECTED.values()
    writers = {**ACCEPTED, **reads, **others}
    source = PRELUDE + "".join(f"fn {name}(f: Writer&, n: i64) {{ {body} }}\n" for name, body in writers.items())
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "writers.goose"
        path.write_text(source)
        data = subprocess.check_output([goosew, "--library", "-O2", "--check", "--dump-ir", path])
    ir = json.loads(data)
    nodes = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name in writers:
        for label, (accepted, why) in [("capture", capture_accepts(ir, nodes[name])),
                                       ("lower", lower_accepts(data, name, nodes[name]))]:
            if accepted != (name in ACCEPTED):
                raise AssertionError(f"{label}: {name}: {why or 'accepted'}")
            if name in reads and not any(text in why for text in READS):
                raise AssertionError(f"{label}: {name} was rejected for another reason: {why}")
    print("Rejected", len(reads) + len(others), "writers in both extractors and accepted", len(ACCEPTED))


if __name__ == "__main__":
    check()
