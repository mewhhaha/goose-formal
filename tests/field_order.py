"""Reject field writers whose appends cannot be stated one after another.

Both extractors see the same checked program. The text of one record field
changes with every append. The rule for a list of appends keeps the first
text, so it may not accept an operand that reads that field. The rule for
one statement at a time does accept it, and reads the new text. The machine has the
same problem with a length it read before a call, so DeferredCalls.bend
checks where it may set a call aside.
"""
from concurrent.futures import ThreadPoolExecutor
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
import row_push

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
# The rule for a known shape rejects all of these. Read one statement at a
# time, every statement sees the text that the last one left, so only two stay.
REFUSED = ("text_argument", "two_outputs")
# The arguments of some models and the text that they leave.
ANSWERS = {
    "length_argument": ("Nil{}, 0n", "[97n,49n]"),
    "helper_argument": ("[65n], 0n", "[65n,97n,50n]"),
    "first_argument": ("[65n], 0n", "[65n,49n,97n]"),
    "length_condition": ("[65n], 1n", "[65n,97n,98n]"),
    "early_condition": ("[65n], 0n", "[65n]"),
}
READS = ("read of the output field between appends", "record used between appends")


def capture_accepts(ir, node):
    try:
        return True, capture.capture_root(ir, node).reading
    except ValueError as error:
        return False, str(error)


def lower_accepts(data, name, node):
    result = subprocess.run([*map(str, extractor.command(len(data))), name, str(node)], input=data, capture_output=True)
    return result.returncode == 0, result.stderr.decode()


def one_at_a_time(folder, ir, data, name, node):
    """Compare both readings of a writer whose statements each see the record that the last one left."""
    work = Path(folder) / name
    work.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copy(path, work)
    model = subprocess.check_output([*map(str, extractor.command(len(data))), name, f"={node}"], input=data)
    row_push.translation(work, ir, node, model)
    if name in ANSWERS:
        given, left = ANSWERS[name]
        (work / "Answer.bend").write_text(f"""import Base
import ./Semantics.bend as S
import ./Model.bend as M

def answer() -> {{M.run({given}) == S.put(0n,S.buffer({left}),S.blank()) : S.Value}}:
  {{==}}
""")
        subprocess.run(["bend", "Answer.bend", "--verdict"], check=True, cwd=work, stdout=subprocess.DEVNULL)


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
        steps = []
        for name in writers:
            known, why = lower_accepts(data, name, nodes[name])
            if known != (name in ACCEPTED):
                raise AssertionError(f"lower: {name}: {why or 'accepted'}")
            accepted, found = capture_accepts(ir, nodes[name])
            if accepted != (name not in REFUSED) or accepted and (found == "=") == (name in ACCEPTED):
                raise AssertionError(f"capture: {name}: {found or 'accepted'}")
            if name in reads and not any(text in why for text in READS):
                raise AssertionError(f"lower: {name} was rejected for another reason: {why}")
            if name in REFUSED and lower_accepts(data, name, f"={nodes[name]}")[0]:
                raise AssertionError(f"lower: {name}: accepted one statement at a time")
            if accepted and name not in ACCEPTED:
                steps.append(name)
        with ThreadPoolExecutor(os.cpu_count()) as pool:
            for done in [pool.submit(one_at_a_time, folder, ir, data, name, nodes[name]) for name in steps]:
                done.result()
        print("Accepted", len(ACCEPTED), "writers, read", len(steps), "one statement at a time and rejected", len(REFUSED))


if __name__ == "__main__":
    check()
