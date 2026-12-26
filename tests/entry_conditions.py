"""Entry conditions that proof_conditions.py finds for small functions."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import proof_conditions
from proof_paths import bounded
from trusted import capture, contracts

SOURCE = """struct Row { next: i64, size: i32 }
struct Book { n: i64, rows: Row[>..]& }
fn product(x: i32, y: i32) -> i32 { return x * y; }
fn add(a: i64, b: i64) -> i64 { return a + b; }
fn inside(b: const Book&, i: i64) -> i64 { if i < 0 { return 0; } return b.rows[i].next; }
fn linked(b: const Book&, i: i64) -> i64 { let j = b.rows[i].size; if j < 0 { return b.n; } return b.rows[j as i64].next; }
fn same(b: const Book&) -> i64 { return if b.rows.len > 0 { b.rows[0].next } else { 0 }; }
fn prefix(n: i64) -> i64 {
    if n < 65536 { return 2; }
    if n <= 4294967295 { return 4; }
    return 8;
}
fn short_prefix(b: const Book&, i: i64) -> bool {
    let bytes = prefix(b.rows[i].next);
    return bytes < 8;
}
"""
ROWS = ["field", "b", "rows"]
LINK = ["cell", ROWS, "i", "size"]
EXPECTED = {
    "product": ["defined", ["i32.mul", "x", "y"]],
    "add": ["add-safe", "a", "b"],
    "inside": ["||", ["negative", "i"], ["<", "i", ["len", ROWS]]],
    "linked": ["&&", ["<", "i", ["len", ROWS]], ["||", ["negative", LINK], ["<", ["widen", LINK], ["len", ROWS]]]],
    "same": True,
    # The signed width tests leave all three sizes possible once the row exists.
    "short_prefix": ["<", "i", ["len", ROWS]],
}


def run(*command, cwd):
    return subprocess.run(command, cwd=cwd, check=True, capture_output=True).stdout


def check(goosew):
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "conditions.goose"
        path.write_text(SOURCE)
        ir = json.loads(subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name, wanted in EXPECTED.items():
        captured = capture.capture_root(ir, roots[name])
        found, dropped = bounded(lambda: proof_conditions.find("bend", run, ROOT / "src", captured))
        assert found == wanted and not dropped, f"{name}: {found}"
    literal_index(capture.capture_root(ir, roots["linked"]).evidence)
    print(f"Found {len(EXPECTED)} entry conditions")


def literal_index(evidence):
    """A condition can name a fixed row, but only an i64 can be its index."""
    def parse(index):
        rules = [{"function": "linked", "requires": ["!=", ["cell", ROWS, index, "next"], 0]}]
        return contracts.parse_contracts(json.dumps(rules).encode(), evidence)

    for index in (0, 1, (1 << 63) - 1):
        parse(index)
    for index in (1 << 63, True, "0"):
        try:
            parse(index)
        except ValueError:
            continue
        raise AssertionError(f"accepted {index!r} as a row")


if __name__ == "__main__":
    check(os.environ.get("GOOSEW", "goosew"))
