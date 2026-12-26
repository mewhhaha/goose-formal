"""Names for slices of a record, which the readers take for the slices themselves."""
import copy
import json
import os
from pathlib import Path
import runpy
import sys
import tempfile
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import manifest
from trusted import capture, kernel, names

SOURCE = """struct Token { kind: u8, at: i64 }
struct Cursor { tokens: const Token[:], others: const Token[:], at: i64, kind: u8 }
struct Board { first: Cursor, n: i64 }
struct Work { tokens: const Token[:], seen: Token[>..]&, at: i64 }

fn read(c: const Cursor&, i: i64) -> i64 {
    let tokens = c.tokens; let others = c.others;
    return tokens[i].at + others[i].at + tokens.len;
}
fn skip(c: Cursor&) {
    let tokens = c.tokens;
    while c.at < tokens.len && tokens[c.at].kind == 3 { c.at += 1; }
}
fn move(c: Cursor&) { let tokens = c.tokens; c.at = tokens[c.at].at + tokens.len; }
fn both(c: Cursor&) { move(c); let mine = c.tokens; if c.at < mine.len { c.kind = mine[c.at].kind; } }

fn swapped(c: Cursor&) { let tokens = c.tokens; c.tokens = c.others; c.at = tokens[0].at; }
fn swap(c: Cursor&) { c.tokens = c.others; }
fn called(c: Cursor&) { let tokens = c.tokens; swap(c); c.at = tokens[0].at; }
fn put(to: const Token[:]&, xs: const Token[:]) { to = xs; }
fn lent(c: Cursor&) { let tokens = c.tokens; put(c.tokens, c.others); c.at = tokens[0].at; }
fn whole(c: Cursor&, d: const Cursor&) { let tokens = c.tokens; c = d; c.at = tokens[0].at; }
fn held(c: Cursor&, b: Board&, d: const Board&) { let tokens = c.tokens; b.first = d.first; c.at = tokens[0].at; }
fn pair(c: const Cursor&) -> const Token[:], i64 { return c.others, 1; }
fn parted(c: Cursor&) { let tokens = c.tokens; c.tokens, c.at = pair(c); c.at = tokens[0].at; }
fn changing(c: Cursor&) { var tokens = c.tokens; tokens = c.others; c.at = tokens[0].at; }
fn twice(c: Cursor&, i: i64) {
    if i > 0 { let tokens = c.tokens; c.at = tokens[0].at; } else { let tokens = c.others; c.at = tokens[0].at; }
}
fn beside(c: Work&) { let tokens = c.tokens; c.seen[0].at = 2; c.at = tokens[0].at; }
fn main() { }
"""
READ = {"skip": [["tokens"]], "read": [["others", "tokens"]], "move": [["tokens"]], "both": [["mine"], ["tokens"]]}
# Nothing stands for a slice that can change, and two names must not look alike.
KEPT = "swapped", "called", "lent", "whole", "held", "parted", "changing", "twice"


def refused(action, *args, **options):
    try:
        action(*args, **options)
    except ValueError as error:
        return str(error)
    raise AssertionError("accepted a wrong name for a slice")


def moved_rows(evidence):
    """The kernel doesn't let a procedure change rows that a slice of the record can show."""
    root = evidence["functions"][0]

    def audit(root):
        groups = [(0, record["observed"]) for record in capture.projected_records(root)]
        kernel.audit_procedure(evidence, root, root["emission"], groups, None)

    audit(root)
    changed = copy.deepcopy(root)
    field = next(f for f in changed["projected"]["observed"] if "table" in f)
    field["table"]["revise"], changed["emission"]["revises"] = True, [field["ordinal"]]
    assert "invalid record procedure" in refused(audit, changed)
    field["table"]["mode"] = "dynamic"
    audit(changed)


def check(goosew):
    cli = SimpleNamespace(**runpy.run_path(str(ROOT / "gooxedo")))
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "names.goose"
        path.write_text(SOURCE)
        ir = json.loads(cli.checked_ir(goosew, path, 2)[2])
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
        before = copy.deepcopy(ir)
        for name in KEPT:
            changed = names.with_fields(ir, roots[name])
            assert changed is None, f"{name}: {changed['names']}"
        for name, listed in {**READ, "beside": [["tokens"]]}.items():
            assert sorted(x for _, x in names.with_fields(ir, roots[name])["names"]) == listed, name
        assert ir == before, "the checked IR changed"
        # Both readers, and the check against the source text.
        requests = [SimpleNamespace(function=name, params=None, returns=None, assumes=None, general=False, partial=name != "read",
                                    known=(), module=None) for name in READ]
        captured = dict(zip(READ, (c for _, c, *_ in cli.extract_many(path, requests, 2)), strict=True))
        for name, listed in READ.items():
            assert sorted(f["names"] for f in captured[name].evidence["functions"] if "names" in f) == listed, name
        moved_rows(captured["skip"].evidence)
        # The rows of a slice can lie in the table that changes.
        assert "beside a table that changes" in refused(
            capture.capture_root, names.with_fields(ir, roots["beside"]), roots["beside"])
        # The coverage report repeats the reading that was refused last.
        assert manifest.diagnose(ir, roots["beside"], {})[1] == roots["beside"]
    print(f"Read {len(READ)} functions with names for slices, kept {len(KEPT)} names as they are")


if __name__ == "__main__":
    check(os.environ.get("GOOSEW", "goosew"))
