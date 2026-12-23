"""Change every node of a small checked program and expect a mismatch."""
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import bodies, frontend  # noqa: E402

GOOSEW = os.environ["GOOSEW"]
SOURCE = ROOT / "tests/bodies.goose"
LINKS = "left", "right", "third", "first", "next"
# The bounds flag is the checker's own claim, not part of the expression.
CLAIMS = {(22, 14)}
# Each pair has the same length, so only the expression itself changes.
EDITS = [("x * by", "x / by"), ("x, x + 1", "x + 1, x"), ("t.used = true;", "t.used= false;"), ("i; i++", "i; i--"),
         ("i < limit && !(", "!(i < limit && "), ("i++; }", "}i++; "), ("k % 3; }", "k % 4; }"), ("0x10", "0x11"),
         ("z: a, x: b", "x: b, z: a"), ("[1, 2, 3]", "[1, 3, 2]"), ("[1..]", "[..1]"), ("1.5e1", "1.5e2"),
         ("total as! u8", "total as  u8"), ("{ p.x }", "{ q.x }"), ("{ p.x }", "{ p.y }"), ('"abc"', '"abd"'),
         ("(pick, 5)", "(pick   )"), ("continue;", "break;   "), ("for x, i in", "for i, x in"), ("var best", "let best"),
         ("c, d = pair", "d, c = pair"), ("let a, b", "let b, a"), ("if up { return x * by; }", "if up { x * by; }       "),
         ("- (small as i64) + d", "+ (small as i64) - d"), ("{ break; }", "{        }"), ("&& !(flag || t.used)", "&& (!flag || t.used)")]


def load():
    raw = subprocess.run([GOOSEW, "--library", "-O2", "--check", "--dump-ir", SOURCE],
                         check=True, capture_output=True).stdout
    ir = json.loads(raw)
    files = [Path(p).read_bytes() for p in ir["sources"]]
    return ir, files


def audited(ir, files):
    audit = frontend.Interfaces(ir, None, {0: files[0]}, dict(enumerate(files[1:], 1)))
    audit.check()
    return audit


def rejected(check, *args):
    try:
        check(*args)
    except ValueError:
        return True
    return False


def node_changes(audit):
    nodes = audit.nodes
    copies = {root: [n["id"] for n in nodes if n["kind"] == 3 and n["origin"] == root] for root in audit.functions}
    changes, kinds = 0, set()
    for root, found in copies.items():
        reach, stack = set(), [nodes[i]["right"] for i in (root, *found)]
        while stack:
            i = stack.pop()
            if i != -1:
                reach.add(i)
                stack += (nodes[i][link] for link in LINKS)
        for i in sorted(reach):
            n = nodes[i]
            kinds.add(n["kind"])
            values = {"kind": [12, 17, 19], "token": [n["token"] - 1, n["token"] + 1], "integer": [n["integer"] + 1],
                      "flags": [n["flags"] ^ 1 << b for b in (0, 1, 2, 5, 9, 10, 11, 14, 23, 24, 29, 30, 34, 39, 41, 47)]}
            for link in LINKS:
                # Drop the child, skip over it, or point at another node.
                child = n[link]
                values[link] = [-1, root] if child == -1 else [-1, root, *(nodes[child][k] for k in LINKS)]
            for key, choices in values.items():
                old = n[key]
                for value in {*choices} - {old}:
                    n[key] = value
                    # Falling off the end of a procedure is the same as returning there.
                    end = key == "first" and nodes[old]["flags"] & bodies.IMPLICIT and value == nodes[old]["first"]
                    if not rejected(bodies.compare, audit, root, found) and not end:
                        flag = (value ^ old).bit_length() - 1
                        assert key == "flags" and (n["kind"], flag) in CLAIMS, (n["id"], n["kind"], key, old, value)
                    changes += 1
                n[key] = old
    assert kinds == set(bodies.Body.KINDS.values()) - {16} | {38, 39, 48, 49}, kinds
    return changes


def source_changes(ir, files):
    """Keep the checked tree and change the source under it."""
    text = files[0].decode()
    for old, new in EDITS:
        assert len(old) == len(new) and text.count(old) >= 1, old
        changed = text.replace(old, new, 1).encode()
        audit = frontend.Interfaces(ir, None, {0: changed}, dict(enumerate(files[1:], 1)))
        # Read the declarations only. The other checks may also object.
        audit.uses = lambda: None
        audit.check()
        assert rejected(bodies.collect, audit), (old, new)


def main():
    ir, files = load()
    audit = audited(ir, files)
    counts = bodies.collect(audit)
    for form in ("implicit_dereferences", "implicit_returns", "types", "added_fields", "added_arguments", "copies",
                 "reordered_records", "generated_comparisons", "folded_literals", "unreachable_statements"):
        assert counts[form], form
    source_changes(ir, files)
    changes = node_changes(audit)
    assert bodies.collect(audit) == counts
    print(f"Rejected {changes} changed nodes and {len(EDITS)} changed expressions")


if __name__ == "__main__":
    main()
