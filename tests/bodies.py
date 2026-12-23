"""Change every node of a small checked program and expect a mismatch."""
import json
import os
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import bodies, frontend

GOOSEW = os.environ["GOOSEW"]
SOURCE = ROOT / "tests/bodies.goose"
LINKS = "left", "right", "third", "first", "next"
# A selection of the flags. The results of the checker's own analyses are not compared.
FLAGS = 0, 1, 2, 5, 9, 10, 11, 14, 23, 24, 29, 30, 34, 39, 41, 47
# The bounds flag is the checker's own claim, not part of the expression.
CLAIMS = {(22, 14)}
# Jumps and returns name the loop or function that they leave.
JUMPS = {33, 34, 35}
# Each pair has the same length, so only the expression itself changes.
EDITS = [("x * by", "x / by"), ("x, x + 1", "x + 1, x"), ("t.used = true;", "t.used= false;"), ("i; i++", "i; i--"),
         ("i < limit && !(", "!(i < limit && "), ("i++; }", "}i++; "), ("k % 3; }", "k % 4; }"), ("0x10", "0x11"),
         ("z: a, x: b", "x: b, z: a"), ("[1, 2, 3]", "[1, 3, 2]"), ("[1..]", "[..1]"), ("1.5e1", "1.5e2"),
         ("total as! u8", "total as  u8"), ("{ p.x }", "{ q.x }"), ("{ p.x }", "{ p.y }"), ('"abc"', '"abd"'),
         ("(pick, 5)", "(pick   )"), ("continue;", "break;   "), ("for x, i in", "for i, x in"),
         ("var best", "let best"), ("c, d = pair", "d, c = pair"), ("let a, b", "let b, a"),
         ("if up { return x * by; }", "if up { x * by; }       "), ("- (small as i64) + d", "+ (small as i64) - d"),
         ("{ break; }", "{        }"), ("&& !(flag || t.used)", "&& (!flag || t.used)")]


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


def spelling(audit, n):
    return audit.tokens[n["token"]]["text"]


def reachable(nodes, stack):
    reach = set()
    while stack:
        i = stack.pop()
        if i != -1:
            reach.add(i)
            stack += (nodes[i][link] for link in LINKS)
    return reach


def node_changes(audit):
    nodes = audit.nodes
    copies = {root: [n["id"] for n in nodes if n["kind"] == 3 and n["origin"] == root] for root in audit.functions}
    changes, kinds = 0, set()
    for root, found in copies.items():
        # The declarations of copies and generated helpers are compared as well.
        written = reachable(nodes, [nodes[root]["right"], *(nodes[i][link] for i in found for link in LINKS[:4])])
        called = {nodes[i]["symbol"] for i in written if nodes[i]["kind"] == 20}
        generated = reachable(nodes, [n[link] for n in nodes if n["kind"] == 3 and n["symbol"] in called
                                      and spelling(audit, n).startswith("__goose_operation") for link in LINKS[:4]])
        for i in sorted(written | generated):
            n = nodes[i]
            kinds.add(n["kind"])
            values = {"kind": [12, 17, 19], "token": [n["token"] - 1, n["token"] + 1], "integer": [n["integer"] + 1],
                      "flags": [n["flags"] ^ 1 << b for b in FLAGS]}
            if n["kind"] in JUMPS:
                values["symbol"] = [-1, *(m["symbol" if n["kind"] == 33 else "id"] for m in nodes
                                          if m["kind"] in ((3,) if n["kind"] == 33 else (28, 29, 30)))]
            if i in generated:
                # No source position corresponds to these.
                del values["token"]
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
                    if not rejected(bodies.compare, audit, root, found, set()) and not end:
                        flag = (value ^ old).bit_length() - 1
                        assert key == "flags" and (n["kind"], flag) in CLAIMS, (n["id"], n["kind"], key, old, value)
                    changes += 1
                n[key] = old
    assert kinds == set(bodies.Body.KINDS.values()) - {16} | {4, 38, 39, 48, 49}, kinds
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


def joint_changes(audit):
    """Change several nodes in ways that agree with each other."""
    nodes = audit.nodes

    def reject(changes):
        old = [(i, dict(nodes[i])) for i, _ in changes]
        for i, values in changes:
            nodes[i].update(values)
        assert rejected(bodies.collect, audit), changes
        for i, n in old:
            nodes[i].update(n)

    [template] = [root for root, f in audit.functions.items() if f[0] == "offset"]
    [copy] = [n for n in nodes if n["kind"] == 3 and n["origin"] == template]
    x, less, more = (n["id"] for n in frontend.chain(nodes, copy["first"]))
    a, b = nodes[less]["right"], nodes[more]["right"]
    [call] = [n for n in nodes if n["kind"] == 20 and n["symbol"] == copy["symbol"]]
    receiver, first, _ = (n["id"] for n in frontend.chain(nodes, call["first"]))
    # Exchange two parameters, or a default together with its argument.
    reject([(x, {"next": more}), (more, {"next": less}), (less, {"next": -1})])
    reject([(a, {"integer": 9}), (first, {"integer": 9})])
    reject([(less, {"right": b}), (more, {"right": a})])
    # Drop the added arguments and make the call look unresolved.
    reject([(receiver, {"next": -1}), (call["id"], {"symbol": -1})])
    reject([(receiver, {"next": -1}), (call["id"], {"symbol": -1, "type_id": -1})])
    reject([(receiver, {"next": -1}), (copy["id"], {"first": x}), (x, {"next": -1})])
    # Drop the added field of a record and make it look unchecked.
    record = next(n for n in nodes if n["kind"] == 26 and spelling(audit, nodes[n["left"]]) == "Point"
                  and nodes[nodes[n["first"]]["next"]]["flags"] & bodies.DEFAULT and n["right"] == -1)
    reject([(record["first"], {"next": -1}), (record["id"], {"type_id": -1})])
    # Give two generated names one symbol.
    for wanted in ("__goose_result", "__goose_a"):
        [one, *others] = [n for n in nodes if n["kind"] in (4, 48) and spelling(audit, n).startswith(wanted)
                          and n["flags"] in (0, bodies.RESULT)][:2]
        if wanted == "__goose_a":
            others = [nodes[one["next"]]]
        [other] = others
        reject([(n["id"], {"symbol": one["symbol"]}) for n in nodes if n["symbol"] == other["symbol"]])
    # Declare a generated helper or a copy differently.
    helper = next(n for n in nodes if n["kind"] == 3 and spelling(audit, n).startswith("__goose_operation"))
    for n in (helper, copy):
        reject([(n["id"], {"flags": n["flags"] ^ bodies.EXTERN})])
        reject([(n["id"], {"left": -1})])
        reject([(n["id"], {"kind": 5})])
    # Use the body or a default of one function in another one.
    reject([(copy["id"], {"right": nodes[template]["right"]})])
    reject([(first, {"next": nodes[nodes[template]["first"]]["next"]})])
    # Drop the statements after a loop that is left from the source of a for.
    [headers] = [root for root, f in audit.functions.items() if f[0] == "headers"]
    outer = nodes[nodes[nodes[nodes[headers]["right"]]["first"]]["next"]]
    assert outer["kind"] == 30
    reject([(outer["id"], {"next": -1})])
    # Keep the checker from claiming that the source has no body.
    saved = audit.bodies.pop(template)
    assert rejected(bodies.collect, audit)
    audit.bodies[template] = saved


def main():
    ir, files = load()
    audit = audited(ir, files)
    counts = bodies.collect(audit)
    for form in ("implicit_dereferences", "implicit_returns", "types", "added_fields", "added_arguments", "copies",
                 "reordered_records", "generated_comparisons", "folded_literals", "unreachable_statements"):
        assert counts[form], form
    source_changes(ir, files)
    joint_changes(audit)
    changes = node_changes(audit)
    assert bodies.collect(audit) == counts
    print(f"Rejected {changes} changed nodes and {len(EDITS)} changed expressions")


if __name__ == "__main__":
    main()
