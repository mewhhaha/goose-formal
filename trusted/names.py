"""Names for a slice of a record, read as the slice itself.

`let tokens = c.tokens;` gives a name to the slice in a field. As long as
nothing changes that field, each use of the name means the same as `c.tokens`.
So the readers see the field at each use, and the declaration is gone.

The checked IR is not changed. The rows of the nodes that differ lie in an
Overlay beside it, as for module variables.
"""
from .variables import CHILDREN, Overlay

VARIABLE = 1  # the flag of a name that can change
MULTI = 1 << 23
DEREFERENCE = 23
ASSIGNMENT, MULTIPLE = 36, 51  # kinds of nodes
REFERENCE, RECORD = 7, 8  # kinds of types


def bodies(ir, root):
    """The nodes of the body of each function that root can reach, itself included."""
    nodes, symbols = ir["nodes"], ir["symbols"]
    found, todo = {}, [root]
    while todo:
        f = todo.pop()
        if f in found:
            continue
        found[f], inside = [], [nodes[f]["right"]]
        while inside:
            n = nodes[inside.pop()]
            found[f].append(n["id"])
            # A block that the compiler has not parsed keeps a token on its left.
            inside += [n[k] for k in CHILDREN if n[k] >= 0 and not (k == "left" and n["kind"] == 11)]
            target = symbols[n["symbol"]]["node"] if n["kind"] == 20 and n["symbol"] >= 0 else -1
            if target >= 0 and nodes[target]["kind"] == 3 and nodes[target]["right"] >= 0:
                todo.append(target)
    return found


def names_field(ir, d):
    """Whether a declaration gives an unchanging name to a slice in a field of a record parameter."""
    nodes, types = ir["nodes"], ir["types"]
    if d["kind"] != 10 or d["flags"] & (VARIABLE | MULTI) or d["left"] >= 0 or d["right"] < 0:
        return False
    field = nodes[d["right"]]
    if field["kind"] != 21 or field["coerced_type"] >= 0 or field["type_id"] != d["type_id"] or types[d["type_id"]]["kind"] != 6:
        return False
    base = nodes[field["left"]]
    if base["kind"] != 18 or base["integer"] != DEREFERENCE:
        return False
    name = nodes[base["left"]]
    return name["kind"] == 17 and name["symbol"] >= 0 and nodes[ir["symbols"][name["symbol"]]["node"]]["kind"] == 4


def with_fields(ir, root):
    """The IR in which each such name is the field, or None if root reaches no such name."""
    nodes, tokens, found = ir["nodes"], ir["tokens"], bodies(ir, root)
    types, fields, behind = ir["types"], set(), set()
    for body in found.values():
        for n in (nodes[i] for i in body):
            if n["kind"] == MULTIPLE:
                return None
            if n["kind"] == ASSIGNMENT:
                target = nodes[n["left"]]
                stored = types[target["type_id"]]
                # An assignment through a reference has the type of that reference.
                if stored["kind"] == REFERENCE:
                    stored = types[stored["element"]]
                    behind.add(stored["id"])
                # Any record can hold the one whose slice has a name.
                if stored["kind"] == RECORD:
                    return None
                if target["kind"] == 21:
                    fields.add(target["symbol"])
    result, names = None, {}
    for f, body in found.items():
        for d in (nodes[i] for i in body if names_field(ir, nodes[i])):
            field = nodes[d["right"]]
            # A store to the field or through a reference can change what the field holds.
            if field["symbol"] in fields or field["type_id"] in behind:
                continue
            text = tokens[d["token"]]["text"]
            if any(nodes[i]["kind"] == 17 and nodes[i]["symbol"] != d["symbol"] and tokens[nodes[i]["token"]]["text"] == text
                   for i in body):
                return None  # The source check tells names apart by their spelling.
            result = result or ir | {"nodes": Overlay(nodes)}
            changed = result["nodes"]
            names.setdefault(f, set()).add(text)
            for i in body:
                if nodes[i]["kind"] == 17 and nodes[i]["symbol"] == d["symbol"]:
                    # Each use has a dereference and a name of its own.
                    base = nodes[field["left"]]
                    left = changed.add(**base | {"left": changed.add(**nodes[base["left"]])})
                    changed.change(i, **{k: field[k] for k in ("kind", "token", "symbol", "integer", "aux")}, left=left)
                for link in ("first", "next"):
                    if changed[i][link] == d["id"]:
                        changed.change(i, **{link: changed[d["id"]]["next"]})
    return result and result | {"names": [[f, sorted(texts)] for f, texts in sorted(names.items())]}
