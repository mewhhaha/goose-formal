"""Records stored inside a record, read as fields of the outer record.

`m.batch.active` reads a field of the record that lies in the field `batch`.
Records have no gaps between their fields, so that field lies at a fixed offset
of `m` too. The readers therefore see the fields of the inner record in place
of `batch`, and the use as a member of the outer record.

The checked IR is not changed. The rows of the nodes that differ lie in an
Overlay beside it, as for module variables.
"""
from .names import RECORD, bodies
from .variables import PLAIN, ROOT, Overlay

FIELD, MEMBER = 6, 21  # kinds of nodes


def fields(nodes, declaration):
    at, found = nodes[declaration]["first"], []
    while at >= 0:
        found.append(at)
        at = nodes[at]["next"]
    return found


def joined(tokens, outer, name):
    """A token for both names, at the place of the second. It keeps the first for the check of the source."""
    first = tokens[outer]
    return tokens.add(**tokens[name] | {"text": f"{first['text']}.{tokens[name]['text']}",
                                        "outer": {k: first[k] for k in ("kind", "source", "line", "column", "text")}})


def with_inner(ir, root):
    """The IR in which the fields of such records are the outer record's own, or None without a use."""
    nodes, tokens, types = (ir[name] for name in ("nodes", "tokens", "types"))
    reached = sorted({i for body in bodies(nodes, ir["symbols"], root).values() for i in body})
    members = [nodes[i] for i in reached if nodes[i]["kind"] == MEMBER]
    outer = {n["left"]: n for n in members if nodes[n["left"]]["kind"] == MEMBER}
    uses = {}
    for n in members:
        if types[n["type_id"]]["kind"] == RECORD:
            uses.setdefault(n["symbol"], []).append(n)

    def plain(ty):
        """Whether the type is a record without arrays of its own, so that its fields lie one after the other."""
        return types[ty]["kind"] == RECORD and not nodes[types[ty]["declaration"]]["flags"] & ROOT

    result = None
    for field, found in sorted(uses.items()):
        holder = nodes[found[0]["left"]]["type_id"]
        # A use of the inner record as a whole needs the record itself. In a chain only the outermost one goes.
        if any(n["id"] not in outer or n["coerced_type"] >= 0 or nodes[n["left"]]["kind"] == MEMBER for n in found):
            continue
        if not plain(holder) or not plain(found[0]["type_id"]):
            continue
        result = result or ir | {name: Overlay(ir[name]) for name in ("nodes", "tokens", "symbols", "types")} | {"inner": []}
        changed, symbols = result["nodes"], result["symbols"]
        old, declaration, inner = changed[field], types[holder]["declaration"], {}
        parts = fields(nodes, types[old["type_id"]]["declaration"])
        for i in parts:
            part = nodes[i]
            token = joined(result["tokens"], old["token"], part["token"])
            symbol = symbols.add(**symbols[part["symbol"]] | {"owner": declaration, "name_token": token, "node": len(changed)})
            inner[i] = changed.add(**part | {"token": token, "symbol": symbol, "integer": old["integer"] + part["integer"]})
        copies = [inner[i] for i in parts]
        for i, following in zip(copies, [*copies[1:], old["next"]]):
            changed.change(i, next=following)
        before = next((i for i in fields(changed, declaration) if changed[i]["next"] == field), None)
        if before is None:
            changed.change(declaration, first=copies[0])
            result["types"].change(holder, first=copies[0])
        else:
            changed.change(before, next=copies[0])
        for n in found:
            use = outer[n["id"]]
            copy = inner[use["symbol"]]
            changed.change(use["id"], left=n["left"], symbol=copy, token=joined(result["tokens"], n["token"], use["token"]))
        result["inner"].append(field)
    return result
