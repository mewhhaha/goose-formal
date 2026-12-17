"""Audit checked calls to functions with parameter defaults.

Locate the supplied prefix in the original call text before looking for
inserted nodes. The declaration parser has independently checked each
initializer against its original tokens, including record field defaults.
"""

from .capture import chain, row


def require(ok, message):
    if not ok:
        raise ValueError(f"default arguments: {message}")


def supplied(tokens, pos):
    """Return half-open token ranges. Nested commas belong to an argument."""
    require(tokens[pos + 1][1] == "(", "expected a direct call with defaults")
    close = {"(": ")", "[": "]", "{": "}"}
    stack, spans = [], []
    start = pos + 2
    for i in range(start, len(tokens)):
        text = tokens[i][1]
        if not stack and text in (",", ")"):
            if start != i:
                spans.append((start, i))
            else:
                require(text == ")", "empty argument")
            if text == ")":
                return spans
            start = i + 1
        elif text in close:
            stack.append(close[text])
        elif text in close.values():
            require(stack and stack.pop() == text, "unbalanced argument")
    raise ValueError("default arguments: missing closing parenthesis")


def copy(audit, original, value, ty, nested=False, magnitude=False):
    """Check a typed copy, including implicit fields of an empty constructor."""
    require(original["id"] != value["id"] and original["next"] == -1
            and (not nested or value["next"] == -1)
            and original["type_id"] in (-1, ty) and value["type_id"] == ty
            and all(original[k] == value[k] for k in ("kind", "token", "integer"))
            and all(value[k] == original[k] == -1 for k in
                    ("symbol", "coerced_type", "right", "third", "captures", "aux", "origin")),
            "wrong default copy")
    kind = original["kind"]
    # F_CHECKED is required. Reachability can vary by call site, and
    # string and null expressions can have a reference context.
    allowed = 256 | 8192 | (1 << 35 if kind in (14, 16) else 0)
    require(original["flags"] == 0 and value["flags"] & 256
            and not value["flags"] & ~allowed, "wrong default flags")
    require(original["first"] == -1 and (kind == 26 or value["first"] == -1)
            and (kind in (18, 26) or original["left"] == value["left"] == -1),
            "unexpected default operand")
    target = row(audit.types, ty)
    if kind == 12:
        require(target["kind"] == 3 and target["count"] in (8, 16, 32, 64)
                and target["flags"] in (0, 1), "expected integer parameter")
        bits = target["count"] - int(not target["flags"])
        require(0 <= value["integer"] < (1 << bits) + int(magnitude), "default out of range")
    elif kind == 15:
        require(ty == 1, "expected Boolean parameter")
    elif kind == 14:
        require(ty == 12 and value["integer"] == 0, "expected byte view")
    elif kind == 16:
        require(target["kind"] == 7 and target["flags"] & 2 and value["integer"] == 0,
                "expected nullable reference")
    elif kind == 18:
        operand = row(audit.nodes, original["left"])
        require(operand["kind"] == 12 and target["kind"] == 3 and not target["flags"],
                "expected negative integer")
        copy(audit, operand, row(audit.nodes, value["left"]), ty, nested=True, magnitude=True)
    elif kind == 26 and not nested:
        record(audit, original, value, target)
    else:
        raise ValueError("default arguments: unsupported initializer")


def record(audit, original, value, target):
    require(target["kind"] == 8, "expected record parameter")
    decl = row(audit.nodes, target["declaration"])
    before, after = (row(audit.nodes, obj["left"]) for obj in (original, value))
    name = row(audit.tokens, before["token"])["text"]
    require(audit.records.get(name) == decl and before["kind"] == after["kind"] == 38
            and after["token"] == before["token"] == before["integer"] == after["integer"]
            and after["symbol"] == decl["symbol"] and after["type_id"] == target["id"]
            and before["aux"] == after["aux"] == 1 and all(before[k] == after[k] == -1 for k in
                    ("left", "right", "third", "first", "next", "origin", "coerced_type", "captures")),
            "wrong default record")
    members = list(audit.members[decl["id"]].values())
    items = list(chain(audit.nodes, value["first"]))
    require(len(items) == len(members), "missing default field")
    for field, item in zip(members, items):
        require(item["kind"] == 48 and item["flags"] == 1 << 24 and item["symbol"] == field["id"]
                and item["token"] == field["token"] and item["type_id"] == field["type_id"]
                and all(item[k] == -1 for k in ("left", "third", "first", "captures", "coerced_type", "origin")),
                "wrong default field")
        copy(audit, row(audit.nodes, field["right"]), row(audit.nodes, item["right"]),
             field["type_id"], True)
        audit.counts["default_argument_fields"] += 1


def check(audit, tokens, pos, params, args):
    spans = supplied(tokens, pos)
    require(len(spans) <= len(params), "too many supplied arguments")
    for (begin, end), value in zip(spans, args):
        require(begin <= audit.position(value, audit.index) < end, "argument outside supplied slot")
    count = len(params) - len(spans)
    for param, value in zip(params[len(spans):], args[len(spans):]):
        require(param["right"] != -1, "omitted required argument")
        copy(audit, row(audit.nodes, param["right"]), value, param["type_id"])
    audit.counts["defaultable_calls"] += 1
    if count:
        audit.counts["calls_with_defaults"] += 1
        audit.counts["inserted_arguments"] += count
