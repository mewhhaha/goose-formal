"""Module variables as the fields of one record that a function receives.

A mutable module variable lies at a fixed address. The compiled code reaches it
with the same loads and column offsets as a field of a record whose arrays are
embedded. So the readers treat all of them as one root record: a function that
uses a variable, itself or through a call, has this record as a first parameter
that its source does not show, and passes it on in each such call.

The checked IR is not changed. Overlay adds the record's declaration, the
parameters and the arguments beside it, and replaces each use of a variable by
a member of the parameter. The addresses follow from the declarations in
Projection.global_layout, as for module flags.
"""

from functools import cached_property

NAME = "module"
MODULE = 10  # the symbol flags of a mutable module variable
VARIABLE = 257
ROOT = 1 << 43
CHILDREN = ("left", "right", "third", "first", "next")
PLAIN = {"coerced_type": -1, "captures": -1, "flags": 0, "integer": 0, "scope": 0}


class Overlay:
    """A table of the checked IR with some rows replaced and some added."""

    def __init__(self, source):
        self.source, self.rows, self.end = source, {}, len(source)

    def __len__(self):
        return self.end

    def __getitem__(self, i):
        return self.rows[i] if i in self.rows else self.source[i]

    def __iter__(self):
        return (self[i] for i in range(self.end))

    def add(self, **fields):
        i, self.end = self.end, self.end + 1
        self.rows[i] = dict.fromkeys(self.source[0], -1) | fields | {"id": i}
        return i

    def change(self, i, **fields):
        self.rows[i] = self[i] | fields


class Nodes(list):
    """The nodes of a checked IR that nobody changes, with an index of its calls."""

    @cached_property
    def calls(self):
        found = {}
        for i, n in enumerate(self):
            if is_call(n):
                found.setdefault(n["symbol"], []).append((i, n))
        return found


def is_call(n):
    return n["kind"] == 20 and n["first"] >= 0


def calls(rows, symbol):
    """All calls of one function that pass arguments, in the order of the table, or None without an index."""
    if isinstance(rows, Nodes):
        return rows.calls.get(symbol, [])
    below = calls(rows.source, symbol) if isinstance(rows, Overlay) else None
    if below is None:
        return None
    changed = [(i, n) for i, n in rows.rows.items() if is_call(n) and n["symbol"] == symbol]
    return sorted([(i, n) for i, n in below if i not in rows.rows] + changed, key=lambda call: call[0])


def first_call(rows, symbol):
    """The first call of a function in the program that passes arguments, or None."""
    found = calls(rows, symbol)
    if found is not None:
        return found[0][1] if found else None
    # The table of a caller's reading records each row that this search reads.
    for n in rows.values() if isinstance(rows, dict) else rows:
        if n["kind"] == 20 and n["symbol"] == symbol and n["first"] >= 0:
            return n
    return None


class Uses:
    """The module variables and calls in one function body."""

    def __init__(self, ir, root):
        nodes, symbols, types = ir["nodes"], ir["symbols"], ir["types"]
        self.names, self.calls, self.writes = [], [], False

        def variable(i):
            """Whether an expression names a module variable or a part of one."""
            while nodes[i]["kind"] in (18, 21, 22):
                i = nodes[i]["left"]
            return nodes[i]["kind"] == 17 and is_variable(ir, nodes[i]["symbol"])

        def exclusive(ty):
            return ty >= 0 and types[ty]["kind"] == 7 and not types[ty]["flags"] & 4

        todo = [nodes[root]["right"]]
        while todo:
            n = nodes[todo.pop()]
            # A block that the compiler has not parsed keeps a token on its left.
            todo += [n[k] for k in CHILDREN if n[k] >= 0 and not (k == "left" and n["kind"] == 11)]
            if n["kind"] == 17 and is_variable(ir, n["symbol"]):
                self.names.append(n["id"])
            elif n["kind"] == 36:
                self.writes |= variable(n["left"])
            elif n["kind"] == 10 and n["right"] >= 0 and exclusive(n["type_id"]):
                self.writes |= variable(n["right"])
            elif n["kind"] == 20 and n["symbol"] >= 0:
                target = symbols[n["symbol"]]["node"]
                declared = target >= 0 and nodes[target]["kind"] == 3 and nodes[target]["right"] >= 0
                if declared:
                    self.calls.append((n["id"], target))
                arg, formal, position = n["first"], nodes[target]["first"] if declared else -1, 0
                while arg >= 0:
                    # A method such as push takes its receiver first. Only
                    # the length of a table is read without a change.
                    writes = (exclusive(nodes[formal]["type_id"]) if formal >= 0 else
                              not declared and position == 0 and ir["tokens"][n["token"]]["text"] != "len")
                    self.writes |= writes and variable(arg)
                    arg, position = nodes[arg]["next"], position + 1
                    formal = nodes[formal]["next"] if formal >= 0 else -1


def is_variable(ir, i):
    if i < 0:
        return False
    symbol = ir["symbols"][i]
    if symbol["owner"] != -1 or symbol["flags"] != MODULE or symbol["node"] < 0:
        return False
    node = ir["nodes"][symbol["node"]]
    return node["kind"] == 10 and node["flags"] & VARIABLE == VARIABLE


def with_record(ir, root):
    """The IR in which root receives the module's record, or None if it uses no variable."""
    uses, todo = {}, [root]
    while todo:
        f = todo.pop()
        if f not in uses:
            uses[f] = Uses(ir, f)
            todo += [target for _, target in uses[f].calls]

    def spread(found):
        while more := {f for f, u in uses.items() if f not in found and any(t in found for _, t in u.calls)}:
            found |= more
        return found

    users = spread({f for f, u in uses.items() if u.names})
    writers = spread({f for f, u in uses.items() if u.writes})
    if root not in users:
        return None
    result = ir | {name: Overlay(ir[name]) for name in ("nodes", "tokens", "types", "symbols")}
    nodes, tokens, types, symbols = (result[name] for name in ("nodes", "tokens", "types", "symbols"))
    identifier = tokens[nodes[root]["token"]]
    token = tokens.add(**identifier | {"text": NAME})
    variables = [s["id"] for s in ir["symbols"] if is_variable(ir, s["id"])]
    declaration, record = len(nodes), len(types)
    result["module_record"] = declaration
    first = declaration + 1
    fields = {v: first + i for i, v in enumerate(variables)}
    nodes.add(**PLAIN | {"kind": 5, "token": token, "type_id": record, "first": first, "flags": ROOT})
    for i, v in enumerate(variables):
        d = ir["nodes"][symbols[v]["node"]]
        symbol = symbols.add(node=first + i, type_id=symbols[v]["type_id"], owner=declaration,
                             name_token=symbols[v]["name_token"], scope=0, flags=0)
        nodes.add(**PLAIN | {"kind": 6, "token": d["token"], "type_id": symbols[v]["type_id"], "symbol": symbol,
                             "left": d["left"], "right": d["right"], "integer": 4 * i,
                             "next": first + i + 1 if i + 1 < len(variables) else -1})
    shape = {"count": 0, "array_kind": 0, "storage": 0, "flags": 0, "padding": 0}
    types.add(**shape | {"kind": 8, "size": 4 * len(variables), "declaration": declaration, "first": first})
    shared, exclusive = (types.add(**shape | {"kind": 7, "element": record, "size": 4, "flags": flags}) for flags in (4, 0))
    for f in users:
        ty = exclusive if f in writers else shared
        symbol = symbols.add(type_id=ty, owner=f, name_token=token, scope=0, flags=4)
        formal = nodes.add(**PLAIN | {"kind": 4, "token": token, "type_id": ty, "symbol": symbol, "next": nodes[f]["first"]})
        symbols.change(symbol, node=formal)
        nodes.change(f, first=formal)
        if types[nodes[f]["type_id"]]["declaration"] == f:
            types.change(nodes[f]["type_id"], first=formal)

        def name(scope, flags):
            return nodes.add(**PLAIN | {"kind": 17, "token": token, "type_id": ty, "symbol": symbol, "aux": 1,
                                        "integer": token, "flags": flags, "scope": scope})

        for i in uses[f].names:
            n = nodes[i]
            reference = nodes.add(**PLAIN | {"kind": 18, "token": token, "type_id": record, "left": name(n["scope"], 8448),
                                             "aux": record, "integer": 23, "flags": 1 << 34 | 256, "scope": n["scope"]})
            nodes.change(i, kind=21, symbol=fields[n["symbol"]], left=reference, aux=-1, integer=0)
        for i, target in uses[f].calls:
            if target in users:
                argument = name(nodes[i]["scope"], 1 << 35 | 8448)
                nodes.change(argument, next=nodes[i]["first"])
                nodes.change(i, first=argument)
    return result
