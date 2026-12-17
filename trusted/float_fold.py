"""Check the compiler's floating division site, including the two narrowing steps.

The projection begins at the operands supplied by node_float and assumes
the existing node and type layout. It checks the guards and the operation
sequence through opt_set_float's conversion, not the optimizer as a whole.
"""

from . import resize, syntax
from .capture import chain, row
from .frontend import require


LIMIT = 0x7FE1CCF385EBC8A0  # positive f64 representation of 1.0e308
FOLD = "opt_fold_binary"
ROUTINES = (FOLD, "opt_set_float", "opt_float_value", "check_numeric_value_type",
            "node_float", "set_node_float")


def position(m, op, arg=None, *, before=None, last=False):
    found = [i for i, instr in enumerate(m.code[:before]) if instr == (op, arg)]
    require(found and (last or len(found) == 1), f"expected one {op} in floating division path")
    return found[-1]


def field(local, offset):
    return (f"Get:{local} I32:64 Resolve I32:{offset} Add32 I32:4 Resolve I32:4 Resolve "
            "Load32:0 ExtendS32")


def operation(binary, indices):
    """Match complete control blocks, including labels and local use/definition order."""
    m = resize.Machine(binary, indices[FOLD], b"\x7f\x7f\x7e\x7f", b"")
    groups = m.info["local_groups"]
    inline = groups == [[29, "i32"], [20, "i64"], [4, "f64"]]
    require(inline or groups == [[8, "i64"], [6, "i32"], [3, "f64"]],
            "unknown opt_fold_binary local layout")
    a, b, q, valid, op = (53, 54, 55, 5, 47) if inline else (18, 19, 20, 12, 6)
    division = position(m, "DivF64")
    start = position(m, "F64", 0, before=division - 8, last=True)
    tag = position(m, "Set", op, before=start, last=True)
    m.i = tag - 8
    m.match(f"Get:3 I32:64 Resolve I32:8 Resolve I32:8 Resolve Load64:0 Set:{op}")
    require(all(name != "Tee" or index != op for name, index in m.code[tag:start]),
            "overwritten floating operation tag")
    # Float inputs are either two direct calls, or the results in the
    # last two f64 locals of the inlined bit decoding blocks.
    m.i = position(m, "I64", 13, before=start, last=True) - 25
    left, right = (28, 29) if inline else (12, 13)
    for record in (left, right):
        m.match(f"{field(record,16)} I64:13 Ne64 BrIf:0")
    if inline:
        m.match(f"Global:3 Set:4 Global:3 Set:5 Get:{left} Set:6")
        m.i = position(m, "Set", a, before=start, last=True) - 1
        m.match(f"""Get:54 Set:{a} Get:7 WriteGlobal:3 Get:8 WriteGlobal:11 Br:0 Get:10 WriteGlobal:3
                    Get:9 WriteGlobal:3 End Get:5 WriteGlobal:3 Global:3 Set:5 Get:{right} Set:6""")
        m.i = position(m, "Set", b, before=start, last=True) - 1
        m.match(f"Get:55 Set:{b} Get:5 WriteGlobal:3")
    else:
        read = indices["node_float"]
        m.match(f"Get:{left} Call:{read} Set:{a} Get:{right} Call:{read} Set:{b}")
    require(m.i == start, "unmatched quotient inputs")
    m.match(f"""F64:0 Set:{q} I32:1 I32:255 And32 Set:{valid}
                Block:64 Block:64 {field(3,48)} I64:10 Eq64 BrIf:0
                {field(3,60)} I64:10 Ne64 BrIf:1 End""")
    casts = [m.offsets[m.i+1], m.offsets[m.i+5]]
    m.match(f"Get:{a} Demote Promote Set:{a} Get:{b} Demote Promote Set:{b} End")
    for value, name in enumerate(("AddF64", "SubF64", "MulF64"), 21):
        m.match(f"""Block:64 Block:64 Get:{op} I64:{value} Ne64 BrIf:0
                    Get:{a} Get:{b} {name} Set:{q} Br:1 End""")
    m.match(f"Block:64 Block:64 Get:{op} I64:24 Ne64 BrIf:0 Get:{b} F64:0")
    guard = m.offsets[m.i]
    m.match(f"NeF64 Eqz32 BrIf:0 Get:{a} Get:{b} DivF64 Set:{q} Br:1 End")
    m.match(f"""I32:0 I32:255 And32 Set:{valid} End End End End Block:64
                Get:{valid} Eqz32 BrIf:0 Get:{q} Get:{q} EqF64 Eqz32 BrIf:0
                Get:{q} F64:{LIMIT | (1 << 63)} GtF64 Eqz32 BrIf:0
                Get:{q} F64:{LIMIT} LtF64 Eqz32 BrIf:0
                Get:0 Get:1 Get:2 Get:{q} Call:{indices['opt_set_float']} End""")
    if inline:
        m.match("Get:4 WriteGlobal:3")
    m.match("End End End Br:0")
    if inline:
        m.match("Get:30 WriteGlobal:3 Get:27 WriteGlobal:3 End Get:22 WriteGlobal:3 Get:21 WriteGlobal:0 End")
    else:
        m.match("End End")
    require(m.i == len(m.code), "trailing floating branch instructions")
    return dict(inline=inline, index=indices[FOLD], division=m.offsets[division], guard=guard,
                operands=casts, output=output_cast(binary, indices, inline), body=m.info["body_sha256"])


def output_cast(binary, indices, inline):
    numeric = indices["check_numeric_value_type"]
    helper = indices["opt_float_value"]
    cast = resize.Machine(binary, helper, b"\x7f\x7e\x7c", b"\x7c")
    cast.match(f"""Global:1 Set:4 Block:64 Block:64 Get:0 Get:1 Call:{numeric} I64:10 Ne64 BrIf:0
                  Get:2 Demote Promote Set:3 Br:1 End Get:2 Set:3 Br:0 End Get:4 WriteGlobal:1 Get:3 End""")
    require(cast.i == len(cast.code), "trailing result conversion")
    setter = resize.Machine(binary, indices["opt_set_float"], b"\x7f\x7f\x7e\x7c", b"")
    if inline:
        convert = position(setter, "Demote")
        setter.i = position(setter, "Set", 17, before=convert, last=True) - 1
        setter.match(f"""Get:0 Set:17 {field(15,48)} Set:7 Get:3 Set:5 Block:64 Block:64
                         Get:17 Get:7 Call:{numeric} I64:10 Ne64 BrIf:0 Get:5 Demote Promote Set:4
                         Br:1 End Get:5 Set:4 Br:0 End""")
        store = position(setter, "StoreF64", 0)
        require(store > setter.i and all(name not in ("Tee", "Set") or index != 4
                for name, index in setter.code[setter.i:store]), "replaced narrowed value")
        setter.i = store - 1
        setter.match("Get:4 StoreF64:0")
        return setter.offsets[convert]
    setter.i = position(setter, "Call", helper) - 13
    setter.match(f"Get:0 {field(6,48)} Get:3 Call:{helper} Call:{indices['set_node_float']}")
    return cast.offsets[position(cast, "Demote")]


# Match tokens separately from the checked tree. Folded calls, omitted
# statements and implicit coercions cannot stand in for these expressions.
PREFIX = """{
    let left: const Node& = p.nodes[n.left];
    if left.kind != N_INTEGER && left.kind != N_BOOL && left.kind != N_FLOAT { return; }
    let right: const Node& = p.nodes[n.right]; let op = n.integer;
"""
BRANCH = """
    else if left.kind == N_FLOAT && right.kind == N_FLOAT {
        var a = node_float(left); var b = node_float(right); var value = 0.0; var valid = true;
        if n.type_id == TYPE_F32 || n.aux == TYPE_F32 { a = (a as! f32) as f64; b = (b as! f32) as f64; }
        if op == T_PLUS { value = a + b; } else if op == T_MINUS { value = a - b; }
        else if op == T_MUL { value = a * b; } else if op == T_DIV && b != 0.0 { value = a / b; }
        else { valid = false; }
        if valid && value == value && value > -1.0e308 && value < 1.0e308 { opt_set_float(p, o, node, value); }
    }
}"""
NARROW = """{
    if check_numeric_value_type(p, type_id) == TYPE_F32 { return (value as! f32) as f64; }
    return value;
}"""
STORE = """
    set_node_float(replacement, opt_float_value(p, old.type_id, value));
    p.nodes[node] = replacement;
}"""


def terms(text):
    return [word for _, word in syntax.source_file(text.encode()).tokens if word]


CONSTANTS = {"N_FLOAT": 13, "TYPE_F32": 10, "T_PLUS": 21, "T_MINUS": 22, "T_MUL": 23, "T_DIV": 24}
# Operation, result type, operand type after promotion.
OPS = {"+": (21, 11, 11), "-": (22, 11, 11), "*": (23, 11, 11), "/": (24, 11, 11),
       "||": (53, 1, -1), "&&": (52, 1, -1), "!=": (38, 1, 11), ">": (40, 1, 11),
       "<": (39, 1, 11), "==": (37, 1, 5), "f==": (37, 1, 11)}


class Site:
    def __init__(self, a, roots):
        self.a, self.roots = a, roots
        self.site = None

    def node(self, link, kind, **fields):
        v = row(self.a.nodes, link)
        require(v["kind"] == kind and v["coerced_type"] == -1 and
                all(v[key] == value for key, value in fields.items()), f"wrong fold node {link}")
        return v

    def children(self, parent, kinds):
        children = list(chain(self.a.nodes, parent["first"]))
        require([v["kind"] for v in children] == kinds, f"wrong fold sequence at {parent['id']}")
        return children

    def name(self, v):
        return row(self.a.tokens, v["token"])["text"]

    def bind(self, v, name):
        require(self.name(v) == name and row(self.a.symbols, v["symbol"])["node"] == v["id"],
                f"wrong binding for {name}")
        self.names[name] = (v["symbol"], v["type_id"])

    def routine(self, name, args, kinds, suffix, prefix=None):
        root = self.roots[name]
        fn = self.a.nodes[root]
        idx, start, end = self.a.bodies[root]
        words = [word for _, word in self.a.sources[idx].tokens[start:end+1]]
        tail = terms(suffix)
        require(words[-len(tail):] == tail and (not prefix or words[:len(terms(prefix))] == terms(prefix)),
                f"wrong floating division source in {name}")
        self.names = {}
        for v, param in zip(chain(self.a.nodes, fn["first"]), args, strict=True):
            self.bind(v, param)
        return self.children(self.node(fn["right"], 11), kinds)

    def call(self, link, name, ty, args):
        symbol = self.a.nodes[self.roots[name]]["symbol"]
        v = self.node(link, 20, symbol=symbol, type_id=ty)
        target = self.node(v["left"], 17, symbol=symbol)
        require(self.name(target) == name, f"wrong fold call to {name}")
        for item, arg in zip(chain(self.a.nodes, v["first"]), args, strict=True):
            self.expr(item["id"], arg)

    def expr(self, link, expected):
        if isinstance(expected, tuple):
            name, *args = expected
            if name in OPS:
                code, ty, aux = OPS[name]
                v = self.node(link, 19, integer=code, type_id=ty, aux=aux)
                self.expr(v["left"], args[0])
                self.expr(v["right"], args[1])
                if name == "/":
                    self.site = link
            elif name == "narrow":
                up = self.node(link, 45, type_id=11)
                down = self.node(up["left"], 45, type_id=10)
                self.node(up["right"], 38, type_id=11)
                self.node(down["right"], 38, type_id=10)
                require(not up["flags"] & 512 and down["flags"] & 512, "wrong narrowing conversion")
                self.expr(down["left"], args[0])
            elif name == "field":
                base, field = args
                v = self.node(link, 21, type_id=5 if field == "integer" else 4)
                decl = self.node(v["symbol"], 6, type_id=v["type_id"],
                                 integer={"integer": 0, "kind": 16, "type_id": 48, "aux": 60}[field])
                require(self.name(v) == self.name(decl) == field and
                        self.a.members[self.a.types[17]["declaration"]][field] == decl, "wrong fold field")
                self.expr(self.node(v["left"], 18, integer=23, type_id=17)["left"], base)
            elif name == "borrow":
                self.expr(self.node(link, 18, integer=49)["left"], args[0])
            else:
                self.call(link, name, args[0], args[1:])
        elif expected in self.names:
            symbol, ty = self.names[expected]
            v = self.node(link, 17, symbol=symbol, type_id=ty)
            require(self.name(v) == expected, "wrong floating operand")
        elif expected in CONSTANTS:
            v = self.node(link, 17, type_id=5)
            decl = self.node(row(self.a.symbols, v["symbol"])["node"], 10, symbol=v["symbol"])
            require(self.name(v) == self.name(decl) == expected, "wrong float constant")
            self.node(decl["right"], 12, type_id=5, integer=CONSTANTS[expected])
        elif expected in ("true", "false"):
            self.node(link, 15, type_id=1, integer=int(expected == "true"))
        elif expected == "-1.0e308":
            self.expr(self.node(link, 18, type_id=11, integer=22)["left"], "1.0e308")
        else:
            literal = self.node(link, 13, type_id=11, integer=int(expected[0]))
            require(self.name(literal) == expected, "wrong floating literal")

    def assign(self, v, name, expr):
        self.node(v["id"], 36, integer=36)
        self.expr(v["left"], name)
        self.expr(v["right"], expr)

    def check(self):
        left, _, right, op, ret = self.routine(FOLD, ["p", "o", "node", "n"], [10, 27, 10, 10, 33], BRANCH, PREFIX)
        for v, name in ((left, "left"), (right, "right"), (op, "op")):
            self.bind(v, name)
        self.expr(op["right"], ("field", "n", "integer"))
        branch, = self.children(ret, [27])
        for _ in range(2):
            branch = self.node(branch["third"], 27)
        require(branch["third"] == -1, "unexpected final floating branch")
        self.expr(branch["left"], ("&&", ("==", ("field", "left", "kind"), "N_FLOAT"),
                                 ("==", ("field", "right", "kind"), "N_FLOAT")))
        *locals_, rounding, dispatch, store = self.children(self.node(branch["right"], 11), [10]*4 + [27]*3)
        for decl, (name, value, ty) in zip(locals_, [
                ("a", ("node_float", 11, "left"), 11), ("b", ("node_float", 11, "right"), 11),
                ("value", "0.0", 11), ("valid", "true", 1)], strict=True):
            self.node(decl["id"], 10, type_id=ty)
            self.expr(decl["right"], value)
            self.bind(decl, name)
        self.expr(rounding["left"], ("||", ("==", ("field", "n", "type_id"), "TYPE_F32"),
                                     ("==", ("field", "n", "aux"), "TYPE_F32")))
        require(rounding["third"] == store["third"] == -1, "unexpected conversion fallback")
        for stmt, name in zip(self.children(self.node(rounding["right"], 11), [36, 36]), "ab", strict=True):
            self.assign(stmt, name, ("narrow", name))
        for tag, symbol in zip(("T_PLUS", "T_MINUS", "T_MUL", "T_DIV"), "+-*/", strict=True):
            guard = ("==", "op", tag)
            if tag == "T_DIV":
                guard = ("&&", guard, ("!=", "b", "0.0"))
            self.expr(dispatch["left"], guard)
            set_value, = self.children(self.node(dispatch["right"], 11), [36])
            self.assign(set_value, "value", (symbol, "a", "b"))
            dispatch = self.node(dispatch["third"], 11 if symbol == "/" else 27)
        clear, = self.children(dispatch, [36])
        self.assign(clear, "valid", "false")
        allowed = ("&&", "valid", ("f==", "value", "value"))
        self.expr(store["left"], ("&&", ("&&", allowed, (">", "value", "-1.0e308")), ("<", "value", "1.0e308")))
        write, = self.children(self.node(store["right"], 11), [20])
        self.call(write["id"], "opt_set_float", 0, ["p", "o", "node", "value"])

        _, old, _, replacement, set_bits, _ = self.routine(
            "opt_set_float", ["p", "o", "node", "value"], [20, 10, 20, 10, 20, 36], STORE)
        self.bind(old, "old")
        self.bind(replacement, "replacement")
        self.call(set_bits["id"], "set_node_float", 0, [
            ("borrow", "replacement"), ("opt_float_value", 11, "p", ("field", "old", "type_id"), "value")])

        test, fallback = self.routine("opt_float_value", ["p", "type_id", "value"], [27, 33], NARROW)
        require(test["third"] == -1, "unexpected floating result branch")
        self.expr(test["left"], ("==", ("check_numeric_value_type", 5, "p", "type_id"), "TYPE_F32"))
        cast, = self.children(self.node(test["right"], 11), [33])
        for ret, kind, value in ((cast, 45, ("narrow", "value")), (fallback, 17, "value")):
            result, = self.children(ret, [kind])
            self.expr(result["id"], value)
        return self.site


def collect(a, binary, report):
    roots = {name: root for root, (name, _, _) in a.functions.items() if name in ROUTINES}
    if FOLD not in roots or "opt_set_float" not in roots:
        return None
    require(len(roots) == len(ROUTINES), "missing floating division helpers")
    site = Site(a, roots).check()
    indices = {name: report["wasm"]["functions"][root]["index"] for name, root in roots.items()}
    return dict(roots=roots, indices=indices, site=site, **operation(binary, indices))
