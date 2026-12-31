"""Shared source expression checks and mutation sites for diagnostic callers."""
from diagnostic_call import expect


class Operands:
    def __init__(self, printer, subject, edits):
        self.printer = printer
        self.n = printer.nodes
        self.types = printer.types
        self.symbols = printer.symbols
        self.chain = printer.chain
        self.subject = subject
        self.edits = edits

    def op(self, node, kind, value, ty):
        expect(node["kind"] == kind and node["integer"] == value and node["type_id"] == ty,
               f"changed {self.subject} expression")
        self.edits.append((node, "integer", value + 1))

    def pair(self, node, value, ty=1):
        self.op(node, 19, value, ty)
        return self.n[node["left"]], self.n[node["right"]]

    def ref(self, node, decl):
        owner = self.symbols[decl["symbol"]]
        expect(node["kind"] == 17 and node["symbol"] == decl["symbol"] and owner["node"] == decl["id"]
               and node["type_id"] == decl["type_id"] == owner["type_id"], f"wrong {self.subject} operand")
        self.edits.append((node, "symbol", -1))

    def call(self, node, name, ty, *, widen=None):
        label = self.n[node["left"]]
        callee = self.n[self.symbols[node["symbol"]]["node"]]
        args = self.chain(node["first"])
        actual = [a["type_id"] for a in args]
        formal = [p["type_id"] for p in self.chain(callee["first"])]
        if widen is not None:
            expect(0 <= widen < len(actual) == len(formal) and actual[widen] == 4 and formal[widen] == 5,
                   "expected signed i32 to i64 argument")
            actual[widen] = 5
        expect(node["kind"] == 20 and node["type_id"] == ty and label["kind"] == 17
               and label["symbol"] == node["symbol"] == callee["symbol"] and callee["kind"] == 3
               and self.printer.text(label) == self.printer.text(callee) == name
               and actual == formal,
               f"wrong {self.subject} helper")
        self.edits.append((label, "symbol", -1))
        return callee, args

    def params(self, fn, expected):
        args = self.chain(fn["first"])
        expect([self.printer.type(a["type_id"]) for a in args] == expected
               and all(a["kind"] == 4 and self.symbols[a["symbol"]]["owner"] == fn["id"] for a in args),
               f"unexpected {self.subject} parameter")
        return args

    def statements(self, block):
        expect(block["kind"] == 11, f"expected {self.subject} block")
        return self.chain(block["first"])

    def branch(self, node):
        expect(node["kind"] == 27 and node["third"] == -1, f"changed {self.subject} branch")
        self.edits.append((node, "third", node["right"]))
        action, = self.statements(self.n[node["right"]])
        return self.n[node["left"]], action

    def returns(self, node, fn):
        expect(node["kind"] == 33 and node["symbol"] == fn["symbol"], f"wrong {self.subject} return")
        self.edits.append((node, "symbol", -1))
        value, = self.chain(node["first"])
        return value

    def field(self, node, decl, index, name, size, offset):
        base = self.n[node["left"]]
        layout = self.types[base["type_id"]]
        col = self.chain(layout["first"])[index]
        self.op(base, 18, 23, self.types[decl["type_id"]]["element"])
        self.ref(self.n[base["left"]], decl)
        expect(layout["kind"] == 8 and layout["size"] == size and col["kind"] == 6
               and self.printer.text(col) == name and col["integer"] == offset and node["kind"] == 21
               and node["symbol"] == col["id"] and node["type_id"] == col["type_id"],
               f"wrong {self.subject} field")
        self.edits.extend([(col, "integer", offset + 1), (node, "symbol", -1)])

    def constant(self, expr, name, value):
        expect(expr["symbol"] >= 0, f"missing {self.subject} constant")
        symbol = self.symbols[expr["symbol"]]
        decl = self.n[symbol["node"]]
        expect(symbol["owner"] == -1 and symbol["scope"] == 0 and decl["kind"] == 10
               and decl["flags"] == 256 and decl["type_id"] == 5
               and self.printer.text(expr) == self.printer.text(decl) == name,
               f"wrong {self.subject} constant")
        self.ref(expr, decl)
        literal = self.n[decl["right"]]
        self.op(literal, 12, value, 5)
        self.edits.extend([(decl, "kind", 4), (expr, "type_id", 4), (literal, "kind", 14)])

    def type_table(self, array, program):
        column = self.n[array["left"]]
        self.field(column, program, 5, "types", 374, 20)
        self.op(array, 18, 23, self.types[column["type_id"]]["element"])
        expect(self.printer.type(array["type_id"]) == "[..]Type#180",
               f"wrong {self.subject} type table")

    def type_field(self, expr, program, index, ordinal, name, offset):
        item = self.n[expr["left"]]
        array = self.n[item["left"]]
        self.type_table(array, program)
        expect(item["kind"] == 22 and item["type_id"] == self.types[array["type_id"]]["element"],
               f"wrong {self.subject} type row")
        self.ref(self.n[item["right"]], index)
        row = self.types[item["type_id"]]
        field = self.chain(row["first"])[ordinal]
        expect(row["kind"] == 8 and row["size"] == 180 and field["kind"] == 6 and field["integer"] == offset
               and self.printer.text(field) == name and expr["kind"] == 21 and expr["symbol"] == field["id"]
               and expr["type_id"] == field["type_id"] == 5, f"wrong {self.subject} type field")
        self.edits.extend([(item, "kind", 21), (item, "type_id", 5),
                           (field, "integer", offset + 8), (expr, "symbol", -1)])

    def type_kind(self, query):
        printer, n = self.printer, self.n
        kinds, key = self.params(query, ["&Program", "i64"])

        # Both dispatchers inline these signed checks before the type lookup.
        guard, read = self.statements(n[query["right"]])
        condition, exit_node = self.branch(guard)
        lower, upper = self.pair(condition, 53)
        signed, zero = self.pair(lower, 39)
        self.ref(signed, key)
        self.op(zero, 12, 0, 5)
        high, length = self.pair(upper, 42)
        self.ref(high, key)
        label = n[length["left"]]
        expect(label["symbol"] == length["symbol"] >= 0, "missing type count")
        builtin = printer.symbols[label["symbol"]]
        expect(length["kind"] == 20 and length["type_id"] == 5 and label["kind"] == 17
               and printer.text(label) == printer.tokens[builtin["name_token"]]["text"] == "len"
               and builtin["scope"] == -2 and builtin["node"] == -1, "wrong type count")
        table, = printer.chain(length["first"])
        self.type_table(table, kinds)
        self.constant(self.returns(exit_node, query), "TY_UNKNOWN", 0)
        self.type_field(self.returns(read, query), kinds, key, 0, "kind", 0)
        self.edits.extend([(length, "type_id", 4), (label, "symbol", -1),
                           (signed, "type_id", 4), (high, "type_id", 4), (zero, "type_id", 4)])
