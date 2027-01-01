"""Cross-check the source of each captured Goose function against the IR.

Parse only the supported function grammar. Use byte positions in both
trees, so even repeated occurrences of a name have distinct identities.
The source parser runs without the compiler's tokens, types or grouping.
"""

from bisect import bisect_left
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re

from . import slots
from .capture import TYPES, parameter_name, projected_records
from .layout import describe
from .numeral import integer


# Longest punctuation first. Comments and strings in other declarations
# must hide any apparent function or operator inside them.
TOKEN = re.compile(rb"""
    [\x20\t\r\n]+ | //[^\n]* | /\* | """
    rb'"""[\s\S]*?""" | "(?:[^"\\]|\\.)*" | '
    rb"""'(?:[^'\\]|\\.)*' | [a-zA-Z_][a-zA-Z0-9_]* | 0[xX][a-fA-F0-9_]+ | [0-9][0-9_]*
    | >>= | <<= | \.[!=]= | [!=+*/%<>&^|-]= | -> | :: | \+\+ | -- | && | \|\| | << | >> | \.\. | .
""", re.X)
COMMENT = re.compile(rb"/\*|\*/")
LEVELS = ("||", "&&", "== !=", "< <= > >=", "|", "^", "&", "<< >>", "+ -", "* / %")
PRECEDENCE = {op: i for i, ops in enumerate(LEVELS, 1) for op in ops.split()}


def require(ok, message):
    if not ok:
        raise ValueError(f"source check: {message}")


def tokenize(data, pattern=TOKEN):
    pos = 3 if data.startswith(b"\xef\xbb\xbf") else 0
    while pos < len(data):
        match = pattern.match(data, pos)
        require(match, f"invalid token at byte {pos}")
        start, pos = match.span()
        raw = match[0]
        if raw.isspace() or raw.startswith(b"//"):
            continue
        if raw == b"/*":
            depth = 1
            for mark in COMMENT.finditer(data, pos):
                depth += 1 if mark[0] == b"/*" else -1
                if depth == 0:
                    pos = mark.end()
                    break
            require(depth == 0, f"unterminated block comment at byte {start}")
            continue
        yield start, raw.decode("utf8")
    yield len(data), ""


@lru_cache(maxsize=128)
def read_tokens(data):
    """Read a file once for all the functions that it declares."""
    return tuple(tokenize(data))


class Source:
    def __init__(self, data):
        self.tokens = list(read_tokens(data))
        self.lines = [0, *(m.end() for m in re.finditer(rb"\n", data))]
        self.size = len(data)

    def locate(self, row):
        line, column = row["line"], row["column"]
        require(1 <= line <= len(self.lines) and column >= 1, "invalid source coordinates")
        offset = self.lines[line - 1] + column - 1
        end = self.lines[line] if line < len(self.lines) else self.size
        i = bisect_left(self.tokens, (offset,))
        require(offset < end and self.tokens[i] == (offset, row["text"]),
                f"token at line {line}, column {column} differs from source")
        return i


class Parser:
    """Independent precedence parser. Tokens are (byte offset, spelling)."""

    def __init__(self, source, start):
        self.tokens = source.tokens
        self.i = start

    @property
    def text(self):
        return self.tokens[self.i][1]

    def take(self, expected=None):
        token = self.tokens[self.i]
        require(token[1] and (expected is None or expected == token[1]),
                f"expected {expected!r} at byte {token[0]}, found {token[1]!r}")
        self.i += 1
        return token

    def accept(self, expected):
        if self.text == expected:
            self.take()
            return True
        return False

    def name(self):
        token = self.take()
        require(re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*", token[1]), f"expected name at byte {token[0]}")
        return token

    def type_name(self):
        prefix = "const " if self.accept("const") else ""
        name = prefix + self.name()[1]
        if self.accept("["):
            if self.accept(":"):
                name += "[:]"
            elif self.text.isdecimal():
                name += "[" + self.take()[1] + "]"
            else:
                self.take(">")
                self.take("..")
                name += "[>..]"
            self.take("]")
            if name == "u8[:]" and self.accept("["):
                self.take(":")
                self.take("]")
                name += "[:]"
        if self.accept("&"):
            name += "&"
        return name

    def series(self, item, stop):
        values = []
        while self.text != stop:
            values.append(item())
            if not self.accept(","):
                break
        return tuple(values)

    def parameter(self):
        name = self.name()
        self.take(":")
        ty = self.type_name()
        if self.accept("="):
            return name, ty, self.expression()
        return name, ty

    def signature(self, type_args=()):
        self.take("fn")
        name = self.name()
        if type_args:
            self.take("<")
            names = self.series(self.name, ">")
            self.take(">")
            require([v[1] for v in names] == [n for n, _ in type_args], "different generic parameters")
        self.take("(")
        params = self.series(self.parameter, ")")
        self.take(")")
        results = self.series(self.type_name, "{") if self.accept("->") else ()
        return name, params, results

    def function(self, type_args=()):
        return (*self.signature(type_args), self.block())

    def initializer(self):
        name = None
        if self.tokens[self.i + 1][1] == ":":
            name = self.name()
            self.take(":")
        return name, self.expression()

    def binding(self):
        name = self.name()
        if self.accept(":"):
            return name, self.type_name()
        return name

    def declaration(self):
        mutable = self.take()[1] == "var"
        names = self.series(self.binding, "=")
        self.take("=")
        value = self.expression()
        self.take(";")
        return "decl", mutable, names, value

    def block(self):
        brace = self.take("{")
        items = []
        while not self.accept("}"):
            if self.text in ("let", "var"):
                items.append(self.declaration())
                continue
            if self.text in ("break", "continue"):
                items.append(("jump", self.take()))
                self.take(";")
                continue
            if self.text == "return":
                token = self.take()
                values = self.series(self.expression, ";")
                self.take(";")
                items.append(("return", token, values))
                continue
            value = self.expression()
            if self.text in ("=", "-=", "+=", "++", "--", ">>=", "^=", "*=", "/=", "|=", "&=", "<<="):
                op = self.take()
                rhs = None if op[1] in ("++", "--") else self.expression()
                value = ("update", op, value, rhs)
            items.append(value)
            if self.text != "}" and value[0] not in ("if", "while", "for", "loop", "block"):
                self.take(";")
            else:
                self.accept(";")
        return "block", brace, tuple(items)

    def expression(self):
        if self.text == "for":
            token = self.take()
            names = self.series(self.name, "in")
            self.take("in")
            source = self.binary(1, restricted=True)
            if self.accept(".."):
                source = "range", token, source, self.binary(1, restricted=True)
            return "for", token, names, source, self.block()
        if self.text == "loop":
            return "loop", self.take(), self.block()
        if self.text in ("if", "while"):
            token = self.take()
            test = self.binary(1, restricted=True)
            body = self.block()
            other = None
            if token[1] == "if" and self.accept("else"):
                other = self.expression() if self.text == "if" else self.block()
            return token[1], token, test, body, other
        if self.text == "{":
            return self.block()
        return self.binary(1)

    def binary(self, minimum, restricted=False):
        left = self.unary(restricted)
        while (level := PRECEDENCE.get(self.text, 0)) >= minimum:
            token = self.take()
            left = ("binary", token, left, self.binary(level + 1, restricted))
        return left

    def unary(self, restricted):
        if self.text in ("-", "!", "~"):
            token = self.take()
            value = self.unary(restricted)
            if token[1] == "-" and value[0] == "integer" and value[2] == 1 << 63:
                return "integer", token, -(1 << 63)
            return "unary", token, value
        if self.accept("("):
            value = self.expression()
            self.take(")")
        elif self.text == "[":
            token = self.take()
            items = self.series(self.expression, "]")
            if self.accept(";"):
                require(len(items) == 1, "expected a single repeated value")
                value = ("repeat", token, items[0], self.expression())
            else:
                value = ("array", token, items)
            self.take("]")
        elif self.text.startswith('"'):
            value = ("string", self.take())
        elif self.text in ("true", "false"):
            value = ("bool", self.take())
        elif self.text and (self.text[0].isdigit() or self.text[0] == "'"):
            token = self.take()
            value = ("integer", token, integer(token[1]))
        else:
            name = self.name()
            if self.accept("("):
                value = ("call", name, self.series(self.expression, ")"))
                self.take(")")
            elif not restricted and self.text == "{":
                value = ("product", self.take(), name, self.series(self.initializer, "}"))
                self.take("}")
            else:
                value = ("name", name)
        while True:
            if self.accept("."):
                field = self.name()
                if self.accept("("):
                    value = ("call", field, (value, *self.series(self.expression, ")")))
                    self.take(")")
                else:
                    value = ("member", field, value)
            elif self.text == "as":
                value = ("cast", self.take(), value, self.accept("!"), self.type_name())
            elif self.text == "[":
                token = self.take()
                lo = None if self.text == ".." else self.expression()
                if self.accept(".."):
                    hi = None if self.text == "]" else self.expression()
                    value = ("slice", token, value, lo, hi)
                else:
                    value = ("index", token, value, lo)
                self.take("]")
            else:
                return value


@lru_cache(maxsize=64)
def source_file(data):
    return Source(data)


def without_names(body, names):
    """The parsed body in which these names for slices are the slices, as trusted/names.py reads them.

    Each declaration goes, and each use becomes the expression that it names.
    The result has these expressions beside the body.
    """
    values = {}

    def visit(tree):
        if not isinstance(tree, tuple):
            return tree
        if len(tree) == 2 and tree[0] == "name" and tree[1][1] in values:
            return values[tree[1][1]]
        out = []
        for part in tree:
            if (isinstance(part, tuple) and len(part) == 4 and part[0] == "decl" and len(part[2]) == 1
                    and part[2][0][1] in names):
                _, mutable, ((_, name),), value = part
                require(not mutable and value[0] == "member" and value[2][0] == "name", "expected a name for a field")
                require(name not in values, f"{name} is declared twice")
                values[name] = value
                continue
            out.append(visit(part))
        return tuple(out)

    changed = visit(body)
    require(set(values) == set(names), "a name for a slice is not declared")
    return changed, list(values.values())


class Checked:
    """Retain the source-visible structure of a checked function."""

    def __init__(self, evidence, rows, sources):
        self.nodes = {n["id"]: n for n in evidence["nodes"]}
        self.tokens = {t["id"]: t for t in rows["tokens"]}
        self.sources = sources
        self.borrow_types = {v["node"]: v["type"] for v in evidence["symbols"].values()
                             if v["type"].endswith("&")}
        self.constants = {c["name"]: int(i) for i, c in evidence.get("constants", {}).items()}
        for g in evidence.get("globals", []):
            require(g["name"] not in self.constants, "ambiguous global name")
            self.constants[g["name"]] = g["symbol"]
        # The record of the module variables is not in the source. Its token
        # marks the parameter, the arguments and the references to it.
        records = {r["declaration"] for f in evidence["functions"] for r in projected_records(f) if r.get("variables")}
        require(len(records) <= 1, "more than one record of module variables")
        self.hidden = {self.nodes[i]["token"] for i in records}
        self.targets = {n["symbol"]: self.tokens[n["token"]]["text"] for n in self.nodes.values()
                        if n["kind"] == 3}
        self.defaults = {n["symbol"]: [(self.nodes.get(p["right"]), p["type_id"])
                                       for p in self.children(n["first"])]
                         for n in self.nodes.values() if n["kind"] == 3}
        self.builtins = {s["id"]: self.tokens[s["name_token"]]["text"] for s in rows["symbols"]
                         if s["flags"] & 64 and s["name_token"] in self.tokens}
        self.row_constructors = {c["item"]: c["declaration"] for f in evidence["functions"]
                                 for k in ("row_constructor", "fill_constructor") if (c := f.get(k))}
        self.row_constructors.update((c["item"], c["declaration"]) for f in evidence["functions"]
                                     for c in f.get("built", {}).get("literals", []))
        self.types = {t["id"]: t for t in rows["types"]}
        for f in evidence["functions"]:
            for c in f.get("packed_constructors", []) + f.get("placed", {}).get("literals", []):
                self.row_constructors[c["item"]] = c["declaration"]
        self.bindings = {}
        self.positions, self.outer = {}, {}
        for i, t in self.tokens.items():
            if i in self.hidden:
                continue
            source = sources[t["source"]]
            if "outer" in t:
                # Two names for a field of a record that is stored in another one.
                outer, name = t["outer"], t["text"].removeprefix(t["outer"]["text"] + ".")
                require(name != t["text"] and outer["source"] == t["source"], "invalid names of an inner field")
                self.outer[i] = source.locate(outer)
                t = t | {"text": name}
            self.positions[i] = source.locate(t)

    def at(self, n):
        i = n["token"]
        require(self.tokens[i]["source"] == self.module, f"node {n['id']} outside source module")
        return self.sources[self.module].tokens[self.positions[i]]

    def children(self, head):
        seen = set()
        while head != -1:
            require(head not in seen, "cyclic node list")
            seen.add(head)
            if self.nodes[head]["token"] not in self.hidden:
                yield self.nodes[head]
            head = self.nodes[head]["next"]

    def field_type(self, ty):
        if ty in TYPES:
            return TYPES[ty][0]
        t = self.types[ty]
        if t["kind"] == 8:
            return self.tokens[self.nodes[t["declaration"]]["token"]]["text"]
        require(t["kind"] == 5 and t["array_kind"] == 0, "expected fixed array field")
        return f"{TYPES[t['element']][0]}[{t['count']}]"

    def row_fields(self, index, parts):
        # A synthesized argument belongs to the struct declaration, which
        # may be imported. Only explicit arguments occur at the call site.
        decl = self.nodes[self.row_constructors[index]]
        caller = self.module
        try:
            parser = self.parser(decl)
            parser.take("struct")
            require(parser.name() == self.at(decl), "wrong row declaration")
            parser.take("{")
            for field, part in zip(self.children(decl["first"]), parts, strict=True):
                require(parser.name() == self.at(field), "wrong row field order")
                parser.take(":")
                require(parser.type_name() == self.field_type(field["type_id"]), "wrong row field type")
                default = parser.expression() if parser.accept("=") else None
                if part["flags"] & (1 << 24):
                    require(default is not None and default == self.shape(part["right"]),
                            "row default differs from source")
                if field["next"] != -1:
                    parser.take(",")
            parser.accept(",")
            parser.take("}")
        finally:
            self.module = caller
        # The checked constructor lists fields by ordinal. Restore source
        # order for named arguments after checking that each is pure.
        return tuple(sorted((self.at(v), self.shape(v["right"])) for v in parts
                            if not v["flags"] & (1 << 24)))

    def copied_default(self, expected, actual, ty):
        # The checked argument points to the exact declaration tokens,
        # even across modules. Only its type and sibling link may differ
        # among the value and structural fields checked here.
        def same(a, b):
            return (a and b and b["type_id"] == ty and a["type_id"] in (-1, ty)
                    and all(b[k] == a[k] for k in ("kind", "token", "integer"))
                    and all(a[k] == b[k] == -1 for k in
                            ("right", "third", "first", "symbol", "coerced_type", "captures", "aux")))

        if not same(expected, actual):
            return False
        if expected["kind"] == 18:
            lhs = self.nodes.get(expected["left"])
            rhs = self.nodes.get(actual["left"])
            return (ty == 5 and expected["integer"] == 22 and same(lhs, rhs)
                    and lhs["kind"] == 12 and lhs["left"] == rhs["left"] == lhs["next"] == rhs["next"] == -1)
        return expected["kind"] in (12, 14, 15) and expected["left"] == actual["left"] == -1

    def shape(self, index):
        if index == -1:
            return None
        n = self.nodes[index]
        k = n["kind"]
        token = self.at(n)
        left, right = n["left"], n["right"]
        items = self.children(n["first"])
        if k == 10:
            names = tuple(items) or (n,)
            value = self.shape(right)
            self.bindings.update({self.at(v)[1]: v["symbol"] for v in names})
            labels = tuple(map(self.at, names))
            if index in self.borrow_types:
                require(len(labels) == 1 and value[0] == "index", "expected an indexed row borrow")
                labels = ((labels[0], self.borrow_types[index]),)
            if value and value[0] == "array":
                require(len(labels) == 1, "expected a single fixed array binding")
                # The capture of a growing array records its type, other captures may leave it out.
                label = self.nodes.get(left)
                if label and label["kind"] == 39 and label["integer"] == 3:
                    array = self.types[n["type_id"]]
                    element = array["element"]
                    require(array["kind"] == 5 and array["array_kind"] == 3 and label["type_id"] == n["type_id"]
                            and (element in (5, 6) or self.types[element]["kind"] == 8),
                            "expected a growing array of integers, bytes or records")
                    spelling = self.field_type(element) + "[>..]"
                else:
                    element = self.nodes[self.nodes[right]["first"]]["type_id"]
                    spelling = f"{TYPES[element][0] if element in (10, 11) else 'u8'}[{len(value[2])}]"
                labels = ((labels[0], spelling),)
            elif value and value[0] == "repeat":
                require(len(labels) == 1 and value[3][0] == "integer", "expected a fixed repeat count")
                labels = ((labels[0], self.field_type(n["type_id"])),)
            elif left != -1 and n["type_id"] in TYPES:
                require(len(labels) == 1, "expected one typed binding")
                labels = ((labels[0], TYPES[n["type_id"]][0]),)
            return "decl", bool(n["flags"] & 1), labels, value
        if k == 11:
            outer = self.bindings.copy()
            body = tuple(self.shape(v["id"]) for v in items)
            self.bindings = outer
            return "block", token, body
        if k == 14:
            return "string", token
        if k == 12:
            # The IR transports the bits of a u64 in a signed field.
            # Compare the source spelling with the full unsigned integer.
            x = n["integer"]
            if n["type_id"] == 9 and -(1 << 63) <= x < 0:
                x += 1 << 64
            return "integer", token, x
        if k == 15:
            return "bool", token
        if k == 17:
            symbol = self.bindings.get(token[1], self.constants.get(token[1]))
            require(symbol == n["symbol"], f"{token[1]} at byte {token[0]} resolves to a different binding")
            return "name", token
        if k == 18:
            # The type checker inserts dereferences for borrowed records.
            if (n["integer"] == 49 and n["flags"] & (1 << 34) and self.nodes[left]["kind"] in (17, 21)
                    and n["token"] == self.nodes[left]["token"]):
                return self.shape(left)
            if n["integer"] == 49 and token[1] == "[" and self.nodes[left]["kind"] == 22:
                return self.shape(left)
            if n["integer"] == 23 and token[1] != "*":
                return self.shape(left)
            return "unary", token, self.shape(left)
        if k == 19:
            return "binary", token, self.shape(left), self.shape(right)
        if k == 20:
            target = self.targets.get(n["symbol"])
            if target is not None:
                formal = self.defaults[n["symbol"]]
                items = list(items)
                while items and len(items) <= len(formal):
                    default, ty = formal[len(items) - 1]
                    if not default or default["token"] != items[-1]["token"]:
                        break
                    actual = items.pop()
                    require(self.copied_default(default, actual, ty), "wrong omitted argument")
            args = tuple(self.shape(v["id"]) for v in items)
            if target is None:
                require(token[1] in ("len", "push", "append", "format", "resize", "clear", "pop", "bytes_of")
                        and token[1] == self.builtins.get(n["symbol"]),
                        "unexpected builtin name")
                pos = self.positions[n["token"]]
                origin = self.sources[self.module].tokens
                if token[1] == "len" and origin[pos - 1][1] == "." and origin[pos + 1][1] != "(":
                    require(len(args) == 1, "invalid length receiver")
                    return "member", token, args[0]
            else:
                require(token[1] == target, f"call at byte {token[0]} names a different function")
            return "call", token, args
        if k == 21 and self.nodes[left]["token"] in self.hidden:
            variable = self.nodes[n["symbol"]]
            require(token[1] not in self.bindings and token[1] == self.tokens[variable["token"]]["text"],
                    f"{token[1]} at byte {token[0]} is not a module variable")
            self.check_variable(variable)
            return "name", token
        if k == 21:
            if n["token"] in self.outer:
                return "member", token, ("member", self.sources[self.module].tokens[self.outer[n["token"]]], self.shape(left))
            return "member", token, self.shape(left)
        if k == 22:
            return "index", token, self.shape(left), self.shape(right)
        if k == 23:
            return "slice", token, self.shape(left), self.shape(right), self.shape(n["third"])
        if k == 24:
            return "array", token, tuple(self.shape(v["id"]) for v in items)
        if k == 25:
            return "repeat", token, self.shape(n["first"]), self.shape(right)
        if k == 26:
            if index in self.row_constructors:
                fields = self.row_fields(index, list(items))
            else:
                fields = tuple((self.at(v) if v["token"] != -1 else None, self.shape(v["right"])) for v in items)
            return "product", token, self.at(self.nodes[left]), fields
        if k in (27, 28):
            return ("if" if k == 27 else "while"), token, self.shape(left), self.shape(right), self.shape(n["third"])
        if k == 46:
            return "range", token, self.shape(left), self.shape(right)
        if k == 29:
            data = self.shape(left)
            saved = self.bindings.copy()
            names = tuple(items)
            self.bindings.update({self.at(v)[1]: v["symbol"] for v in names})
            body = self.shape(right)
            self.bindings = saved
            return "for", token, tuple(map(self.at, names)), data, body
        if k == 30:
            return "loop", token, self.shape(right)
        if k == 33:
            args = tuple(self.shape(v["id"]) for v in items)
            if token[1] == "return":
                return "return", token, args
            require(len(args) == 1, "invalid implicit return")
            return args[0]
        if k in (34, 35):
            require(token[1] == ("break" if k == 34 else "continue"), "wrong loop jump")
            return "jump", token
        if k == 36:
            return "update", token, self.shape(left), self.shape(right)
        if k == 45:
            return "cast", token, self.shape(left), bool(n["flags"] & 512), TYPES[n["type_id"]][0]
        raise ValueError(f"source check: unsupported expression {k}")

    def parser(self, decl):
        t = decl["token"]
        self.module = self.tokens[t]["source"]
        start = self.positions[t] - 1
        require(start >= 0, "missing declaration keyword")
        return Parser(self.sources[self.module], start)

    def check_function(self, f, wasm=False, *, specialization=False):
        decl = self.nodes[f["root"]]
        parser = self.parser(decl)
        # parse_function permits modifiers between export and fn. Walk
        # back from this exact declaration, past comments already lexed.
        i = parser.i
        while i and parser.tokens[i - 1][1] in ("trusted", "checkfree", "simd", "inline", "recursive", "coro"):
            i -= 1
        alias = parser.tokens[i - 1][1] if i and parser.tokens[i - 1][1].startswith('"') else None
        if alias:
            i -= 1
        exported = bool(i and parser.tokens[i - 1][1] == "export")
        require(exported == bool(decl["flags"] & 4), "export flag differs from source")
        type_args = f.get("type_args", ())
        parsed = parser.function(type_args)
        name = parsed[0][1]
        require(name == f["function"], "function name differs from source")
        if "names" in f:
            body, fields = without_names(parsed[3], f["names"])
            parsed = (*parsed[:3], body)
            self.check_unchanged(decl, fields)
        if wasm and exported and alias:
            require(alias == f'"{name}"', "unsupported Wasm export alias")
        params = tuple((self.at(p), parameter_name(f, p["type_id"])) +
                       ((self.shape(p["right"]),) if p["right"] >= 0 else ())
                       for p in self.children(decl["first"]))
        if "frozen_receiver" in f:
            # Only the declaration uses the original spelling. The body and
            # Wasm linkage keep the checked instance's read-only parameter.
            spelling = f["frozen_receiver"]
            require((f["index"] or specialization) and decl["origin"] >= 0 and params
                    and params[0][1:] == ("const " + spelling,),
                    "wrong read-only receiver")
            params = ((params[0][0], spelling), *params[1:])
        rows = dict([f["row_result"]]) if "row_result" in f else {}
        results = tuple("u8[:]" if f.get("slice_result") == k else TYPES[k][0] if k in TYPES else rows[k] if k in rows
                        else (f.get("product") or f["built"])["name"] for k in f["results"])
        if type_args:
            # Compare the template spelling as well as the inferred
            # concrete types. The body is still checked expression by expression.
            actual = {name: TYPES[k][0] for name, k in type_args}
            words = tuple(self.at(self.nodes[v["left"]])[1] for v in self.children(decl["first"]))
            outputs = tuple(self.at(v)[1] for v in self.children(decl["left"]))
            require(tuple(actual.get(w, w) for w in words) == tuple(v[1] for v in params)
                    and tuple(actual.get(w, w) for w in outputs) == results,
                    "generic type arguments differ from the checked signature")
            params = tuple((v[0], w) for v, w in zip(params, words))
            results = outputs
        self.bindings = {self.at(v)[1]: v["symbol"] for v in self.children(decl["first"])}
        # The proof of such a callee checks its body. The module check compares both proofs.
        body = parsed[3] if "known" in f else self.shape(decl["right"])
        if "unreachable_return" in f:
            # A terminal word scan has only returns and a backedge. The
            # compiler also retains the detached return in its parse rows.
            kind, brace, items = body
            require(kind == "block" and items and items[-1][0] == "loop", "expected a terminal loop")
            body = kind, brace, (*items, self.shape(f["unreachable_return"]))
        expected = self.at(decl), params, results, body
        require(parsed == expected, f"{f['function']} differs from checked syntax")
        return [name] if exported else []

    def check_unchanged(self, decl, fields):
        """No captured function stores to these fields of parameters, to a whole record or through a reference to a slice."""
        params = {self.at(p)[1] for p in self.children(decl["first"])}
        require(all(base[1][1] in params for _, _, base in fields), "a name for a slice of another record than a parameter")
        stored = [self.nodes[n["left"]] for n in self.nodes.values() if n["kind"] == 36]
        require(not any(n["kind"] == 51 for n in self.nodes.values()), "a multiple assignment beside a name for a slice")
        for n in stored:
            ty = self.types[n["type_id"]]
            behind = self.types[ty["element"]] if ty["kind"] == 7 else None
            require((behind or ty)["kind"] != 8 and not (behind and behind["kind"] == 6),
                    "a record or a slice behind a reference changes beside a name for a slice")
        # A field of a record inside another one has a name of two parts. The store can name either.
        last = lambda name: name.rpartition(".")[2]
        require(not {last(self.tokens[n["token"]]["text"]) for n in stored if n["kind"] == 21} & {last(field[1]) for _, field, _ in fields},
                "a slice with a name changes")

    def check_slot_helper(self, helper):
        """A template instance has no spelling of its own. Compare the template."""
        parser = self.parser(self.nodes[helper])
        name = slots.spelling(parser.tokens, parser.i)
        require(name == self.tokens[self.nodes[helper]["token"]]["text"], "slot helper name differs from source")

    def check_variable(self, field):
        """The declaration of a module variable, whose type and initial value the proof does not use."""
        source, place = self.sources[self.tokens[field["token"]]["source"]], self.positions[field["token"]]
        depth = 0
        for _, text in source.tokens[:place]:
            depth += (text in ("{", "(", "[")) - (text in ("}", ")", "]"))
        require(place and source.tokens[place - 1][1] == "var" and depth == 0, "expected a mutable module variable")

    def check_intrinsic(self, root, link):
        decl = self.nodes[root]
        parser = self.parser(decl)
        if decl["left"] == -1:
            require(parser.i > 0 and parser.tokens[parser.i - 1][1] == "extern",
                    "missing external stream declaration")
        name, params, results = parser.signature()
        param = self.nodes[decl["first"]]
        returns = () if decl["left"] == -1 else (TYPES[self.nodes[decl["left"]]["type_id"]][0],)
        require(name == self.at(decl) and params == ((self.at(param), TYPES[param["type_id"]][0]),)
                and results == returns, "intrinsic signature mismatch")
        parser.take("=")
        source = self.sources[self.module]
        require(link["source"] == self.module and source.locate(link) == parser.i, "intrinsic link mismatch")
        parser.take(link["text"])
        parser.take(";")

    def check_constant(self, c):
        decl = self.nodes[c["declaration"]]
        parsed = self.parser(decl).declaration()
        require(parsed == self.shape(decl["id"]), f"{c['name']} differs from checked syntax")


def check_syntax(evidence, rows, data, target=None, *, specialization=False):
    sources = {i: source_file(raw) for i, raw in data.items()}
    checked = Checked(evidence, rows, sources)
    functions = evidence["functions"]
    exports = [checked.check_function(f, target is not None, specialization=specialization) for f in functions]
    if "helper" in functions[0].get("extension", {}):
        checked.check_slot_helper(functions[0]["extension"]["helper"])
    # An inlined array helper has no function of its own in the capture.
    for f in evidence.get("inlined", []):
        checked.check_function(f)
    if target is not None:
        # audit_layout independently reads each export list from Module.wasm.
        # Inlining can remove callees. Only compare bodies still present.
        require(exports[0] == target["exports"], "Wasm entry exports differ from source")
        for entry in target.get("callees", []):
            if entry.get("runtime"):
                continue
            signature = {key: entry[key] for key in ("name", "parameters", "results")}
            matches = [names for f, names in zip(functions[1:], exports[1:]) if describe(f) == signature]
            require(matches and all(names == entry["exports"] for names in matches),
                    "Wasm callee exports differ from source or are ambiguous")
    for c in (*evidence.get("constants", {}).values(), *evidence.get("globals", [])):
        checked.check_constant(c)
    for root, link in evidence.get("intrinsics", {}).items():
        checked.check_intrinsic(int(root), link)


def indices(rows):
    return sorted({t["source"] for t in rows["tokens"]})


def collect(rows, paths):
    used = indices(rows)
    require(all(type(i) is int and 0 <= i < len(paths) for i in used), "unknown source index")
    return {i: Path(paths[i]).read_bytes() for i in used}


def write_sources(folder, captured, receipt):
    # Archive complete files so the bytes can be checked against their
    # original SHA-256 digests, even if the checkout no longer exists.
    data = collect(captured.checked_rows, list(receipt["sources_sha256"]))
    payload = {i: text.decode() for i, text in data.items()}
    (folder / "Sources.json").write_text(json.dumps(payload, ensure_ascii=False) + "\n")


def replay_sources(folder, receipt):
    """Only read archived files in this mode. Receipt paths are labels."""
    evidence = json.loads((folder / "capture.json").read_text())
    rows = json.loads((folder / "CheckedRows.json").read_text())
    sources = json.loads((folder / "Sources.json").read_bytes())
    hashes = receipt["sources_sha256"]
    paths = list(hashes)
    used = indices(rows)
    require(list(sources) == list(map(str, used)), "wrong source inventory")
    data = {}
    for i in used:
        require(type(i) is int and 0 <= i < len(paths), "unknown source index")
        raw = sources[str(i)].encode()
        require(hashlib.sha256(raw).hexdigest() == hashes[paths[i]], f"source {i} hash mismatch")
        data[i] = raw
    root = evidence["functions"][0]["source"]
    require(root in data and paths[root] == receipt.get("module", receipt["source"]),
            "wrong source for entry point")
    check_syntax(evidence, rows, data, receipt.get("wasm"))
