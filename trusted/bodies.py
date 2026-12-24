"""Compare every expression of every function body with its checked IR.

Parse each body from the original bytes, without the compiler's tokens or
tree, and walk both trees together. Every source expression must have one
node at its position, with the same operator, operands and order. Nodes
that the checker adds are accepted only in the forms listed here.
"""
from collections import Counter

from . import syntax
from .capture import chain, row
from .frontend import require
from .numeral import integer

BINARY = {"+": 21, "-": 22, "*": 23, "/": 24, "%": 25, "==": 37, "!=": 38, "<": 39, ">": 40, "<=": 41,
          ">=": 42, "<<": 43, ">>": 44, "&": 49, "|": 50, "^": 51, "&&": 52, "||": 53}
UNARY = {"-": 22, "!": 47, "~": 48, "&": 49}
ASSIGN = {"=": 36, "+=": 26, "-=": 27, "*=": 28, "/=": 29, "%=": 30, "&=": 31, "|=": 32, "^=": 33,
          "++": 34, "--": 35, "<<=": 45, ">>=": 46}

# Node flags.
VAR, WRAPPING, IMPLICIT, MULTI, DEFAULT, SYNTHETIC, PROPERTY, RESULT = (
    1 << b for b in (0, 9, 11, 23, 24, 34, 39, 41))
# Results of the checker's own analyses: tail position, checked, reachable,
# reference context and diverging. The backends rely on them. They are not
# compared here and stay trusted.
ANALYSIS = sum(1 << b for b in (6, 8, 13, 35, 36))
EXTERN, GENERIC, UNSIGNED, BOUNDS_PROVEN = 1 << 3, 1 << 7, 1 << 9, 1 << 14
RETURNS = 1 << 37
FLAGS = {4: 0, 10: VAR | MULTI | SYNTHETIC, 11: SYNTHETIC, 12: UNSIGNED | SYNTHETIC, 18: SYNTHETIC, 20: PROPERTY,
         22: BOUNDS_PROVEN | SYNTHETIC, 33: IMPLICIT, 38: 4, 39: 4, 40: 6, 45: WRAPPING, 48: DEFAULT | RESULT}
# Kinds whose integer holds a value or an operator.
PAYLOAD = {12, 13, 15, 18, 19, 36, 39, 46, 49}


class Parser:
    """Read one body. A tree node is (tag, token index, *children)."""

    def __init__(self, tokens, start):
        self.tokens = tokens
        self.i = start

    @property
    def text(self):
        return self.tokens[self.i][1]

    def ahead(self, n=1):
        return self.tokens[self.i + n][1]

    def fail(self, message):
        raise ValueError(f"{message} at byte {self.tokens[self.i][0]}, found {self.text!r}")

    def take(self, expected=None):
        if not self.text or expected is not None and self.text != expected:
            self.fail(f"expected {expected!r}")
        self.i += 1
        return self.i - 1

    def accept(self, expected):
        if self.text != expected:
            return False
        self.i += 1
        return True

    def touching(self):
        """No space between the previous token and this one."""
        offset, text = self.tokens[self.i - 1]
        return offset + len(text) == self.tokens[self.i][0]

    def name(self):
        if not (self.text[:1].isalpha() or self.text[:1] == "_"):
            self.fail("expected a name")
        return self.take()

    def items(self, item, stop):
        found = []
        while self.text != stop:
            found.append(item())
            if not self.accept(","):
                break
        self.take(stop)
        return found

    def type(self):
        """Constness belongs to the innermost reference or slice suffix."""
        const = self.accept("const")
        ty = ["type", self.name(), False]
        while self.text in ("[", "&", "?"):
            at = self.take()
            form, size = self.tokens[at][1], None
            if form == "[":
                if self.accept(":"):
                    form = "[:]"
                elif self.accept(">"):
                    self.take("..")
                    form = "[>..]"
                else:
                    size = self.expression()
                self.take("]")
            elif form == "&" and self.accept("?"):
                form = "&?"
            ty = ["suffix", at, const and form != "[" and form != "[>..]", form, ty, size]
            const = const and not ty[2]
        if const:
            self.fail("unsupported const type")
        return ty

    def block(self):
        start = self.take("{")
        found = []
        tail = False
        while not self.accept("}"):
            require(not tail, "statement after a block value")
            if self.text in ("let", "var"):
                found.append(self.variable())
                self.take(";")
                continue
            value = self.expression()
            if self.text == "." and self.ahead() == "=":
                at = self.take()
                self.take("=")
                value = "rebind", at, value, self.expression()
                self.take(";")
            elif self.text in ASSIGN:
                at = self.take()
                right = None if self.tokens[at][1] in ("++", "--") else self.expression()
                value = "assign", at, value, right
                self.take(";")
            elif self.text == ",":
                at, targets = self.i, [value]
                while self.accept(","):
                    targets.append(self.expression())
                self.take("=")
                value = "assign_all", at, targets, self.expression()
                self.take(";")
            elif self.text == ";":
                self.take()
            elif self.text == "}":
                tail = True
            elif value[0] not in ("if", "while", "for", "loop", "block"):
                self.fail("expected ;")
            found.append(value)
        return "block", start, found, tail

    def variable(self):
        mutable = self.tokens[self.take()][1] == "var"
        names = [self.name()]
        while self.accept(","):
            names.append(self.name())
        ty = self.type() if self.accept(":") else None
        value = self.expression() if self.accept("=") else None
        return "variable", names[0], mutable, names, ty, value

    def expression(self, restricted=False):
        at, text = self.i, self.text
        if text == "if":
            self.take()
            test = self.expression(True)
            yes = self.block()
            no = None
            if self.accept("else"):
                no = self.expression() if self.text == "if" else self.block()
            return "if", at, test, yes, no
        if text == "{":
            return self.block()
        if text == "while":
            self.take()
            return "while", at, self.expression(True), self.block()
        if text == "loop":
            self.take()
            return "loop", at, self.block()
        if text == "for":
            self.take()
            names = [self.name()]
            while self.accept(","):
                names.append(self.name())
            self.take("in")
            source = self.expression(True)
            if self.accept(".."):
                source = "range", at, source, self.expression(True)
            return "for", at, names, source, self.block()
        if text == "return":
            self.take()
            values = []
            if self.text not in (";", "}"):
                values.append(self.expression(restricted))
                while self.accept(","):
                    values.append(self.expression(restricted))
            return "return", at, values
        if text in ("break", "continue"):
            self.take()
            if self.text not in (";", "}"):
                self.fail("unsupported loop value")
            return text, at
        return self.binary(1, restricted)

    def binary(self, minimum, restricted):
        left = self.unary(restricted)
        while (level := syntax.PRECEDENCE.get(self.text, 0)) >= minimum:
            at = self.take()
            left = "binary", at, left, self.binary(level + 1, restricted)
        return left

    def unary(self, restricted):
        if self.text in UNARY:
            at = self.take()
            value = self.unary(restricted)
            minimum = self.tokens[at][1] == "-" and value == ("integer", at + 1)
            if minimum and integer(self.tokens[at + 1][1]) == 1 << 63:
                return "integer", at
            return "unary", at, value
        return self.postfix(self.primary(restricted), restricted)

    def call(self, name, receiver=None):
        self.take("(")
        args = self.items(self.expression, ")")
        return "call", name, receiver, args

    def postfix(self, value, restricted):
        while True:
            if self.text == "." and self.ahead() == "=":
                # The tokens of the declaration check split .= in two.
                return value
            if self.accept("."):
                name = self.name()
                if self.text == "(":
                    value = self.call(name, value)
                else:
                    value = "member", name, value
            elif self.text == "[":
                at = self.take()
                low = None if self.text == ".." else self.expression()
                if self.accept(".."):
                    high = None if self.text == "]" else self.expression()
                    value = "slice", at, value, low, high
                else:
                    value = "index", at, value, low
                self.take("]")
            elif self.text == "as":
                at = self.take()
                unchecked = self.accept("!")
                value = "cast", at, value, unchecked, self.type()
            else:
                return value

    def initializer(self):
        name = None
        if self.ahead() == ":":
            name = self.name()
            self.take(":")
        return name, self.expression()

    def primary(self, restricted):
        at, text = self.i, self.text
        if self.accept("("):
            value = self.expression()
            self.take(")")
            return value
        if text == "[":
            self.take()
            if self.accept("]"):
                return "array", at, []
            first = self.expression()
            if self.accept(";"):
                count = self.expression()
                self.take("]")
                return "fill", at, first, count
            if not self.accept(","):
                self.take("]")
                return "array", at, [first]
            return "array", at, [first, *self.items(self.expression, "]")]
        if text.startswith('"'):
            return "string", self.take()
        if text[:1].isdigit() or text[:1] == "'":
            self.take()
            # The tokens of the declaration check have no floating literals.
            if self.text == "." and self.ahead()[:1].isdigit():
                self.i += 2
            exponent = self.text[:1] in ("e", "E") and self.touching()
            if exponent:
                signed = len(self.text) == 1
                self.i += 3 if signed else 1
            return ("integer", at) if self.i == at + 1 else ("float", at, self.i)
        if text in ("true", "false"):
            return "bool", self.take()
        if text == "null":
            return "null", self.take()
        name = self.name()
        types = []
        if self.text == "<" and self.generic():
            self.take("<")
            types = self.items(self.type, ">")
        if self.text == "(":
            return *self.call(name), types
        require(not types, "unsupported type arguments")
        if self.text == "{" and not restricted:
            brace = self.take()
            return "record", brace, name, self.items(self.initializer, "}")
        return "name", name

    def generic(self):
        """Type arguments end with > directly in front of a parenthesis."""
        start = self.i
        try:
            self.take("<")
            self.items(self.type, ">")
            return self.text == "("
        except ValueError:
            return False
        finally:
            self.i = start


def escapes(tree):
    """Whether a break leaves this loop body. Nested loops keep their own.

    A break in the condition of a while belongs to that loop, but the source
    of a for runs before its loop starts.
    """
    if not isinstance(tree, (tuple, list)):
        return False
    if tree and tree[0] in ("while", "loop"):
        return False
    if tree and tree[0] == "for":
        return escapes(tree[3])
    return bool(tree) and tree[0] == "break" or any(map(escapes, tree))


class Body:
    """Walk the source tree and the checked nodes of one function together."""

    KINDS = {"block": 11, "integer": 12, "float": 13, "string": 14, "bool": 15, "null": 16, "name": 17, "unary": 18,
             "binary": 19, "call": 20, "index": 22, "slice": 23, "array": 24, "fill": 25, "record": 26, "if": 27,
             "while": 28, "for": 29, "loop": 30, "return": 33, "break": 34, "continue": 35, "assign": 36,
             "assign_all": 11, "rebind": 36, "cast": 45, "range": 46, "variable": 10, "member": 21}

    def __init__(self, audit, root, index, seen):
        self.audit = audit
        self.nodes = audit.nodes
        self.index = index
        self.root = root
        self.tokens = audit.sources[index].tokens
        self.counts = Counter()
        self.seen = seen
        self.own = set()
        self.listed = set()
        self.loops = []
        # The body of a template that was not copied has no types yet.
        self.template = bool(self.nodes[root]["flags"] & GENERIC) and root in audit.functions

    def items(self, head):
        found = list(chain(self.nodes, head))
        self.listed.update(n["id"] for n in found)
        return found

    def check(self, tree):
        if self.root not in self.audit.functions:
            self.signature()
        self.whole(tree, self.nodes[self.root]["right"])

    def whole(self, tree, i):
        self.match(tree, i)
        for i in self.own - self.listed:
            require(self.nodes[i]["next"] == -1, f"single operand {i} is part of a list")

    def signature(self):
        """A copy keeps the parameters, defaults and results of its template."""
        copy = self.nodes[self.root]
        template = row(self.nodes, copy["origin"])
        ignored = ANALYSIS | GENERIC | RETURNS
        require(copy["token"] == template["token"] and copy["third"] == -1
                and copy["flags"] & ~ignored == template["flags"] & ~ignored, "wrong declaration of a copy")
        self.same_types(copy["left"], template["left"])
        params, written = (self.items(n["first"]) for n in (copy, template))
        require(len(params) == len(written), "wrong parameters of a copy")
        for param, source in zip(params, written):
            self.node(param["id"])
            self.only(param, "left", "right")
            self.same_types(param["left"], source["left"])
            require(all(param[k] == source[k] for k in ("kind", "token", "integer", "flags"))
                    and row(self.audit.symbols, param["symbol"])["node"] == param["id"], "wrong parameter of a copy")
            self.copied(source["right"], param["right"])

    def same_types(self, i, j):
        """Compare written types, without what their names stand for."""
        copies, written = self.items(i), self.items(j)
        require(len(copies) == len(written), "wrong type in a copy")
        for n, source in zip(copies, written):
            self.node(n["id"])
            require(all(n[k] == source[k] for k in ("kind", "token", "integer", "flags"))
                    and n["third"] == source["third"] == n["first"] == source["first"] == -1, "wrong type in a copy")
            for link in ("left", "right"):
                self.same_types(n[link], source[link])

    def generated(self, bindings):
        """Names without a source position have a symbol of their own."""
        for n in bindings:
            symbol = row(self.audit.symbols, n["symbol"])
            require((symbol["node"], symbol["name_token"]) == (n["id"], n["token"]), "wrong symbol of a generated name")

    def inside(self, loop, body):
        self.loops.append(loop["id"])
        self.match(body, loop["right"])
        self.loops.pop()

    def node(self, i):
        n = row(self.nodes, i)
        require(n["id"] not in self.seen, f"shared node {n['id']}")
        self.seen.add(n["id"])
        self.own.add(n["id"])
        extra = n["flags"] & ~(ANALYSIS | FLAGS.get(n["kind"], 0))
        require(not extra, f"unexpected flags {extra:#x} of node {n['id']}")
        if n["kind"] not in PAYLOAD:
            # Names may keep the index of their last token.
            require(n["integer"] in ((0, n["token"]) if n["kind"] in (17, 38) else (0,)),
                    f"unexpected payload of node {n['id']}")
        return n

    def at(self, n, pos, end=None):
        if end is not None:
            token = row(self.audit.tokens, n["token"])
            offset = self.audit.sources[self.index].lines[token["line"] - 1] + token["column"] - 1
            text = "".join(t for _, t in self.tokens[pos:end])
            require((token["source"], offset, token["text"]) == (self.index, self.tokens[pos][0], text)
                    and self.tokens[end - 1][0] + len(self.tokens[end - 1][1]) == offset + len(text),
                    f"wrong literal at byte {self.tokens[pos][0]}")
            return
        require(self.audit.position(n, self.index) == pos,
                f"node {n['id']} of kind {n['kind']} is not at byte {self.tokens[pos][0]}")

    def only(self, n, *used):
        for link in {"left", "right", "third", "first"} - {*used}:
            require(n[link] == -1, f"unexpected {link} of node {n['id']}")

    def unwrap(self, i):
        """Skip references and dereferences that the checker made explicit."""
        n = self.node(i)
        while n["kind"] == 18 and n["flags"] & SYNTHETIC:
            self.only(n, "left")
            inner = self.node(n["left"])
            require(n["token"] == inner["token"] and n["integer"] in (23, 49), "wrong implicit reference")
            outer_type, inner_type = (row(self.audit.types, x["type_id"]) for x in (n, inner))
            if n["integer"] == 49:
                require(outer_type["kind"] == 7 and outer_type["element"] == inner_type["id"],
                        "wrong type of an implicit reference")
                self.counts["implicit_references"] += 1
            else:
                require(inner_type["kind"] == 7 and inner_type["element"] == outer_type["id"],
                        "wrong type of an implicit dereference")
                self.counts["implicit_dereferences"] += 1
            n = inner
        return n

    def series(self, sources, head):
        nodes = [n["id"] for n in self.items(head)]
        require(len(nodes) == len(sources), "different number of operands")
        for source, n in zip(sources, nodes):
            self.match(source, n)

    def optional(self, source, i):
        require((source is None) == (i == -1), "missing or added operand")
        if source is not None:
            self.match(source, i)

    def match(self, source, i):
        tag, pos, *parts = source
        n = self.unwrap(i)
        if n["kind"] == 12 and tag == "unary":
            return self.folded(n, pos, *parts)
        if n["kind"] == 20 and tag == "binary":
            return self.equality(n, pos, *parts)
        if n["kind"] == 14 and tag == "call":
            return self.embedded(n, pos, *parts)
        if n["flags"] & PROPERTY:
            require(tag == "member", "call became a property")
            tag, parts = "call", [parts[0], []]
        require(bool(n["flags"] & SYNTHETIC) == (tag == "assign_all"), "unexpected generated node")
        require(n["kind"] == self.KINDS[tag], f"{tag} at byte {self.tokens[pos][0]} became kind {n['kind']}")
        if tag in ("float", "rebind"):
            self.at(n, pos, parts.pop() if tag == "float" else pos + 2)
        else:
            self.at(n, pos)
        self.counts["expressions"] += 1
        getattr(self, "visit_" + tag)(n, pos, *parts)

    def type(self, source, i):
        tag, pos, const, *parts = source
        n = self.node(i)
        self.at(n, pos)
        require(bool(n["flags"] & 4) == const, "wrong constness of a written type")
        self.counts["types"] += 1
        if tag == "type":
            require(n["kind"] == 38, "expected a type name")
            self.only(n)
            return
        form, inner, size = parts
        require(n["kind"] == (39 if form[0] == "[" else 40), "wrong type suffix")
        self.only(n, "left", "right")
        if form[0] == "[":
            require(n["integer"] == {"[": 0, "[:]": 5, "[>..]": 3}[form], "wrong array form")
        else:
            require(n["flags"] & 2 == 2 * ("?" in form), "wrong optional marker")
        self.optional(size, n["right"])
        self.type(inner, n["left"])

    def visit_name(self, n, pos):
        self.only(n)

    def visit_integer(self, n, pos):
        self.only(n)
        text = self.tokens[pos][1]
        value = -(1 << 63) if text == "-" else integer(text)
        require((n["integer"] - value) % (1 << 64) == 0 and bool(n["flags"] & UNSIGNED) == (value >= 1 << 63),
                "wrong integer literal")

    visit_string = visit_null = visit_name

    def visit_bool(self, n, pos):
        self.only(n)
        require(n["integer"] == (self.tokens[pos][1] == "true"), "wrong Boolean literal")

    def visit_float(self, n, pos):
        # The dump keeps the token and the digits in front of the point.
        self.only(n)
        require(n["integer"] == int(self.tokens[pos][1].lower().split("e")[0]), "wrong floating literal")

    def binding(self, n, at=None, flags=0, link=()):
        require(n["kind"] == 48 and n["flags"] & (DEFAULT | RESULT) == flags, "unexpected kind of binding")
        self.node(n["id"])
        self.only(n, *link)
        if at is not None:
            self.at(n, at)

    def visit_block(self, n, pos, items, tail):
        self.only(n, "first")
        if n["type_id"] not in (-1, 0):
            require(tail, "value of a block without a final expression")
        elif tail and not self.template:
            # A block that never ends has no type.
            *_, last = self.items(n["first"])
            endless = last["type_id"] == -1 or last["kind"] == 30 and not escapes(items[-1][2])
            require(last["type_id"] == 0 if n["type_id"] == 0 else endless, "lost value of a block")
        count = len(self.items(n["first"]))
        if count < len(items):
            # The checker drops what follows a loop that never ends.
            last = items[count - 1]
            require(count and last[0] == "loop" and not escapes(last[2]), "missing statement")
            self.counts["unreachable_statements"] += len(items) - count
            items = items[:count]
        if n["id"] == self.nodes[self.root]["right"]:
            self.function_block(items, n)
        else:
            self.series(items, n["first"])

    def function_block(self, items, n):
        """A procedure returns from its last conditional or loop."""
        nodes = [x["id"] for x in self.items(n["first"])]
        require(len(nodes) == len(items), "different number of statements")
        for i, (source, node) in enumerate(zip(items, nodes)):
            last = row(self.nodes, node)
            if last["kind"] == 33 and last["flags"] & IMPLICIT:
                owner = self.nodes[self.root]
                last = self.node(node)
                self.only(last, "first")
                self.at(last, source[1])
                require(i == len(items) - 1 and source[0] in ("if", "while", "for", "loop") and owner["left"] == -1
                        and last["symbol"] == owner["symbol"], "wrong implicit return")
                [node] = [x["id"] for x in self.items(last["first"])]
                self.counts["implicit_returns"] += 1
            self.match(source, node)

    def visit_variable(self, n, pos, mutable, names, ty, value):
        require(bool(n["flags"] & VAR) == mutable and bool(n["flags"] & MULTI) == (len(names) > 1),
                "wrong declaration form")
        if len(names) > 1:
            self.only(n, "first", "left", "right")
            bindings = self.items(n["first"])
            require(len(bindings) == len(names), "different number of variables")
            for binding, name in zip(bindings, names):
                self.binding(binding, name)
        else:
            self.only(n, "left", "right")
        require((ty is None) == (n["left"] == -1), "wrong type annotation")
        if ty is not None:
            self.type(ty, n["left"])
        self.optional(value, n["right"])

    def visit_assign(self, n, pos, target, value):
        self.only(n, "left", "right")
        require(n["integer"] == ASSIGN[self.tokens[pos][1]], "wrong assignment operator")
        self.match(target, n["left"])
        self.optional(value, n["right"])

    def visit_rebind(self, n, pos, target, value):
        self.only(n, "left", "right")
        require(n["integer"] == 18, "wrong assignment operator")
        self.match(target, n["left"])
        self.match(value, n["right"])

    def visit_assign_all(self, n, pos, targets, value):
        """The checker stores all results first and then assigns them in order."""
        self.only(n, "first")
        require(n["flags"] & SYNTHETIC, "expected a generated block")
        first, *stores = self.items(n["first"])
        first = self.node(first["id"])
        self.at(first, pos)
        self.only(first, "first", "right")
        require(first["kind"] == 10 and first["flags"] & FLAGS[10] == MULTI | SYNTHETIC, "expected saved results")
        saved = self.items(first["first"])
        self.generated(saved)
        require(len(saved) == len(stores) == len(targets), "different number of results")
        self.match(value, first["right"])
        for source, result, store in zip(targets, saved, stores):
            self.binding(result, flags=RESULT)
            store = self.node(store["id"])
            self.at(store, pos)
            self.only(store, "left", "right")
            require(store["kind"] == 36 and store["integer"] == 36, "expected an assignment")
            self.match(source, store["left"])
            use = self.node(store["right"])
            self.only(use)
            require(use["kind"] == 17 and use["symbol"] == result["symbol"] and use["token"] == result["token"]
                    and use["type_id"] == result["type_id"], "wrong saved result")
        self.counts["expressions"] += 1

    def folded(self, n, pos, value):
        """The checker computes the complement of a literal."""
        self.at(n, pos)
        self.only(n)
        require(n["flags"] & ~ANALYSIS == SYNTHETIC and self.tokens[pos][1] == "~" and value[0] == "integer"
                and n["integer"] == ~integer(self.tokens[value[1]][1]), "wrong folded literal")
        self.counts["folded_literals"] += 1
        self.counts["expressions"] += 1

    def embedded(self, n, pos, receiver, args, types=()):
        """The checker reads an embedded file and keeps a string literal there.

        The dump names no file, so its content stays trusted.
        """
        name = self.tokens[pos][1]
        require(receiver is None and not types and [a[0] for a in args] == ["string"]
                and name == "embed_file" and name not in self.audit.declared, "call became a string")
        self.at(n, pos)
        self.only(n)
        require(not n["flags"] & SYNTHETIC, "unexpected generated node")
        self.counts["embedded_files"] += 1

    def equality(self, n, pos, left, right):
        """Equality of byte views calls a loop that the checker generates."""
        self.at(n, pos)
        self.only(n, "left", "first")
        callee = self.node(n["left"])
        self.only(callee)
        symbol = row(self.audit.symbols, n["symbol"])
        require(callee["kind"] == 17 and callee["symbol"] == symbol["id"] and self.tokens[pos][1] == "=="
                and not n["flags"] & PROPERTY and n["type_id"] == 1, "wrong generated comparison")
        require(callee["token"] == symbol["name_token"], "wrong name of a generated comparison")
        decl = row(self.nodes, symbol["node"])
        if decl["id"] not in self.seen:
            self.audit_equality(decl)
        self.series([left, right], n["first"])
        self.counts["generated_comparisons"] += 1
        self.counts["expressions"] += 1

    def audit_equality(self, decl):
        """Lengths are compared first, then the elements from the first on."""
        self.seen.add(decl["id"])
        params = self.items(decl["first"])
        self.generated(params)
        body = row(self.nodes, decl["right"])
        result = row(self.nodes, decl["left"])
        require(row(self.audit.tokens, result["token"])["text"] == "==", "wrong generated comparison")
        for n in (*params, result):
            self.node(n["id"])
            require(not n["flags"], "wrong generated comparison")
            self.only(n)
        require((decl["kind"], decl["third"], result["kind"], result["type_id"]) == (3, -1, 38, 1)
                and not decl["flags"] & EXTERN and [p["kind"] for p in params] == [4, 4],
                "wrong generated comparison")
        a, b = (p["symbol"] for p in params)

        def shape(i):
            n = self.node(i)
            items = [shape(x["id"]) for x in self.items(n["first"])]
            links = [None if n[k] == -1 else shape(n[k]) for k in ("left", "right", "third")]
            k = n["kind"]
            require(n["flags"] & ~ANALYSIS == {20: PROPERTY, 22: SYNTHETIC}.get(k, 0),
                    "wrong generated comparison body")
            if k == 20:
                called = row(self.audit.symbols, n["symbol"])
                require(links == [("name", n["symbol"]), None, None], "wrong generated comparison body")
                return row(self.audit.tokens, called["name_token"])["text"], *items
            if k == 48:
                self.generated([n])
            if k in (17, 48):
                require(not items and links == [None] * 3, "wrong generated comparison body")
                return "name" if k == 17 else "bind", n["symbol"]
            if k == 33:
                require(n["symbol"] == decl["symbol"], "return from another function")
            return k, n["integer"], items, *links

        def stop(value):
            return 33, 0, [(15, value, [], None, None, None)], None, None, None

        def differ(x, y):
            return 19, BINARY["!="], [], x, y, None

        def block(*items):
            return 11, 0, [*items], None, None, None

        def leave(test):
            return 27, 0, [], test, block(stop(0)), None

        actual = shape(body["id"])
        loops = [n for n in self.items(body["first"]) if n["kind"] == 29]
        require(len(loops) == 1 and loops[0]["first"] != -1, "wrong generated comparison body")
        i = self.nodes[loops[0]["first"]]["symbol"]
        size = ("len", ("name", a)), ("len", ("name", b))
        items = ((22, 0, [], ("name", x), ("name", i), None) for x in (a, b))
        unequal = 18, UNARY["!"], [], (19, BINARY["=="], [], *items, None), None, None
        loop = 29, 0, [("bind", i)], size[0], block(leave(unequal)), None
        require(i not in (a, b) and actual == block(leave(differ(*size)), loop, stop(1)),
                "wrong generated comparison body")

    def visit_unary(self, n, pos, value):
        self.only(n, "left")
        require(n["integer"] == UNARY[self.tokens[pos][1]], "wrong unary operator")
        self.match(value, n["left"])

    def visit_binary(self, n, pos, left, right):
        self.only(n, "left", "right")
        require(n["integer"] == BINARY[self.tokens[pos][1]], "wrong binary operator")
        self.match(left, n["left"])
        self.match(right, n["right"])

    def visit_call(self, n, pos, receiver, args, types=()):
        self.only(n, "left", "first")
        callee = self.node(n["left"])
        self.at(callee, pos)
        require(callee["kind"] in (17, 21), "expected a named callee")
        self.only(callee, "left" if callee["kind"] == 21 else "first")
        written = self.items(callee["first"]) if callee["kind"] == 17 else []
        require(len(written) == len(types), "different number of type arguments")
        for source, ty in zip(types, written):
            self.type(source, ty["id"])
        if callee["kind"] == 21:
            # A template keeps the method form until it is specialized.
            require(receiver is not None and self.template, "unresolved method in a checked body")
            self.match(receiver, callee["left"])
            receiver = None
        actual = [x["id"] for x in self.items(n["first"])]
        if receiver is not None:
            args = [receiver, *args]
        self.audit.written[n["id"]] = len(args)
        require(len(actual) >= len(args), "missing argument")
        for source, i in zip(args, actual):
            self.match(source, i)
        target = row(self.audit.symbols, n["symbol"])["node"] if n["symbol"] != -1 else -1
        if target != -1 and self.nodes[target]["kind"] == 3:
            params = self.items(self.nodes[target]["first"])
            require(len(params) == len(actual), "missing or added argument")
            for param, i in zip(params[len(args):], actual[len(args):]):
                self.copied(param["right"], i)
                self.counts["added_arguments"] += 1
        else:
            # Only builtins and external functions have no declaration here.
            name = self.tokens[pos][1]
            require(self.template or n["type_id"] != -1 and name not in self.audit.declared,
                    f"unresolved call of {name}")
            require(len(actual) == len(args), "added argument")

    def copied(self, original, i):
        """A default is copied from its declaration, with its own tokens."""
        require((original == -1) == (i == -1) and (i == -1 or i != original), "missing or shared default")
        if i == -1:
            return
        n = self.unwrap(i)
        source = row(self.nodes, original)
        while source["kind"] == 18 and source["flags"] & SYNTHETIC:
            source = row(self.nodes, source["left"])
        require(all(source[k] == n[k] for k in ("kind", "token", "integer"))
                and source["flags"] & ~ANALYSIS == n["flags"] & ~ANALYSIS, "wrong copy of a default")
        for link in ("left", "right", "third"):
            self.copied(source[link], n[link])
        written = self.items(source["first"])
        items = [x for x in self.items(n["first"]) if not (n["kind"] == 26 and x["flags"] & DEFAULT)]
        require(len(written) == len(items), "wrong copy of a default")
        if n["kind"] == 26:
            self.defaults(n)
        for x, y in zip(written, items):
            self.copied(x["id"], y["id"])

    def defaults(self, n):
        """Every field of a record is present once, in declaration order."""
        decl = row(self.nodes, row(self.audit.types, n["type_id"])["declaration"])
        fields = self.items(decl["first"])
        bindings = self.items(n["first"])
        require(len(fields) == len(bindings), "missing field of a record")
        for field, binding in zip(fields, bindings):
            require(binding["kind"] == 48 and binding["symbol"] == field["id"], "wrong field of a record")
            if binding["flags"] & DEFAULT:
                self.binding(binding, flags=DEFAULT, link=["right"])
                require(binding["token"] == field["token"], "wrong token of an added field")
                self.copied(field["right"], binding["right"])
                self.counts["added_fields"] += 1

    def visit_member(self, n, pos, value):
        self.only(n, "left")
        if not self.template:
            ty = row(self.audit.types, row(self.nodes, n["left"])["type_id"])
            require(ty["kind"] != 7, "missing implicit dereference")
        self.match(value, n["left"])

    def visit_index(self, n, pos, value, at):
        self.only(n, "left", "right")
        self.match(value, n["left"])
        self.match(at, n["right"])

    def visit_slice(self, n, pos, value, low, high):
        self.only(n, "left", "right", "third")
        self.match(value, n["left"])
        self.optional(low, n["right"])
        self.optional(high, n["third"])

    def visit_array(self, n, pos, items):
        self.only(n, "first")
        self.series(items, n["first"])

    def visit_fill(self, n, pos, value, count):
        self.only(n, "first", "right")
        self.series([value], n["first"])
        self.match(count, n["right"])

    def visit_cast(self, n, pos, value, unchecked, ty):
        self.only(n, "left", "right")
        require(bool(n["flags"] & WRAPPING) == unchecked, "wrong cast form")
        self.match(value, n["left"])
        self.type(ty, n["right"])

    def visit_record(self, n, pos, name, fields):
        self.only(n, "left", "first", "right")
        head = self.node(n["left"])
        self.at(head, name)
        self.only(head)
        require(head["kind"] == 38 and not head["flags"], "expected the name of a record")
        bindings = self.items(n["first"])
        order = self.items(n["right"])
        if self.template:
            # A record inside a template has not been completed yet.
            require(n["type_id"] == -1 and not order, "unexpected field order")
            supplied = bindings
        else:
            self.defaults(n)
            supplied = [b for b in bindings if not b["flags"] & DEFAULT]
        if order:
            # Fields are stored in declaration order but run in source
            # order, which the checker records if the two differ.
            decl = row(self.nodes, row(self.audit.types, n["type_id"])["declaration"])
            declared = self.items(decl["first"])
            written = []
            for item in order:
                self.node(item["id"])
                self.only(item)
                require(item["kind"] == 49 and 0 <= item["integer"] < len(declared)
                        and item["token"] == declared[item["integer"]]["token"], "wrong field order")
                written.append(bindings[item["integer"]])
            require(sorted(b["id"] for b in written) == sorted(b["id"] for b in supplied), "wrong field order")
            supplied = written
            self.counts["reordered_records"] += 1
        require(len(supplied) == len(fields), "different number of fields")
        for (label, value), binding in zip(fields, supplied):
            self.binding(binding, label, link=["right"])
            if not self.template:
                field = row(self.nodes, binding["symbol"])
                require(row(self.audit.tokens, field["token"])["text"] == self.tokens[label][1], "wrong field of a label")
            self.match(value, binding["right"])

    def visit_if(self, n, pos, test, yes, no):
        self.only(n, "left", "right", "third")
        self.match(test, n["left"])
        self.match(yes, n["right"])
        self.optional(no, n["third"])

    def visit_while(self, n, pos, test, body):
        self.only(n, "left", "right")
        self.loops.append(n["id"])
        self.match(test, n["left"])
        self.loops.pop()
        self.inside(n, body)

    def visit_loop(self, n, pos, body):
        self.only(n, "right")
        self.inside(n, body)

    def visit_for(self, n, pos, names, source, body):
        self.only(n, "first", "left", "right")
        bindings = self.items(n["first"])
        require(len(bindings) == len(names), "different number of iterators")
        for binding, name in zip(bindings, names):
            self.binding(binding, name)
        self.match(source, n["left"])
        self.inside(n, body)

    def visit_range(self, n, pos, low, high):
        self.only(n, "left", "right")
        require(n["integer"] == 17, "wrong range operator")
        self.match(low, n["left"])
        self.match(high, n["right"])

    def visit_return(self, n, pos, values):
        self.only(n, "first")
        require(not n["flags"] & IMPLICIT, "written return marked as implicit")
        target = -1 if self.template else self.nodes[self.root]["symbol"]
        require(n["symbol"] == target, "return from another function")
        self.series(values, n["first"])

    def visit_break(self, n, pos):
        self.only(n)
        require(self.loops and n["symbol"] == (-1 if self.template else self.loops[-1]), "jump to another loop")

    visit_continue = visit_break


def compare(audit, root, copies, seen):
    """Compare one function and the copies made of it for type arguments.

    No node may belong to two functions, so `seen` is shared.
    """
    index, start, end = audit.bodies[root]
    counts = Counter()
    try:
        parser = Parser(audit.sources[index].tokens, start)
        tree = parser.block()
        require(parser.i == end + 1, "wrong end of a function body")
        for i in (root, *copies):
            body = Body(audit, i, index, seen)
            body.check(tree)
            counts.update(body.counts)
    except (ValueError, RecursionError) as exc:
        raise ValueError(f"{audit.paths[index]} {audit.functions[root][0]} body: {exc}") from exc
    return counts


def variables(audit, index):
    """Pair the variables of a source file with the nodes of its module."""
    tokens = audit.sources[index].tokens
    nodes = {audit.position(n, index): n for n in audit.globals(index)}
    # They are initialized in the order of the module.
    require(list(nodes) == sorted(nodes), "wrong order of variables")
    depth, i, found = 0, 0, []
    while tokens[i][1]:
        text = tokens[i][1]
        if depth == 0 and text in ("let", "var"):
            parser = Parser(tokens, i)
            tree = parser.variable()
            parser.take(";")
            require(tree[1] in nodes, f"unchecked variable {tokens[tree[1]][1]}")
            found.append((tree, nodes.pop(tree[1])["id"]))
            i = parser.i
            continue
        depth += (text in "([{") - (text in ")]}")
        i += 1
    require(not nodes, "variable without a source")
    return found


def collect(audit):
    """Compare every body and every global variable in scope."""
    require(audit.bodies and audit.bodies.keys() == audit.functions.keys(), "function without a source body")
    copies = {root: [] for root in audit.bodies}
    for n in audit.nodes:
        if n["kind"] == 3 and n["origin"] in copies and n["id"] not in copies:
            copies[n["origin"]].append(n["id"])
    counts = Counter(functions=len(copies), copies=sum(map(len, copies.values())))
    seen = set()
    for root, found in copies.items():
        counts.update(compare(audit, root, found, seen))
    for index in sorted(audit.scope):
        try:
            for tree, i in variables(audit, index):
                body = Body(audit, i, index, seen)
                body.listed.add(i)
                body.whole(tree, i)
                counts.update(body.counts, globals=1)
        except (ValueError, RecursionError) as exc:
            raise ValueError(f"{audit.paths[index]} variable: {exc}") from exc
    # Every other declaration must belong to a body above. The dump also holds
    # unused copies of statements, which have no types.
    for n in audit.nodes:
        if n["kind"] == 10 and n["type_id"] != -1 and row(audit.tokens, n["token"])["source"] in audit.scope:
            require(n["id"] in seen, f"variable {n['id']} without a source")
    return dict(counts)
