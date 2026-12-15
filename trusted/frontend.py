"""Cross-check a whole checked tree against its original declaration text.

Independent of the body projector. This pass checks interfaces and storage
layout, including declarations for which no execution proof is available.
"""

from collections import Counter
import json
from pathlib import Path

from . import modulecheck, syntax
from .capture import TYPES, chain, row
from .kernel import digest


def require(ok, message):
    if not ok:
        raise ValueError(f"frontend: {message}")


def headers(source):
    """Enumerate declarations from the source, without IR start positions."""
    stack = []
    pairs = {"(": ")", "[": "]", "{": "}"}
    for i, (offset, text) in enumerate(source.tokens):
        if not stack and text in ("fn", "struct"):
            yield i, text
        if text in pairs:
            stack.append(pairs[text])
        elif text in pairs.values():
            require(stack and stack.pop() == text, f"unmatched {text} at byte {offset}")
    require(not stack, "incomplete declaration")


class Interfaces:
    def __init__(self, ir, tree, files, dependencies):
        self.nodes = ir["nodes"]
        self.types = ir["types"]
        self.symbols = ir["symbols"]
        self.tokens = ir["tokens"]
        self.paths = ir["sources"]
        self.pointer = ir["pointer_bytes"]
        require(self.pointer == 4, "expected Wasm32 layout")
        self.scope = set(files)
        self.sources = {i: syntax.source_file(data) for i, data in (files | dependencies).items()}
        self.counts = Counter(files=len(files))

        self.functions = modulecheck.declarations(ir, tree)
        self.records = {}
        self.members = {}
        self.declarations = {}
        for module in self.nodes:
            if module["kind"] != 0:
                continue
            index = row(self.tokens, module["token"])["source"]
            if index not in self.sources:
                continue
            for decl in chain(self.nodes, module["first"]):
                if decl["id"] not in self.functions and decl["kind"] != 5:
                    continue
                pos = self.position(decl, index)
                key = (index, pos)
                require(key not in self.declarations, "duplicate declaration position")
                self.declarations[key] = decl
                if decl["kind"] == 5:
                    name = self.sources[index].tokens[pos][1]
                    require(name not in self.records, f"ambiguous record {name}")
                    self.records[name] = decl

    def position(self, n, index):
        token = row(self.tokens, n["token"])
        require(token["source"] == index, f"wrong source at node {n['id']}")
        return self.sources[index].locate(token)

    def at(self, node, expected):
        pos = self.position(node, self.index)
        require(self.parser.tokens[pos] == expected, f"wrong source position at node {node['id']}")

    def symbol(self, node, owner, flags):
        s = row(self.symbols, node["symbol"])
        require((s["node"], s["owner"], s["name_token"], s["type_id"], s["flags"]) ==
                (node["id"], owner, node["token"], node["type_id"], flags),
                f"symbol mismatch at node {node['id']}")

    def annotation(self, node):
        # The source puts const before the type but applies it to the
        # outermost constructor. Read the type tree in source order.
        parser = self.parser
        const = parser.accept("const")
        layers = []
        inner = node
        while inner["kind"] in (39, 40):
            require(len(layers) < 64, "cyclic or excessively nested type")
            layers.append(inner)
            inner = row(self.nodes, inner["left"])
        token = parser.name()
        name = token[1]
        self.at(inner, token)
        require(inner["kind"] == 38 and inner["flags"] == 0, f"expected named type {name}")
        ty = row(self.types, inner["type_id"])
        if ty["id"] in range(1, 12):
            spelling, _, kind, bits, flags = TYPES[ty["id"]]
            require((name, ty["kind"], ty["count"], ty["flags"], ty["size"]) ==
                    (spelling, kind, bits, flags, max(1, bits // 8)), f"wrong scalar type {name}")
        else:
            generic = name in self.generics
            decl = self.generics.get(name) if generic else self.records.get(name)
            require(decl and ty["kind"] == (11 if generic else 8) and ty["declaration"] == decl["id"]
                    and decl["type_id"] == ty["id"], f"wrong nominal type {name}")
        require(not const or layers, "unsupported const value")
        for layer in reversed(layers):
            outer = row(self.types, layer["type_id"])
            flags = 4 if const and layer is node else 0
            if layer["kind"] == 40:
                self.at(layer, parser.take("&"))
                if parser.accept("?"):
                    flags |= 2
                kind, form, count, size = 7, 0, 0, self.pointer
            else:
                self.at(layer, parser.take("["))
                if parser.accept(":"):
                    kind, form, count, size = 6, 5, -1, 2 * self.pointer
                elif parser.accept(">"):
                    parser.take("..")
                    kind, form, count, size = 5, 3, -1, 24
                else:
                    literal = parser.take()
                    bound = row(self.nodes, layer["right"])
                    self.at(bound, literal)
                    count = syntax.integer(literal[1])
                    require(bound["kind"] == 12 and bound["integer"] == count, "wrong array bound")
                    kind, form, size = 5, 0, count * ty["size"]
                parser.take("]")
            actual = 0 if outer["id"] == 12 and kind == 6 and ty["id"] == 6 and flags == 4 else form
            require(layer["flags"] == flags and layer["integer"] == form and
                    (outer["kind"], outer["element"], outer["array_kind"], outer["count"],
                     outer["flags"], outer["size"]) == (kind, ty["id"], actual, count, flags, size),
                    f"wrong type constructor at node {layer['id']}")
            ty = outer
        return ty

    def initializer(self, value):
        parser = self.parser
        kind = value["kind"]
        if kind == 26:
            self.at(row(self.nodes, value["left"]), parser.name())
        token = parser.take()
        self.at(value, token)
        if kind == 12:
            require(syntax.integer(token[1]) == value["integer"], "wrong integer initializer")
        elif kind == 15:
            require(token[1] in ("true", "false") and value["integer"] == int(token[1] == "true"),
                    "wrong Boolean initializer")
        elif kind == 18:
            require(token[1] == "-" and value["integer"] == 22, "wrong unary initializer")
            self.initializer(row(self.nodes, value["left"]))
        elif kind in (24, 25, 26):
            require(token[1] == ("{" if kind == 26 else "["), "wrong aggregate initializer")
            for j, item in enumerate(chain(self.nodes, value["first"])):
                if j:
                    parser.take(",")
                if kind == 26:
                    require(item["kind"] == 48, "expected field initializer")
                    self.at(item, parser.name())
                    parser.take(":")
                    item = row(self.nodes, item["right"])
                self.initializer(item)
            if kind == 25:
                parser.take(";")
                self.initializer(row(self.nodes, value["right"]))
            parser.take("}" if kind == 26 else "]")
        else:
            require((kind == 16 and token[1] == "null") or (kind == 14 and token[1].startswith('"'))
                    or (kind == 17 and token[1].isidentifier()), "unsupported initializer")

    def bindings(self, decl, record=False):
        parser = self.parser
        names = {}
        offset = 0
        for n in chain(self.nodes, decl["first"]):
            if names:
                parser.take(",")
            token = parser.name()
            self.at(n, token)
            require(n["kind"] == (6 if record else 4) and token[1] not in names,
                    f"invalid binding {token[1]}")
            self.symbol(n, decl["id"], 0 if record else 4)
            parser.take(":")
            ty = self.annotation(row(self.nodes, n["left"]))
            require(n["type_id"] == ty["id"], f"incorrect binding type for {token[1]}")
            if n["right"] != -1:
                parser.take("=")
                self.initializer(row(self.nodes, n["right"]))
                self.counts["defaults"] += 1
            names[token[1]] = n
            if record:
                require(n["integer"] == offset, f"field offset mismatch for {token[1]}")
                offset += self.pointer if decl["flags"] & (1 << 43) else ty["size"]
        if names:
            parser.accept(",")
        if record:
            self.members[decl["id"]] = names
        self.counts["fields" if record else "parameters"] += len(names)
        return offset

    def record(self, decl, ty, start):
        root = start > 0 and self.parser.tokens[start - 1][1] == "root"
        require(bool(decl["flags"] & (1 << 43)) == root, "root record flag mismatch")
        self.symbol(decl, -1, 16)
        self.parser.take("{")
        size = self.bindings(decl, record=True)
        self.parser.take("}")
        require(ty["kind"] == 8 and ty["size"] == size and ty["flags"] == 0, "record size mismatch")
        self.counts["records" if self.index in self.scope else "dependency_records"] += 1
        self.counts["root_records"] += int(root)

    def function(self, decl, ty, start):
        parser = self.parser
        self.symbol(decl, -1, 1)
        modifiers = {"inline": 1 << 21, "recursive": 16, "export": 4}
        flags = 0
        while start and parser.tokens[start - 1][1] in modifiers:
            start -= 1
            flags |= modifiers[parser.tokens[start][1]]
        if parser.accept("<"):
            flags |= 128
            for generic in chain(self.nodes, decl["third"]):
                if self.generics:
                    parser.take(",")
                token = parser.name()
                self.at(generic, token)
                self.symbol(generic, decl["id"], 16)
                require(generic["kind"] == 42 and token[1] not in self.generics, "invalid type parameter")
                self.generics[token[1]] = generic
            parser.take(">")
        require(bool(self.generics) == (decl["third"] != -1) and decl["flags"] & (4 | 16 | 128 | (1 << 21)) == flags,
                "function modifier mismatch")
        parser.take("(")
        self.bindings(decl)
        parser.take(")")
        results = []
        for n in chain(self.nodes, decl["left"]):
            parser.take("," if results else "->")
            results.append(self.annotation(n))
        body = row(self.nodes, decl["right"])
        self.at(body, parser.take("{"))
        require(body["kind"] == 11 and ty["kind"] == 10 and ty["size"] == self.pointer, "function shape mismatch")
        if not results:
            require(ty["element"] == (-1 if self.generics else 0), "unexpected function result")
        elif len(results) == 1:
            declared = results[0]
            effective = row(self.types, ty["element"])
            # Lifetime analysis can make a returned slice read-only.
            require(effective == declared or
                    (declared["kind"] == 6 and declared["flags"] == 0 and effective["flags"] == 4
                     and all(effective[k] == declared[k] for k in ("kind", "element", "size", "count", "array_kind"))),
                    "effective result differs from annotation")
            self.counts["readonly_results"] += int(effective != declared)
        else:
            group = row(self.types, ty["element"])
            require(group["kind"] == 13 and group["count"] == len(results) and group["first"] == decl["left"]
                    and group["size"] == sum(t["size"] for t in results), "wrong tuple result")
        self.counts["results"] += len(results)
        self.counts["functions"] += 1

    def check(self):
        for index, source in self.sources.items():
            self.index = index
            for start, keyword in headers(source):
                if index not in self.scope and keyword != "struct":
                    continue
                self.parser = syntax.Parser(source, start + 1)
                name = self.parser.name()
                decl = self.declarations.pop((index, start + 1), None)
                try:
                    require(decl and decl["kind"] == (3 if keyword == "fn" else 5), "unmatched declaration")
                    ty = row(self.types, decl["type_id"])
                    require(ty["declaration"] == decl["id"] and ty["first"] == decl["first"], "wrong type owner")
                    self.generics = {}
                    if keyword == "fn":
                        self.function(decl, ty, start)
                    else:
                        self.record(decl, ty, start)
                except ValueError as exc:
                    raise ValueError(f"{self.paths[index]} {name[1]}: {exc}") from exc
        require(not self.declarations, "checked declarations missing from source")
        return dict(self.counts)


def check(raw, tree, archive=None):
    """Check current source bytes. Never count an interface as a body proof."""
    ir = json.loads(raw)
    paths = [Path(p) for p in ir["sources"]]
    require(len(paths) == len(set(paths)), "duplicate source path")
    scope = {i for i, p in enumerate(paths) if p.is_relative_to(tree)} if tree else {0}
    require(scope, "no sources in scope")
    # Include the defining files of imported records. Their functions
    # are outside the requested interface inventory.
    owners = {row(ir["tokens"], n["token"])["source"] for n in ir["nodes"] if n["kind"] == 5}
    hashes = {}
    files = {}
    for i in sorted(scope | owners):
        require(0 <= i < len(paths), "invalid source index")
        path = paths[i]
        files[i] = path.read_bytes()
        hashes[str(path)] = digest(files[i])
        if archive is not None:
            require(hashes[str(path)] == archive["sources_sha256"][str(path)], f"changed source {path}")
    audit = Interfaces(ir, tree, {i: files[i] for i in scope}, {i: files[i] for i in owners - scope})
    if archive is not None:
        entries = [*archive["functions"], *archive.get("unproved", [])]
        require(len(entries) == len(audit.functions) and {e["root"] for e in entries} == audit.functions.keys(),
                "module declaration inventory mismatch")
        for entry in entries:
            name, line, index = audit.functions[entry["root"]]
            require((name, line, str(paths[index])) ==
                    (entry["function"], entry["line"], entry.get("module", archive["source"])),
                    "module declaration mismatch")
    return {"source": str(paths[0]), "ir_sha256": digest(raw), "sources_sha256": hashes,
            "checks": audit.check()}


def saved(path):
    archive = json.loads(path.read_bytes())
    require(archive["format"] in (modulecheck.TREE_FORMAT, modulecheck.FORMAT), "expected a module receipt")
    raw = (path.parent / "Checked.json").read_bytes()
    require(digest(raw) == archive["ir_sha256"], "changed checked IR")
    tree = Path(archive["tree"]) if archive["format"] == modulecheck.TREE_FORMAT else None
    return check(raw, tree, archive)
