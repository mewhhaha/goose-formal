"""Cross-check a whole checked tree against its original declaration text.

Independent of the body projector. This pass checks interfaces and storage
layout, including declarations for which no execution proof is available.
"""

from collections import Counter
import json
import subprocess
from pathlib import Path

from . import abi, arguments, detached, linkage, modulecheck, syntax
from .capture import TYPES, chain, row
from .kernel import contract_nat, digest
from .layout import layout, ordinary_indices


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
        self.files = files
        self.scope = set(files)
        self.sources = {i: syntax.source_file(data) for i, data in (files | dependencies).items()}
        self.counts = Counter(files=len(files))

        self.functions = modulecheck.declarations(ir, tree)
        self.declared = {row(self.tokens, n["token"])["text"] for n in self.nodes if n["kind"] == 3}
        self.records = {}
        self.members = {}
        self.bodies = {}
        self.written = {}
        self.parameters = {}
        self.integer_arguments = []
        self.float_arguments = []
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
                marker = parser.take()
                self.at(layer, marker)
                require(marker[1] in ("&", "?"), "expected reference type")
                if marker[1] == "?" or parser.accept("?"):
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
        else:
            self.parameters[decl["id"]] = {v["id"] for v in names.values()}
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
        depth = 1
        for end in range(parser.i, len(parser.tokens)):
            text = parser.tokens[end][1]
            depth += (text == "{") - (text == "}")
            if not depth:
                self.bodies[decl["id"]] = (self.index, parser.i - 1, end)
                break
        require(depth == 0, "missing function body end")
        self.counts["results"] += len(results)
        self.counts["functions"] += 1

    def globals(self, index):
        """The variables that the module of a source file declares."""
        return [n for module in self.nodes
                if module["kind"] == 0 and row(self.tokens, module["token"])["source"] == index
                for n in chain(self.nodes, module["first"]) if n["kind"] == 10]

    def parameter(self, n, symbol, pos):
        owner = symbol["owner"]
        index, start, end = self.bodies[owner]
        param = row(self.nodes, symbol["node"])
        name = row(self.tokens, param["token"])["text"]
        require(self.index == index and start < pos < end and param["kind"] == 4 and
                self.sources[index].tokens[pos][1] == name and param["symbol"] == symbol["id"]
                and param["id"] in self.parameters[owner], "incorrect parameter use")
        if n["type_id"] != param["type_id"]:
            # The checker narrows an optional reference on a non-null path.
            # Establish the shape of the narrowing, not the path condition.
            ref = row(self.types, param["type_id"])
            narrow = row(self.types, n["type_id"])
            require(ref["kind"] == narrow["kind"] == 7 and ref["flags"] & 2 and
                    ref["flags"] == narrow["flags"] + 2 and ref["element"] == narrow["element"]
                    and ref["size"] == narrow["size"] == self.pointer, "incorrect parameter type")
            self.counts["optional_narrowings"] += 1
        self.counts["parameter_uses"] += 1

    def access(self, n, tokens, pos):
        receiver = row(self.nodes, n["left"])
        if receiver["type_id"] == -1:
            require(n["type_id"] == n["symbol"] == -1 and not n["flags"] & 256,
                    "missing receiver type")
            self.counts["untyped_accesses"] += 1
            return
        ty = row(self.types, receiver["type_id"])
        if ty["kind"] == 7:
            ty = row(self.types, ty["element"])
        if n["kind"] == 22:
            index = row(self.nodes, n["right"])
            require(tokens[pos][1] == "[" and ty["kind"] in (5, 6)
                    and row(self.types, index["type_id"])["kind"] == 3
                    and n["type_id"] == ty["element"], "wrong indexing types")
            self.counts["indices"] += 1
            return
        require(pos and tokens[pos - 1][1] == ".", "expected member access")
        if ty["kind"] in (5, 6):
            require(n["type_id"] == n["symbol"] == -1 and tokens[pos + 1][1] == "(",
                    "expected an array method")
            self.counts["array_methods"] += 1
            return
        require(ty["kind"] == 8, "expected record receiver")
        field = self.members[ty["declaration"]].get(tokens[pos][1])
        require(field and n["symbol"] == field["id"] and n["type_id"] == field["type_id"],
                "field does not belong to receiver or has wrong type")
        self.counts["field_uses"] += 1

    def argument(self, param, value):
        src = row(self.types, value["type_id"])
        dst = row(self.types, param["type_id"])
        require(value["coerced_type"] == -1, "unsupported explicit argument coercion")
        if src["id"] == dst["id"]:
            return "exact"
        if dst["kind"] == 6 and src["kind"] in (5, 6) and src["element"] == dst["element"] and (
                src["flags"] | dst["flags"]) == dst["flags"]:
            return "slice"
        if src["kind"] == dst["kind"] == 7 and src["element"] == dst["element"] and (
                src["flags"] | dst["flags"]) == dst["flags"]:
            return "reference"
        if src["kind"] == dst["kind"] == 3 and src["count"] < dst["count"] and dst["flags"] == 0:
            return "widened_integer"
        if src["id"] == 5 and dst["id"] == 11:
            return "integer_to_float"
        if src["id"] == 5 and dst["id"] == 4 and value["kind"] == 18 and value["integer"] == 22:
            literal = row(self.nodes, value["left"])
            require(literal["kind"] == 12 and 0 <= literal["integer"] <= 1 << 31, "invalid negative argument")
            return "negative_literal"
        raise ValueError(f"unsupported argument types {src['id']} to {dst['id']}")

    def call(self, n, tokens, pos):
        name = tokens[pos][1]
        callee = row(self.nodes, n["left"])
        if n["symbol"] == -1:
            require(callee["symbol"] == n["type_id"] == -1 and not n["flags"] & 256, "unresolved checked call")
            self.counts["untyped_calls"] += 1
            return
        symbol = row(self.symbols, n["symbol"])
        require(callee["symbol"] == symbol["id"] and not n["flags"] & (1 << 33), "wrong call link or dispatch")
        if symbol["flags"] & 64:
            require(row(self.tokens, symbol["name_token"])["text"] == name and name not in self.names,
                    "wrong builtin binding")
            self.counts["builtin_names"] += 1
            return
        decl = row(self.nodes, symbol["node"])
        root = decl["id"] if decl["id"] in self.functions else decl["origin"]
        if root not in self.functions:
            require(name not in self.names, "local call redirected outside tree")
            self.counts["external_calls"] += 1
            return
        require(callee["kind"] == 17 and n["token"] == callee["token"] and tokens[pos + 1][1] in ("(", "<")
                and decl["kind"] == 3 and decl["token"] == self.nodes[root]["token"]
                and self.functions[root][0] == name, "wrong named call destination")
        self.symbol(decl, -1, 1)
        signature = row(self.types, decl["type_id"])
        require(signature["kind"] == 10 and signature["declaration"] == decl["id"]
                and signature["first"] == decl["first"] and n["type_id"] == signature["element"],
                "call signature mismatch")
        params = list(chain(self.nodes, decl["first"]))
        args = list(chain(self.nodes, n["first"]))
        require(len(params) == len(args), "call argument count mismatch")
        if any(param["right"] != -1 for param in params):
            arguments.check(self, tokens, pos, params, args)
        for param, arg in zip(params, args):
            kind = self.argument(param, arg)
            self.counts["arguments_" + kind] += 1
            if kind in ("widened_integer", "negative_literal"):
                self.integer_arguments.append((n["id"], param["id"], arg["id"]))
            elif kind == "integer_to_float":
                self.float_arguments.append((n["id"], param["id"], arg["id"]))
        self.counts["direct_calls" if root == decl["id"] else "specialized_calls"] += 1

    def uses(self):
        # Checked rows include template copies. Count IR occurrences,
        # not unique source locations or executions.
        self.names = {name for name, _, _ in self.functions.values()}
        for n in self.nodes:
            if n["kind"] not in (17, 20, 21, 22):
                continue
            self.index = row(self.tokens, n["token"])["source"]
            if self.index not in self.scope:
                continue
            try:
                if n["kind"] == 17:
                    if n["symbol"] != -1:
                        symbol = row(self.symbols, n["symbol"])
                        if symbol["flags"] == 4 and symbol["owner"] in self.functions:
                            self.parameter(n, symbol, self.position(n, self.index))
                    continue
                pos = self.position(n, self.index)
                tokens = self.sources[self.index].tokens
                if n["kind"] == 20:
                    self.call(n, tokens, pos)
                else:
                    self.access(n, tokens, pos)
            except ValueError as exc:
                raise ValueError(f"{self.paths[self.index]} node {n['id']}: {exc}") from exc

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
        self.uses()


def check(raw, tree, archive=None, layouts=None, wasm=None, growth=False, projections=None,
          bodies=False, optimization=None):
    """Check current source bytes. Never count an interface as a body proof."""
    require(wasm is None or optimization in (0, 1, 2), "library bytes need their optimization level")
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
    audit.check()
    if layouts is not None:
        for name, decl in audit.records.items():
            root = decl["id"]
            fields = []
            for label, field in audit.members[root].items():
                width = audit.pointer if decl["flags"] & (1 << 43) else audit.types[field["type_id"]]["size"]
                fields.append({"name": label, "offset": field["integer"], "width": width})
            layouts.append({"name": name, "root": root, "size": audit.types[decl["type_id"]]["size"],
                            "fields": fields})
    report = {"source": str(paths[0]), "ir_sha256": digest(raw), "sources_sha256": hashes}
    if bodies:
        from . import bodies as tree_check, typed
        report["bodies"] = tree_check.collect(audit)
        report["types"] = typed.collect(audit)
    if wasm is not None:
        report["wasm_sha256"] = digest(wasm)
        report["wasm"] = wasm_interfaces(audit, wasm, archive, growth)
        binary = layout(wasm)
        linked = linkage.check(ir, binary, ordinary_indices(ir["nodes"], ir["symbols"], binary), optimization)
        audit.counts["linked_bodies"] = linked["functions"]
        audit.counts["linked_calls"] = linked["calls"]
    for module, inputs in (projections or {}).values():
        if getattr(module, "WASM", False):
            require(wasm is not None, "Wasm projection needs library bytes")
            result = module.collect(audit, wasm, report)
        elif getattr(module, "SOURCE_BYTES", False):
            result = module.collect(audit, files)
        elif getattr(module, "ALL_SOURCES", False):
            result = module.collect(audit, archive)
        else:
            result = module.collect(audit)
        inputs.update(result, tree=str(tree) if tree else None)
    if projections and ("bitwise" in projections or "shifts" in projections):
        report["detached"] = detached.check(audit, projections)
    report["checks"] = dict(audit.counts)
    return report


def saved(path, layouts=None, check_wasm=False, growth=False, projections=None, bodies=False):
    archive = json.loads(path.read_bytes())
    require(archive["format"] in (modulecheck.TREE_FORMAT, modulecheck.FORMAT), "expected a module receipt")
    raw = (path.parent / "Checked.json").read_bytes()
    require(digest(raw) == archive["ir_sha256"], "changed checked IR")
    tree = Path(archive["tree"]) if archive["format"] == modulecheck.TREE_FORMAT else None
    wasm = None
    if check_wasm:
        require(archive["wasm"], "receipt has no Wasm module")
        wasm = (path.parent / "Module.wasm").read_bytes()
        require(digest(wasm) == archive["wasm_sha256"], "changed Wasm module")
    return check(raw, tree, archive, layouts, wasm, growth, projections, bodies,
                 archive.get("optimization"))


def layout_proofs(layouts):
    """Quote only natural numbers. Keep source names out of generated code."""
    require(layouts, "no record declarations to prove")
    lines = ["import Base", "import ./Layout.bend as L", "import ./FieldFrame.bend as F", ""]
    for layout in layouts:
        root, size = layout["root"], layout["size"]
        fields = layout["fields"]
        require(type(root) is int and root >= 0 and type(size) is int and 0 <= size <= 8191,
                "layout outside the kernel numeral range")
        body = ""
        for field in fields:
            at, width = field["offset"], field["width"]
            require(type(at) is int and type(width) is int and 0 <= at and 0 < width <= size,
                    "invalid field interval")
            body += f"L.Field{{{at}n,{width}n,"
        body += f"L.End{{{size}n}}" + "}" * len(fields)
        lines.extend([f"def r{root}() -> L.Record:", "  " + body, "",
                      f"def layout{root}() -> L.Safe(r{root}()):", f"  L.certify(r{root}(),{{==}})", "",
                      f"def frame{root}() -> F.Protected(r{root}()):", f"  F.preserve(r{root}(),layout{root}())", ""])
    return "\n".join(lines)


def audit_layout_proofs(layouts, proof):
    # Reconstruct the literal kernel tuples from the checked offsets.
    # Do not rely on the generated Bend text or a count of theorems.
    lines = proof.read_text().splitlines()
    positions = {line: i for i, line in enumerate(lines) if line.startswith(("r", "layout", "frame"))}
    for layout in layouts:
        root = layout["root"]
        fields = layout["fields"]
        prefix = "".join("(.Layout_3a_Field, (" + contract_nat(f["offset"]) + ", (" +
                         contract_nat(f["width"]) + ", (" for f in fields)
        expected = "  " + prefix + "(.Layout_3a_End, (" + contract_nat(layout["size"]) + ", ()))"
        expected += ", ()))))" * len(fields)
        start = positions.get(f"r{root} : Layout_3a_Record =")
        require(start is not None and start + 1 < len(lines) and lines[start + 1] == expected,
                f"kernel record differs for {layout['name']}")
        require(f"layout{root} : (Layout_3a_Safe +r{root}) =" in positions,
                f"missing bounds and separation proof for {layout['name']}")
        require(f"frame{root} : (FieldFrame_3a_Protected +r{root}) =" in positions,
                f"missing byte preservation proof for {layout['name']}")


def wasm_slot(ty):
    """Wasm32 library profile without captures or split aggregate returns."""
    kind = ty["kind"]
    if kind in (2, 5, 7, 8):
        return 0x7f
    if kind == 6:
        return 0x7e
    if kind == 3 and ty["count"] in (8, 16, 32, 64):
        return 0x7e if ty["count"] == 64 else 0x7f
    if kind == 4 and ty["count"] in (32, 64):
        return 0x7d if ty["count"] == 32 else 0x7c
    raise ValueError(f"unsupported Wasm signature type {ty['id']}")


def wasm_interfaces(audit, wasm, archive, growth=False):
    validation = subprocess.run(
        ["node", "-e", "if (!WebAssembly.validate(require('node:fs').readFileSync(0))) process.exit(1)"],
        input=wasm)
    require(validation.returncode == 0, "invalid Wasm module")
    binary = layout(wasm)
    counts = audit.counts
    # Reconstruct the ordinary function order before selecting our scope.
    # Imported functions precede this list. Runtime helpers follow it.
    # Do not use Stats.json to identify the declarations or their rank.
    functions = {}
    ordinary = ordinary_indices(audit.nodes, audit.symbols, binary)
    for i, index in ordinary.items():
        decl = audit.nodes[i]
        symbol = audit.symbols[decl["symbol"]]
        root = i if i in audit.functions else decl["origin"]
        if root not in audit.functions:
            continue
        name = audit.functions[root][0]
        require(decl["token"] == audit.nodes[root]["token"] and decl["captures"] == -1,
                f"unsupported origin or captures for {name}")
        signature = row(audit.types, symbol["type_id"])
        require(signature["kind"] == 10 and signature["declaration"] == i and
                signature["first"] == decl["first"], f"wrong signature owner for {name}")
        arguments = list(chain(audit.nodes, decl["first"]))
        returned = list(chain(audit.nodes, decl["left"]))
        params = bytes(wasm_slot(row(audit.types, p["type_id"])) for p in arguments)
        results = [row(audit.types, p["type_id"]) for p in returned]
        hidden = sum(t["kind"] in (5, 8) for t in results)
        params += bytes([0x7f]) * hidden
        returns = bytes(map(wasm_slot, results))
        reader, actual, info = binary.body(index)
        require(actual == (params, returns), f"Wasm signature mismatch for {name} at index {index}")
        require(info["exports"] == ([name] if decl["flags"] & 4 else []),
                f"Wasm exports differ for {name}")
        require(reader.i < len(reader.data) and reader.data[-1] == 11, f"invalid body end for {name}")
        counts["wasm_signatures" if i == root else "wasm_specializations"] += 1
        counts["return_pointers"] += hidden
        functions[i] = {"name": name, "index": index, "root": root,
                        "source_parameters": [abi.source_type(audit.types, p) for p in arguments],
                        "source_results": [abi.source_type(audit.types, p) for p in returned],
                        "parameters": actual[0].hex(), "results": actual[1].hex(),
                        "instruction_sha256": digest(reader.data[reader.i:])}
    for root, (name, _, _) in audit.functions.items():
        if audit.nodes[root]["flags"] & 128:  # generic template
            counts["generic_templates"] += 1
        else:
            require(root in functions, f"no Wasm body for {name}")
    if archive:
        for entry in archive["functions"]:
            require(functions[entry["root"]]["index"] == entry["function_index"],
                    f"receipt index mismatch for {entry['function']}")
    details = {}
    if growth:
        from .resize import collect
        details["growth"] = collect(audit, binary, functions)
    return {**details, "imports": binary.imported, "outside_scope": len(ordinary) - len(functions),
            "additional_bodies": len(binary.bodies) - len(ordinary), "functions": functions}


def projection_receipt(format_id, inputs, report, level, proof):
    return {"format": format_id, "optimization": level, "source": report["source"],
            "sources_sha256": report["sources_sha256"], "ir_sha256": report["ir_sha256"],
            "proof_sha256": digest(proof.read_bytes()), **inputs}


def compare_projection(saved, current):
    # JSON serialization also normalizes the integer record and field keys.
    # Compare encodings to distinguish booleans from integers.
    require(saved.keys() == current.keys(), "wrong projection receipt keys")
    for key, value in current.items():
        require(json.dumps(saved[key], sort_keys=True) == json.dumps(json.loads(json.dumps(value)), sort_keys=True),
                f"projection receipt differs in {key}")
