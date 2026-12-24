"""Check every array load that the pinned code generator moves out of a loop.

The observer records each descriptor cached by `cg_hoist_enter_loop` and
`cg_hoist_enter_for`, each iteration over a cached view, and each access
that uses one. The checker below never reads the compiler's own verdict
on aliasing. It walks the whole loop again in the optimized IR and gives
a reason why each effect leaves the descriptor alone, or refuses.
"""
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from .capture import chain, require, row
from .kernel import nat


LIBRARIES = ("Hoists.bend", "Separate.bend")

# The observer only adds output. MUTANT stays zero in an ordinary run,
# so the emitted Wasm must be identical to the reference compiler's.
# Tests select a broken rule with --expansion-node-limit 100000+MUTANT.
OBSERVER = """
import os;
var gooxedo_mutant: i64 = 0;
fn gooxedo_hoist(kind: i64, f: CgBody&, node: i64, h: CgHoist&) {
    var out: u8[>..] = [];
    out.push('['); out.format(kind); out.push(','); out.format(f.function); out.push(','); out.format(node);
    out.push(','); out.format(h.sym); out.push(','); out.format(h.field); out.push(','); out.format(h.target_type);
    out.push(','); out.format(h.len_local >= 0);
    out.push(','); out.format(h.gooxedo_loop); out.push(','); out.format(h.gooxedo_pointer); out.append("]\\n"); write_stdout(out);
}
"""
LOOP, VIEW, USE = range(3)


def edit(text, *changes):
    for old, new in changes:
        require(text.count(old) == 1, f"unexpected hoist code {old[:60]!r}")
        text = text.replace(old, new)
    return text


def instrument(text):
    text = edit(text,
        # Every entry remembers the loop that filled it.
        ("struct CgHoist {\n", "struct CgHoist {\n    gooxedo_loop: i32 = -1,\n    gooxedo_pointer: i32 = -1,\n"),
        ("        f.hoists.push(CgHoist {\n", "        f.hoists.push(CgHoist {\n            gooxedo_loop: node as i32,\n"),
        # Tell the emitter which loop receives the descriptor.
        ("recursive fn cg_hoist_emit_cands(p: Program&, m: CgModule&, f: CgBody&, cands: CgHoist[:], cand_count: i64) {",
         "recursive fn cg_hoist_emit_cands(p: Program&, m: CgModule&, f: CgBody&, cands: CgHoist[:], cand_count: i64, site: i64) {"),
        ("{ cg_hoist_emit_cands(p, m, f, cands, cand_count); }\n    return mark;",
         "{ cg_hoist_emit_cands(p, m, f, cands, cand_count, node); }\n    return mark;"),
        ("        cg_hoist_emit_cands(p, m, f, cands, cand_count);\n    }\n}",
         "        cg_hoist_emit_cands(p, m, f, cands, cand_count, node);\n    }\n}"),
        ("for i in 0..ready_count { f.hoists.push(ready[i]); }",
         "for i in 0..ready_count { ready[i].gooxedo_loop = site as i32; gooxedo_hoist(0, f, site, ready[i]); f.hoists.push(ready[i]); }"),
        # An entry can copy its pointer from an outer entry without a length.
        ("    var existing_ptr: i32 = -1;\n", "    var existing_ptr: i32 = -1; var gooxedo_from: i32 = -1;\n"),
        ("            existing_ptr = f.hoists[hi].ptr_local;\n", "            existing_ptr = f.hoists[hi].ptr_local; gooxedo_from = f.hoists[hi].gooxedo_loop;\n"),
        ("cands[cand_count] = CgHoist {\n            sym: sym as i32, field: field as i32, ptr_local: existing_ptr,", "cands[cand_count] = CgHoist {\n            gooxedo_pointer: gooxedo_from, sym: sym as i32, field: field as i32, ptr_local: existing_ptr,"),
        # Iterating over a view needs no entry in f.hoists.
        ("    var seq_hoistable = false;\n", "    var seq_hoistable = false; let gooxedo_stable = stable_view;\n"),
        ("                stable_view = true;\n            }\n        }\n    }\n",
         "                stable_view = true;\n            }\n        }\n    }\n"
         "    if sequence && stable_view && seq_hoistable && (!gooxedo_stable || f.hoists.len < 4) {\n"
         "        var gooxedo_view = CgHoist { gooxedo_loop: node as i32, sym: seq_sym as i32, field: seq_field as i32, len_local: 0, target_type: seq_ty as i32 };\n"
         "        gooxedo_hoist(1, f, node, gooxedo_view);\n    }\n"),
        ("        if f.hoists[i].sym == sym as i32 && f.hoists[i].field == field as i32 { return i; }",
         "        if f.hoists[i].sym == sym as i32 && f.hoists[i].field == field as i32 { gooxedo_hoist(2, f, expr, f.hoists[i]); return i; }"),
        # Broken rules for the rejection tests.
        ("fn cg_hoist_disjoint(p: Program&, f: CgBody&, cand: CgHoist&, target_node: i64) -> bool {",
         "fn cg_hoist_disjoint(p: Program&, f: CgBody&, cand: CgHoist&, target_node: i64) -> bool {\n"
         "    if gooxedo_mutant == 1 { return true; }"),
        ("alive_count: i64&) {\n    if sym < 0 { return; }",
         "alive_count: i64&) {\n    if sym < 0 || gooxedo_mutant == 2 { return; }"),
        ("if cidx < 0 || !m.functions[cidx].header_pure {",
         "if cidx < 0 || gooxedo_mutant != 3 && !m.functions[cidx].header_pure {"),
    )
    return text + OBSERVER.replace("\nimport os;\n", "\n")


def digest(path):
    with path.open("rb") as file:
        return sha256(file.read()).hexdigest()


def build(tree, work, compiler, cc):
    sources = work / "sources"
    sources.mkdir()
    for path in tree.glob("*.goose"):
        shutil.copyfile(path, sources / path.name)
    shutil.copytree(tree.parent / "native", work / "native")
    codegen = sources / "codegen.goose"
    codegen.write_text("import os;\n" + instrument(codegen.read_text()))
    driver = sources / "driver.goose"
    call = "optimize_program(p); let optimized = clock_ns();"
    driver.write_text(edit(driver.read_text(),
        ("if o.dump_ir {\n                    driver_ir(p);", "if o.dump_ir && o.check {\n                    driver_ir(p);"),
        (call, "optimize_program(p); if o.dump_ir { driver_ir(p); } "
               "gooxedo_mutant = p.expansion_limit - 100000; let optimized = clock_ns();")))
    subprocess.run([compiler, "--no-daemon", "sources/main.goose", "--target", "native",
                    "-O2", "-o", "observed.c"], cwd=work, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([cc, "-std=gnu11", "-O0", "observed.c", "-lm", "-ldl", "-pthread", "-o", "observed"],
                   cwd=work, check=True)
    return work / "observed"


# Node, type and symbol numbers of the pinned model.goose.
FUNCTION, VARIABLE, NAME, UNARY, CALL, MEMBER, INDEX, FUNCTION_VALUE = 3, 10, 17, 18, 20, 21, 22, 43
WHILE, FOR, LOOP_NODE, ASSIGN, BINDING, PATTERN = 28, 29, 30, 36, 48, 52
ARRAY_TYPE, SLICE_TYPE, REF_TYPE = 5, 6, 7
GLOBAL, PARAMETER, BUILTIN, CAPTURE = 2, 4, 64, 128
OPTIONAL, UNSIGNED, UNSAFE, DISPATCH = 2, 1, 512, 1 << 33
DEREF, ADDRESS, REBIND, INCREMENT = 23, 49, 18, (34, 35)

# Evaluating one of these does not itself write to existing storage.
# Their children are checked separately. Unlisted kinds are refused.
READS = {11, 12, 13, 14, 15, 16, 17, 19, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32,
         33, 34, 35, 37, 45, 46, 47}
# Declarations and types nested in the loop body are not evaluated there.
INERT = {1, 3, 5, 7, 9, 38, 39, 40, 41, 43, 49, 55}
QUERIES = {"print", "str", "assert", "abort", "exit", "hardware_threads", "default", "copy",
           "bytes_of", "len", "cap", "index_of", "range_index", "check_length"}
GROW, SHRINK = {"format", "push", "append", "to_bytes"}, {"pop", "pop_n", "resize", "clear"}


class Storage:
    """Which descriptor cells a value of each type holds inline."""

    def __init__(self, ir):
        self.types, self.nodes = ir["types"], ir["nodes"]
        self.inline = {}

    def strip(self, t):
        return row(self.types, t)["element"] if self.kind(t) == REF_TYPE else t

    def kind(self, t):
        return row(self.types, t)["kind"] if t >= 0 else -1

    def owner(self, t):
        if self.kind(t) != ARRAY_TYPE:
            return False
        t = row(self.types, t)
        return t["array_kind"] in (1, 3, 4) or t["array_kind"] == 2 and t["count"] < 0

    def key(self, t):
        # Drop constness and capacity, which can differ between two
        # views of one owner. Nominal types keep their identity.
        n = row(self.types, t)
        k = n["kind"]
        if k in (2, 3, 4):
            return k, n["count"], n["storage"], n["flags"] & UNSIGNED
        if k == ARRAY_TYPE:
            return ("owner" if self.owner(t) else "array", self.key(n["element"]))
        if k in (SLICE_TYPE, REF_TYPE):
            return k, self.key(n["element"])
        if k in (8, 9):
            return k, n["declaration"], n["arguments"]
        return k, t

    def cells(self, t):
        """Descriptor types stored inside a value, or None if unknown."""
        if t in self.inline:
            return self.inline[t]
        self.inline[t] = None  # recursive storage is refused
        n = row(self.types, t)
        k = n["kind"]
        found = set()
        parts = []
        if k in (SLICE_TYPE, REF_TYPE):
            found.add(self.key(t))
        elif k == ARRAY_TYPE:
            if self.owner(t):
                found.add(self.key(t))
            parts.append(n["element"])
        elif k in (8, 9, 13):
            for f in chain(self.nodes, n["first"]):
                parts.append(f["type_id"])
        elif k not in (2, 3, 4, 10):
            return None
        for part in parts:
            inner = self.cells(part) if part >= 0 else None
            if inner is None:
                return None
            found |= inner
        self.inline[t] = frozenset(found)
        return self.inline[t]


class Place:
    """A root symbol and the fields leading to a cell.

    direct means that the path crosses no reference, slice or owner, so
    the cell lies in the root variable's own slot. exact is false below
    an array element, where the path only names an enclosing cell.
    """

    def __init__(self, root, fields=(), direct=False):
        self.root, self.fields, self.direct = root, tuple(fields), direct


class Check:
    def __init__(self, ir):
        self.ir = ir
        self.nodes, self.symbols = ir["nodes"], ir["symbols"]
        self.store = Storage(ir)
        self.parents = {}
        self.rebound = {}
        self.escapes = {}

    def text(self, i):
        return row(self.ir["tokens"], i)["text"]

    def place(self, i):
        n = row(self.nodes, i)
        k, ty = n["kind"], self.store.kind
        if k == NAME and n["symbol"] >= 0:
            return Place(n["symbol"], (), True)
        if k == UNARY and n["integer"] in (DEREF, ADDRESS):
            return self.pointee(n["left"])
        if k in (MEMBER, INDEX):
            left = row(self.nodes, n["left"])
            p = self.pointee(left["id"])
            if k == MEMBER:
                if n["symbol"] < 0 or row(self.nodes, n["symbol"])["kind"] != 6:
                    return Place(None)
                return Place(p.root, (*p.fields, n["symbol"]), p.direct)
            t = self.store.strip(left["type_id"])
            fixed = ty(t) == ARRAY_TYPE and row(self.store.types, t)["array_kind"] == 0
            return Place(p.root, p.fields, p.direct and fixed)
        return Place(None)

    def pointee(self, i):
        """The storage reached after an implicit dereference."""
        p = self.place(i)
        if self.store.kind(row(self.nodes, i)["type_id"]) == REF_TYPE:
            return Place(p.root, p.fields)
        return p

    def rebinds(self, function):
        """Reference variables that one function points elsewhere."""
        if function not in self.rebound:
            found = set()
            pending = [row(self.nodes, function)["right"]]
            while pending:
                n = row(self.nodes, pending.pop())
                if n["kind"] == ASSIGN and n["integer"] == REBIND:
                    p = self.place(n["left"])
                    if not p.fields:
                        found.add(p.root)
                pending.extend(c["id"] for c in self.children(n))
            self.rebound[function] = found
        return self.rebound[function]

    def private(self, function, symbol):
        """Whether only direct assignments can reach a slice variable.

        That needs no reference to it and no closure in the function,
        since a closure could assign a captured variable when called.
        """
        if self.store.kind(row(self.symbols, symbol)["type_id"]) != SLICE_TYPE:
            return False
        if function not in self.escapes:
            found, closed = set(), True
            pending = [row(self.nodes, function)["right"]]
            while pending:
                n = row(self.nodes, pending.pop())
                if n["kind"] == UNARY and n["integer"] == ADDRESS:
                    found.add(self.place(n["left"]).root)
                closed &= n["kind"] not in (FUNCTION, FUNCTION_VALUE)
                pending.extend(c["id"] for c in self.children(n))
            self.escapes[function] = found if closed else None
        found = self.escapes[function]
        return found is not None and None not in found and symbol not in found

    def children(self, n):
        for side in ("left", "right", "third", "first"):
            if n[side] < 0:
                continue
            # Any operand can start a list. An inlined return keeps its
            # results on the left and a declaration of several variables
            # keeps their initial values on the right.
            yield from chain(self.nodes, n[side])

    def descriptor(self, function, symbol, field, early=True):
        """The cells read to reach a pointer and length.

        An early load runs before the code asks for it. It must not start
        from a global variable or follow a reference that can be null.
        """
        s = row(self.symbols, symbol)
        local = s["owner"] == function and not s["flags"] & GLOBAL
        require((local or not early and s["flags"] & GLOBAL) and not s["flags"] & (CAPTURE | BUILTIN | 1 | 16),
                "cached descriptor is not rooted in a local")
        cells = []

        def through(place, t):
            # Follow at most one reference. Its pointer must stay put too.
            if self.store.kind(t) != REF_TYPE:
                return place, t
            require(not early or not row(self.store.types, t)["flags"] & OPTIONAL, "early load of an optional reference")
            cells.append((place, self.store.key(t)))
            return Place(place.root, place.fields), self.store.strip(t)

        place, t = through(Place(symbol, (), True), s["type_id"])
        if field >= 0:
            f = row(self.nodes, field)
            require(f["kind"] == 6, "cached member is not a field")
            place, t = through(Place(place.root, (field,), place.direct), f["type_id"])
        require(self.store.kind(t) == SLICE_TYPE or self.store.owner(t), "cached value has no descriptor")
        cells.append((place, self.store.key(t)))
        return cells, t

    def apart(self, function, cell, target, written):
        """Name the proof rule that separates a write from one cell."""
        place, key = cell
        if written is not None and key not in written:
            return "kinds"
        if not target.direct or target.root is None:
            # References to a reference variable do not exist, so only
            # a direct assignment can change where the root points.
            return "slots" if place.direct and not place.fields and key[0] == REF_TYPE else None
        t = row(self.symbols, target.root)
        if t["flags"] & CAPTURE:
            return None
        if place.direct:
            if target.root != place.root:
                return "slots"
            split = any(a != b for a, b in zip(place.fields, target.fields))
            return "slots" if split else None
        # A reference received from the caller cannot point into this
        # call's frame, unless the function points it somewhere else.
        root = row(self.symbols, place.root)
        fields = [row(self.nodes, f)["type_id"] for f in place.fields]
        if (root["flags"] & PARAMETER and self.store.kind(root["type_id"]) == REF_TYPE
                and all(self.store.kind(f) != REF_TYPE for f in fields)
                and place.root not in self.rebinds(function)
                and t["owner"] == function and not t["flags"] & (GLOBAL | PARAMETER)):
            return "older"
        return None

    def loop(self, function, node, symbol, field):
        """Give a reason for every effect in one loop, or refuse the load."""
        n = row(self.nodes, node)
        require(n["kind"] in (WHILE, FOR, LOOP_NODE), "descriptor cached outside a loop")
        cells, _ = self.descriptor(function, symbol, field)
        private = field < 0 and self.private(function, symbol)
        reasons = Counter()

        def fail(i, why):
            token = row(self.ir["tokens"], row(self.nodes, i)["token"])
            path = self.ir["sources"][token["source"]] if token["source"] >= 0 else "?"
            raise ValueError(f"load moved across {why} at {Path(path).name}:{token['line']} (node {i}, loop {node})")

        def write(i, target, written, why):
            for cell in cells:
                rule = self.apart(function, cell, target, written)
                if rule is None:
                    fail(i, why)
                reasons[rule] += 1

        def bind(i, s):
            if s < 0:
                return
            if s == symbol:
                fail(i, "a new binding of its own root")
            reasons["slots"] += 1

        def assign(n, callee=None):
            left = row(self.nodes, n["left"])
            if left["kind"] not in (NAME, MEMBER, INDEX) or n["symbol"] != -1:
                fail(n["id"], "an unsupported assignment")
            ty = left["type_id"]
            if n["integer"] == REBIND and self.store.kind(ty) == REF_TYPE:
                target, written = self.place(left["id"]), {self.store.key(ty)}
            else:
                target, written = self.pointee(left["id"]), self.store.cells(self.store.strip(ty))
            if callee is None:
                write(n["id"], target, written, "an assignment")
            elif written is None or written:
                # A callee sees none of our locals by name.
                local = (target.direct and row(self.symbols, target.root)["owner"] == callee
                         and not row(self.symbols, target.root)["flags"] & (GLOBAL | CAPTURE))
                if not local:
                    fail(n["id"], "an assignment in a call")

        def call(n, callee=None):
            s = n["symbol"]
            if private and callee is None and (s < 0 or not row(self.symbols, s)["flags"] & BUILTIN):
                reasons["private"] += 1
                return
            if s < 0 or n["flags"] & DISPATCH:
                fail(n["id"], "an unknown call")
            target = row(self.symbols, s)
            args = list(chain(self.nodes, n["first"]))
            if not target["flags"] & BUILTIN:
                if callee is not None or not target["flags"] & 1 or target["node"] < 0:
                    fail(n["id"], "a call")
                body = row(self.nodes, target["node"])
                if body["kind"] != FUNCTION or body["right"] < 0:
                    fail(n["id"], "a call without a body")
                visit(body["right"], target["node"])
                reasons["calls"] += 1
                return
            name = self.text(target["name_token"])
            if name in QUERIES:
                return
            if callee is not None:
                fail(n["id"], f"{name} in a call")
            if name == "move_from":
                ty = self.store.strip(args[0]["type_id"])
                require(self.store.kind(ty) in (ARRAY_TYPE, SLICE_TYPE), "unexpected copy destination")
                write(n["id"], Place(None), self.store.cells(row(self.store.types, ty)["element"]), name)
                return
            if name not in GROW | SHRINK:
                fail(n["id"], name)
            out = args[1] if name == "to_bytes" else args[0]
            ty = self.store.strip(out["type_id"])
            if self.store.kind(ty) != ARRAY_TYPE:
                fail(n["id"], f"{name} of another kind of storage")
            place = self.pointee(out["id"])
            write(n["id"], place, {self.store.key(ty)}, name)
            # New elements land past the length, where no live reference
            # points. After a shrink they can reuse an element's cells.
            if name in SHRINK:
                write(n["id"], place, self.store.cells(row(self.store.types, ty)["element"]), f"{name} of its container")
            else:
                reasons["spare"] += 1

        active = set()

        def visit(i, callee=None):
            n = row(self.nodes, i)
            k = n["kind"]
            require(i not in active, "cyclic loop body")
            if k in INERT:
                return
            active.add(i)
            if k in (VARIABLE, FOR, BINDING, PATTERN):
                if callee is None:
                    bind(i, n["symbol"] if k in (VARIABLE, BINDING) else -1)
            elif k == ASSIGN:
                assign(n, callee)
            elif k == CALL:
                call(n, callee)
            elif k == UNARY:
                # Other unary operators and taking an address only read.
                if n["integer"] in INCREMENT:
                    fail(i, "an increment")
            elif k not in READS:
                fail(i, f"node kind {k}")
            if k == 45 and n["flags"] & UNSAFE and self.store.kind(n["type_id"]) == REF_TYPE:
                fail(i, "an unchecked reference")
            for child in self.children(n):
                visit(child["id"], callee)
            active.remove(i)

        if n["kind"] == WHILE:
            visit(n["left"])
        for b in chain(self.nodes, n["first"]) if n["kind"] == FOR else ():
            visit(b["id"])
        visit(n["right"])
        return reasons

    def enclosed(self, i, loop):
        """Whether an expression is evaluated inside a loop."""
        if loop not in self.parents:
            n = row(self.nodes, loop)
            inside = set()
            pending = [n["right"]] + ([n["left"]] if n["kind"] == WHILE else [])
            while pending:
                j = pending.pop()
                if j in inside:
                    continue
                inside.add(j)
                pending.extend(c["id"] for c in self.children(row(self.nodes, j)))
            self.parents[loop] = inside
        return i in self.parents[loop]


def check(ir, events):
    """Validate each moved load and each access that uses it."""
    checker = Check(ir)
    loads, uses, copies = {}, set(), set()
    for event in events:
        require(len(event) == 9 and event[0] in (LOOP, VIEW, USE), "unexpected hoist event")
        kind, function, node, symbol, field, ty, length, loop, source = event
        if kind == USE:
            uses.add((function, node, symbol, field, loop))
        else:
            require(loop == node, "cached descriptor names another loop")
            if source >= 0:
                copies.add((function, node, symbol, field, source))
            loads.setdefault((function, node, symbol, field), set()).add((kind, ty, bool(length)))
    totals, sites = Counter(), []
    for site, forms in sorted(loads.items()):
        function, node, symbol, field = site
        reasons = checker.loop(*site)
        _, t = checker.descriptor(function, symbol, field)
        require(all(checker.store.key(ty) == checker.store.key(t) for _, ty, _ in forms), "wrong cached type")
        totals.update(reasons)
        sites.append([*site, 2 if any(n for *_, n in forms) else 1, sorted(reasons)])
    for function, expr, symbol, field, loop in sorted(uses):
        p = checker.place(expr)
        n = row(checker.nodes, expr)
        while n["kind"] == UNARY and n["integer"] in (DEREF, ADDRESS):
            n = row(checker.nodes, n["left"])
        base = n
        if n["kind"] == MEMBER:
            base = row(checker.nodes, n["left"])
            while base["kind"] == UNARY and base["integer"] in (DEREF, ADDRESS):
                base = row(checker.nodes, base["left"])
        require(base["kind"] == NAME and p.root == symbol and p.fields == ((field,) if field >= 0 else ()),
                "access reads a different descriptor")
        # Deferred code is emitted once for each exit. Another loop may
        # cache the same descriptor there, so check the one that was used.
        require((function, loop, symbol, field) in loads, "access uses an unknown cached descriptor")
        require(checker.enclosed(expr, loop), "cached descriptor used outside its loop")
    # The copy happens when the inner loop starts, so the outer copy must
    # still be valid there. No access to the outer entry records this.
    for function, loop, symbol, field, source in sorted(copies):
        require((function, source, symbol, field) in loads, "pointer copied from an unknown cached descriptor")
        require(checker.enclosed(loop, source), "cached pointer copied outside its loop")
    forms = [form for group in loads.values() for form in group]
    return dict(loads=len(loads), cached=sum(k == LOOP for k, *_ in forms), views=sum(k == VIEW for k, *_ in forms),
                uses=len({use[:4] for use in uses}), reasons=dict(sorted(totals.items())), sites=sites)


def observe(work, compiler, observer, source, flags=(), mutant=0):
    """Compile once with each compiler and check that only the trace differs."""
    args = ["--no-daemon", "--stdlib", compiler.parent / "stdlib", "--jobs", "1", "-O2", *flags]
    binary = work / "observed.wasm"
    if mutant:
        args += ["--expansion-node-limit", str(100000 + mutant)]
    with (work / "trace").open("wb") as file:
        subprocess.run([observer, *args, source, "--dump-ir", "-o", binary], check=True, stdout=file)
    if not mutant:
        reference = work / "reference.wasm"
        subprocess.run([compiler, *args, source, "-o", reference], check=True, stdout=subprocess.DEVNULL)
        require(binary.read_bytes() == reference.read_bytes(), "instrumentation changed Wasm")
    with (work / "trace").open("rb") as file:
        raw = file.readline()
        ir = json.loads(raw)
        events = [json.loads(line) for line in file if line.startswith(b"[")]
    return ir, events, dict(flags=list(flags), optimized_sha256=sha256(raw).hexdigest(), wasm_sha256=digest(binary))


PROFILES = {"wasm32": ("--library",), "wasm64": ("--library", "--wasm-memory64")}


def profile(work, name, compiler, observer, source):
    folder = work / name
    folder.mkdir()
    ir, events, record = observe(folder, compiler, observer, source, PROFILES[name])
    return {**record, **check(ir, events)}


def measure(tree, compiler, cc, directory):
    """Rebuild the compiler with the observer and check its own compilation."""
    with tempfile.TemporaryDirectory(dir=directory) as folder:
        work = Path(folder)
        observer = build(tree, work, compiler, cc)
        with ProcessPoolExecutor(len(PROFILES)) as pool:
            jobs = {name: pool.submit(profile, work, name, compiler, observer, tree / "main.goose")
                    for name in PROFILES}
            runs = {name: job.result() for name, job in jobs.items()}
        return dict(sources_sha256={p.name: digest(p) for p in sorted(tree.glob("*.goose"))},
                    compiler_sha256=digest(compiler), observer_sha256=digest(work / "sources/codegen.goose"),
                    runs=runs)


# A cached entry holds the pointer alone or the pointer and the length.
# Both widths of address put each of them in its own cell.
WIDTHS = 1, 2
STEP = "~step: List<&2,Nat> -> List<&2,Nat> -> Nat -> H.Turn"


def proofs():
    lines = ["import Base", "import ./Hoists.bend as H", "import ./Separate.bend as P", "",
             "def needed() -> H.Needed():", "  H.stale()", "",
             "def possible() -> H.Possible():", "  H.possible()", ""]
    for w in WIDTHS:
        lines += [f"def hoist{w}({STEP}, +turns: Nat, +at: Nat, +mem: List<&2,Nat>, +s: Nat,",
                  f"           clear: H.Clear(~step,turns,{w}n,at,mem,s)) -> H.Hoist(~step,turns,{w}n,at,mem,s):",
                  f"  H.hoist(~step,turns,{w}n,at,mem,s,clear)", "",
                  f"def slots{w}(+xs: List<&2,Nat>, +j: Nat, +k: Nat, +i: Nat, +skip: Nat, +base: Nat,",
                  "           distinct: H.Apart(j,k), within: P.Le(1n+i,P.size(xs,j)),",
                  f"           fits: P.Le(Nat.add(skip,{w}n),P.size(xs,k))) ->",
                  f"  H.Miss({w}n,P.end(i,P.start(xs,j,base)),P.end(skip,P.start(xs,k,base))):",
                  f"  P.nested(xs,j,k,i,skip,{w}n,base,distinct,within,fits)", "",
                  f"def kinds{w}(+i: Nat, +at: Nat, +map: List<&2,Nat>, +t: Nat,",
                  f"           differ: H.Apart(H.read(i,map),t), typed: P.Holds({w}n,at,map,t)) -> H.Miss({w}n,i,at):",
                  f"  P.kinds({w}n,i,at,map,t,differ,typed)", ""]
    return "\n".join(lines)


def audit(proof):
    """Compare the kernel's statements, not only their names."""
    statements = set(proof.read_text().splitlines())
    cells = "(List -.Q2 -Nat)"
    expected = ["needed : Hoists_3a_Needed =", "possible : Hoists_3a_Possible ="]
    for w in WIDTHS:
        n = nat(w)
        expected += [
            f"hoist{w}.qv : ∀+x0 : Nat -> ∀+x1 : Nat -> ∀+x2 : {cells} -> ∀+x3 : Nat -> "
            f"∀x4 : (Hoists_3a_Clear.qv x0 +{n} +x1 +x2 +x3) -> (Hoists_3a_Hoist.qv +x0 +{n} +x1 +x2 +x3) =",
            f"slots{w} : ∀+x0 : {cells} -> ∀+x1 : Nat -> ∀+x2 : Nat -> ∀+x3 : Nat -> ∀+x4 : Nat -> ∀+x5 : Nat -> "
            f"∀x6 : (Hoists_3a_Apart x1 x2) -> ∀x7 : (Separate_3a_Le (.Succ, (x3, ())) (Separate_3a_size x0 x1)) -> "
            f"∀x8 : (Separate_3a_Le (Nat.add x4 {n}) (Separate_3a_size x0 x2)) -> "
            f"(Hoists_3a_Miss {n} +(Separate_3a_end x3 (Separate_3a_start x0 x1 x5)) "
            f"+(Separate_3a_end x4 (Separate_3a_start x0 x2 x5))) =",
            f"kinds{w} : ∀+x0 : Nat -> ∀+x1 : Nat -> ∀+x2 : {cells} -> ∀+x3 : Nat -> "
            f"∀x4 : (Hoists_3a_Apart (Hoists_3a_read x0 x2) x3) -> ∀x5 : (Separate_3a_Holds {n} +x1 +x2 +x3) -> "
            f"(Hoists_3a_Miss {n} +x0 +x1) ="]
    for line in expected:
        require(line in statements, f"wrong kernel statement for {line.split()[0]}")
