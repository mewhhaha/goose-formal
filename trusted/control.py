"""Statement-level control graphs. Expressions remain parameterized effects."""
from collections import Counter

from .capture import chain, row
from .frontend import require
from .kernel import nat, vector

FORMAT = "gooxedo-control-1"

LIBRARIES = ("Signed.bend", "Flow.bend", "Control.bend")
KEYWORDS = {27: "if", 28: "while", 29: "for", 30: "loop", 33: "return", 34: "break", 35: "continue"}


class Procedure:
    def __init__(self, audit, root):
        self.audit = audit
        self.nodes = audit.nodes
        self.root = root
        self.source, self.start, self.end = audit.bodies[root]
        self.tokens = audit.sources[self.source].tokens
        self.seen = set()
        self.sites = []
        self.edges = []
        self.imports = []
        self.keywords = set()
        self.counts = Counter()

    def site(self, n, tag, *args):
        pc = len(self.sites)
        self.sites.append((n["id"], tag))
        return (pc, tag, *args)

    def visit(self, n, loop=None):
        require(n["id"] not in self.seen, "cyclic or shared statement")
        self.seen.add(n["id"])
        k = n["kind"]
        if k == 11 or k == 33 and n["flags"] & 2048:
            items = list(chain(self.nodes, n["first"]))
            if k == 33:
                require(len(items) == 1 and n["symbol"] == self.nodes[self.root]["symbol"],
                        "malformed implicit return")
            return [x for item in items for x in self.visit(item, loop)]
        if k in KEYWORDS:
            pos = self.audit.position(n, self.source)
            require(self.start < pos < self.end and self.tokens[pos][1] == KEYWORDS[k]
                    and pos not in self.keywords, "wrong statement keyword or position")
            self.keywords.add(pos)
            self.counts[KEYWORDS[k]] += 1
        if k == 33:
            require(n["symbol"] == self.nodes[self.root]["symbol"], "wrong return destination")
            return [self.site(n, "Finish")]
        if k in (34, 35):
            require(loop is not None and n["symbol"] == loop, "wrong break or continue target")
            return [self.site(n, "Escape" if k == 34 else "Again")]
        if k in (27, 28, 29, 30):
            body = row(self.nodes, n["right"])
            require(body["kind"] == 11, "expected block")
            if k == 27:
                site = self.site(n, "Branch")
                yes = self.visit(body, loop)
                no = []
                if n["third"] != -1:
                    other = row(self.nodes, n["third"])
                    require(other["kind"] in (11, 27), "expected else block or conditional")
                    no = self.visit(other, loop)
                return [(*site, yes, no)]
            require(n["third"] == -1, "unexpected loop continuation")
            # Bind a for iterator exactly once. Re-entering the test site
            # obtains its next value, including after a continue.
            init = [self.site(n, "Update")] if k == 29 else []
            site = self.site(n, "Cycle", k != 30)
            return [*init, (*site, self.visit(body, n["id"]))]
        require(k in (10, 20, 36), f"unsupported statement kind {k}")
        if k == 20 and n["symbol"] != -1:
            callee = row(self.audit.symbols, n["symbol"])["node"]
            if callee in self.audit.functions:
                if callee not in self.imports:
                    self.imports.append(callee)
                self.counts["linked_calls"] += 1
                return [self.site(n, "Call", self.imports.index(callee))]
        if k == 20:
            self.counts["opaque_calls"] += 1
        return [self.site(n, "Update")]

    def wire(self, block, after, targets=None):
        # Resolve backwards, independently of the forward Bend traversal.
        for pc, tag, *args in reversed(block):
            if tag == "Branch":
                yes, no = (self.wire(arm, after, targets) for arm in args)
                edge = ("Choose", yes, no)
            elif tag == "Cycle":
                enter = self.wire(args[1], pc, (after, pc))
                edge = ("Choose", enter, after) if args[0] else ("Jump", enter)
            elif tag == "Call":
                edge = ("Invoke", args[0], after)
            elif tag == "Finish":
                edge = ("Ret",)
            elif tag in ("Escape", "Again"):
                edge = ("Jump", targets[tag == "Again"])
            else:
                edge = ("Jump", after)
            self.edges[pc] = edge
            after = pc
        return after

    def project(self):
        tree = self.visit(row(self.nodes, self.nodes[self.root]["right"]))
        # Loop and transfer keywords cannot occur inside a scalar expression
        # on this profile. Detect omissions as well as altered destinations.
        required = {i for i in range(self.start+1, self.end)
                    if self.tokens[i][1] in ("while", "loop", "for", "break", "continue")}
        require(required <= self.keywords, "unprojected loop or transfer keyword")
        end = len(self.sites)
        self.edges = [None] * end + [("Ret",)]
        require(self.wire(tree, end) == 0 and all(self.edges), "missing control edge")
        return dict(root=self.root, name=self.audit.functions[self.root][0], sites=self.sites,
                    imports=self.imports, source=tree, edges=self.edges, counts=dict(self.counts))


def collect(audit):
    graphs = {}
    counts = Counter()
    for root, (name, _, _) in audit.functions.items():
        try:
            g = Procedure(audit, root).project()
        except ValueError as e:
            raise ValueError(f"{name} control: {e}") from e
        counts.update(g["counts"])
        counts["sites"] += len(g["sites"])
        graphs[root] = g
    shapes = group(graphs.values())
    for graph in graphs.values():
        reassemble(graph, shapes)
    groups = recursive_groups(graphs)
    counts["fragments"] = sum(len(g["fragments"]) for g in graphs.values())
    counts["recursive_groups"] = len(groups)
    counts["proofs"] = len(shapes)
    audit.counts.update({"control_" + k: v for k, v in counts.items()})
    return dict(graphs=graphs, counts=dict(counts), recursive=groups, shapes=shapes)


def fragments(graph, limit):
    # Cut the source tree only at block entries. Hand the detached subtree
    # its actual join and enclosing loop exits. A nested arm may reach the
    # limit before its sibling. No instruction is repeated or omitted.
    end = len(graph["sites"])
    pending = [([*graph["source"], (end, "Finish")], end, end, end)]
    covered = []
    while pending:
        items, after, stop, again = pending.pop()
        sites = []
        labels = {}
        callees = {}

        def label(pc):
            return labels.setdefault(pc, len(labels))

        def call(i):
            return callees.setdefault(i, len(callees))

        def cut(block, join, brk, cont):
            result = []
            for i, (pc, tag, *args) in enumerate(block):
                if len(sites) == limit:
                    pending.append((block[i:], join, brk, cont))
                    result.append((label(pc), "External"))
                    break
                sites.append(pc)
                at = label(pc)
                following = block[i+1][0] if i+1 < len(block) else join
                if tag == "Branch":
                    args = [cut(arm, following, brk, cont) for arm in args]
                elif tag == "Cycle":
                    args = [args[0], cut(args[1], pc, following, pc)]
                elif tag == "Call":
                    args = [call(args[0])]
                result.append((at, tag, *args))
            return tuple(result)

        tree = cut(items, after, stop, again)
        context = (label(after), label(stop), label(again))
        edges = []
        for pc in sites:
            op, *args = graph["edges"][pc]
            if op == "Invoke":
                edges.append((op, call(args[0]), label(args[1])))
            else:
                edges.append((op, *map(label, args)))
        covered.extend(sites)
        yield (tree, context, tuple(edges)), (sites, list(labels), list(callees))
    require(sorted(covered) == list(range(end+1)), "incomplete control fragment coverage")


def group(graphs, limit=3):
    # Sharing is up to an injective relabeling, including external targets.
    groups = {}
    for graph in graphs:
        graph["fragments"] = []
        for key, mapping in fragments(graph, limit):
            i = groups.setdefault(key, len(groups))
            graph["fragments"].append((i, *mapping))
    return list(groups)


def block(items):
    result = "C.EmptyBlock{}"
    for pc, tag, *args in reversed(items):
        if tag == "External":
            result = f"C.External{{{pc}n}}"
        elif tag == "Branch":
            result = f"C.Branch{{{pc}n,{block(args[0])},{block(args[1])},{result}}}"
        elif tag == "Cycle":
            result = f"C.Cycle{{{pc}n,{args[0]}{{}},{block(args[1])},{result}}}"
        else:
            field = f"{args[0]}n" if args else ""
            result = f"C.Do{{{pc}n,C.{tag}{{{field}}},{result}}}"
    return result


def proofs(groups):
    lines = ["import Base", "import ./Flow.bend as F", "import ./Control.bend as C", ""]
    for i, (tree, context, edges) in enumerate(groups):
        code = ",".join("F." + op + "{" + ",".join(f"{n}n" for n in args) + "}"
                        for op, *args in edges)
        targets = ",".join(f"{n}n" for n in context)
        lines.extend([f"def source{i}() -> C.Block:", "  " + block(tree), "",
                      f"def graph{i}() -> List<&2,F.Edge>:", "  [" + code + "]", "",
                      f"def linked{i}() -> C.Linked(source{i}(),{targets},graph{i}()):", "  {==}", ""])
    return "\n".join(lines)


def reassemble(graph, shapes):
    """Expand every cut back to the original tree and every edge to its PC.

    Each child must receive the parent's join and the closest enclosing
    loop's stop/restart labels. Targets cannot be inferred from the
    candidate edges under test.
    """
    end = len(graph["sites"])
    pieces = {sites[0]: (i, sites, labels, calls) for i, sites, labels, calls in graph["fragments"]}
    require(len(pieces) == len(graph["fragments"]), "duplicate fragment entry")
    covered = set()

    def expand(start, after, stop, again):
        require(start in pieces, "missing or repeated fragment")
        i, sites, labels, calls = pieces.pop(start)
        tree, context, edges = shapes[i]
        require(len(set(labels)) == len(labels) and len(set(calls)) == len(calls)
                and [labels[n] for n in context] == [after, stop, again], "wrong transferred loop scope")
        require(len(sites) == len(edges), "missing fragment edges")
        for pc, (op, *args) in zip(sites, edges):
            mapped = ((op, calls[args[0]], labels[args[1]]) if op == "Invoke"
                      else (op, *(labels[n] for n in args)))
            require(pc not in covered and mapped == tuple(graph["edges"][pc]), "changed graph edge")
            covered.add(pc)
        seen = []

        def restore(items, join, brk, cont):
            full = []
            for j, (local, tag, *args) in enumerate(items):
                pc = labels[local]
                following = labels[items[j+1][0]] if j+1 < len(items) else join
                if tag == "External":
                    require(j+1 == len(items), "nonterminal control cut")
                    full.extend(expand(pc, join, brk, cont))
                    continue
                seen.append(pc)
                if tag == "Branch":
                    args = [restore(arm, following, brk, cont) for arm in args]
                elif tag == "Cycle":
                    args = [args[0], restore(args[1], pc, following, pc)]
                elif tag == "Call":
                    args = [calls[args[0]]]
                full.append((pc, tag, *args))
            return full

        result = restore(tree, after, stop, again)
        require(seen == sites, "wrong statement order")
        return result

    tree = expand(0, end, end, end)
    require(not pieces and len(covered) == end+1 and tree == [*graph["source"], (end, "Finish")],
            "fragment assembly differs from source")


def recursive_groups(graphs):
    """Strongly connected components of linked statement calls."""
    order, low, stack, active, groups = {}, {}, [], set(), []

    def visit(root):
        order[root] = low[root] = len(order)
        stack.append(root)
        active.add(root)
        for callee in graphs[root]["imports"]:
            if callee not in order:
                visit(callee)
                low[root] = min(low[root], low[callee])
            elif callee in active:
                low[root] = min(low[root], order[callee])
        if order[root] == low[root]:
            members = []
            while True:
                member = stack.pop()
                active.remove(member)
                members.append(member)
                if member == root:
                    break
            if len(members) > 1 or root in graphs[root]["imports"]:
                groups.append(sorted(members))

    for root in graphs:
        if root not in order:
            visit(root)
    return groups


def term(tag, *args):
    fields = "()"
    for arg in reversed(args):
        fields = f"({arg}, {fields})"
    return f"(.{tag}, {fields})"


def source_term(items):
    result = term("Control_3a_EmptyBlock")
    for pc, tag, *args in reversed(items):
        name = "Control_3a_" + tag
        if tag == "External":
            result = term(name, nat(pc))
        elif tag == "Branch":
            result = term(name, nat(pc), source_term(args[0]), source_term(args[1]), result)
        elif tag == "Cycle":
            result = term(name, nat(pc), term(str(args[0])), source_term(args[1]), result)
        else:
            result = term("Control_3a_Do", nat(pc), term(name, *map(nat, args)), result)
    return result


def audit(shapes, proof):
    lines = proof.read_text().splitlines()
    positions = {line: i for i, line in enumerate(lines) if line.startswith(("source", "graph", "linked"))}
    for i, (tree, context, edges) in enumerate(shapes):
        source = positions.get(f"source{i} : Control_3a_Block =")
        graph = positions.get(f"graph{i} : (List -.Q2 -Flow_3a_Edge) =")
        code = vector(term("Flow_3a_" + op, *map(nat, args)) for op, *args in edges)
        require(source is not None and lines[source+1] == "  " + source_term(tree), "wrong kernel control tree")
        require(graph is not None and lines[graph+1] == "  " + code, "wrong kernel control graph")
        targets = " ".join(map(nat, context))
        require(f"linked{i} : (Control_3a_Linked source{i} {targets} graph{i}) =" in positions,
                f"missing control proof linked{i}")
