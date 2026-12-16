"""Lexical binding witnesses for checked variable references."""
from bisect import bisect_right
from collections import Counter, defaultdict

from .capture import row
from .frontend import require

FORMAT = "gooxedo-bindings-1"
LIBRARIES = ("Binding.bend",)


def scopes(tokens):
    """Match braces, and associate statements with their terminating semicolon."""
    closing = {}
    semis = {}
    stack = []
    for pos, (_, word) in enumerate(tokens):
        if word == "{":
            stack.append(pos)
        elif word == "}":
            closing[stack.pop()] = pos
        elif word in ("let", "var", "for"):
            semis[pos] = stack[-1] if stack else -1
    # Match each initializer to the next semicolon at its own brace depth.
    end = {}
    for pos in reversed(range(len(tokens))):
        word = tokens[pos][1]
        if word == "}":
            stack.append(pos)
        elif word == "{":
            stack.pop()
        elif word == ";":
            end[stack[-1] if stack else -1] = pos
        elif pos in semis and word != "for":
            owner = semis[pos]
            semis[pos] = owner, end[closing[owner] if owner != -1 else -1]
    return closing, semis


def declarations(a, index, functions):
    """Tokens determine visibility. The IR supplies no scope or lifetime bounds."""
    tokens = a.sources[index].tokens
    closing, sites = scopes(tokens)
    starts = sorted(functions)
    for pos, bounds in sites.items():
        word = tokens[pos][1]
        block = bounds if word == "for" else bounds[0]
        if block == -1:
            require(word != "for", "top-level loop")
            yield pos + 1, -1, "global", 0, 0, 10, 2 | (8 if word == "var" else 0), pos
            continue
        j = bisect_right(starts, pos) - 1
        require(j >= 0, "declaration outside function")
        root = functions[starts[j]]
        require(pos < a.bodies[root][2], "variable outside function")
        names = [pos+1]
        while tokens[names[-1]+1][1] == ",":
            names.append(names[-1] + 2)
        nxt = names[-1] + 1
        if word == "for":
            require(tokens[nxt][1] == "in", "expected iterator")
            depth = 0
            for body in range(nxt + 1, closing[block]):
                item = tokens[body][1]
                if not depth and item == "{":
                    break
                depth += (item in ("(", "[")) - (item in (")", "]"))
            else:
                raise ValueError("missing loop body")
            for name in names:
                yield name, root, "iterator", body + 1, closing[body], 48, 0, pos
        else:
            require(tokens[nxt][1] in (":", "="), "expected binding or annotation")
            for name in names:
                kind = 10 if len(names) == 1 else 48
                yield name, root, "local", bounds[1] + 1, closing[block], kind, 8 if word == "var" else 0, pos


def ownership(a):
    """Recover function membership without relying on symbol owners."""
    functions = defaultdict(list)
    owners = {}
    for fn in a.nodes:
        if fn["kind"] != 3:
            continue
        owner = fn["id"]
        root = owner if owner in a.bodies else fn["origin"]
        if root not in a.bodies:
            continue
        require(fn["token"] == a.nodes[root]["token"], "wrong specialized declaration")
        if not fn["flags"] & 128:
            functions[root].append(owner)
        todo = [fn["right"], fn["first"]]
        while todo:
            i = todo.pop()
            if i == -1:
                continue
            if i in owners:
                require(owners[i] == owner, "variable subtree shared between functions")
                continue
            owners[i] = owner
            n = row(a.nodes, i)
            todo.extend(n[k] for k in ("left", "first", "right", "third", "next"))
    return functions, owners


def environment(a, functions, owners):
    funcs = defaultdict(dict)
    for root, (index, start, end) in a.bodies.items():
        funcs[index][start] = root
    loops = {}
    for loop in a.nodes:
        if loop["kind"] == 29 and loop["id"] in owners:
            owner = owners[loop["id"]]
            index = row(a.tokens, loop["token"])["source"]
            site = a.position(loop, index)
            loops[owner, site] = a.position(row(a.nodes, loop["right"]), index)
    symbols = {}
    counts = Counter()
    for s in a.symbols:
        if s["node"] == -1:
            continue
        d = row(a.nodes, s["node"])
        if d["kind"] not in (4, 10, 48) or d["kind"] == 48 and d["flags"] & (1 << 41):
            continue
        index = row(a.tokens, d["token"])["source"]
        if index not in a.scope:
            continue
        owner = owners.get(d["id"], -1)
        if owner == -1 and d["kind"] == 4 and row(a.nodes, s["owner"])["flags"] & 8:
            continue  # External declaration without a body
        require(s["owner"] == owner, "wrong variable owner")
        if owner != -1 and a.nodes[owner]["flags"] & 128:
            continue
        key = owner, index, a.position(d, index)
        require(key not in symbols, f"duplicate variable at {key}")
        symbols[key] = d

    env = defaultdict(list)
    globals_ = {}
    for index in sorted(a.scope):
        tokens = a.sources[index].tokens
        for pos, root, tag, start, end, kind, flags, site in declarations(a, index, funcs[index]):
            label = tokens[pos][1]
            for owner in functions[root] if root != -1 else [-1]:
                decl = symbols.pop((owner, index, pos), None)
                require(decl and decl["kind"] == kind, f"missing {tag} {label} at {index}/{pos}")
                a.symbol(decl, owner, flags)
                if tag == "iterator":
                    require(loops.get((owner, site)) == start - 1, "wrong iterator scope")
                if kind == 10:
                    require(decl["flags"] == 256 + int(bool(flags & 8)), "wrong variable mutability")
                counts[tag + "_declarations"] += 1
                if tag == "global":
                    require(label not in globals_, f"ambiguous global {label}")
                    globals_[label] = decl["id"]
                else:
                    env[owner, label].append((start, end, decl["id"], tag))
    for root, params in a.parameters.items():
        index, start, end = a.bodies[root]
        for param in params:
            pos = a.position(a.nodes[param], index)
            label = a.sources[index].tokens[pos][1]
            for owner in functions[root]:
                decl = symbols.pop((owner, index, pos), None)
                require(decl and decl["kind"] == 4, "wrong parameter binding")
                a.symbol(decl, owner, 4)
                env[owner, label].append((start + 1, end, decl["id"], "parameter"))
    require(not symbols, f"orphan variable declarations {list(symbols)[:3]}")
    return env, globals_, counts


def inventory(a):
    functions, owners = ownership(a)
    env, globals_, counts = environment(a, functions, owners)
    for candidates in env.values():
        candidates.sort(reverse=True)
    shapes = {}
    uses = []
    visited = set()
    callees = {n["left"] for n in a.nodes if n["kind"] == 20}
    defaults = {n["right"]: n for n in a.nodes if n["kind"] == 48 and n["flags"] == 1 << 24}
    for n in a.nodes:
        if n["kind"] != 17:
            continue
        token = row(a.tokens, n["token"])
        index = token["source"]
        if index not in a.scope:
            continue
        owner = owners.get(n["id"])
        if n["symbol"] == -1:
            require(owner is None or a.nodes[owner]["flags"] & 128, "unresolved variable in checked body")
            continue
        s = row(a.symbols, n["symbol"])
        d = row(a.nodes, s["node"]) if s["node"] != -1 else None
        if d and d["kind"] == 48 and d["flags"] & (1 << 41):
            require(n["token"] == d["token"] and owner == s["owner"] and n["type_id"] == d["type_id"],
                    "wrong generated result temporary")
            counts["synthetic"] += 1
            continue
        pos = a.position(n, index)
        require(owner is not None, f"unowned variable at {n['id']}")
        root = owner if owner in a.bodies else a.nodes[owner]["origin"]
        label = token["text"]
        source, start, end = a.bodies[root]
        if source == index and start < pos < end:
            candidates = env.get((owner, label), [])
        else:
            wrapper = defaults.get(n["id"])
            require(wrapper is not None, "variable use outside owner body")
            field = row(a.nodes, wrapper["symbol"])
            default = row(a.nodes, field["right"])
            require(field["kind"] == 6 and field["token"] == wrapper["token"] and default["kind"] == 17
                    and default["token"] == n["token"] and label in globals_, "wrong copied field default")
            start, end = 0, len(a.sources[index].tokens)
            candidates = []
            counts["field_defaults"] += 1
        if label in globals_:
            candidates = [*candidates, (start, end, globals_[label], "global")]
        if n["id"] in callees and (not d or d["kind"] == 3):
            continue
        require(d and d["kind"] in (4, 10, 48), f"non-variable for {label} at {n['id']}")
        visible = [i for i, (lo, hi, _, _) in enumerate(candidates) if lo <= pos < hi]
        require(visible and candidates[visible[0]][2] == d["id"] and s["id"] == d["symbol"] == n["symbol"],
                f"wrong lexical binding for {label} at {n['id']}")
        if n["type_id"] != d["type_id"]:
            ref = row(a.types, d["type_id"])
            narrow = row(a.types, n["type_id"])
            require(ref["kind"] == narrow["kind"] == 7 and ref["flags"] & 2 and
                    ref["flags"] == narrow["flags"] + 2 and ref["element"] == narrow["element"]
                    and ref["size"] == narrow["size"] == a.pointer, "incorrect variable type")
            counts["narrowed"] += 1
        # Order compression preserves all interval tests and keeps even
        # large source positions out of the unary proof terms.
        points = {pos}
        for lo, hi, _, _ in candidates:
            points.update((lo, hi))
        rank = {x: i for i, x in enumerate(sorted(points))}
        key = (rank[pos], tuple((rank[lo], rank[hi]) for lo, hi, _, _ in candidates), visible[0])
        shape = shapes.setdefault(key, len(shapes))
        uses.append((n["id"], owner, d["id"], shape))
        counts[candidates[visible[0]][3] + "_uses"] += 1
        counts["multiple_candidates"] += int(len(candidates) > 1)
        counts["shadowed"] += int(len(visible) > 1)
        visited.add(root)
    counts.update(proofs=len(shapes), uses=len(uses), functions=len(visited))
    return dict(uses=uses, counts=dict(counts), shapes=list(shapes))


def collect(a):
    result = inventory(a)
    a.counts.update({"binding_" + k: v for k, v in result["counts"].items()})
    return result


def proofs(shapes):
    lines = ["import Base", "import ./Binding.bend as B", ""]
    for i, (pos, spans, selected) in enumerate(shapes):
        scopes = ",".join(f"B.Span{{{lo}n,{hi}n}}" for lo, hi in spans)
        args = f"[{scopes}],{pos}n,{selected}n"
        lines.extend([f"def binding{i}() -> B.Resolved({args}):", f"  B.checked({args},{{==}})", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    from .kernel import nat, vector

    lines = set(line for line in proof.read_text().splitlines() if line.startswith("binding"))
    for i, (pos, spans, selected) in enumerate(shapes):
        scopes = vector(f"(.Binding_3a_Span, ({nat(lo)}, ({nat(hi)}, ())))" for lo, hi in spans)
        expected = f"binding{i} : (Binding_3a_Resolved +{scopes} +{nat(pos)} +{nat(selected)}) ="
        require(expected in lines, f"wrong kernel binding statement {i}")
