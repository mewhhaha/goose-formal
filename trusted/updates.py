"""Bind a scalar assignment target to an address and replacement theorem."""
from collections import Counter

from . import access
from .capture import row
from .frontend import require

FORMAT = "gooxedo-writes-1"
LIBRARIES = access.LIBRARIES + ("Goose.bend", "Refine.bend", "Bounds.bend", "Wasm.bend",
                                "Memory.bend", "Store.bend", "Update.bend")
OPERATORS = {36: "=", 26: "+=", 27: "-=", 31: "&=", 32: "|=", 33: "^=", 34: "++", 35: "--"}


def assignment(a, layouts, stmt, symbol, path):
    key, use = access.project(a, layouts, symbol, path)
    source, _, end = a.bodies[use[0]]
    tokens = a.sources[source].tokens
    last = path[-1]
    pos = a.position(last, source)
    if last["kind"] == 22:
        pos = access.close_index(tokens, pos, end)
    op = OPERATORS.get(stmt["integer"])
    require(op and pos+1 < end and a.position(stmt, source) == pos+1 and tokens[pos+1][1] == op
            and stmt["type_id"] == 0 and stmt["first"] == stmt["third"] == -1
            and (stmt["right"] == -1) == (op in ("++", "--")), "wrong scalar assignment")
    if stmt["right"] != -1:
        row(a.nodes, stmt["right"])
    # A const enclosing record may itself hold a mutable borrow. At each
    # pointer or slice boundary the pointee's access mode takes over.
    modes = []
    for receiver, target in zip(path, path[1:]):
        ty = row(a.types, receiver["type_id"])
        if target["kind"] == 18 or (target["kind"] == 22 and ty["kind"] == 6):
            modes.append(ty["flags"])
    require(modes and modes[-1] == 0, "write through read-only storage")
    return key, (*use, stmt["id"], op, stmt["right"], modes)


def collect(a):
    layouts = access.records(a)
    groups = {}
    counts = Counter()
    owners = set()
    for stmt in a.nodes:
        if stmt["kind"] != 36 or row(a.tokens, stmt["token"])["source"] not in a.scope:
            continue
        target = row(a.nodes, stmt["left"])
        found = None
        if target["kind"] in (21, 22) and 1 <= target["type_id"] <= 11:
            found = access.spine(a, target)
        if found is None:
            counts["other_assignments"] += 1
            continue
        key, use = assignment(a, layouts, stmt, *found)
        groups.setdefault(key, []).append(use)
        owners.add(use[0])
        counts["simple_writes" if use[4] == "=" else "compound_writes"] += 1
    require(groups, "no parameter-rooted scalar writes")
    shapes = {}
    paths = []
    for (param, actual, steps), uses in groups.items():
        instance = shapes.setdefault(tuple(access.shape(steps)), len(shapes))
        paths.append(dict(parameter=param, receiver=actual, steps=steps, uses=uses, proof=instance))
    counts.update(write_functions=len(owners), write_paths=len(paths), write_proofs=len(shapes))
    a.counts.update(counts)
    return dict(records=layouts, paths=paths, shapes=list(shapes), counts=dict(counts))


def proofs(shapes):
    lines = ["import Base", "import ./Access.bend as A", "import ./Update.bend as U", ""]
    for i, shape in enumerate(shapes):
        lines.extend([f"def path{i}() -> A.Place:", "  " + access.quote(shape), "",
                      f"def write{i}() -> U.Frame(path{i}()):", f"  U.certify(path{i}())", ""])
    return "\n".join(lines)


def audit(shapes, proof):
    lines = proof.read_text().splitlines()
    positions = {line: i for i, line in enumerate(lines) if line.startswith(("path", "write"))}
    for i, place in enumerate(shapes):
        start = positions.get(f"path{i} : Access_3a_Place =")
        require(start is not None and start + 1 < len(lines) and lines[start+1] == access.kernel_term(place),
                f"wrong offset, stride or width in path{i}")
        require(f"write{i} : (Update_3a_Frame +path{i}) =" in positions, f"missing write{i} theorem")
