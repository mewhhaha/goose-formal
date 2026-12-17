"""Bottom-up witnesses for the two C layout routines on a finite typed DAG.

This module models the storage decisions independently of the compiler.
It is an input to focused checks, not a way to issue body receipts.
"""
from dataclasses import dataclass
from graphlib import CycleError, TopologicalSorter


BOOL, INT, ARRAY, REF, STRUCT, ENUM, TUPLE = 2, 3, 5, 7, 8, 9, 13
FIXED, VAR, LIMITED, GROW, SHRINK = range(5)
OPTIONAL, PAD, VARIABLE, ROOT = 2, 1 << 19, 1 << 31, 1 << 43
N_STRUCT, U8 = 5, 6
TYPE_KEYS = ("kind", "element", "count", "declaration", "first", "flags", "size",
             "array_kind", "storage", "length_storage", "pool", "tail")
NODE_KEYS = ("kind", "flags", "first", "next", "type_id")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def integer(x, bits):
    return type(x) is int and -(1 << (bits - 1)) <= x < (1 << (bits - 1))


@dataclass(frozen=True)
class Field:
    node: int
    child: int
    padding: bool


@dataclass(frozen=True)
class Row:
    kind: int
    element: int
    count: int
    declaration: int
    first: int
    flags: int
    size: int
    array_kind: int
    storage: int
    length_storage: int
    pool: int
    tail: int
    root: bool
    fields: tuple[Field, ...]

    def edges(self):
        if self.kind == ARRAY:
            yield self.element
        for f in self.fields:
            # Tuple and variant paths in frame/region visit every field.
            if not f.padding or self.kind != STRUCT:
                yield f.child

    def fixed_array(self):
        return self.array_kind == FIXED or (self.array_kind == LIMITED and self.count >= 0)


def graph(types, nodes):
    """Preserve occurrence order, duplicate references and explicit padding."""
    require(0 < len(types) < (1 << 31), "bad type table size")

    def node(i):
        require(0 <= i < len(nodes), f"missing node {i}")
        n = nodes[i]
        require(n["id"] == i and all(integer(n[key], 64 if key == "flags" else 32) for key in NODE_KEYS),
                f"malformed node {i}")
        return n

    rows = []
    for i, t in enumerate(types):
        require(t["id"] == i and all(integer(t[key], 64) for key in TYPE_KEYS), f"malformed type {i}")
        k, d = t["kind"], t["declaration"]
        require(1 <= k <= TUPLE and t["size"] >= 0, f"invalid type {i}")
        start = t["first"] if k == TUPLE else -1
        root = False
        if k in (STRUCT, ENUM) and d >= 0:
            decl = node(d)
            root = k == STRUCT and decl["kind"] == N_STRUCT and bool(decl["flags"] & ROOT)
            start = decl["first"]
        fields = []
        seen = set()
        while start >= 0:
            require(start not in seen, f"cycle in fields of type {i}")
            seen.add(start)
            n = node(start)
            fields.append(Field(start, n["type_id"], bool(n["flags"] & PAD)))
            start = n["next"]
        if k == STRUCT and t["tail"] >= 0:
            require(fields and fields[-1].node == t["tail"] and not fields[-1].padding,
                    f"invalid tail of type {i}")
        row = Row(*(t[key] for key in TYPE_KEYS), root, tuple(fields))
        require(all(0 <= j < len(types) for j in row.edges()), f"missing child of type {i}")
        rows.append(row)
    return tuple(rows)


@dataclass(frozen=True)
class Answer:
    size_class: int
    image_fields: bool
    image: bool
    self_image: bool
    run: bool
    relative: bool
    fixed: bool
    relative_tail: bool
    region: int
    frame: int


@dataclass(frozen=True)
class Witness:
    row: Row
    rank: int
    answer: Answer


def checked(n):
    require(integer(n, 64), "overflow in frame equation")
    return n


def fold(i, rows, answers):
    """Evaluate one row, using only summaries of strictly lower rank."""
    t = rows[i]
    k = t.kind
    record = k in (STRUCT, ENUM)
    variable = k == ENUM and bool(t.flags & VARIABLE)
    members = [f.child for f in t.fields if not f.padding]
    children = list(t.edges())
    element = answers[t.element] if k == ARRAY else None
    encoded = k == INT and t.storage != 0
    relative_ref = k == REF and t.length_storage == 0
    dynamic = k == ARRAY and (t.array_kind == VAR or (t.array_kind == LIMITED and t.count < 0))
    if k == ARRAY:
        cls = 0 if t.fixed_array() else 1 if dynamic else 2
    elif k == STRUCT or variable:
        cls = max([int(variable), *(answers[j].size_class for j in members)])
        if t.root and cls:
            cls = 2
    else:
        cls = int(encoded or relative_ref)
    image_fields = variable or encoded or relative_ref or (k == ARRAY and (dynamic or element.image_fields))
    image_fields |= record and any(answers[j].image_fields for j in members)
    image = dynamic or (cls == 1 and (k == ENUM or (k == STRUCT and image_fields)))

    self_image = False
    if k == STRUCT and cls == 1:
        link = text = False
        for f in t.fields:
            if f.padding:
                continue
            x = rows[f.child]
            if x.kind == REF and x.element == i and x.length_storage > 0 and x.pool < 0 and not x.flags & OPTIONAL:
                link = True
            elif x.kind == ARRAY and x.array_kind == VAR and x.element == U8 and f == t.fields[-1]:
                text = True
            elif x.kind not in (BOOL, INT) or x.storage != 0:
                break
        else:
            self_image = link and text
    run = k == ARRAY and t.array_kind == GROW and element.self_image

    if k == ARRAY:
        relative = t.fixed_array() and element.relative
        fixed = t.fixed_array() and element.fixed
    elif k == REF:
        relative = t.length_storage >= 0 and t.pool < 0
        fixed = not relative_ref
    else:
        relative = any(answers[j].relative for j in members if k != TUPLE or rows[j].kind != REF)
        fixed = not (variable or encoded) and all(answers[j].fixed for j in members)
    relative_tail = False
    if k == STRUCT and not t.root and t.tail >= 0 and cls == 2:
        last = members[-1]
        z = rows[last]
        array = z.kind == ARRAY and z.array_kind in (GROW, SHRINK) and not answers[last].run
        nested = answers[last].relative_tail
        prefix = all(answers[j].fixed and answers[j].region == 0 for j in members[:-1])
        relative_tail = (array or nested) and prefix and (relative or nested or answers[z.element].relative)

    if image:
        region = 1
    elif k == ARRAY:
        region = int(t.array_kind not in (FIXED, VAR, LIMITED))
    elif k == ENUM:
        region = max((answers[j].region for j in children), default=0)
    else:
        region = sum(answers[j].region for j in children)
    require(integer(region, 32), f"region too wide at type {i}")
    if image:
        frame = 24
    elif run:
        frame = 32
    elif t.root:
        frame = sum(10 if rows[j].kind == INT and rows[j].storage == 1 else answers[j].frame for j in members)
    elif relative_tail:
        frame = 8 + answers[members[-1]].frame
    elif k == STRUCT:
        frame = t.size
        for j in members:
            frame = checked(frame + checked(answers[j].frame - rows[j].size))
    elif k == TUPLE:
        frame = sum(8 if rows[j].kind == REF or (rows[j].kind == INT and rows[j].storage != 0)
                    else answers[j].frame for j in children)
    elif k == ENUM and t.declaration >= 0:
        payload = max((answers[j].frame for j in children), default=0)
        frame = checked(t.length_storage + payload) + (8 if region else 0)
    else:
        frame = t.size
    require(checked(frame) >= 0, f"negative frame at type {i}")
    return Answer(cls, image_fields, image, self_image, run, relative, fixed, relative_tail, region, frame)


def build(rows):
    by_id = {}
    results = {}
    try:
        for i in TopologicalSorter({i: list(r.edges()) for i, r in enumerate(rows)}).static_order():
            rank = max((by_id[j].rank + 1 for j in rows[i].edges()), default=0)
            results[i] = fold(i, rows, results)
            by_id[i] = Witness(rows[i], rank, results[i])
    except CycleError as error:
        raise ValueError(f"cycle in type graph {error.args[1]}") from error
    return tuple(by_id[i] for i in range(len(rows)))

# Only these slots are read transitively by the two layout queries.
SLOTS = {0: "size_class", 2: "image", 4: "self_image", 10: "relative",
         12: "fixed", 24: "relative_tail"}


def cache_ok(i, answer, tag, flags, frame, region):
    require(integer(tag, 32) and type(flags) is int and 0 <= flags < 2**32 and
            integer(frame, 64) and integer(region, 32), f"bad memo representation at {i}")
    if tag != i:
        return
    for bit, field in SLOTS.items():
        code = (flags >> bit) & 3
        require(code in (0, getattr(answer, field) + 1), f"stale {field} at {i}")
    if flags & (1 << 20):
        require(region == answer.region, f"stale region at {i}")
    if flags & (1 << 21):
        require(frame == answer.frame, f"stale frame at {i}")


def verify(types, nodes, witness, cache):
    """Check all local equations, edges and hits without trusting traversal order."""
    rows = graph(types, nodes)
    require(len(witness) == len(rows) == len(cache), "incomplete layout witness")
    for i, (row, item) in enumerate(zip(rows, witness)):
        require(item.row == row, f"changed type or field chain at {i}")
        require(type(item.rank) is int and 0 <= item.rank < len(rows), f"invalid rank at {i}")
    answers = [w.answer for w in witness]
    for i, row in enumerate(rows):
        expected = 0
        for child in row.edges():
            require(witness[child].rank < witness[i].rank, f"non-decreasing type edge {i} to {child}")
            expected = max(expected, 1 + witness[child].rank)
        require(witness[i].rank == expected, f"incorrect rank at {i}")
        local = fold(i, rows, answers)
        require(answers[i] == local and all(type(v) is type(getattr(answers[i], key))
                                           for key, v in vars(local).items()), f"wrong layout at {i}")
        cache_ok(i, local, *cache[i])
    return answers
