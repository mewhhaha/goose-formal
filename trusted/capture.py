"""Small trusted projection of goosew v2026.6-2's checked node tables.

This does not use the code generator in src/lower.goose. Keep the tree in
source order, including blocks, conversions, lets and name references. The
Bend interpreter resolves the symbols and executes the captured operations.
"""

from dataclasses import dataclass
from itertools import accumulate
import json
import re

from . import slots
from . import general_loops
from .general_loops import GeneralLoops
from .known import ANSWERS, KnownCalls, before, const_predicate
from .loops import guarded_call, loop_limits, own_loops, stores_words, write_limits
from .numeral import integer
from .names import dropped_records, stored_records, with_fields
from .records import with_inner
from .variables import Nodes, first_call, with_record


# Type IDs in goosew selfhost/model.goose, checked against the type table.
# An index or slice bound counted from the end carries one of these flags.
RELATIVE = (1 << 29) | (1 << 30)
TYPES = {
    1: ("bool", "Bool", 2, 1, 0),
    2: ("i8", "Nat", 3, 8, 0),
    3: ("i16", "Nat", 3, 16, 0),
    4: ("i32", "Nat", 3, 32, 0),
    5: ("i64", "Nat", 3, 64, 0),
    6: ("u8", "Nat", 3, 8, 1),
    7: ("u16", "Nat", 3, 16, 1),
    8: ("u32", "Nat", 3, 32, 1),
    9: ("u64", "Nat", 3, 64, 1),
    10: ("f32", "Nat", 4, 32, 0),
    11: ("f64", "Nat", 4, 64, 0),
    12: ("const u8[:]", "Nat", 6, -1, 4),
}
# Use the operator spelling from the token, independently of the lowering
# pass's numeric opcode dispatch.
OPS = {"&&": "And", "||": "Or", "==": "Eq", "!=": "Ne", "<": "Lt",
       ">": "Gt", "<=": "Le", ">=": "Ge"}


def require(ok, why):
    if not ok:
        raise ValueError(f"IR capture: {why}")


def row(table, i):
    require(type(i) is int and 0 <= i < len(table) and table[i]["id"] == i,
            f"invalid table link {i}")
    return table[i]


def chain(nodes, i):
    seen = set()
    while i != -1:
        require(i not in seen, "cyclic node list")
        seen.add(i)
        n = row(nodes, i)
        yield n
        i = n["next"]


def mutable_bytes(t):
    return (t["kind"] == 6 and t["element"] == 6 and t["array_kind"] == 5
            and t["storage"] == t["flags"] == 0 and t["count"] == -1)


def output_bytes(text):
    """The compiler's plain UTF-8 string spelling and supported escapes."""
    require(len(text) >= 2 and text[0] == text[-1] == '"', "expected a quoted output literal")
    escapes = {"n": "\n", "r": "\r", "t": "\t", '"': '"', "\\": "\\"}
    out = []
    chars = iter(text[1:-1])
    for c in chars:
        require(ord(c) >= 32 and c != '"', "invalid output character")
        if c == "\\":
            key = next(chars, None)
            require(key in escapes, "unsupported escape in output literal")
            c = escapes[key]
        out.append(c)
    return "".join(out).encode("utf-8")


def spare_room(target):
    """The free bytes assumed by an appending body, as a Bend expression."""
    parts = [f"S.count(p{i})" for i in target.get("spare_lengths", ())]
    if target["spare_bytes"] or not parts:
        parts.insert(0, f"{target['spare_bytes']}n")
    room = parts[0]
    for part in parts[1:]:
        room = f"Nat.add({room}, {part})"
    return room


# The longest text that a compiled constant may name.
TEXT_LIMIT = 4095


def byte_literal(text, limit=48):
    return (2 <= len(text) <= 2 + limit and text[0] == text[-1] == '"'
            and all(32 <= ord(ch) <= 126 and ord(ch) not in (34, 92) for ch in text[1:-1]))


def byte_view(t):
    return (t["kind"] == 6 and t["element"] == 6 and t["count"] == -1 and t["storage"] == 0
            and t["size"] == 8 and (t["array_kind"], t["flags"]) in ((0, 4), (5, 0), (5, 4)))


# Elements that can be the only column of a row. A bool takes a whole byte.
SCALAR_ROWS = (1, 4, 5, 8, 9)


def element_bytes(ty):
    return 1 if ty == 1 else TYPES[ty][3] // 8


def packed_bytes(table):
    """A byte array is read as one view. A stored byte or a clear makes each byte a row."""
    return table.get("row") == 6 and not table.get("revise") and not table.get("clear")


def slice_loan(t):
    """The one mutable slice layout accepted beside an exclusive record."""
    return t["element"] == 5 and integer_slice(t, writable=True)


def integer_slice(t, *, writable=False):
    return (t["kind"] == 6 and t["element"] in SCALAR_ROWS and t["flags"] == (0 if writable else 4)
            and t["array_kind"] == 5 and t["count"] == -1 and t["size"] == 8
            and t["storage"] == 0 and t["tail"] == t["length_storage"] == -1)


def row_slice(t, types):
    """A read-only slice of packed records."""
    return (t["kind"] == 6 and t["flags"] == 4 and t["array_kind"] == 5
            and row(types, t["element"])["kind"] == 8)


def text_slice(t, inner):
    """Both the outer slice and each byte view are packed pointer-length pairs."""
    return (t["kind"] == 6 and t["element"] == inner["id"] and mutable_bytes(inner)
            and all(a["array_kind"] == 5 and a["size"] == 8 and a["flags"] == a["storage"] == 0
                    and a["count"] == a["tail"] == a["length_storage"] == -1 for a in (t, inner)))


def slice_tables(fn):
    """Row layout of each slice parameter other than bytes. A scalar is a row of one column."""
    scalars = {k: {"stride": element_bytes(ty), "columns": [{"ordinal": 0, "offset": 0, "type": ty}]}
               for k, ty in fn.get("integer_slices", [])}
    texts = {k: {"stride": 8, "columns": [], "texts": True} for k, _ in fn.get("text_slices", [])}
    return {**scalars, **texts, **{item["id"]: item["table"] for item in fn.get("row_slices", [])}}


def parameter_name(fn, ty):
    if ty == fn.get("row_argument", {}).get("id"):
        return fn["row_argument"]["name"]
    if ty in dict(fn.get("text_slices", [])):
        return "u8[:][:]"
    if ty in dict(fn.get("integer_slices", [])):
        qualifier = "" if "slice_write" in fn else "const "
        return qualifier + TYPES[dict(fn["integer_slices"])[ty]][0] + "[:]"
    for item in fn.get("row_slices", []):
        if item["id"] == ty:
            return item["name"]
    if ty in fn.get("arrays", []):
        return "i32[>..]&"
    for ref in borrows(fn):
        if ref["id"] == ty:
            return ref["name"]
    if "same" in fn and ty == fn["params"][fn["same"][0]]:
        return fn["same"][2]
    if fn.get("writer", {}).get("slice_id") == ty or ty in (fn.get("slice_id"), fn.get("frozen_slice_id")):
        return "u8[:]"
    return TYPES[ty][0]


class Selector:
    """Resolve requests within one freshly parsed, read-only checked IR."""

    def __init__(self, ir):
        self._ir = dict(ir, nodes=Nodes(ir["nodes"])) if type(ir["nodes"]) is list else ir
        self._roots = None

    def select(self, name, params=None, module=0):
        # Only the module enumeration is shared. Keep duplicates in table
        # order, validate every module token and walk the selected declaration
        # chain to its end for each lookup, including repeat lookups.
        nodes, tokens = self._ir["nodes"], self._ir["tokens"]
        if self._roots is None:
            self._roots = tuple(n for n in nodes if n["kind"] == 0)
        roots = [n for n in self._roots if row(tokens, n["token"])["source"] == module]
        require(len(roots) == 1, "expected exactly one matching module")
        return _declaration(self._ir, roots[0], name, params, module)

    def capture(self, name, params=None, module=0, general=False, known=()):
        return capture_root(self._ir, self.select(name, params, module)["id"], general=general, known=known)

    def read(self, name, params=None, module=0, general=False, known=()):
        """Capture a function by the first rule that reads it, or only with the general rule for loops."""
        if general:
            return self.capture(name, params, module, general=True, known=known)
        return read_root(self._ir, self.select(name, params, module)["id"], known)


def read_root(ir, root, known=()):
    """Capture a function by its shape, or else with the general rule for loops.

    Loops that change the record are read one statement at a time only if
    that rule refuses them. Only a function that all of these refuse is read
    with module variables as the fields of a record, and at last with the
    fields of a record inside another one as fields of the outer one.
    """
    ways = {"storing": False}, {"general": True}, {}
    refused = None
    for inner in (False, True):
        for variables in (False, True):
            shared = with_inner(ir, root) if inner else ir
            if variables and shared is not None:
                shared = with_record(shared, root)
            for named in (False, True) if shared is not None else ():
                tables = with_fields(shared, root) if named else shared
                for way in ways if tables is not None else ():
                    try:
                        return capture_root(tables, root, known=known, **way)
                    except ValueError as error:
                        refused = error if way == {} and not inner and (named or not variables) else refused
    raise refused


def select(ir, name, params=None, module=0):
    return Selector(ir).select(name, params, module)


def _declaration(ir, root, name, params, module):
    nodes, tokens = ir["nodes"], ir["tokens"]
    matches = [n for n in chain(nodes, root["first"]) if n["kind"] == 3
               and row(tokens, n["token"])["source"] == module
               and row(tokens, n["token"])["text"] == name]
    if params is not None:
        def label(p):
            ty = p["type_id"]
            if ty in TYPES:
                return TYPES[ty][0]
            ref = row(ir["types"], ty)
            if ref["kind"] == 6 and text_slice(ref, row(ir["types"], ref["element"])):
                return "u8[:][:]"
            if slice_loan(ref):
                return "i64[:]"
            if integer_slice(ref):
                return "const " + TYPES[ref["element"]][0] + "[:]"
            if ref["kind"] == 6 and row_slice(ref, ir["types"]):
                decl = row(nodes, row(ir["types"], ref["element"])["declaration"])
                return "const " + row(tokens, decl["token"])["text"] + "[:]"
            if mutable_bytes(ref):
                return "u8[:]"
            if ref["kind"] == 7:
                item = row(ir["types"], ref["element"])
                if item["id"] == 5 and ref["flags"] == 0:
                    return "i64&"
                if item["kind"] == 5 and item["array_kind"] == 3 and item["element"] == 6:
                    return "u8[>..]&"
                if item["kind"] == 8:
                    decl = row(nodes, item["declaration"])
                    prefix = "const " if ref["flags"] == 4 else ""
                    return prefix + row(tokens, decl["token"])["text"] + "&"
            return None

        requested = [s.strip() for s in params.split(",")] if params.strip() else []
        matches = [f for f in matches if [label(p) for p in chain(nodes, f["first"])] == requested]
    require(matches, "no matching top-level function in the input module")
    require(len(matches) == 1, "ambiguous function, select an overload with --params")
    return matches[0]


def projected_records(function):
    record = function.get("projected")
    return [record, *record.get("others", [])] if record else []


def slice_and_vector(entry, *, lent=None, nested=False, probe=()):
    """One exclusive i32 slice and one growing vector. Other slices only supply lengths."""
    effect = entry.get("emission") or {}
    records = projected_records(entry)
    if (not effect.get("steps") or len(records) != 1 or entry["results"]
            or entry["params"] != [records[0]["id"], 4] or effect["calls"] or effect["pops"]
            or len(effect["revises"]) != 1 or len(effect["pushes"]) != 1
            or effect.keys() & {"fits", "clears", "code", "appends"}
            or effect["rows"] != [[effect["pushes"][0], 1]]):
        return False
    fixed, vector = effect["revises"][0], effect["pushes"][0]
    tables = {f["ordinal"]: f["table"] for f in records[0]["observed"] if "table" in f}
    if lent is not None:
        # A caller's projection can include a const map that the callee never sees.
        maps = [k for k, t in tables.items() if t["mode"] == "slice" and t["row"] == 4]
        if len(maps) != 1 or maps[0] in lent or not {fixed, vector} <= set(lent):
            return False
        del tables[maps[0]]
        if nested:
            # The outer caller reads one other slice, of records, and passes
            # three disjoint mutable tables to the separately proved probe.
            other = [k for k, t in tables.items() if t["mode"] == "slice" and t["row"] != 4]
            if len(other) != 1 or other[0] in lent:
                return False
            del tables[other[0]]
            for k in probe:
                if k not in tables or tables[k]["mode"] != "mutable" or k in (fixed, vector):
                    return False
                del tables[k]
    return (fixed != vector and {fixed, vector} <= tables.keys()
            and all(t["row"] == 4 and t["mode"] == ("dynamic" if k == vector else "mutable")
                    and (k in (fixed, vector) or not t["columns"]) for k, t in tables.items()))


def vector_caller(functions, nodes, *, pending=False):
    """Check a dependency writer, its wrapper and an optional caller of a probe."""
    nested = len(functions) == (3 if pending else 4)
    if not nested and len(functions) != 2:
        return False
    if any(fn.get("index") != index for index, fn in enumerate(functions)):
        return False
    root, leaf = functions[1:3] if nested else functions
    probe = functions[3].get("emission", {}).get("revises", ()) if nested and not pending else ()
    records = projected_records(root)
    effect = root.get("emission") or {}
    if (len(records) != 2 or effect.get("written") != 1 or not effect.get("steps")
            or root["params"] != [records[0]["id"], records[1]["id"], 5] or root["results"]
            or leaf.get("projected") != records[1] or len(effect["calls"]) != 1):
        return False
    call, = effect["calls"]
    if (call.get("kind") != "whole" or call.get("function") != leaf["index"]
            or not slice_and_vector(leaf, lent=call.get("fields", ()), nested=nested, probe=probe)
            or effect != {**leaf["emission"], "written": 1, "calls": [call]}):
        return False

    def body(fn):
        pending, seen = [nodes[fn["root"]]["right"]], set()
        while pending:
            i = pending.pop()
            if i in seen or i not in nodes:
                continue
            seen.add(i)
            n = nodes[i]
            yield n
            pending.extend(n[k] for k in ("left", "right", "first", "third", "next"))

    # No store in the caller, even to a field already in the callee's
    # effects. Apart from the one call, only i64 queries are permitted.
    def actions(fn):
        return sorted(n["symbol"] if n["kind"] == 20 else -1 for n in body(fn)
                      if n["kind"] == 36 or n["kind"] == 20 and n["type_id"] != 5)

    def members(fn):
        symbols = {n["symbol"] for n in body(fn) if n["kind"] == 21}
        return {i for i, m in enumerate(records[1]["fields"]) if m in symbols}

    if actions(root) != [nodes[leaf["root"]]["symbol"]] or call["fields"] != sorted(members(leaf)):
        return False
    if not nested or pending:
        return True

    outer, _, _, known = functions
    output = outer.get("emission", {})
    record = records[1]["id"]
    args = known.get("known", {})
    changed = known.get("emission", {})
    writes = changed.get("stores", [])
    shared = set(probe) & members(leaf)
    if (len(probe) != 3 or len(shared) != 1 or not writes or known["params"] != [record, 5, 8, 4]
            or known["results"] or known.get("projected") != records[1]
            or outer["params"] != [*root["params"], 1] or outer["results"]
            or outer.get("projected") != root["projected"] or args.get("written") != record
            or args.get("keys") != [[record, sorted(probe + writes)]] or args.get("changes") != sorted(probe + writes)
            or changed != {"allocates": False, "procedure": True, "steps": True, "calls": [], "pushes": [],
                           "pops": [], "stores": writes, "revises": probe, "clears": [], "rows": []}):
        return False
    # The only table used on both sides is the i32 slot slice. The
    # dependency writer uses it for its length, never as an indexed row.
    slot, = shared
    table = next(f["table"] for f in records[1]["observed"] if f["ordinal"] == slot)
    reads = {n["id"] for n in body(leaf) if n["kind"] == 21 and n["symbol"] == records[1]["fields"][slot]}
    lengths = {n["first"] for n in body(leaf) if n["kind"] == 20 and n["type_id"] == 5}
    if table["row"] != 4 or members(root) & set(probe) or not reads <= lengths:
        return False
    calls = [{"kind": "whole", "function": 1, "fields": sorted(members(root) | members(leaf))},
             {"kind": "whole", "function": 3, "fields": sorted(probe + writes)}]
    return (actions(outer) == sorted(nodes[f["root"]]["symbol"] for f in (root, known))
            and output == {**effect, "calls": calls, "revises": sorted(effect["revises"] + probe),
                           "stores": sorted(set(effect["stores"] + writes))})


def vector_probe(evidence):
    """The mixed procedure that keeps a disjoint immutable row across its calls."""
    functions = evidence["functions"]
    return bool(evidence.get("known") and len(functions) == 4 and
                vector_caller(functions, {n["id"]: n for n in evidence["nodes"]}))


# The evidence of functions that only read. A record passed by value allows
# nothing else, so a new kind of update is refused beside one by default.
READS = {"root", "function", "source", "index", "params", "slots", "results", "reference", "projected",
         "names", "type_args", "traversal", "walk", "walks", "row_slices", "integer_slices", "loops", "built", "work_list"}


# The bytes of a number or a Boolean behind a reference.
SCALAR_CELLS = {1: 1, 4: 4, 5: 8, 8: 4, 9: 8}


def only_reads(functions):
    # A store through a cursor reference is a plain binding in the terms.
    return all(set(f) <= READS and f["reference"] is None for f in functions)


def read_through(functions):
    """Permit a const predicate beside reads of a table inside an embedded record."""
    for f in functions:
        if "known" not in f:
            if not only_reads([f]):
                return False
            continue
        claim = f["known"]
        fields = {"root", "function", "source", "index", "params", "slots", "results", "reference",
                  "projected", "known"}
        if (f.keys() - fields or not const_predicate(f)
                or set(claim) != {"answers", "keys", "flags", "shape"} or claim["flags"]
                or claim["shape"] != "S.Truth{}"):
            return False
    return True


def by_value(record):
    """A record parameter without a reference. The machine still passes its address."""
    return record["id"] == record["element"]


def new_columns(layout):
    """The columns of a returned record, which its fields hold until they are stored."""
    return [{"offset": at, "ordinal": i, "type": ty}
            for i, (at, ty) in enumerate(zip(layout["offsets"], layout["types"], strict=True))]


def read_only(record):
    return by_value(record) or record["name"].startswith("const ")


def record_positions(function):
    """Where the projected records stand among the declared parameters."""
    ids = [record["id"] for record in projected_records(function)]
    return [i for i, ty in enumerate(function["params"]) if ty in ids]


def value_positions(function):
    """The other declared parameters. Their inputs follow all record fields."""
    taken = {*record_positions(function), *function.get("same", [])[:1]}
    return [i for i in range(len(function["params"])) if i not in taken]


def record_slots(function):
    return [function["slots"][i] for i in record_positions(function)]


# Functions that store an error message and are not proved yet. A theorem
# about a caller ends at the call, so the caller does not count as proved.
REPORTERS = ("diagnose",)
# A statement procedure ends at the calls of these functions, and of those that end
# in one. Its theorem claims nothing about inputs that lead there, and the evidence
# lists the called functions under `stops`.
STOPS = ("diagnose", "diagnose_at")
# Return, guard, `?`, defer and yield. A function with one of these before its last statement may skip that statement.
LEAVES_EARLY = (33, 44, 58, 59, 62)
NO_REPORT = "G.Boolean{True{}}"

# Terms that write to a record, a buffer or a table. tests/record_slices.py
# lists every other term, so a new one has to be put on one side.
WRITES = re.compile(r"\bG\.(Update|Advance|Append|PushRow|Revise|Resize|Fit|Push|StoreByte|SliceGroups|Settle"
                    r"|GrowScalar|GrowRecord|GrowThrough|Clear|Relay|Passes|DropRow)\{")


def slices_unchanged(function, bodies):
    """Whether writes preserve the promised views of slices and stored references.

    A shared slice may view a table in a record beside it. Keep such
    tables immutable, including when a local text is built for a report.
    A writable slice requires a separate exclusive borrow.
    An i64 reference can point into a slice of integers or records. A
    store through it is a plain binding in the captured terms, so the two
    cannot stand together at all.
    """
    if "text_slices" in function:
        # All views can alias. This path has no stores through any argument.
        if WRITES.search(bodies):
            return False
    tables = any(key in function for key in ("integer_slices", "row_slices", "text_slices"))
    if stored_references(projected_records(function)) and WRITES.search(bodies):
        return False
    if tables and any(function.get(key) is not None for key in ("word_cell", "offset_ref", "reference")):
        return False
    # The private message cannot alias the record or a borrowed byte
    # slice. Account for each append exactly once, including both arms.
    # An additional write in any helper must still be rejected.
    if not tables and "slice_id" in function and "local_text" in function and "report" in function:
        return WRITES.findall(bodies) == ["Append"] * len(function["local_text"]["appends"])
    if "slice_write" in function:
        # The two exclusive borrows are disjoint. Only the leading
        # record and the word table bound to slot one may change.
        params = function["params"]
        writes = WRITES.findall(bodies)
        return (function.get("projected") is not None and not read_only(function["projected"])
                and type(function["slice_write"]) is int and function["slice_write"] == 1
                and len(params) >= 2 and params[2:] == [5] * (len(params) - 2)
                and function["slots"] == list(range(len(params))) and not function["results"]
                and record_positions(function) == [0] and function.get("integer_slices") == [[params[1], 5]]
                and not ({"row_slices", "slice_id", "writer", "stores", "loops", "known"} & function.keys())
                and all("table" not in f for f in function["projected"]["observed"])
                and set(writes) == {"Update", "Revise"} and bodies.count("G.Update{0n,") == writes.count("Update")
                and bodies.count("G.Revise{G.Name{1n},") == writes.count("Revise"))
    slices = tables or "slice_id" in function
    return not slices or not projected_records(function) or not WRITES.search(bodies)


def holds_variables(function):
    """Whether the first parameter is the record of the module variables, which the machine doesn't pass."""
    return any(record.get("variables") for record in projected_records(function))


def places(record, step):
    """The address of each observed module variable and its offset in the machine's record.

    Bend counts offsets in unary, so the variables are moved next to each
    other. The step is larger than every offset in the code. So no pointer
    to one variable reaches another one, which memory holds elsewhere.
    """
    fields = [f for f in record["observed"] if "through" not in f]
    require(len(fields) == len(record["observed"]), "unsupported part of a module variable")
    return [(1024 + f["offset"], step * (i + 1)) for i, f in enumerate(fields)]


def leading_records(function):
    positions = record_positions(function)
    return positions == list(range(len(positions)))


def nested_field(record):
    """The one embedded record updated through a parent, if there is one."""
    inner = [f for f in record["observed"] if "record" in f]
    if not inner:
        return None
    require(len(record["observed"]) == 1 and not read_only(record)
            and inner[0]["record"]["observed"]
            and all("table" not in f and "record" not in f for f in inner[0]["record"]["observed"]),
            "an embedded record update must be its parent's only observation")
    return inner[0]


def leaves(record):
    """Each input is one scalar or table. Offsets are relative to the parent."""
    inner = nested_field(record)
    if inner is None:
        return record["observed"]
    return [{**f, "offset": inner["offset"] + f["offset"]} for f in inner["record"]["observed"]]


def described(record):
    """Name every input with its address for the receipt's assumptions."""
    inner = nested_field(record)
    prefix = inner["name"] + "." if inner else ""

    def place(f):
        stored = f" of the record at the pointer in byte {f['reference']['offset']}" if "reference" in f else ""
        nameless = "the value" if f["type"] in SCALAR_CELLS else "the array header"
        return f"{prefix}{f['name'] or nameless} at byte {f['offset']}{stored}"
    return ", ".join(map(place, leaves(record)))


def stored_references(records):
    """The records with fields behind a reference that they store. One pointer each."""
    return [i for i, record in enumerate(records) if any("reference" in f for f in record["observed"])]


def record_output(function):
    candidates = [i for i, record in enumerate(projected_records(function))
                  if not read_only(record)]
    if len(candidates) == 1:
        return candidates[0]
    # A query on the first record can select a writer of the second one.
    emission = function.get("emission") or {}
    selected = function.get("receiver", emission.get("written", emission.get("record")))
    require(type(selected) is int and selected in candidates, "expected one writable record")
    return selected


# Calls in a procedure that write instruction bytes, alone or with an event.
EMITTED = {"code", "choice", "record", "saved", "whole"}
# In place of a number of added rows: the rows of every round of a loop.
UNLIMITED = -1
# The changes of a procedure that its evidence lists by field.
STEP_EFFECTS = ("pushes", "pops", "stores", "revises", "clears", "fits")


def publishes(function):
    """A function that returns one number or Boolean with one updated scalar record."""
    return "receiver" in function and len(function["results"]) == 1


def array_pair(function):
    """Two exclusive array arguments share one result record when both are updated."""
    return "resized" in function and len(projected_records(function)) == 2


def joined_records(function):
    """The written records whose fields the machine joins, in parameter order."""
    if array_pair(function):
        return [0, 1]
    return (function.get("emission") or {}).get("joined", [])


def ordinal_shift(function, index):
    """Effects of a later written record are listed behind the fields of the ones before it."""
    records = projected_records(function)
    if array_pair(function):
        return function["resized"][index]
    return sum(len(records[i]["fields"]) for i in joined_records(function) if i < index)


def joined_sizes(function):
    """How many fields each of the joined written records declares, without the last one."""
    records = projected_records(function)
    return [len(records[i]["fields"]) for i in joined_records(function)[:-1]]


def offset_base(function, index):
    """Where the fields of a later written record start in the machine's list. No offset of an earlier one reaches it."""
    records = projected_records(function)
    return sum(records[i]["bytes"] for i in joined_records(function) if i < index)


def receiver_walk(entry):
    """One signed cursor and one non-nested walk over a table of the receiver."""
    record = entry.get("projected")
    if (not record or record.get("others") or record.get("variables") or not record["name"].startswith("const ")
            or entry["params"] != [record["id"], 5] or entry["results"] != [5]
            or entry.get("traversal") is not True
            or any(key in entry for key in ("writer", "same", "span", "inner_walk", "walks"))):
        return False
    # The ordinary reader records the table directly. The general
    # loop reader records its row budget on the one loop.
    if "walk" in entry:
        if "loops" in entry:
            return False
        bound = entry["walk"]
    else:
        loops = entry.get("loops", ())
        if len(loops) != 1 or loops[0].get("loops") != []:
            return False
        limit = loops[0].get("limit")
        if not isinstance(limit, list) or limit[:1] != ["rows"]:
            return False
        bound = limit[1:]
    return any(bound == [entry["slots"][0], f["ordinal"]] and "table" in f for f in record["observed"])


def walk_parameter(function):
    """Find the projected table or direct slice supplying a terminal walk's budget."""
    if "span" in function:
        slot = function["span"]
        records = projected_records(function)
        # The machine runs such a loop with its record in the first local.
        require(type(slot) is int and slot in function["slots"] and leading_records(function)
                and (not records or len(records) == 1 and slot != function["slots"][0])
                and not function.get("writer") and not function.get("reference") and "walk" not in function,
                "invalid slice traversal binding")
        pos = function["slots"].index(slot)
        ty = function["params"][pos]
        require(ty == 12 or ty in slice_tables(function), "expected a slice traversal bound")
        return pos
    if "walk" not in function:
        return None
    index = 0
    for record, slot in zip(projected_records(function), record_slots(function)):
        for field in record["observed"]:
            if [slot, field["ordinal"]] == function["walk"] and "table" in field:
                return index
            index += 1
    raise ValueError("IR capture: walk bound is not a projected table")


def field_queries(functions):
    """Loops run by a query on each visit or level of the caller.

    The caller is a receiver walk or a single chain of recursive calls.
    The queries share its receiver and link table, but each invocation
    starts with a fresh traversal budget.
    """
    root = functions[0]
    layout, keys = root.get("projected"), root.get("revision")
    require(layout and not layout.get("others") and len(layout["observed"]) == 2 and keys is not None
            and root["params"] == [layout["id"], 5] and root["results"] == [1]
            and root.get("walk") and root["walk"][0] == root["slots"][0] and root["walk"][1] != keys
            and not any(k in f for f in functions for k in ("fold", "descent", "guarded_scan"))
            and ("receiver_walk" in root) != ("descent_query" in root)
            and not any(k in f for f in functions[1:] for k in ("receiver_walk", "descent_query")),
            "expected one receiver walk or descent over a pair of tables")
    links = root["walk"][1]
    require({keys, links} == {f["ordinal"] for f in layout["observed"] if "table" in f},
            "expected distinct key and link tables")
    if plan := root.get("descent_query"):
        require(plan["keys"] == keys and plan["links"] == links and root["slots"] == [0, 1],
                "recursive query must use the caller's tables")
    nested = [f for f in functions[1:] if "walk" in f]
    for f in nested:
        require(f["params"] == [layout["id"], 5] and f["projected"]["id"] == layout["id"]
                and f["results"] == [1] and f.get("revision") == keys and f["walk"] == [f["slots"][0], links],
                "nested query receiver or traversal mismatch")
    return nested


def called_queries(functions):
    """Recursive queries that a straight-line caller asks, and the walks beside them.

    A recursion can run loops of its own on each level, and the caller
    can ask the same loops or a whole receiver walk directly. Return the
    recursions and every other query that uses the link table.
    """
    root = functions[0]
    if "walk" not in root or any(k in root for k in ("fold", "descent", "descent_query", "receiver_walk", "guarded_scan")):
        return [], []
    recursions = [f for f in functions[1:] if "descent_query" in f]
    if not recursions:
        return [], []
    layout, keys = root.get("projected"), root.get("revision")
    require(layout and not layout.get("others") and len(layout["observed"]) == 2 and keys is not None
            and root["params"][:1] == [layout["id"]] and set(root["params"][1:]) == {5} and root["results"] == [1]
            and root["walk"][0] == root["slots"][0] and root["walk"][1] != keys
            and not any(k in f for f in functions for k in ("fold", "descent", "guarded_scan")),
            "expected one caller of recursive receiver queries")
    links = root["walk"][1]
    require({keys, links} == {f["ordinal"] for f in layout["observed"] if "table" in f},
            "expected distinct key and link tables")
    walks = [f for f in functions[1:] if "walk" in f]
    for f in walks:
        require(f["params"] == [layout["id"], 5] and f["projected"]["id"] == layout["id"]
                and f["results"] == [1] and f.get("revision") == keys and f["walk"] == [f["slots"][0], links],
                "called query receiver or traversal mismatch")
    require(all(f["descent_query"]["keys"] == keys and f["descent_query"]["links"] == links for f in recursions),
            "recursive query must use the caller's tables")
    return recursions, [f for f in walks if "descent_query" not in f]


def tail_queries(functions):
    """Every query that a tail query reaches, on its own pair of tables.

    A query can contain others. Each one starts with a fresh descent and
    field budget, taken from the lengths of the caller's tables.
    """
    root = functions[0]
    layout, plan = root.get("projected"), root["tail_query"]
    require(layout and not layout.get("others") and len(layout["observed"]) == 2
            and root["params"] == [layout["id"], 5] and len(root["slots"]) == 2 and root["results"] == [1]
            and root.get("walk") == [root["slots"][0], plan["links"]]
            and root.get("revision") == plan["keys"] != plan["links"]
            and {plan["keys"], plan["links"]} == {f["ordinal"] for f in layout["observed"] if "table" in f}
            and not any(k in root for k in ("fold", "descent", "descent_query", "receiver_walk", "guarded_scan"))
            and len({plan["target"], plan["loop"], plan["stop"]}) == 3,
            "expected one tail query over a pair of tables")
    nested = [f for f in functions[1:] if any(k in f for k in ("fold", "descent", "guarded_scan"))]
    for f in nested:
        fold = f.get("fold", {})
        mode = [1] if "stop" in fold and len(f["params"]) == 3 else []
        require(f["projected"]["id"] == layout["id"] and f["params"] == [layout["id"], 5, *mode]
                and f.get("walk") == [f["slots"][0], plan["links"]] and "depth" not in fold
                and sum(k in f for k in ("fold", "descent", "guarded_scan")) == 1
                and not any(k in f for k in ("tail_query", "descent_query", "receiver_walk")),
                "nested query receiver or traversal mismatch")
        if "descent" in f:
            inner = f["descent"]
            require(f["results"] == [1] and "revision" not in f and inner["links"] == plan["links"]
                    and inner["keys"] == plan["keys"] and len(set(inner["targets"])) == 2,
                    "nested recursive search must use the caller's tables")
        else:
            require(f.get("revision") == plan["keys"] and f["results"] == ([5] if fold and "stop" not in fold else [1])
                    and (not fold or fold["links"] == plan["links"])
                    and ("branches" not in fold or len(fold["branches"]) == 3),
                    "nested recursive query must return the caller's table")
    # A guarded scan does not enter itself. It keeps its own field loop.
    return [f for f in nested if "guarded_scan" not in f]


def self_calls(function):
    """Call sites of a nested query that refer to the query itself."""
    if "tail_query" in function:
        return 1
    fold = function.get("fold", {})
    if "descent" in function or "direct" in fold:
        return 2
    return 3 if "branches" in fold else int(bool(fold))


def frame_queries(functions, reading=False):
    """Every query that a frame query reaches, on its own pair of tables.

    The frame query calls itself from field loops and from one helper,
    whose body is inlined at its call. Each other query starts with fresh
    budgets, taken from the lengths of the caller's tables. The checked
    function is the frame query, its helper or a guarded scan over both tables.
    """
    root, = [f for f in functions if "frame" in f]
    layout, plan = root.get("projected"), root["frame"]
    require(layout and not layout.get("others") and len(layout["observed"]) == 2
            and root["params"] == [layout["id"], 5] and len(root["slots"]) == 2 and root["results"] == [5]
            and root.get("walk") == [root["slots"][0], plan["links"]] and root.get("revision") == plan["keys"] != plan["links"]
            and {plan["keys"], plan["links"]} == {f["ordinal"] for f in layout["observed"] if "table" in f}
            and not any(k in root for k in ("fold", "descent", "descent_query", "tail_query", "receiver_walk", "guarded_scan"))
            and plan["targets"] and len(set(plan["targets"])) == len(plan["targets"])
            and plan["loops"] and len(set(plan["loops"])) == len(plan["loops"]),
            "expected one frame query over a pair of tables")
    helper = functions[plan["helper"]] if 0 < plan.get("helper", 0) < len(functions) else {}
    require(helper and helper["index"] == plan["helper"]
            and all(helper.get(k) == root.get(k) for k in ("params", "results", "revision", "projected"))
            and helper.get("walk") == [helper["slots"][0], plan["links"]]
            and not any(k in helper for k in ("fold", "descent", "descent_query", "tail_query", "receiver_walk", "guarded_scan", "frame")),
            "expected a helper that passes the caller's tables back")
    recursive = ("fold", "descent", "guarded_scan", "tail_query")
    entry = functions[0]
    # While the query is read, its caller is not complete yet.
    if entry is not root and not reading:
        scan = entry.get("guarded_scan", {}).get("updating") is True
        require((scan and entry["root"] != helper["root"]
                 or not scan and entry["root"] == helper["root"] and "guarded_scan" not in entry)
                and entry["params"] == root["params"] and entry["slots"] == [0, 1]
                and entry["results"] == ([1] if scan else [5])
                and entry.get("projected") == layout and entry.get("revision") == plan["keys"]
                and entry.get("walk") == [0, plan["links"]]
                and not any(k in entry for k in ("fold", "descent", "tail_query", "descent_query", "receiver_walk")),
                "expected a helper or updating guarded scan as the caller of a frame query")
    nested = [f for f in functions[1:] if any(k in f for k in recursive)]
    for f in nested:
        fold = f.get("fold", {})
        mode = [1] if "stop" in fold and len(f["params"]) == 3 else []
        kinds = [k for k in recursive if k in f]
        require(f["projected"]["id"] == layout["id"] and f["params"] == [layout["id"], 5, *mode]
                and f.get("walk") == [f["slots"][0], plan["links"]] and "depth" not in fold and len(kinds) == 1
                and not any(k in f for k in ("frame", "descent_query", "receiver_walk")),
                "nested query receiver or traversal mismatch")
        inner = f[kinds[0]] if kinds != ["guarded_scan"] else {}
        require(inner.get("links", plan["links"]) == plan["links"] and inner.get("keys", plan["keys"]) == plan["keys"],
                "nested recursive query must use the caller's tables")
        if "descent" in f:
            require(f["results"] == [1] and "revision" not in f and len(set(inner["targets"])) == 2,
                    "expected a nested recursive search")
        else:
            require(f.get("revision") == plan["keys"] and f["results"] == ([5] if fold and "stop" not in fold else [1])
                    and ("branches" not in fold or len(fold["branches"]) == 3),
                    "nested recursive query must return the caller's table")
    # A guarded scan does not enter itself. It keeps its own field loop.
    return [f for f in nested if "guarded_scan" not in f]


def called_functions(functions):
    """The callees of the checked function, without its own recursion.

    A frame query and its helper recurse as one. The proof of either covers
    every call between the two from its own condition, as for a function that
    calls itself. The helper is then no call to another proof. For any other
    function that reaches the pair, both are callees.
    """
    own = {f["frame"]["helper"] for f in functions if "frame" in f
           and (f is functions[0] or functions[f["frame"]["helper"]]["root"] == functions[0]["root"])}
    return [f for f in functions[1:] if f["index"] not in own]


def behind_rows(capture):
    """The queries that return a row, and the functions that only they reach.

    A query that returns a row has no proof of its own, because its result has
    no form in the Wasm model. The proof of its caller runs its body and all
    that it calls. A function whose own proof the caller uses is no such
    function: the caller's proof doesn't run its body, only assumes its answers.
    """
    nodes = {n["id"]: n for n in capture["nodes"]}
    known = {f["root"] for f in capture["functions"] if "known" in f}
    rows = {f["root"] for f in capture["functions"][1:] if "row_result" in f}
    if not rows:
        return rows
    declared = {nodes[f["root"]]["symbol"]: f["root"] for f in capture["functions"]}

    def reached(roots, closed):
        found, seen, pending = set(roots), set(), [nodes[root]["right"] for root in roots]
        while pending:
            i = pending.pop()
            if i not in nodes or i in seen:
                continue
            seen.add(i)
            pending += [nodes[i][k] for k in ("left", "right", "first", "third", "next")]
            called = declared.get(nodes[i]["symbol"]) if nodes[i]["kind"] == 20 else None
            if called is not None and called not in found | closed:
                found.add(called)
                pending.append(nodes[called]["right"])
        return found

    return reached(rows, set()) - reached([capture["functions"][0]["root"]], rows) - known


def nested_queries(functions):
    """The caller and recursive queries must share one fixed pair of tables."""
    root = functions[0]
    if any("frame" in f for f in functions):
        return frame_queries(functions)
    if "tail_query" in root:
        return tail_queries(functions)
    recursions, _ = called_queries(functions)
    if recursions:
        return recursions
    if "receiver_walk" in root or "descent_query" in root:
        return field_queries(functions)
    nested = [f for f in functions[1:] if "fold" in f or "descent" in f]
    depth = "depth" in root.get("fold", {})
    aggregate = "branches" in root.get("fold", {})
    found = "stop" in root.get("fold", {})
    require(depth == ("array" in root.get("fold", {})) and (not depth or aggregate),
            "expected a direct array site only in a depth query")
    if not nested and not aggregate:
        return []
    layout = root.get("projected")
    # A counting writer asks the query first and then only uses its other record.
    counter = "record" in (root.get("emission") or {})
    others = [r["id"] for r in layout.get("others", [])] if layout else []
    require(("fold" not in root or aggregate or found) and "descent" not in root and layout
            and len(others) == int(counter) and not (counter and "fold" in root)
            and len(layout["observed"]) == 2 and "revision" in root and root["results"] in ([1], [5])
            and root["params"] == [layout["id"], *others, 5] + ([5] if depth or counter else [])
            and root.get("walk") and root["walk"][0] == root["slots"][0],
            "expected one caller with a revised record and recursive queries")
    keys, links = root["revision"], root["walk"][1]
    require(keys != links and {keys, links} == {f["ordinal"] for f in layout["observed"] if "table" in f},
            "expected distinct key and link tables")
    if depth:
        plan = root["fold"]
        require(root["results"] == [1] and plan["links"] == links and plan["depth"] == root["slots"][2]
                and len(plan["branches"]) == 3 and len({plan["array"], *(b["target"] for b in plan["branches"])}) == 4
                and len(nested) == 2 and sum("fold" in f for f in nested) == 1,
                "expected an array, three field scans and two nested queries")
    elif aggregate:
        plan = root["fold"]
        require(root["results"] == [5] and plan["links"] == links and len(plan["branches"]) == 3
                and len({b["target"] for b in plan["branches"]}) == 3
                and len(nested) == 2 and sum("fold" in f for f in nested) == 1,
                "expected three field folds and two nested queries")
    elif found:
        require(root["results"] == [1] and root["fold"]["links"] == links and "direct" not in root["fold"]
                and len(nested) == 2 and sum("fold" in f for f in nested) == 1,
                "expected one field search and two nested queries")
    for f in nested:
        require(f["params"] == [layout["id"], 5] and f["projected"]["id"] == layout["id"]
                and f.get("walk") == [f["slots"][0], links] and ("fold" in f) != ("descent" in f),
                "nested recursive receiver or traversal mismatch")
        if "fold" in f:
            require(f["results"] == [5] and "branches" not in f["fold"] and "depth" not in f["fold"]
                    and f["fold"]["links"] == links and f.get("revision") == keys,
                    "nested recursive fold must return the caller's table")
        else:
            plan = f["descent"]
            require(f["results"] == [1] and "revision" not in f and plan["links"] == links
                    and plan["keys"] == keys and len(set(plan["targets"])) == 2,
                    "nested recursive search must use the caller's tables")
    return nested


def walk_parameters(function):
    """Find every table that bounds a search below a read-only query."""
    if "walks" not in function:
        return None
    walks = function["walks"]
    require(isinstance(walks, list) and len(walks) > 1 and walks[0] == function.get("walk")
            and len({tuple(w) for w in walks}) == len(walks), "expected distinct table walks")
    require(function["results"] and all(function.get(k) is None for k in (
        "revision", "receiver", "link", "emission", "writer", "reference", "fold", "descent", "extension", "resized", "stores",
        "guarded_push", "append_field", "edit_append", "trace", "row_argument", "span", "offset_ref")), "several table walks need a read-only query")
    return [walk_parameter({**function, "walk": w}) for w in walks]


def nested_entry(functions):
    """The one callee that recurses under a depth cutoff, for its caller.

    The caller has no budget for a loop of its own. Such a loop traps in
    the linked Wasm, so no proof about it can succeed.
    """
    root = functions[0]
    nested = [f for f in functions[1:] if "nest" in f]
    if not nested:
        return None
    layout = root.get("projected")
    require(len(nested) == 1 and layout and not layout.get("others") and root["results"] in ([1], [5])
            and not any(root.get(k) is not None for k in ("nest", "fold", "descent", "revision", "writer", "link",
                                            "output", "emission", "reference", "product"))
            and not any(k in f for f in functions[1:] for k in ("fold", "descent", "revision")),
            "expected a read-only caller of one nested search")
    f = nested[0]
    require(f["projected"]["id"] == layout["id"] and f["params"] == [layout["id"], *[5] * (len(f["params"]) - 1)]
            and f["results"] == [1] and f.get("walk", [None])[0] == f["slots"][0]
            and root.get("walk") == [root["slots"][0], f["walk"][1]],
            "nested receiver or traversal mismatch")
    return f


def loop_budgets(functions):
    """The visits of the root's outer and inner loop, or None without such loops.

    A budget is the parameter of the table that bounds a walk, or the
    literal of a loop over integers.
    """
    root = functions[0]
    if not any("rounds" in f or "inner_walk" in f for f in functions):
        return None
    require(root.get("projected") and not any(root.get(k) is not None for k in (
                "nest", "deep", "fold", "descent", "descent_query", "tail_query", "revision", "receiver_walk", "writer", "link", "output",
                "emission", "reference", "product", "walks", "span", "trace", "stores", "extension", "resized", "lists"))
            and not any(k in f for f in functions[1:] for k in (
                "fold", "descent", "descent_query", "tail_query", "revision", "nest", "deep", "walk", "span"))
            and not ("rounds" in root and "walk" in root),
            "expected read-only loops with separate budgets")
    outer = walk_parameter(root)
    inner = walk_parameter({**root, "walk": root["inner_walk"]}) if "inner_walk" in root else None
    return (f"{root.get('rounds', 0)}n" if outer is None else [outer], "0n" if inner is None else [inner])


def query_loops(functions):
    """The limit of every loop, in terms of the query's parameters, or None without such limits."""
    root = functions[0]
    observed, texts, index = {}, set(), 0
    for record, slot in zip(projected_records(root), record_slots(root)):
        for field in leaves(record):
            if "table" in field:
                observed[slot, field["ordinal"]] = index
                if packed_bytes(field["table"]):
                    texts.add(index)
            index += 1
    # The fields of the records come before the other arguments.
    slices, records, lengths = slice_tables(root), record_positions(root), {}
    for i, ty in enumerate(root["params"]):
        if i in records or i in root.get("same", [])[:1]:
            continue
        text = ty == 12 or ty in (root.get("slice_id"), root.get("frozen_slice_id"))
        if text or ty in slices:
            lengths[i] = "bytes" if text else "rows", index
        index += 1
    return loop_limits(functions, observed, lengths, texts)


def search_parameter(function):
    """The type table supplies the outer budget of a recursive search."""
    if "descent" not in function:
        return None
    return walk_parameter({**function, "walk": [function["slots"][0], function["descent"]["keys"]]})


def limited_queries(functions):
    """Callees that call themselves up to a depth, below another function."""
    root = functions[0]
    queries = [f for f in functions[1:] if "deep" in f]
    if not queries:
        return []
    layout = root.get("projected")
    kinds = ("nest", "fold", "descent", "descent_query", "tail_query", "receiver_walk", "reference", "writer", "product",
             "receiver", "link", "revision", "emission", "output", "trace", "word_cell", "offset_ref", "guarded_push", "edit_append")
    require(layout and not layout.get("others") and root["results"] == [1]
            and all(root.get(k) is None or root.get(k) is False for k in kinds)
            and not any(k in f for f in functions[1:] for k in ("nest", "fold", "descent", "descent_query", "tail_query", "receiver_walk"))
            and all(f.get("projected", {}).get("id") == layout["id"] and f["results"] == [1] for f in queries),
            "expected read-only predicates as the recursive queries and their caller")
    return queries


def query_bound(root, query):
    """The number of calls for a depth, or none, and a table input.

    The query is the root itself or one of its callees. The rows of the
    table bound a query without a depth. Otherwise any table does, since
    the number of calls only waits for its rows.
    """
    deep = query["deep"]
    if "last" in deep:
        fields = [field for record in projected_records(root) for field in record["observed"]]
        table = next((i for i, field in enumerate(fields) if "table" in field), None)
        require(table is not None, "expected a table beside a recursive query")
        # One call per depth and one past the last, as S.allowed counts them.
        return deep["last"] + 2, table
    table = walk_parameter({**root, "walk": [root["slots"][0], deep["table"]]})
    require(table is not None, "missing table bound for a recursive query")
    return None, table


def text_turns(function):
    """The input with the text whose length bounds a writer's loops."""
    field = function["writer"].get("turns")
    observed = projected_records(function)[0]["observed"]
    return None if field is None else next(i for i, f in enumerate(observed) if f["ordinal"] == field)


def output_position(function):
    """The declared position of the byte buffer that a void writer appends to."""
    return function["writer"].get("position", 0)


def cell_slot(function):
    """Binding slot of the sole i64& in a function that also returns values."""
    cell = function.get("word_cell")
    return None if cell is None else function["slots"][cell[0]]


def borrows(function):
    if "word_cell" in function:
        return [{"id": function["word_cell"][1], "name": "i64&"}]
    if "offset_ref" in function:
        return [{"id": function["offset_ref"], "name": "i64&"}]
    leading = function.get("reference") or function.get("writer")
    if leading and function.get("projected"):
        return [*projected_records(function), leading]
    if function.get("link") == "cells":
        return [function["projected"], *({"id": t, "name": "i64&"} for t in function["params"][1:3])]
    return [leading] if leading else projected_records(function)


def borrowed_parameters(function):
    """The same references by declared position."""
    refs = borrows(function)
    if function.get("projected") and function.get("writer"):
        return dict(zip([*record_positions(function), output_position(function)], refs, strict=True))
    if function.get("projected") and function.get("link") != "cells":
        return dict(zip(record_positions(function), refs))
    return dict(enumerate(refs))


def emission_sites(target):
    """The calls whose effects the caller takes from separate executions."""
    sites = []
    for site in target["emission_sites"]:
        i = site["function"]
        index = f"W.Groups{{{i & 127}n, {i >> 7}n}}"
        fields = "[" + ", ".join(f"{a}n" for a in site["fields"]) + "], " if site["kind"] == "events" else ""
        name = {"events": "Events", "bytes": "Bytes", "constant": "Constant"}[site["kind"]]
        sites.append(f"W.{name}{{{index}, {fields}{site['room']}n}}")
    return "[" + ", ".join(sites) + "]"


@dataclass
class Capture:
    parameters: list
    results: list
    definitions: list
    evidence: dict
    checked_rows: dict | None = None

    def masked_field(self, field):
        """An i64 field of a sequence of appends is its 64-bit pattern."""
        return bool(field["type"] in (5, 9) and self.arithmetic and self.emission and "sequence" in self.emission)

    def record_input(self, layout, first):
        require(nested_field(layout) is None or self.trace is None and self.edit_append is None,
                "unexpected trace or push beside an embedded record")
        record = "S.blank()" if self.trace is None else f"S.put({self.trace}n, S.bit(True{{}}), S.blank())"
        # The byte buffer can lie in any of the written records.
        root = self.evidence["functions"][0]
        index = next((i for i, other in enumerate(self.records) if other is layout), None)
        buffer = (self.emission["code"] - ordinal_shift(root, index) if self.emission and "code" in self.emission
                  and index in (joined_records(root) or [self.written]) else None)
        for i, field in reversed(list(enumerate(leaves(layout), first))):
            tag = ("buffer" if field["ordinal"] == buffer else
                   "view" if packed_bytes(field.get("table", {})) else
                   "table" if "table" in field else "bit" if field["type"] == 1 else
                   "word64" if self.masked_field(field) else "word")
            record = f"S.put({field['ordinal']}n, S.{tag}(p{i}), {record})"
        if inner := nested_field(layout):
            record = f"S.put({inner['ordinal']}n, {record}, S.blank())"
        return record

    def procedure_run(self, target, prefix, vals, limits=()):
        """The run of a procedure along its plan, with the limits of its loops if it has any."""
        how = target["procedure"]
        keys = "[" + ", ".join(f"{f['ordinal']}n" for f in self.written_fields) + "]"
        variables = self.records[self.written].get("variables")
        code, slots = f"{prefix}code()", f"{prefix}inputs({vals})"
        if variables and limits:
            require(len(self.records) == 1 and self.emission.get("steps") and "joined" not in self.emission,
                    "expected one written module record beside a loop")
            # Use the same copies as run_looped, but the record comes from
            # the module environment and not from any numbered local.
            return (f"W.procedure_looped({how['depth']}n, {code}, {slots}, W.module_record({slots}), m, "
                    f"{prefix}plan(), {keys}, {spare_room(target)}, {how['stack']}n, "
                    f"W.with_trips({code}, {', '.join(limits)}))")
        # The record of module variables is no parameter of the code.
        place = f"{self.record_positions[self.written] - holds_variables(self.evidence['functions'][0])}n, "
        run = ("run_module(" if variables else f"run_looped({place}" if limits else
               "run_procedure(" if len(self.records) == 1 else f"run_beside({place}")
        if joined := joined_records(self.evidence["functions"][0]):
            sizes = ", ".join(f"{n}n" for n in joined_sizes(self.evidence["functions"][0]))
            run = f"run_joined{'_looped' if limits else ''}([{sizes}], {place}"
        return (f"W.{run}{how['depth']}n, {code}, {slots}, m, {prefix}plan(), {keys}, "
                f"{', '.join([spare_room(target), str(how['stack']) + 'n', *limits])})")

    def loop_arguments(self, target):
        """The width and the limits of a query with a limit for each loop."""
        limits = query_loops(self.evidence["functions"])
        if limits is None:
            return None

        def call(name, *fields):
            fields = [re.sub(r"^input", "p", f) for f in fields]
            return f"{name}({', '.join(fields)})" if name.startswith("S.") else f"{name}{{{', '.join(fields)}}}"
        return write_limits(target["loops"], *limits, call=call,
                            number=lambda n, term: f"{n}n" + (f"+{term}" if term else ""),
                            plus=lambda a, b: f"Nat.add({a}, {b})")

    def machine(self, prefix, vals, target):
        args = f"{prefix}code(), {prefix}inputs({vals}), m"
        if self.offset_ref:
            return f"W.slice_groups({args})"
        if self.output:
            out, err = target["streams"]
            return f"W.output({args}, {out}n, {err}n)"
        bound = walk_parameter(self.evidence["functions"][0])
        deep = self.evidence["functions"][0].get("deep")
        queries = limited_queries(self.evidence["functions"])
        if deep or queries:
            visits = "1n" if bound is None else f"1n+S.rows(p{bound})"
            def bounded(query):
                calls, table = query_bound(self.evidence["functions"][0], query)
                return f"1n+S.rows(p{table})" if calls is None else f"S.after_known(S.rows(p{table}), {calls}n)"

            items = [f"W.Query{{{prefix}target{index}(), {len(query['params'])}n, {bounded(query)}}}"
                     for index, query in zip(target.get("limited", []), queries, strict=True)]
            if (limits := self.loop_arguments(target)) is not None:
                return f"W.looped_calling({args}, {', '.join(limits)}, [{', '.join(items)}], {visits})"
            if not deep:
                return f"W.calling({args}, [{', '.join(items)}], {visits})"
            code = f"W.attached({prefix}code(), [{', '.join(items)}], {visits})" if items else f"{prefix}code()"
            root = self.evidence["functions"][0]
            if "scratch_bytes" in target:
                require(not items, "a stack frame beside a query with other recursive queries")
            runner = "W.limited_frames" if "scratch_bytes" in target else "W.limited_calls"
            return (f"{runner}({code}, {prefix}inputs({vals}), m, {prefix}recursion(), {len(root['params'])}n, "
                    f"{bounded(root)}, {visits})")
        keys = search_parameter(self.evidence["functions"][0])
        if nest := self.evidence["functions"][0].get("nest"):
            require(bound is not None and len(self.tables) == 1, "expected one table for the nested loops")
            return (f"W.nested_calls({args}, {prefix}recursion(), "
                    f"{len(self.evidence['functions'][0]['params'])}n, {nest['limit']}n, p{bound})")
        if entry := nested_entry(self.evidence["functions"]):
            index = target["nested"][0]
            return (f"W.nested_entry({args}, {prefix}target{index}(), {prefix}callee{index}(), "
                    f"{len(entry['params'])}n, {entry['nest']['limit']}n, p{bound})")
        if (limits := self.loop_arguments(target)) is not None:
            if self.emission:
                return self.procedure_run(target, prefix, vals, limits)
            if self.writer and self.known:
                pos = output_position(self.evidence["functions"][0])
                return f"W.print_looped({args}, {pos}n, {', '.join(limits)})"
            runner = "listing" if any("work_list" in f for f in self.evidence["functions"]) else "looped"
            if self.results and self.receiver is not None:
                require(runner == "looped", "a local array beside a written record and a result")
                runner = "looped_answer"
            if self.built:
                require(runner == "looped" and "local" not in self.built, "expected a read-only loop returning a record")
                runner = "looped_built"
            return f"W.{runner}({args}, {', '.join(limits)})"
        if (budgets := loop_budgets(self.evidence["functions"])) is not None:
            budgets = ", ".join(b if type(b) is str else f"1n+S.rows(p{b[0]})" for b in budgets)
            ids = ", ".join(f"W.Groups{{{i & 127}n, {i >> 7}n}}" for i in target.get("rounds", []))
            return f"W.nested_loops({args}, {budgets}, [{ids}])"
        if keys is not None:
            require(bound is not None and keys != bound, "expected independent type and field budgets")
            return f"W.search({args}, {prefix}recursion(), p{keys}, p{bound})"
        if self.edit_append is not None:
            return f"W.run_append({args})"
        if self.trace is not None:
            out, err = target["streams"]
            return f"W.run_traced({args}, {self.trace}n, {out}n, {err}n)"
        if self.report is not None:
            runner = "run_text_report" if "local_text" in self.evidence["functions"][0] else "run_reported"
            return f"W.{runner}({args}, {target['report']}n)"
        if self.emission and "record" in self.emission:
            # The query runs on the first record, the writes on the second.
            own = len(self.projected["observed"])
            i, = [i for i, f in enumerate(self.fields[:own]) if f["ordinal"] == self.revision]
            table, = [i for i, f in enumerate(self.fields) if i >= own and f["ordinal"] == self.emission["search"]]
            return (f"W.queried_counter({prefix}code(), {prefix}queries(), {prefix}inputs({vals}), m, {spare_room(target)}, "
                    f"p{i}, p{bound}, {self.revision}n, {self.record_input(self.projected, 0)}, p{table}, "
                    f"{self.emission['counted']}n, {self.emission['code']}n, "
                    f"{self.record_input(self.projected['others'][0], own)})")
        if self.revision is not None and not self.slice_edit:
            if len(self.fields) > 1:
                i, = [i for i, f in enumerate(self.fields) if f["ordinal"] == self.revision]
                entry = self.record_input(self.projected, 0)
                if self.results:
                    if bound is not None:
                        if "frame" in self.evidence["functions"][0]:
                            return (f"W.pair_query({args}, {prefix}recursion(), {prefix}helper(), "
                                    f"{prefix}callee{target['helper']}(), {prefix}queries(), "
                                    f"p{i}, {self.revision}n, {entry}, p{bound})")
                        if "entered" in target:
                            query, helper = target["entered"]["index"], target["helper"]
                            other = "code" if helper == target["function_index"] else f"callee{helper}"
                            runner = "enter_scan" if "entry_scan" in target else "enter_pair"
                            return (f"W.{runner}({args}, {prefix}target{query}(), {prefix}helper(), "
                                    f"{prefix}callee{query}(), {prefix}{other}(), {prefix}queries(), "
                                    f"p{i}, {self.revision}n, {entry}, p{bound})")
                        if "tail_query" in self.evidence["functions"][0]:
                            return (f"W.tail_query({args}, {prefix}recursion(), {prefix}queries(), "
                                    f"p{i}, {self.revision}n, {entry}, p{bound})")
                        if any(k in self.evidence["functions"][0] for k in ("fold", "descent_query")):
                            if nested_queries(self.evidence["functions"]):
                                code = (f"W.embedded({prefix}code(), {prefix}queries(), "
                                        f"1n+S.rows(p{i}), 1n+S.rows(p{bound}))")
                                args = f"{code}, {prefix}inputs({vals}), m"
                                if "depth" in self.evidence["functions"][0].get("fold", {}):
                                    return (f"W.depth_query({args}, {prefix}recursion(), "
                                            f"p{i}, {self.revision}n, {entry}, p{bound})")
                            runner = "mode_query" if len(self.evidence["functions"][0]["params"]) == 3 else "recursive"
                            return (f"W.{runner}({args}, {prefix}recursion(), "
                                    f"p{i}, {self.revision}n, {entry}, p{bound})")
                        if nested_queries(self.evidence["functions"]):
                            if called_queries(self.evidence["functions"])[0]:
                                # The loops below a recursion are linked
                                # first. The recursion then copies them.
                                budgets = f"1n+S.rows(p{i}), 1n+S.rows(p{bound})"
                                program = f"W.embedded({prefix}code(), {prefix}leaves(), {budgets})"
                                if target["cursors"]:
                                    # A receiver walk keeps its loop, as
                                    # in its own statement.
                                    return (f"W.walk_framed(W.embedded({program}, {prefix}queries(), {budgets}), "
                                            f"{prefix}inputs({vals}), m, p{i}, {self.revision}n, {entry}, p{bound})")
                                args = f"{program}, {prefix}inputs({vals}), m"
                            elif any("guarded_scan" in f or "receiver_walk" in f
                                   for f in self.evidence["functions"]):
                                program = (f"W.embedded({prefix}code(), {prefix}queries(), "
                                           f"1n+S.rows(p{i}), 1n+S.rows(p{bound}))")
                                return (f"W.walk_framed({program}, {prefix}inputs({vals}), m, "
                                        f"p{i}, {self.revision}n, {entry}, p{bound})")
                            return (f"W.nested_queries({args}, {prefix}queries(), "
                                    f"p{i}, {self.revision}n, {entry}, p{bound})")
                        run = "search_framed" if self.evidence["functions"][0].get("search") else "walk_framed"
                        return f"W.{run}({args}, p{i}, {self.revision}n, {entry}, p{bound})"
                    return f"W.run_framed({args}, p{i}, {self.revision}n, {entry})"
                return f"S.update(W.run_edits({args}, p{i}), {entry}, {self.revision}n)"
            if self.results:
                return f"W.run_revised({args}, p0, {self.revision}n)"
            return f"S.put({self.revision}n, W.run_edits({args}, p0), S.blank())"
        if self.stores == [0]:
            return f"W.run_mixed({args}, " + ("0n)" if bound is None else f"1n+S.rows(p{bound}))")
        if self.slice_write is not None:
            return f"W.run_loan({args})"
        if self.stores:
            return f"W.run_stores({args})"
        if self.resized:
            if self.lists is not None:
                return f"W.run_lists({args}, {self.lists}n)"
            return f"W.run_resizes({args})"
        if self.rebuild:
            i, = [i for i, f in enumerate(self.fields) if f["ordinal"] == self.rebuild["extent"]]
            return f"W.run_{'rebuilt' if self.results else 'index'}({args}, p{i})"
        if self.placed:
            return f"W.run_placed({args})"
        if self.collected is not None:
            visits = f"1n+S.rows(p{self.collected_list})" if self.collected else "0n"
            return f"W.run_collect({args}, {self.record_positions[self.output_record]}n, {visits})"
        if self.link == "chain":
            return f"W.run_edits({args}, p0)"
        if self.link:
            return f"W.run_links({args})"
        if self.emission and self.emission.get("procedure"):
            return self.procedure_run(target, prefix, vals)
        if self.emission and "calls" in self.emission:
            return f"W.run_emission({args}, {emission_sites(target)}, {self.field_keys}, {target['spare_bytes']}n)"
        if self.emission and "sequence" in self.emission:
            if "search" in self.emission:
                table, = [i for i, f in enumerate(self.fields) if f["ordinal"] == self.emission["search"]]
                return (f"W.search_counter({args}, {spare_room(target)}, p{table}, {self.emission['counted']}n, "
                        f"{self.emission['code']}n, {self.record_input(self.projected, 0)})")
            if "counted" in self.emission:
                return (f"W.field_counter({args}, {spare_room(target)}, {self.emission['counted']}n, "
                        f"{self.emission['code']}n, {self.record_input(self.projected, 0)})")
            return f"W.field_writer({args}, {spare_room(target)})"
        if self.emission and "pair" in self.emission:
            return f"W.field_pairs({args})"
        if self.emission and "branches" in self.emission:
            return f"W.field_const({args})"
        if self.emission:
            return f"W.emit({args}, {self.emission['capacity']}n)"
        if self.writer and self.projected:
            # The records are read only. The output is the one writable
            # region, wherever it stands in the declaration.
            slots = f"{prefix}inputs({vals})"
            code = f"{prefix}code()"
            state = f"W.initial(W.get({slots},{output_position(self.evidence['functions'][0])}n))"
            start = f"W.Run{{{slots},W.EmptyStack{{}},{state}}}"
            if self.known:
                return f"W.print_run({args}, {output_position(self.evidence['functions'][0])}n)"
            if self.writer.get("deferred"):
                return f"W.beside_writer({args}, {output_position(self.evidence['functions'][0])}n)"
            if self.writer.get("frames"):
                return f"W.observe(W.fixed_in({code},{start},m,W.reservation({code})))"
            turns = text_turns(self.evidence["functions"][0])
            limit = "10n" if turns is None else f"Nat.add(S.count(p{turns}),11n)"
            return f"W.observe(W.limited_in({code},{start},m,{limit},W.allowance({code})))"
        if self.writer and self.writer.get("fixed"):
            return f"W.fixed_writer({args})"
        if self.writer and self.writer.get("deferred"):
            return f"W.buffer_writer({args})"
        if self.writer and self.writer.get("scratch_call"):
            return f"W.signed_const({args})"
        if self.writer and self.writer.get("scratch_blocks"):
            return f"W.signed_op({args})"
        if self.writer and self.writer.get("record"):
            if self.writer.get("growth_field"):
                return f"W.grow_through({args})"
            return f"W.grow_record({args})"
        if self.writer and self.writer.get("growth"):
            return f"W.grow{8 * self.writer['growth']}({args})"
        if "span" in self.evidence["functions"][0]:
            return f"W.span({args}, {bound}n)"
        if self.embedded:
            require(not publishes(self.evidence["functions"][0]), "unexpected answer in an embedded record update")
            run = f"W.run({args})"
            if bound is not None:
                require(packed_bytes(self.tables.get(bound, {})), "unexpected walk in an embedded record update")
                # The bytes are a part of this text, so the source gives the trips.
                parameters = ", ".join(v for v in vals.split(", ") if re.fullmatch(r"p\d+", v))
                run = f"W.run_with({args}, G.trips(C.tree(), C.inputs({parameters})))"
            return f"S.put({self.embedded['ordinal']}n, {run}, S.blank())"
        if self.extension:
            return f"W.run_extension({args})"
        if "built" in self.evidence["functions"][0]:
            require(bound is None, "unexpected walk in a function that returns a record")
            drafted = "local" in self.evidence["functions"][0]["built"]
            return f"W.run_{'drafted' if drafted else 'built'}({args})"
        if publishes(self.evidence["functions"][0]):
            return f"W.walk_answer({args}, p{bound})" if bound is not None else f"W.run_answer({args})"
        if walk_parameters(self.evidence["functions"][0]) is not None:
            return f"W.walk_tables({args})"
        if self.evidence["functions"][0].get("float_frame"):
            require(bound is None, "unexpected walk beside the bytes of a floating-point value")
            return f"W.write_values({args})" if self.writer else f"W.run_values({args})"
        if self.keyed is not None and len(self.keyed) > 4:
            # Too long to check in one run. The proof splits it into stages.
            require(bound is None, "unexpected walk in an update of several tables")
            return f"W.run_steady({args})"
        return f"W.walk({args}, p{bound})" if bound is not None else f"W.run({args})"

    def rows_json(self):
        require(self.checked_rows is not None, "missing checked rows")
        return json.dumps(self.checked_rows, separators=(",", ":")) + "\n"

    @property
    def reading(self):
        """The mark that asks the extractor for the same reading of the function.

        A plus sign selects the general reading of loops, an equals sign the
        reading of one statement at a time. A percent sign comes first when
        the fields of a record inside another one are read as fields of the
        outer one, then a dollar sign when module variables are read as the
        fields of a record, then an at sign when names for slices are read as
        the slices.
        """
        shared = "%" if "inner" in self.evidence else ""
        shared += "$" if holds_variables(self.evidence["functions"][0]) else ""
        if any("names" in f for f in self.evidence["functions"]):
            shared += "@"
        if self.evidence.get("general"):
            return shared + "+"
        return shared + ("=" if "steps" in (self.emission or {}) else "")

    @property
    def globals(self):
        return self.evidence.get("globals", [])

    @property
    def known(self):
        """The callees with their own proof: root, reading and the slot of their answers."""
        return self.evidence.get("known", [])

    @property
    def order(self):
        """These callees and those that their own proofs use, each after the ones that it calls."""
        return self.evidence.get("order", [[root, general] for root, general, _ in self.known])

    @property
    def arithmetic(self):
        return self.evidence.get("signed_arithmetic", False)

    @property
    def memory(self):
        return self.evidence["uses_memory"]

    @property
    def reference(self):
        return self.evidence["functions"][0]["reference"]

    @property
    def projected(self):
        return self.evidence["functions"][0].get("projected")

    @property
    def offset_ref(self):
        return self.evidence["functions"][0].get("offset_ref")

    @property
    def word_cell(self):
        return self.evidence["functions"][0].get("word_cell")

    @property
    def output(self):
        return self.evidence["functions"][0].get("output", False)

    @property
    def writer(self):
        return self.evidence["functions"][0].get("writer")

    @property
    def field_keys(self):
        return "[" + ", ".join(f"{f['ordinal']}n" for f in self.fields) + "]"

    @property
    def emission(self):
        return self.evidence["functions"][0].get("emission")

    @property
    def traversal(self):
        return self.evidence["functions"][0].get("traversal", False)

    @property
    def counter_loop(self):
        return self.evidence["functions"][0].get("counter_loop")

    @property
    def product(self):
        return self.evidence["functions"][0].get("product")

    @property
    def built(self):
        return self.evidence["functions"][0].get("built")

    @property
    def returns_view(self):
        return 12 in self.results or "slice_result" in self.evidence["functions"][0] or bool(self.product)

    @property
    def predicate(self):
        return (not self.reference and not self.word_cell and self.revision is None and self.receiver is None
                and self.results == [1] and not (self.emission and self.emission.get("procedure")))

    @property
    def records(self):
        return projected_records(self.evidence["functions"][0])

    @property
    def output_record(self):
        """The one record or borrowed array that the function writes."""
        return record_output(self.evidence["functions"][0])

    @property
    def receiver(self):
        return self.evidence["functions"][0].get("receiver")

    @property
    def extension(self):
        return self.evidence["functions"][0].get("extension")

    @property
    def written(self):
        """The record that an emission function writes, among all its records."""
        emission = self.emission or {}
        return emission.get("written", emission.get("record", 0))

    @property
    def written_places(self):
        """The fields that the machine's record holds, by their place among all observed fields.

        Those of several written records stand one after the other.
        """
        root = self.evidence["functions"][0]
        starts = [0, *accumulate(len(leaves(r)) for r in self.records)]
        if not joined_records(root):
            return dict(enumerate(leaves(self.records[self.written]), starts[self.written]))
        return {at: {**f, "ordinal": ordinal_shift(root, i) + f["ordinal"], "offset": offset_base(root, i) + f["offset"]}
                for i in joined_records(root) for at, f in enumerate(leaves(self.records[i]), starts[i])}

    @property
    def written_fields(self):
        return list(self.written_places.values())

    @property
    def code_field(self):
        """The byte buffer that an emission function appends to, if there is one."""
        return next((f for f in self.written_fields if f["ordinal"] == self.emission.get("code")), None)

    @property
    def stores(self):
        return self.evidence["functions"][0].get("stores", [])

    @property
    def link(self):
        return self.evidence["functions"][0].get("link")

    @property
    def revision(self):
        return self.evidence["functions"][0].get("revision")

    @property
    def resized(self):
        return self.evidence["functions"][0].get("resized")

    @property
    def rewrites(self):
        """The tables of one record whose rows this function changes."""
        return self.evidence["functions"][0].get("rewrites")

    @property
    def rebuild(self):
        """The tables of an index that is filled again and then extended."""
        return self.evidence["functions"][0].get("rebuild")

    @property
    def placed(self):
        """The arrays that hold row numbers, and the table that receives new rows."""
        return self.evidence["functions"][0].get("placed")

    @property
    def lists(self):
        """Offset of the array that bounds every list search, including those in helpers."""
        used = {i for f in self.evidence["functions"] for i in f.get("lists", ())}
        if not used:
            return None
        ordinal, = used
        return next(f["offset"] for f in self.records[0]["observed"] if f["ordinal"] == ordinal)

    @property
    def collected(self):
        """The table of the walked list, when the function pushes to a borrowed array."""
        return self.evidence["functions"][0].get("collected")

    @property
    def collected_list(self):
        """The parameter that holds the rows of the walked list."""
        (record, ordinal), = self.collected
        before = sum(len(leaves(r)) for r in self.records[:record])
        return before + [f["ordinal"] for f in leaves(self.records[record])].index(ordinal)

    @property
    def slice_edit(self):
        return self.revision is not None and any(
            f["ordinal"] == self.revision and f.get("table", {}).get("mode") == "mutable"
            for f in self.fields)

    @property
    def keyed(self):
        """Ordinals of the tables that may change beside other fields."""
        return self.evidence["functions"][0].get("keyed")

    @property
    def embedded(self):
        return next((f for f in map(nested_field, self.records) if f), None)

    @property
    def trace(self):
        return self.evidence["functions"][0].get("trace")

    @property
    def report(self):
        """The unproved function that receives the errors, or None."""
        return self.evidence["functions"][0].get("report")

    @property
    def reporter(self):
        """The name of that function."""
        node = next(n for n in self.evidence["nodes"] if n["id"] == self.report)
        return next(t["text"] for t in self.evidence["tokens"] if t["id"] == node["token"])

    @property
    def edit_append(self):
        return self.evidence["functions"][0].get("edit_append")

    @property
    def record_positions(self):
        return record_positions(self.evidence["functions"][0])

    def value_slot(self, i):
        """The declared position of an input that is not a record field."""
        if not self.projected:
            return i - int(bool(self.reference) and i > 0)
        return value_positions(self.evidence["functions"][0])[i - len(self.fields)]

    @property
    def output_input(self):
        """The input that lists the bytes of the output buffer, or None."""
        if not self.writer:
            return None
        if not self.projected:
            return 0
        function = self.evidence["functions"][0]
        return len(self.fields) + value_positions(function).index(output_position(function))

    @property
    def record_pointers(self):
        single = self.reference or self.offset_ref or self.word_cell or self.writer and self.writer.get("growth_field")
        count = 3 if self.link == "cells" else len(self.records) or int(bool(single))
        return ["record" if not i else f"record{i}" for i in range(count)]

    @property
    def fields(self):
        return [field for record in self.records for field in leaves(record)]

    @property
    def tables(self):
        if not self.projected:
            return {}
        return {i: f["table"] for i, f in enumerate(self.fields) if "table" in f}

    @property
    def table_pointers(self):
        """The addresses of all tables, and then those behind stored references."""
        names = []
        for i, table in self.tables.items():
            names.append(f"data{i}")
            if table["mode"] == "dynamic":
                names.append(f"header{i}")
        return names + [f"inner{i}" for i in stored_references(self.records)]

    @property
    def slice_write(self):
        return self.evidence["functions"][0].get("slice_write")

    @property
    def integer_slices(self):
        return dict(self.evidence["functions"][0].get("integer_slices", []))

    @property
    def text_slices(self):
        return self.evidence["functions"][0].get("text_slices")

    @property
    def row_slices(self):
        return self.evidence["functions"][0].get("row_slices")

    @property
    def slice_tables(self):
        return slice_tables(self.evidence["functions"][0])

    @property
    def row_argument(self):
        return self.evidence["functions"][0].get("row_argument")

    def slice_input(self, i, ty):
        """The row layout of an input that is a slice parameter. A record can hold a field of the same type."""
        return self.slice_tables.get(ty) if i >= len(self.fields) else None

    def param_type(self, index):
        ty = self.parameters[index]
        if ty == ANSWERS:
            return "S.Atom"
        if self.row_argument and ty == self.row_argument["id"]:
            return "List<&2, Nat>"
        if ty in self.slice_tables or ty == 12 and self.writer and self.writer.get("record"):
            return "List<&2, List<&2, Nat>>"
        fields = self.fields
        if ty not in TYPES and index < len(fields) and "table" in fields[index]:
            return "List<&2, Nat>" if packed_bytes(fields[index]["table"]) else "List<&2, List<&2, Nat>>"
        return "List<&2, Nat>" if ty == 12 and self.memory else TYPES[ty][1]

    def modules(self, *, manual_translation=False):
        names = [f"p{i}" for i in range(len(self.parameters))]
        params = [f"{name}: {self.param_type(i)}" for i, name in enumerate(names)]
        args = ", ".join(names)
        env = "G.EmptyEnv{}"
        if self.reference:
            env = f"G.Bind{{0n, S.cursor(p0, p1), {env}}}"
        first = 0
        for index, layout in enumerate(self.records):
            record = self.record_input(layout, first)
            env = f"G.Bind{{{self.record_positions[index]}n, {record}, {env}}}"
            first += len(leaves(layout))
        ordinary = len(self.parameters) - len(self.globals)
        answers = ordinary - len(self.known)
        for i, ty in enumerate(self.parameters):
            if ty == ANSWERS:
                env = f"G.Bind{{{self.known[i - answers][2]}n, S.Good{{p{i}}}, {env}}}"
                continue
            if i >= ordinary:
                slot = self.globals[i - ordinary]["slot"]
                env = f"G.Bind{{{slot}n, S.bit(p{i}), {env}}}"
                continue
            if (self.reference and i < 2) or i < first:
                continue
            slot = self.value_slot(i)
            if self.row_argument and ty == self.row_argument["id"]:
                count = len(self.tables[0]["fields"])
                env = f"G.Bind{{{slot}n, S.by_value({count}n, p{i}), {env}}}"
                continue
            tag = {1: "bit", 2: "i8", 3: "i16", 10: "f32", 11: "f64", 12: "view" if self.memory else "extent"}.get(ty, "word")
            if self.slice_input(i, ty):
                tag = "table"
            if ty in (5, 9) and (self.arithmetic or self.counter_loop
                                  or self.writer and (self.writer.get("loop_bound") or self.writer.get("growth"))):
                tag = "word64"
            if ty in (4, 8) and stores_words(self.evidence["functions"][0]):
                # A stored 32-bit argument has to be the word that reaches memory.
                tag = "word32"
            if i == self.output_input:
                tag = "table" if self.writer.get("record") else "buffer"
            env = f"G.Bind{{{slot}n, S.{tag}(p{i}), {env}}}"

        imports = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
"""
        program = imports + "\n" + "\n\n".join(self.definitions) + f"""

def inputs({", ".join(params)}) -> G.Env:
  {env}
"""
        context = "".join(f"  for {param}\n" for param in params)
        invocation = f"Model.run({args})"

        def evaluation(policy):
            value = f"G.eval(C.tree(), C.inputs({args}), {policy})"
            return f"S.predicate({value})" if self.predicate else value

        result = "Maybe<&2, Bool>" if self.predicate else "S.Value"
        payload = "Bool" if self.predicate else "S.Atom"
        success = "Some{answer}" if self.predicate else "S.Good{answer}"
        lemma = "success" if self.predicate else "returned"
        verified = f"R.{lemma}(C.tree(), C.inputs({args}), modulus, answer, ok)"
        translate = "{==}"
        bridge = ""
        if self.traversal or manual_translation:
            translate = f"User.translation({args})"
            inputs = ", ".join("+" + p for p in params)
            bridge = f"""def translated({inputs}, +modulus: Nat, +answer: {payload},
               ok: {{{invocation} == {success} : {result}}}) ->
  {{{evaluation('S.Modulo{modulus}')} == {success} : {result}}}:
  R.{lemma}(C.tree(), C.inputs({args}), modulus, answer,
    %translation({args}) : {{_ == {success} : {result}}}
    ok)

"""
            verified = f"translated({args}, modulus, answer, ok)"
        proof = imports + f"""import ./Refine.bend as R
import ./Capture.bend as C
import ./Model.bend as Model
import ./PROOF.bend as User

law translation:
{context}  {{{invocation} == {evaluation('S.Exact{}')} : {result}}}

def translation({args}):
  {translate}

{bridge}law preservation:
{context}  for modulus: Nat
  for answer: {payload}
  for ok: {{{invocation} == {success} : {result}}}
  {{{evaluation('S.Modulo{modulus}')} == {success} : {result}}}

def preservation({", ".join(names + ["modulus", "answer", "ok"])}):
  {verified}
"""
        return {"Capture.bend": program, "Verify.bend": proof,
                "capture.json": json.dumps(self.evidence, indent=2) + "\n"}


def payloads(n):
    """Quote every seven-bit payload. Keep large literals out of unary Nat syntax."""
    groups = "Nil{}"
    for shift in reversed(range(0, n.bit_length(), 7)):
        groups = f"Con{{{n >> shift & 127}n, {groups}}}"
    return groups


class Projection(KnownCalls, GeneralLoops):
    """Capture each reachable function once. Slots are unique across frames."""

    def __init__(self, ir, *, specialization=False, separate_masks=False, general=False, steps=False, storing=True, known=()):
        self.general = general
        # The callees that have their own proof, and whether the general rule for loops reads them.
        self.known = dict(known)
        self.own_readings = {}
        # Read the root and the callees that write its record one statement at a time.
        self.steps = steps
        self.storing = storing  # Whether the statement rule takes loops that change the record.
        # Parameters that stand for a field of the record beside them.
        self.same, self.given = {}, {}
        self.specialization = specialization
        self.separate_masks = separate_masks
        self.pointer_bytes = ir.get("pointer_bytes")
        # The declaration of the record that holds the module variables.
        self.module_record = ir.get("module_record")
        # The names for slices that each function's tree shows as the slices.
        self.named = dict(ir.get("names", ()))
        self.nodes = ir["nodes"]
        self.tokens = ir["tokens"]
        self.types = ir["types"]
        self.symbols = ir["symbols"]
        self.bindings = {}
        self.text_guard = None
        self.local_rows = {}
        self.row_results = {}
        self.local_lists = {}
        self.copied_item = None
        self.fixed_lists = {}
        self.stopping, self.stopped = {}, set()
        self.live_rows = {}
        self.stored_rows = {}
        self.borrowed_rows = {}
        # Expressions that an earlier step has already evaluated, and their slots.
        self.lifted = {}
        self.spent = set()
        self.written = {}
        self.flag_columns = set()
        self.constants = {}
        self.output_globals = {}
        self.globals = {}
        self.intrinsics = {}
        self.products = {}
        self.built = {}
        # Changeable local copies of the returned record, by symbol.
        self.drafts = {}
        self.row_slices = {}
        self.text_slices = {}
        self.records = {}
        self.byte_reads = []
        # The extractor projects the union of the fields used for each
        # declaration. A const and an exclusive borrow share the layout.
        self.observed = {}
        self.editable = set()
        self.element_store = False
        self.copied_row = False
        self.loop_writers = []  # The functions that are read by loop_writer.
        self.read_tables = set()
        self.edits = {}
        # The list for the loops of the statement that is read, by function.
        self.open_loops = {}
        self.idle_loops = 0
        self.free_rows = []
        self.inner_tables = self.inner_reads = False
        self.pushes = {}
        # A Boolean callee read a table of the record this root writes.
        self.guard_reads = False
        # Array parameters of an inlined callee, by symbol.
        self.views = {}
        self.inlined = []
        self.revising = set()
        self.signed_ranges = set()
        self.first_versions = {}  # The slots of written records as they were at the start.
        self.scalar_exits = set()
        self.components = {}
        self.projection = {}
        self.functions = {}
        # The functions being read, from the entry to the innermost one.
        self.active = []
        # Slots of a function with its own numbering count from here.
        self.frame = 0
        self.callees = {}
        # The functions that the general rule for loops reads.
        self.looping = set()
        # Calls of queries with loops, by caller and call.
        self.placed = set()
        # Loops whose limit is a parameter of their function's caller, by the root of that caller.
        self.unsettled = {}
        self.unsettled_rows = {}  # The same for the tables of a record that is not the first input.
        self.definitions = []
        self.append_counts = {}
        # Projected fields and callees used below each function. The
        # observations of a record are shared by all of its borrowers.
        self.field_uses = {}
        self.appending = set()
        self.emitting = []
        self.reached = {}
        self.reporters = {}
        self.memory = False
        # A block loop checks each byte before it loads it, so its bytes
        # are joined by separate shifts and ORs.
        self.separate = False
        self.arithmetic = False

    def own_reading(self, root, general):
        """Read a callee as the checked function of its own proof.

        That proof can leave out bodies too. Those functions come first in the
        order of `known`, so each reading only looks at the ones before it.
        """
        tables = {name: getattr(self, name) for name in TABLES}
        return capture_callee(dict(tables, pointer_bytes=self.pointer_bytes), root, general, before(self.known, root))

    def record(self, n):
        token = row(self.tokens, n["token"])
        # A procedure can have the same body under a branch or a loop.
        # Don't reinterpret one as the other on fallback. Some synthetic
        # branches have no 'if' token, e.g. a lowered guard.
        if self.steps and n["kind"] in (27, 28):
            require((n["kind"], token["text"]) not in ((27, "while"), (28, "if")),
                    "branch or loop differs from its keyword")
        # Validate signed literals before arithmetic dispatch. Otherwise a
        # stale stride can change a specialized scale into a generic product.
        # Negative constants folded onto a unary operator have no such token.
        if n["kind"] == 12 and 2 <= n["type_id"] <= 5 and (token["kind"] == 2 or n["integer"] >= 0):
            require(token["kind"] == 2 and integer(token["text"]) == n["integer"],
                    "signed integer differs from its token")
        if n["kind"] == 19:
            require(n["left"] >= 0 and n["right"] >= 0 and n["third"] == n["first"] == n["symbol"] == -1,
                    "expected two operands for a built-in binary expression")
        # The compiler marks a bound counted from the end only by a flag.
        require(n["kind"] not in (22, 23) or not n["flags"] & RELATIVE, "indexing from the end is unsupported")
        if n["kind"] == 20:
            require(n["symbol"] >= 0 and not n["flags"] & (1 << 33),
                    "unresolved or dispatched call is outside the direct call profile")
        self.projection[n["id"]] = n
        return token

    def check_type(self, ty):
        require(ty in TYPES, f"unsupported type {ty}")
        t = row(self.types, ty)
        require(tuple(t[k] for k in ("kind", "count", "flags")) == TYPES[ty][2:],
                "unexpected type table")
        require(ty != 12 or t["element"] == 6, "expected byte slice")

    def reference(self, ty):
        ref = row(self.types, ty)
        require(ref["kind"] == 7 and ref["flags"] == 0, "expected exclusive reference")
        product = self.cursor_value(ref["element"])
        return {"name": product["name"] + "&", "id": ty, "element": ref["element"],
                "fields": product["fields"]}

    def cursor_value(self, ty):
        record = row(self.types, ty)
        require(record["kind"] == 8 and record["flags"] == 0, "expected ordinary record")
        declaration = row(self.nodes, record["declaration"])
        name = self.record(declaration)["text"]
        fields = list(chain(self.nodes, record["first"]))
        require(declaration["kind"] == 5 and not declaration["flags"] & (1 << 43)
                and declaration["type_id"] == record["id"]
                and record["first"] == declaration["first"]
                and [f["type_id"] for f in fields] == [12, 5]
                and all(f["kind"] == 6 for f in fields), "unsupported reference layout")
        for field in fields:
            self.check_type(field["type_id"])
            self.record(field)
        self.memory = True
        return {"name": name, "id": ty, "fields": [f["id"] for f in fields]}

    def built_record(self, ty, *, local=False):
        """The layout of a plain record the function keeps or returns."""
        table = row(self.types, ty)
        decl, fields, sizes, offsets, size, _ = self.record_layout(table)
        require(not decl["flags"] & (1 << 43), "expected a plain record as the result")
        # A local copy of a token keeps its unsigned source index. The
        # return ABI has no corresponding two-byte field rule.
        allowed = (1, 4, 5, 6, 7, 8, 9) if local else (1, 4, 5, 6, 8, 9)
        for field, width in zip(fields, sizes, strict=True):
            part = field["type_id"]
            if local and field["next"] == -1 and self.value_parameter(part):
                # Only a final field can expand into columns without
                # changing the ordinal of any following field.
                inner = self.built_record(part)
                item = row(self.types, part)
                require(inner["bytes"] == width and item["storage"] == 0
                        and item["tail"] == item["length_storage"] == -1, "invalid local record field")
                self.built.setdefault(part, inner)
                continue
            require(part in allowed and element_bytes(part) == width,
                    "unsupported field in a local record" if local else "unsupported field in a returned record")
            self.check_type(part)
        self.components[ty] = table
        self.memory = True
        return {"name": self.record(decl)["text"], "id": ty, "declaration": decl["id"],
                "fields": [f["id"] for f in fields], "types": [f["type_id"] for f in fields],
                "offsets": offsets, "bytes": size, "literals": []}

    def record_literal(self, n, scope):
        """A new record. Every field has one initializer, in declaration order."""
        layout = self.built[n["type_id"]]
        label = row(self.nodes, n["left"])
        decl = row(self.nodes, row(self.types, n["type_id"])["declaration"])
        parts = list(chain(self.nodes, n["first"]))
        require(self.record(label)["text"] == self.record(decl)["text"] and label["kind"] == 38
                and label["type_id"] == n["type_id"] and [p["symbol"] for p in parts] == layout["fields"],
                "expected every field in declaration order")
        layout["literals"].append({"item": n["id"], "declaration": decl["id"]})
        values = []
        for part, ty in zip(parts, layout["types"], strict=True):
            if part["token"] == -1:
                self.projection[part["id"]] = part
            else:
                self.record(part)
            value = row(self.nodes, part["right"])
            require(part["kind"] == 48 and part["type_id"] == ty and part["flags"] in (0, 1 << 24)
                    and part["coerced_type"] == part["captures"] == -1, "unsupported field initializer")
            if part["flags"]:
                default = row(self.nodes, row(self.nodes, part["symbol"])["right"])
                self.record(default)
                require((default["kind"], default["token"]) == (value["kind"], value["token"]), "wrong field default")
            values.append(self.field_value(value, ty, scope))
        tree = "G.EmptyFields{}"
        for i, value in reversed(list(enumerate(values))):
            tree = f"G.Fields{{{i}n, {value}, {tree}}}"
        return tree

    def field_value(self, value, ty, scope):
        """The new value of one field of a returned record."""
        # A negated literal in the i32 range keeps its i64 type.
        narrow = (ty, value["type_id"]) == (4, 5)
        require(narrow or value["type_id"] == ty, "conversion in a field of a returned record")
        return self.low_literal(value["id"]) if narrow else self.term(value["id"], scope)

    def whole_record(self, n, scope):
        """A copy of a complete record, from a local or a parameter. It reads every field."""
        name = n
        if n["kind"] == 18:
            self.record(n)
            require(n["integer"] == 23 and n["coerced_type"] == n["captures"] == -1, "expected implicit dereference")
            name = row(self.nodes, n["left"])
        slot, ref = self.ref_name(name, scope)
        layout = self.built[n["type_id"]]
        require(ref["element"] == n["type_id"] and ref["fields"] == layout["fields"] and "observed" in ref,
                "expected a record of the returned type")
        if name["symbol"] not in self.drafts:
            for ordinal, (field, ty, offset) in enumerate(
                    zip(layout["fields"], layout["types"], layout["offsets"], strict=True)):
                for user in self.active:
                    self.field_uses[user].add((ref["element"], ordinal))
                if not any(f["ordinal"] == ordinal for f in ref["observed"]):
                    ref["observed"].append({"ordinal": ordinal, "type": ty, "offset": offset,
                                            "name": self.record(row(self.nodes, field))["text"]})
            ref["observed"].sort(key=lambda f: f["ordinal"])
        return f"G.Name{{{slot}n}}"

    def draft(self, fn, n, rest, results, scope):
        """A changeable local record that the function returns at the end.

        It starts as a copy or a literal. The statements behind it only
        change its fields, so the copy never shares an address with its source.
        """
        entry = self.functions[fn["id"]]
        layout = self.built[n["type_id"]]
        require(entry["index"] == 0 and not self.drafts and fn["id"] not in self.revising
                and n["flags"] & (1 | 1 << 23) == 1 and n["left"] == n["first"] == n["third"] == -1,
                "expected one changeable local record")
        value = row(self.nodes, n["right"])
        require(value["type_id"] == n["type_id"], "conversion of a local record")
        start = self.term(value["id"], scope)
        slot = self.bind(fn, n, 10, scope, {"name": layout["name"]}, mutable=True)
        widths = {1: 1, 4: 4, 5: 8, 6: 1, 8: 4, 9: 8}
        self.drafts[n["symbol"]] = {"id": n["type_id"], "name": layout["name"], "element": n["type_id"],
                                    "fields": layout["fields"], "sizes": [widths[t] for t in layout["types"]],
                                    "observed": []}
        layout["local"] = n["id"]
        steps = self.draft_steps(fn, rest[:-1], scope, slot)
        last = rest[-1]
        result = row(self.nodes, last["first"]) if last["first"] >= 0 else last
        require(result["kind"] == 17 and result["symbol"] == n["symbol"], "expected the local record as the result")
        tree = self.returned(fn, last, results, scope)
        for step in reversed(steps):
            tree = f"{step} {tree}}}"
        return f"G.Let{{{slot}n, {start}, {tree}}}"

    def draft_steps(self, fn, actions, scope, slot, shared=True):
        """One binding for each statement. Every change makes the next version of the record.

        A branch decides between its versions first. Only the next version
        behind the whole statement is shared.
        """
        steps = []
        for n in actions:
            if n["kind"] == 10:
                self.record(n)
                require(n["flags"] & (1 | 1 << 23) == 0 and n["right"] >= 0
                        and row(self.nodes, n["right"])["type_id"] == n["type_id"],
                        "expected an immutable scalar beside a local record")
                value = self.term(n["right"], scope)
                steps.append(f"G.Let{{{self.bind(fn, n, 10, scope)}n, {value},")
            else:
                change = self.draft_change(fn, n, scope, slot)
                steps.append(f"G.Let{{{slot}n, {f'G.Share{{{change}}}' if shared else change},")
        return steps

    def draft_change(self, fn, n, scope, slot):
        token = self.record(n)
        require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1, "expected a change of a local record")
        if n["kind"] == 11:
            require(n["first"] >= 0, "empty change of a local record")
            inner = set(scope)
            tree = f"G.Name{{{slot}n}}"
            for step in reversed(self.draft_steps(fn, list(chain(self.nodes, n["first"])), inner, slot, False)):
                tree = f"{step} {tree}}}"
            return f"G.Block{{{tree}}}"
        if n["kind"] == 27:
            require(row(self.nodes, n["left"])["type_id"] == 1, "expected a boolean guard")
            test = self.term(n["left"], scope)
            yes = self.draft_change(fn, row(self.nodes, n["right"]), scope, slot)
            no = (self.draft_change(fn, row(self.nodes, n["third"]), scope, slot) if n["third"] >= 0
                  else f"G.Name{{{slot}n}}")
            return f"G.If{{{test}, {yes}, {no}}}"
        require(n["kind"] == 36 and n["integer"] == token["kind"] and n["symbol"] == -1,
                "expected a change of a local record")
        field = row(self.nodes, n["left"])
        base, key, observed = self.member(field, scope)
        require(base == slot and observed, "expected a field of the local record")
        ty, op = field["type_id"], token["text"]
        old = f"G.Member{{{slot}n, {key}n}}"
        value = self.field_value(row(self.nodes, n["right"]), ty, scope)
        if op == "+=":
            require(ty in (4, 5), "unsupported addition to a field")
            self.arithmetic = True
            value = (f"G.Compute32{{S.Plus{{}}, {old}, {value}}}" if ty == 4 else
                     f"G.Compute{{S.Plus{{}}, False{{}}, {old}, {value}}}")
        elif op == "|=":
            require(ty in (6, 8, 9), "unsupported bits of a field")
            value = f"G.Binary{{S.BitOr{{{TYPES[ty][3]}n}}, {old}, {value}}}"
        else:
            require(op == "=", "unsupported change of a field")
        return f"G.Update{{{slot}n, {key}n, {value}}}"

    def root_alignment(self, item):
        """Slot alignment for the supported Wasm32 root-owner components."""
        kind, size = item["kind"], item["size"]
        require(self.pointer_bytes == 4 and item["storage"] == 0 and item["tail"] == -1,
                "unsupported root storage")
        if item["id"] in TYPES:
            self.check_type(item["id"])
            expected = 1 if kind == 2 else 8 if kind == 6 else item["count"] // 8
            require(expected == size, "unexpected scalar size")
            return size
        if kind == 5 and item["array_kind"] == 3 and size == 24 and not item["flags"]:
            return 4
        if kind == 7 and size == 4 and item["length_storage"] == -1:
            return 4
        if kind == 8 and not item["flags"]:
            decl = row(self.nodes, item["declaration"])
            require(decl["kind"] == 5 and not decl["flags"] & (1 << 43)
                    and decl["type_id"] == item["id"], "unsupported nested owner")
            self.record(decl)
            return 1
        raise ValueError("IR capture: unsupported root component")

    def record_parameter(self, ty):
        """A record, a shared growing array or a written array of numbers. A text cursor is only supported as the first parameter."""
        ref = row(self.types, ty)
        item = row(self.types, ref["element"]) if ref["kind"] == 7 else ref
        if self.scalar_output(ref):
            return True
        if ref["kind"] == 7 and item["kind"] == 5 and (
                item["element"] == 5 if ref["flags"] == 0 else ref["flags"] == 4 and item["element"] != 6):
            return True
        return (ref["kind"] == 7 and item["kind"] == 8
                and (ref["flags"] != 0 or row(self.nodes, item["declaration"])["flags"] & (1 << 43)
                     or [f["type_id"] for f in chain(self.nodes, item["first"])] != [12, 5]))

    def scalar_output(self, ref):
        """An exclusive reference to a number or a Boolean, in the reading of one statement at a time."""
        return self.steps and ref["kind"] == 7 and ref["flags"] == 0 and ref["element"] in SCALAR_CELLS

    def value_parameter(self, ty):
        """A plain record passed by value."""
        item = row(self.types, ty)
        return (item["kind"] == 8 and item["flags"] == 0
                and not row(self.nodes, item["declaration"])["flags"] & (1 << 43))

    def pushed(self, fn, param):
        """The second of two parameters, appended whole by the second statement."""
        body = list(chain(self.nodes, row(self.nodes, fn["right"])["first"]))
        return (param["next"] == -1 and len(list(chain(self.nodes, fn["first"]))) == 2 and len(body) == 3 and body[1]["kind"] == 20
                and row(self.tokens, body[1]["token"])["text"] == "push")

    def output_buffer(self, ty):
        """An exclusive growing byte array."""
        ref = row(self.types, ty)
        if ref["kind"] != 7 or ref["flags"]:
            return False
        array = row(self.types, ref["element"])
        return (array["kind"] == 5 and array["array_kind"] == 3 and array["element"] == 6
                and array["flags"] == array["storage"] == 0 and array["count"] == -1)

    def record_reference(self, ty):
        """Check the entire field sequence, even though only some values are used."""
        if ty in self.records:
            return self.records[ty]
        ref = row(self.types, ty)
        value = self.value_parameter(ty)
        require(value or ref["kind"] == 7 and ref["flags"] in (0, 4), "unsupported reference flags")
        table = ref if value else row(self.types, ref["element"])
        if table["kind"] == 5:
            return self.array_reference(ref, table)
        if self.scalar_output(ref):
            return self.scalar_reference(ref, table)
        decl, fields, sizes, offsets, offset, _ = self.record_layout(table)
        owner = bool(decl["flags"] & (1 << 43))
        prefix = "const " if ref["flags"] == 4 else ""
        self.memory = True
        self.records[ty] = {
            "id": ty, "name": prefix + self.record(decl)["text"] + ("" if value else "&"),
            "element": table["id"], "declaration": decl["id"], "bytes": offset,
            "fields": [f["id"] for f in fields], "sizes": sizes,
            "observed": self.observed.setdefault(table["id"], []),
            **({"frame_offsets": offsets} if owner else {}),
            **({"variables": True} if decl["id"] == self.module_record else {}),
        }
        return self.records[ty]

    def array_reference(self, ref, array):
        """A borrowed growing array is a record whose only field is its header."""
        require(ref["size"] == 4 and ref["storage"] == 0 and array["kind"] == 5, "expected an array reference")
        table = self.table_layout(array["id"])
        self.components[ref["id"]] = ref
        self.memory = True
        item = row(self.types, array["element"])
        name = (self.record(row(self.nodes, item["declaration"]))["text"] if item["kind"] == 8 else TYPES[item["id"]][0])
        self.records[ref["id"]] = {
            "id": ref["id"], "name": ("const " if ref["flags"] == 4 else "") + name + "[>..]&",
            "element": array["id"], "declaration": -1, "bytes": 24, "fields": [array["id"]], "sizes": [24],
            "observed": self.observed.setdefault(array["id"], [
                {"ordinal": 0, "type": array["id"], "name": "", "offset": 0, "table": table}]),
        }
        return self.records[ref["id"]]

    def scalar_reference(self, ref, cell):
        """A borrowed number is a record whose only field is the number."""
        width = SCALAR_CELLS[cell["id"]]
        require(ref["size"] == 4 and ref["storage"] == 0 and cell["size"] == width,
                "expected a reference to a number")
        self.check_type(cell["id"])
        self.components[ref["id"]] = ref
        self.memory = True
        self.records[ref["id"]] = {
            "id": ref["id"], "name": TYPES[cell["id"]][0] + "&", "element": cell["id"], "declaration": -1,
            "bytes": width, "fields": [cell["id"]], "sizes": [width],
            "observed": self.observed.setdefault(cell["id"], [{"ordinal": 0, "type": cell["id"], "name": "", "offset": 0}]),
        }
        return self.records[ref["id"]]

    def scalar_name(self, n, scope):
        """The slot of a name of a borrowed number, or None. The number is field zero."""
        if n["kind"] != 17 or n["symbol"] not in scope or not self.scalar_output(row(self.types, n["type_id"])):
            return None
        slot, ref = self.ref_name(n, scope)
        for user in self.active:
            self.field_uses[user].add((ref["element"], 0))
        return slot

    def only_grows(self, fn):
        """Whether the body is one loop. The growth profile checks its details."""
        body = list(chain(self.nodes, row(self.nodes, fn["right"])["first"]))
        return (len(body) == 1 and body[0]["kind"] == 33 and body[0]["first"] >= 0
                and row(self.nodes, body[0]["first"])["kind"] == 28)

    def growth_field(self, fn, ty, table):
        """A terminal loop over a record's reference to a growing table."""
        if not self.only_grows(fn):
            return None
        ret = row(self.nodes, row(self.nodes, fn["right"])["first"])
        loop = row(self.nodes, ret["first"])
        if loop["left"] < 0:
            return None
        test = row(self.nodes, loop["left"])
        if test["kind"] != 19 or test["integer"] != 41:
            return None
        length = row(self.nodes, test["left"])
        if length["kind"] != 20 or length["first"] < 0:
            return None
        arg = row(self.nodes, length["first"])
        if arg["kind"] != 18 or arg["left"] < 0:
            return None
        access = row(self.nodes, arg["left"])
        if access["kind"] != 21:
            return None
        pointer = row(self.types, access["type_id"])
        if pointer["kind"] != 7:
            return None
        buf = row(self.types, pointer["element"])
        if buf["kind"] != 5 or buf["array_kind"] != 3:
            return None
        elem = row(self.types, buf["element"])
        if elem["kind"] != 8:
            return None
        decl, fields, _, _, size, _ = self.record_layout(table)
        field = row(self.nodes, access["symbol"])
        require(ty["flags"] == ty["storage"] == pointer["flags"] == pointer["storage"] == 0
                and ty["size"] == pointer["size"] == self.pointer_bytes == 4
                and buf["flags"] == buf["storage"] == 0 and buf["count"] == -1
                and not decl["flags"] & (1 << 43) and decl["id"] != self.module_record
                and field in fields and field["type_id"] == pointer["id"] and size <= 8191,
                "expected exclusive array field of a packed record")
        for item in (ty, table, buf, elem, *(row(self.types, f["type_id"]) for f in fields)):
            self.components[item["id"]] = item
        member = {"id": field["id"], "name": self.record(field)["text"], "offset": field["integer"],
                  "bytes": size, "owner": table["id"], "pointer": pointer["id"]}
        writer = {"name": self.record(decl)["text"] + "&", "id": ty["id"], "element": buf["id"],
                  "record": elem["id"], "growth_field": member}
        return writer, buf, elem

    def array_name(self, n, scope):
        """A name of a borrowed array, or None. The array is field zero of its slot."""
        if n["kind"] != 17 or n["symbol"] not in scope or n["symbol"] in self.same:
            return None
        ref = row(self.types, n["type_id"])
        if ref["kind"] != 7 or row(self.types, ref["element"])["kind"] != 5:
            return None
        slot, ref = self.ref_name(n, scope)
        require(ref.get("observed"), "read of an array that is only written")
        for user in self.active:
            self.field_uses[user].add((ref["element"], 0))
        return slot, ref["observed"][0]["table"]

    def global_size(self, item):
        """Reconstruct Wasm32 cg_collect layout before the last observed flag."""
        require(self.pointer_bytes == 4 and item["storage"] == 0 and item["tail"] == -1,
                "unsupported module storage")
        if item["kind"] == 8:
            *_, size, align = self.record_layout(item, capture=False)
            return size, align
        if item["kind"] == 5 and item["array_kind"] == 0:
            element = row(self.types, item["element"])
            require(element["id"] in TYPES and item["flags"] in (0, 4)
                    and item["count"] > 0 and item["size"] == element["size"] * item["count"],
                    "unsupported fixed array in module layout")
            return item["size"], self.root_alignment(element)
        return item["size"], self.root_alignment(item)

    def global_layout(self, locations=None):
        if locations is None:
            locations = self.globals
        address = 1024
        for i in range(max(locations) + 1):
            symbol = row(self.symbols, i)
            if not symbol["flags"] & 2 or symbol["type_id"] < 0:
                continue
            decl = row(self.nodes, symbol["node"])
            require(symbol["owner"] == -1 and symbol["flags"] in (2, 10)
                    and decl["kind"] == 10 and decl["symbol"] == i
                    and decl["type_id"] == symbol["type_id"], "unsupported module data declaration")
            size, align = self.global_size(row(self.types, symbol["type_id"]))
            address += -address % align
            require(size > 0 and address + size <= 1 << 32, "invalid module allocation")
            if i in locations:
                locations[i]["address"] = address
            address += size
        return [locations[i] for i in sorted(locations)]

    def flag(self, sym, token):
        symbol = row(self.symbols, sym)
        require(symbol["owner"] == -1 and symbol["flags"] == 10, "expected a module flag")
        decl = row(self.nodes, symbol["node"])
        name = self.record(decl)
        require(decl["kind"] == 10 and decl["flags"] == 257 and decl["symbol"] == sym
                and decl["token"] == symbol["name_token"] and name["text"] == token["text"]
                and decl["coerced_type"] == decl["captures"] == decl["first"] == -1
                and symbol["type_id"] == decl["type_id"] == 1, "invalid module flag")
        value = row(self.nodes, decl["right"])
        initial = self.record(value)
        self.check_type(1)
        require(value["kind"] == 15 and value["type_id"] == 1
                and value["coerced_type"] == value["captures"] == -1
                and initial["text"] in ("true", "false")
                and value["integer"] == int(initial["text"] == "true"), "invalid initial flag")
        if sym not in self.globals:
            require(sym not in self.bindings, "duplicate flag binding")
            slot = self.next_slot()
            self.bindings[sym] = {"slot": slot, "owner": -1, "node": decl["id"],
                                  "type": "bool", "name": name["text"]}
            self.globals[sym] = {"slot": slot, "symbol": sym, "declaration": decl["id"],
                                 "name": name["text"]}
        return f"G.Name{{{self.globals[sym]['slot']}n}}"

    def data_places(self):
        """The declaration token, size and address of the module's data, in the order of the declarations.

        A declaration of an unknown kind ends the list, since every later address depends on it.
        """
        address = 1024
        for i in range(len(self.symbols)):
            symbol = row(self.symbols, i)
            if not symbol["flags"] & 2 or symbol["type_id"] < 0:
                continue
            # The record of the variables has symbols of its own behind all others.
            if self.module_record is not None and symbol["owner"] == self.module_record:
                break
            decl = row(self.nodes, symbol["node"])
            require(symbol["owner"] == -1 and symbol["flags"] in (2, 10) and decl["kind"] == 10 and decl["symbol"] == i
                    and decl["type_id"] == symbol["type_id"], "unsupported module data declaration")
            try:
                size, align = self.global_size(row(self.types, symbol["type_id"]))
            except ValueError:
                break
            address += -address % align
            require(size > 0 and address + size <= 1 << 32, "invalid module allocation")
            yield i, decl["token"], size, address
            address += size

    def variable_layout(self, fields):
        """The sizes of the module variables and their offsets from the first address of the module."""
        places = {token: (size, address - 1024) for _, token, size, address in self.data_places()}
        found = [places.get(f["token"], (0, None)) for f in fields]
        return [size for size, _ in found], [offset for _, offset in found]

    def record_layout(self, table, capture=True):
        require(table["kind"] == 8 and table["flags"] == 0, "expected ordinary record")
        decl = row(self.nodes, table["declaration"])
        fields = list(chain(self.nodes, table["first"]))
        require(decl["kind"] == 5 and decl["type_id"] == table["id"]
                and decl["first"] == table["first"] and fields, "invalid record declaration")
        if decl["id"] == self.module_record:
            sizes, offsets = self.variable_layout(fields)
            return decl, fields, sizes, offsets, max(o + n for o, n in zip(offsets, sizes) if o is not None), 8
        # A root has one pointer per field in the checked table. The
        # emitted frame instead contains the components themselves.
        owner = bool(decl["flags"] & (1 << 43))
        sizes, offsets = [], []
        offset = 0
        widest = 4
        for i, field in enumerate(fields):
            item = row(self.types, field["type_id"])
            require(field["kind"] == 6 and field["integer"] == (4 * i if owner else offset)
                    and item["size"] > 0, "inconsistent checked field layout")
            if owner:
                alignment = self.root_alignment(item)
                if capture:
                    self.components[item["id"]] = item
                offset = (offset + alignment - 1) // alignment * alignment
                widest = max(widest, alignment)
            offsets.append(offset)
            sizes.append(item["size"])
            offset += item["size"]
            if capture:
                self.record(field)
        require(table["size"] == (len(fields) * 4 if owner else offset),
                "inconsistent checked record size")
        if owner:
            offset = (offset + widest - 1) // widest * widest
        return decl, fields, sizes, offsets, offset, widest if owner else 1

    def ref_name(self, n, scope):
        self.record(n)
        require(n["kind"] == 17 and n["symbol"] in scope and n["coerced_type"] == -1
                and n["captures"] == -1, "invalid reference name")
        binding = self.bindings[n["symbol"]]
        if n["symbol"] in self.drafts:
            require(n["type_id"] == self.drafts[n["symbol"]]["id"], "wrong local record")
            return binding["slot"], self.drafts[n["symbol"]]
        owner = self.functions[binding["owner"]]
        position = owner["slots"].index(binding["slot"])
        refs = borrowed_parameters(owner)
        require(position in refs, "expected a record parameter")
        ref = refs[position]
        require(binding["type"] == ref["name"] and n["type_id"] == ref["id"],
                "wrong reference binding")
        return binding["slot"], ref

    def embedded_record(self, n, scope):
        """Reborrow one ordinary record stored inside an exclusive parent."""
        token = self.record(n)
        member = row(self.nodes, n["left"])
        ref = row(self.types, n["type_id"])
        require(n["kind"] == 18 and n["integer"] == 49 and n["flags"] & (1 << 34)
                and n["coerced_type"] == n["captures"] == n["symbol"] == -1
                and all(n[k] == -1 for k in ("right", "third", "first"))
                and ref["kind"] == 7 and ref["flags"] == ref["storage"] == 0 and ref["size"] == 4
                and member["kind"] == 21 and member["token"] == n["token"]
                and member["type_id"] == ref["element"]
                and member["coerced_type"] == member["captures"] == -1
                and self.record(member) == token, "expected an implicit borrow of an embedded record")
        deref = row(self.nodes, member["left"])
        self.record(deref)
        require(deref["kind"] == 18 and deref["integer"] == 23
                and deref["coerced_type"] == -1, "expected implicit dereference")
        slot, parent = self.ref_name(row(self.nodes, deref["left"]), scope)
        require("observed" in parent and "frame_offsets" not in parent
                and row(self.types, parent["id"])["flags"] == 0,
                "expected an embedded field of an exclusive ordinary record")
        field = row(self.nodes, member["symbol"])
        require(deref["type_id"] == parent["element"] and field["id"] in parent["fields"]
                and self.record(field)["text"] == token["text"]
                and field["type_id"] == member["type_id"], "field does not belong to reference")
        ordinal = parent["fields"].index(field["id"])
        inner = self.record_reference(ref["id"])
        require(inner["element"] != parent["element"] and "frame_offsets" not in inner
                and inner["bytes"] == parent["sizes"][ordinal], "wrong embedded record layout")
        self.components[ref["id"]] = ref
        self.components[ref["element"]] = row(self.types, ref["element"])
        if not any(f["ordinal"] == ordinal for f in parent["observed"]):
            parent["observed"].append({"ordinal": ordinal, "type": field["type_id"], "name": token["text"],
                                       "offset": field["integer"], "record": inner})
            parent["observed"].sort(key=lambda f: f["ordinal"])
        return slot, ordinal, inner

    def member(self, n, scope, indexed=False):
        token = self.record(n)
        if indexed and n["kind"] == 17 and n["symbol"] in self.same:
            return self.same_member(n, scope)
        require(n["kind"] == 21 and n["coerced_type"] == -1, "expected field access")
        deref = name = row(self.nodes, n["left"])
        if indexed and deref["kind"] == 21:
            return self.inner_table(n, deref, scope)
        if deref["kind"] == 18 and row(self.nodes, deref["left"])["kind"] == 21:
            return self.referenced_field(n, deref, row(self.nodes, deref["left"]), scope, indexed)
        self.record(deref)
        if deref["kind"] != 17 or not self.value_parameter(deref["type_id"]):
            require(deref["kind"] == 18 and deref["integer"] == 23
                    and deref["coerced_type"] == -1, "expected implicit dereference")
            name = row(self.nodes, deref["left"])
        slot, ref = self.ref_name(name, scope)
        # For N_MEMBER the symbol link is a field declaration node ID.
        field = row(self.nodes, n["symbol"])
        require(deref["type_id"] == ref["element"] and field["id"] in ref["fields"]
                and self.record(field)["text"] == token["text"]
                and n["type_id"] == field["type_id"], "field does not belong to reference")
        ordinal = ref["fields"].index(field["id"])
        if "observed" in ref:
            ty = field["type_id"]
            offset = ref["frame_offsets"][ordinal] if "frame_offsets" in ref else field["integer"]
            require(offset is not None, "unknown address of a module variable")
            info = {"ordinal": ordinal, "type": ty, "name": token["text"], "offset": offset}
            if name["symbol"] not in self.drafts:
                for user in self.active:
                    self.field_uses[user].add((ref["element"], ordinal))
            present = next((f for f in ref["observed"] if f["ordinal"] == ordinal), None)
            if indexed:
                root = self.functions[next(iter(self.functions))]
                require(root.get("emission", {}).get("locals") != ordinal,
                        "read of locals after allocation")
                reader = self.functions[self.bindings[name["symbol"]]["owner"]]
                query = (reader is not root and reader["results"] == [1] and len(root["slots"]) > 0
                         and root["slots"][0] in self.editable)
                allowed = bool(root["results"] or root.get("guarded_push") or root.get("emission") or root.get("link")
                               or slot in self.editable or slot in self.read_tables or "lists" in root
                               or "report" in root or any("extent" in self.functions[k] for k in self.active) or "stores" in root
                               or "writer" in root or "collected" in root and ref["declaration"] != -1)
                require(allowed or query, "table access in an update")
                self.guard_reads |= not allowed
                if not present:
                    info["table"] = self.table_layout(ty)
            else:
                self.check_type(ty)
                width = {1: 1, 4: 4, 5: 8, 6: 1, 8: 4, 9: 8}
                require(ref["sizes"][ordinal] == width.get(ty),
                        "unsupported record field type")
            if not present:
                ref["observed"].append(info)
                ref["observed"].sort(key=lambda f: f["ordinal"])
            if indexed:
                return f"G.Member{{{slot}n, {ordinal}n}}", (present or info)["table"]
        require(not indexed, "expected a record table")
        return slot, ordinal, "observed" in ref

    def same_member(self, n, scope):
        """A table parameter that stands for one field of the record beside it."""
        receiver, field = self.same[n["symbol"]]
        entry = self.functions[self.bindings[n["symbol"]]["owner"]]
        require(n["symbol"] in scope and receiver in scope and n["coerced_type"] == n["captures"] == -1
                and n["type_id"] == field["type_id"] and "emission" in entry, "invalid reference name")
        ref, slot = entry["projected"], self.bindings[receiver]["slot"]
        ordinal = ref["fields"].index(field["id"])
        for user in self.active:
            self.field_uses[user].add((ref["element"], ordinal))
        present = next((f for f in ref["observed"] if f["ordinal"] == ordinal), None)
        if not present:
            present = {"ordinal": ordinal, "type": field["type_id"], "name": self.record(field)["text"],
                       "offset": field["integer"], "table": self.table_layout(field["type_id"])}
            ref["observed"].append(present)
            ref["observed"].sort(key=lambda f: f["ordinal"])
        return f"G.Member{{{slot}n, {ordinal}n}}", present["table"]

    def given_field(self, fn, args):
        """The parameter that receives a table of the record beside it, and that field.

        The call passes `p` and `p.field`. Return None for any other call.
        """
        params = list(chain(self.nodes, fn["first"])) if fn["first"] >= 0 else []
        found = []
        for at, (param, arg) in enumerate(zip(params, args)):
            ty = row(self.types, param["type_id"])
            if ty["kind"] != 7 or ty["flags"] or row(self.types, ty["element"])["kind"] != 5 or arg["kind"] != 21:
                continue
            base = row(self.nodes, arg["left"])
            if base["kind"] == 18 and base["integer"] == 23:
                name = row(self.nodes, base["left"])
                beside = [i for i, a in enumerate(args) if a["kind"] == 17 and a["symbol"] == name["symbol"]
                          and a["type_id"] == name["type_id"]]
                if name["kind"] == 17 and len(beside) == 1:
                    found.append((at, beside[0], arg["symbol"]))
        return found[0] if len(found) == 1 and len(params) == len(args) else None

    def field_node(self, n):
        """The declaration behind an expression that `member` read as a table."""
        return self.same[n["symbol"]][1]["id"] if n["kind"] == 17 else n["symbol"]

    def array_label(self, ty):
        """The declared type of a reference to a growing array."""
        item = row(self.types, row(self.types, row(self.types, ty)["element"])["element"])
        name = TYPES[item["id"]][0] if item["id"] in TYPES else self.record(row(self.nodes, item["declaration"]))["text"]
        return name + "[>..]&"

    def same_table(self, fn):
        """Bind such a parameter. A caller decides which field it is.

        The checked function has no caller. Take the first call in the
        program, and state the field in the assumptions of the receipt.
        """
        if self.functions:
            return self.given.get(fn["id"])
        call = first_call(self.nodes.source, fn["symbol"])
        if call is None:
            return None
        call = row(self.nodes, call["id"])
        return self.given_field(fn, list(chain(self.nodes, call["first"])))

    def referenced_field(self, n, deref, holder, scope, indexed):
        """Read a field of the record behind a reference that a parameter stores.

        The parent stays flat, with the keys that inner_table uses. The
        address of an inner field is relative to the stored pointer.
        """
        name = self.record(holder)
        self.record(deref)
        base = row(self.nodes, holder["left"])
        self.record(base)
        require(all(d["kind"] == 18 and d["integer"] == 23 and d["coerced_type"] == -1 for d in (deref, base))
                and holder["coerced_type"] == holder["captures"] == -1, "expected implicit dereference")
        slot, parent = self.ref_name(row(self.nodes, base["left"]), scope)
        field = row(self.nodes, holder["symbol"])
        require("observed" in parent and base["type_id"] == parent["element"] and field["id"] in parent["fields"]
                and self.record(field)["text"] == name["text"]
                and field["type_id"] == holder["type_id"], "field does not belong to reference")
        ref = row(self.types, holder["type_id"])
        require(ref["kind"] == 7 and ref["flags"] in (0, 4) and ref["storage"] == 0 and ref["size"] == 4
                and ref["element"] == deref["type_id"], "expected a stored record reference")
        root = self.functions[next(iter(self.functions))]
        require(root["results"] and slot not in self.editable, "stored record reference in an update")
        item = row(self.types, ref["element"])
        _, fields, sizes, offsets, _, _ = self.record_layout(item)
        self.record(row(self.nodes, item["declaration"]))
        self.components[ref["id"]] = ref
        self.components[item["id"]] = item
        for inner in fields:
            self.components[inner["type_id"]] = row(self.types, inner["type_id"])
        ordinal = parent["fields"].index(field["id"])
        ids = [f["id"] for f in fields]
        require(n["symbol"] in ids, "field does not belong to reference")
        position = ids.index(n["symbol"])
        column = fields[position]
        ty = column["type_id"]
        require(n["type_id"] == ty and self.record(column)["text"] == self.record(n)["text"],
                "field does not belong to reference")
        require(all(f.get("through", ordinal) == ordinal for f in parent["observed"]),
                "fields behind two stored references")
        start = parent["frame_offsets"][ordinal] if "frame_offsets" in parent else field["integer"]
        info = {"ordinal": len(parent["fields"]) + position, "type": ty, "through": ordinal,
                "name": f"{name['text']}.{self.record(n)['text']}", "offset": offsets[position],
                "reference": {"id": ref["id"], "offset": start}}
        for user in self.active:
            self.field_uses[user].add((parent["element"], info["ordinal"]))
        present = next((f for f in parent["observed"] if f["ordinal"] == info["ordinal"]), None)
        if not present:
            if indexed:
                info["table"] = self.table_layout(ty)
            else:
                self.check_type(ty)
                require(sizes[position] == {1: 1, 4: 4, 5: 8, 6: 1, 8: 4, 9: 8}.get(ty), "unsupported record field type")
            present = info
            parent["observed"].append(present)
            parent["observed"].sort(key=lambda f: f["ordinal"])
        self.memory = True
        if indexed:
            return f"G.Member{{{slot}n, {info['ordinal']}n}}", present["table"]
        return slot, info["ordinal"], True

    def inner_table(self, n, holder, scope):
        """Read a borrowed table through a record stored in the parent.

        Such a table may be the caller's own, so it can only be read beside
        a write if the parent is the updated record.

        The parent stays flat. The key of an inner field follows all of the
        parent's own keys and its address is relative to the parent.
        """
        name = self.record(holder)
        deref = row(self.nodes, holder["left"])
        self.record(deref)
        require(deref["kind"] == 18 and deref["integer"] == 23 and deref["coerced_type"] == -1
                and holder["coerced_type"] == holder["captures"] == -1, "expected implicit dereference")
        slot, parent = self.ref_name(row(self.nodes, deref["left"]), scope)
        field = row(self.nodes, holder["symbol"])
        updated = slot in self.editable
        require("observed" in parent and row(self.types, parent["id"])["flags"] in ((0,) if updated else (0, 4))
                and (updated or not by_value(parent)), "expected an embedded record of a borrowed one")
        require(deref["type_id"] == parent["element"] and field["id"] in parent["fields"]
                and self.record(field)["text"] == name["text"]
                and field["type_id"] == holder["type_id"], "field does not belong to reference")
        item = row(self.types, holder["type_id"])
        decl, fields, _, offsets, size, _ = self.record_layout(item)
        self.record(decl)
        self.components[item["id"]] = item
        for inner in fields:
            self.components[inner["type_id"]] = row(self.types, inner["type_id"])
        ordinal = parent["fields"].index(field["id"])
        ids = [f["id"] for f in fields]
        require(not decl["flags"] & (1 << 43) and item["id"] != parent["element"]
                and size == parent["sizes"][ordinal] and n["symbol"] in ids, "invalid embedded record")
        position = ids.index(n["symbol"])
        column = fields[position]
        ty = column["type_id"]
        outer = row(self.types, ty)
        require(n["type_id"] == ty and self.record(column)["text"] == self.record(n)["text"]
                and outer["kind"] == 7 and outer["flags"] == 4, "expected a borrowed const table")
        require(all(f.get("through", ordinal) == ordinal for f in parent["observed"]),
                "tables of two embedded records")
        start = (parent["frame_offsets"][ordinal] if "frame_offsets" in parent else field["integer"])
        info = {"ordinal": len(parent["fields"]) + position, "type": ty, "through": ordinal,
                "name": f"{name['text']}.{self.record(n)['text']}", "offset": start + offsets[position]}
        present = next((f for f in parent["observed"] if f["ordinal"] == info["ordinal"]), None)
        if not present:
            present = info | {"table": self.table_layout(ty)}
            parent["observed"].append(present)
            parent["observed"].sort(key=lambda f: f["ordinal"])
        self.inner_tables = True
        self.inner_reads |= not updated
        return f"G.Member{{{slot}n, {info['ordinal']}n}}", present["table"]

    def table_layout(self, ty):
        outer = row(self.types, ty)
        self.components[ty] = outer
        if outer["kind"] == 7:
            array = row(self.types, outer["element"])
            self.components[array["id"]] = array
            require(outer["size"] == 4 and outer["flags"] in (0, 4)
                    and array["kind"] == 5 and array["array_kind"] == 3
                    and array["size"] == 24 and not array["flags"] and array["count"] == -1,
                    "expected a reference to a dynamic array")
            mode = "dynamic"
        elif outer["kind"] == 5:
            require(outer["array_kind"] == 3 and outer["size"] == 24 and not outer["flags"]
                    and outer["count"] == -1, "expected an embedded dynamic array")
            mode, array = "inline", outer
        else:
            require(outer["kind"] == 6 and outer["size"] == 8 and outer["flags"] in (0, 4)
                    and (outer["array_kind"] == 5 or outer["id"] == 12 and outer["array_kind"] == 0)
                    and outer["count"] == -1, "expected a record slice")
            mode = "slice" if outer["flags"] else "mutable"
            array = outer
        item = row(self.types, array["element"])
        self.components[item["id"]] = item
        require(all(t["storage"] == 0 and t["tail"] == -1 and t["length_storage"] == -1
                    for t in (outer, array, item)), "expected ordinary table storage")
        require(mode != "mutable" or item["kind"] == 8 or item["id"] in (4, 5, 8, 9), "expected mutable record elements")
        if item["id"] == 6:
            self.check_type(6)
            require(item["size"] == 1 and (mode in ("inline", "dynamic") or outer["id"] == 12), "invalid byte buffer")
            self.memory = True
            return {"mode": mode, "row": 6, "stride": 1, "fields": [], "columns": []}
        if item["id"] in (4, 5, 8, 9) or item["id"] == 1 and (mode == "slice" or self.steps):
            self.check_type(item["id"])
            width = element_bytes(item["id"])
            require(item["size"] == width, "invalid integer element width")
            return {"mode": mode, "row": item["id"], "stride": width, "fields": [], "columns": []}
        require(item["kind"] == 8 and not item["flags"], "expected ordinary record elements")
        decl = row(self.nodes, item["declaration"])
        self.record(decl)
        require(decl["kind"] == 5 and not decl["flags"] & (1 << 43)
                and decl["type_id"] == item["id"] and item["first"] == decl["first"],
                "expected a packed record table")
        offset = 0
        fields = []
        for field in chain(self.nodes, item["first"]):
            self.record(field)
            component = row(self.types, field["type_id"])
            self.components[component["id"]] = component
            require(field["kind"] == 6 and field["integer"] == offset and component["size"] > 0,
                    "invalid table column layout")
            offset += component["size"]
            fields.append(field["id"])
        require(0 < offset == item["size"] <= 8191, "unsupported record stride")
        return {"mode": mode, "row": item["id"], "stride": offset, "fields": fields, "columns": []}

    def row_slice(self, t):
        """Functions that pass on a slice share one set of observed columns."""
        if t["id"] not in self.row_slices:
            table = self.table_layout(t["id"])
            decl = row(self.nodes, row(self.types, t["element"])["declaration"])
            name = "const " + self.record(decl)["text"] + "[:]"
            self.row_slices[t["id"]] = {"id": t["id"], "name": name, "table": table}
            self.memory = True
        return self.row_slices[t["id"]]

    def table(self, n, scope, visited=False):
        self.record(n)
        require(n["coerced_type"] == n["captures"] == -1, "table conversion")
        if n["kind"] == 18:
            base = row(self.nodes, n["left"])
            ty = row(self.types, base["type_id"])
            require(n["integer"] == 23 and ty["kind"] == 7 and ty["element"] == n["type_id"],
                    "expected implicit array dereference")
        else:
            base = n
            ty = row(self.types, n["type_id"])
            # A loop over the elements names a reference to an array without a dereference.
            whole = visited and n["kind"] == 21 and ty["kind"] == 7 and row(self.types, ty["element"])["kind"] == 5
            require(ty["kind"] in (5, 6) or whole or n["kind"] == 17 and (n["symbol"] in self.views or n["symbol"] in self.same),
                    "expected table storage")
        if base["kind"] == 17 and (base["symbol"] in self.local_lists or base["symbol"] in self.fixed_lists):
            return self.local_list(base, scope)
        if base["kind"] == 17 and (integer_slice(row(self.types, base["type_id"]))
                                   or slice_loan(row(self.types, base["type_id"]))):
            return self.term(base["id"], scope), self.table_layout(base["type_id"])
        if base["kind"] == 17 and base["type_id"] in self.row_slices:
            return self.term(base["id"], scope), self.row_slices[base["type_id"]]["table"]
        if base["kind"] == 17 and base["symbol"] in self.views:
            self.record(base)
            slot, key, table, ty = self.views[base["symbol"]]
            require(base["type_id"] == ty and base["coerced_type"] == base["captures"] == -1,
                    "wrong array parameter")
            return f"G.Member{{{slot}n, {key}n}}", table
        if borrowed := self.array_name(base, scope):
            return f"G.Member{{{borrowed[0]}n, 0n}}", borrowed[1]
        return self.member(base, scope, indexed=True)

    def row_index(self, index, scope, scalar=False, store=False):
        op = self.record(index)
        tab, table = self.table(row(self.nodes, index["left"]), scope)
        require((table["row"] in (*SCALAR_ROWS, 6)) == scalar, "wrong table element shape")
        if table.get("mode") == "fixed":
            require(row(self.nodes, index["right"])["type_id"] == 5, "expected an i64 fixed-array index")
        require((table["row"] != 6 or store) and index["kind"] == 22 and op["text"] == "["
                and index["integer"] == 0 and index["first"] == index["third"] == index["aux"] == -1
                and index["type_id"] == table["row"]
                and index["coerced_type"] == index["captures"] == index["symbol"] == -1
                and row(self.nodes, index["right"])["type_id"] in (4, 5, 7), "invalid table index")
        return tab, table

    def row_key(self, index, scope):
        key = self.term(index["right"], scope)
        width = row(self.nodes, index["right"])["type_id"]
        if width != 5:
            key = f"G.Widen32{{{key}}}" if width == 4 else f"G.WidenUnsigned{{16n, 64n, {key}}}"
        return key

    def observe_column(self, access, table):
        decl = row(self.nodes, access["symbol"])
        require(access["type_id"] == decl["type_id"]
                and self.record(decl)["text"] == self.record(access)["text"], "invalid table column")
        return self.observe_field(decl, table)

    def observe_field(self, decl, table):
        ty = decl["type_id"]
        self.check_type(ty)
        require(decl["id"] in table["fields"] and ty in (1, 2, 3, 4, 5, 6, 7, 8, 9)
                and self.types[ty]["size"] == (1 if ty == 1 else TYPES[ty][3] // 8), "invalid table column")
        ordinal = table["fields"].index(decl["id"])
        info = {"ordinal": ordinal, "offset": decl["integer"], "type": ty,
                "name": self.record(decl)["text"]}
        if info not in table["columns"]:
            table["columns"].append(info)
            table["columns"].sort(key=lambda item: item["ordinal"])
        return ordinal

    @staticmethod
    def column_value(ty, cell):
        if ty == 1:
            return f"G.Binary{{S.Ne{{}}, {cell}, G.Integer{{0n}}}}"
        return f"G.WrapI{8 if ty == 2 else 16}{{{cell}}}" if ty in (2, 3) else cell

    def column(self, access, index, scope):
        tab, table = self.row_index(index, scope)
        ordinal = self.observe_column(access, table)
        key = self.row_key(index, scope)
        cell = f"G.Column{{{tab}, G.Pair{{{key}, G.Integer{{{ordinal}n}}}}}}"
        return self.column_value(access["type_id"], cell)

    def bind_row(self, fn, n, scope):
        # Both a copy and a const borrow observe the same immutable
        # row. Keep the check at the let, even if no field is read.
        typ = row(self.types, n["type_id"])
        value = row(self.nodes, n["right"])
        borrowed = typ["kind"] == 7
        update = fn["left"] < 0
        require((not update or borrowed or self.steps or {"lists", "writer"} & self.functions[fn["id"]].keys()) and value["type_id"] == typ["id"]
                and value["captures"] == value["coerced_type"] == -1, "invalid row binding")
        if borrowed:
            self.record(value)
            self.components[typ["id"]] = typ
            require((typ["flags"] == 4 or self.steps and typ["flags"] == 0) and typ["size"] == 4 and typ["storage"] == 0
                    and typ["tail"] == typ["length_storage"] == -1
                    and value["kind"] == 18 and value["integer"] == 49
                    and value["symbol"] == -1, "expected a const row borrow")
            index = row(self.nodes, value["left"])
            require(index["token"] == value["token"] and index["type_id"] == typ["element"],
                    "expected an implicit borrow of the indexed row")
        else:
            require(typ["kind"] == 8 and n["left"] == -1, "expected an inferred row copy")
            index = value
        tab, table = self.row_index(index, scope)
        key = self.row_key(index, scope)
        item = row(self.types, table["row"])
        name = self.record(row(self.nodes, item["declaration"]))["text"]
        info = {"name": ("const " if typ["flags"] == 4 else "") + f"{name}&" if borrowed else name}
        slot = self.bind(fn, n, 10, scope, info)
        self.local_rows[n["symbol"]] = (table, borrowed)
        if self.lives(fn, n):
            # Every use reads the row as it is by then, so the name holds the
            # checked index and no values.
            self.live_rows[n["symbol"]] = index
            return slot, self.checked_index(slot, tab, key)
        if update and borrowed and "position" not in self.functions[fn["id"]].get("writer", {}):
            self.borrowed_rows.setdefault(fn["id"], []).append(tab)
        if borrowed and fn["id"] in self.revising:
            # Check the borrow at its declaration. Retain the evaluated
            # index, not a row snapshot or an expression to evaluate again.
            self.live_rows[n["symbol"]] = tab
            return slot, self.checked_index(slot, tab, key)
        return slot, f"G.Index{{{tab}, {key}}}"

    @staticmethod
    def checked_index(slot, tab, key):
        saved = f"G.Name{{{slot}n}}"
        checked = f"G.Second{{G.Pair{{G.Index{{{tab}, {saved}}}, {saved}}}}}"
        return f"G.Let{{{slot}n, {key}, {checked}}}"

    def lives(self, fn, n):
        """Whether a borrowed row can change while the statement rule uses its name.

        That is so for every reference that the function could write through,
        and for the others if the function or one that it calls assigns to a
        row of this type.
        """
        typ = row(self.types, n["type_id"])
        if not self.steps or typ["kind"] != 7:
            return False
        if fn["id"] not in self.stored_rows:
            self.stored_rows[fn["id"]] = stored_records(self.nodes, self.symbols, self.types, fn["id"])
        if typ["flags"] != 0 and typ["element"] not in self.stored_rows[fn["id"]]:
            return False
        # Without its row, a name has no value in the model, and a proof would say nothing about what follows.
        require(typ["element"] not in dropped_records(self.nodes, self.symbols, self.types, self.tokens, fn["id"]),
                "a row is borrowed from a table that can lose it")
        return True

    def local_column(self, access, base, scope):
        indirect = base["kind"] == 18
        name = row(self.nodes, base["left"]) if indirect else base
        sym = name["symbol"]
        if name["kind"] != 17 or sym not in self.local_rows:
            return None
        table, borrowed = self.local_rows[sym]
        binding = self.bindings[sym]
        self.record(base)
        require(sym in scope and indirect == borrowed and base["type_id"] == table["row"]
                and (not indirect or base["integer"] == 23)
                and base["coerced_type"] == base["captures"] == -1
                and self.record(name)["text"] == binding["name"]
                and name["coerced_type"] == name["captures"] == -1
                and name["type_id"] == row(self.nodes, binding["node"])["type_id"],
                "inconsistent local row reference")
        ordinal = self.observe_column(access, table)
        if sym in self.live_rows:
            index = f"G.Pair{{G.Name{{{binding['slot']}n}}, G.Integer{{{ordinal}n}}}}"
            tab = self.live_rows[sym]
            if not isinstance(tab, str):
                tab, _ = self.row_index(tab, scope)
            return self.column_value(access["type_id"], f"G.Column{{{tab}, {index}}}")
        return self.column_value(access["type_id"], f"G.Member{{{binding['slot']}n, {ordinal}n}}")

    def parameter_default(self, ty, index):
        """Check the declaration before the compiler copies a typed argument."""
        def part(i):
            n = row(self.nodes, i)
            token = self.record(n)
            require(n["type_id"] in (-1, ty) and all(n[key] == -1 for key in
                    ("symbol", "coerced_type", "captures", "next", "right", "third", "first", "aux")),
                    "invalid default parameter expression")
            return n, token

        value, token = part(index)
        kind, x, text = value["kind"], value["integer"], token["text"]
        if kind == 18:
            magnitude, digits = part(value["left"])
            n = magnitude["integer"]
            require(ty == 5 and text == "-" and x == token["kind"] == 22
                    and magnitude["kind"] == 12 and magnitude["left"] == -1
                    and digits["kind"] == 2 and digits["text"] == str(n)
                    and 0 < n < 1 << 63 and n & (n - 1) == 0,
                    "expected an i64 negative power of two as a default")
            return
        require(value["left"] == -1, "unexpected operand on parameter default")
        if kind == 15:
            require(ty == 1 and (text, x, token["kind"]) in (("true", 1, 85), ("false", 0, 86)),
                    "wrong Boolean default")
        elif kind == 14:
            require(ty == 12 and token["kind"] == 4 and x == 0 and byte_literal(text),
                    "wrong byte-view default")
        else:
            require(2 <= ty <= 9 and kind == 12 and token["kind"] == 2 and text == str(x)
                    and 0 <= x <= 8191 and x < 1 << (TYPES[ty][3] - int(ty <= 5)),
                    "expected a supported literal default")

    def bind(self, fn, n, kind, scope, reference=None, mutable=False):
        t = self.record(n)
        sym = row(self.symbols, n["symbol"])
        ty = n["type_id"]
        if kind == 4 and n["right"] != -1:
            self.parameter_default(ty, n["right"])
        if reference is None:
            self.check_type(ty)
        # A bounded query may hold a second copy of its last statements, on
        # a path that never meets the first. Both bind the same slots.
        bound = self.bindings.get(sym["id"])
        # So does a procedure whose branches may return.
        again = (bound is not None and kind == 10 and (not mutable or self.steps) and sym["id"] not in scope
                 and (reference is None and "deep" in self.functions[fn["id"]]
                      or self.functions[fn["id"]].get("emission", {}).get("procedure")))
        require(n["kind"] == kind and bool(n["flags"] & 1) == mutable and n["coerced_type"] == -1
                and sym["node"] == n["id"] and sym["type_id"] == ty
                and sym["owner"] == fn["id"] and (bound is None or again),
                f"unsupported binding on line {t['line']}")
        scope.add(sym["id"])
        if again:
            return bound["slot"]
        slot = self.next_slot()
        self.bindings[sym["id"]] = {"slot": slot, "name": t["text"], "owner": fn["id"],
                                    "type": reference["name"] if reference else TYPES[ty][0],
                                    "node": n["id"]}
        return slot

    def frozen_receiver(self, fn, params, entry):
        """A read-only instance can retain the declaration's exclusive reference annotation."""
        annotation = row(self.nodes, params[0]["left"])
        if annotation["type_id"] == params[0]["type_id"]:
            return

        def bound(node, owner, flags):
            symbol = row(self.symbols, node["symbol"])
            return (symbol["node"] == node["id"] and symbol["owner"] == owner and symbol["flags"] == flags
                    and symbol["name_token"] == node["token"] and symbol["type_id"] == node["type_id"])

        origin = row(self.nodes, fn["origin"])
        signature = row(self.types, fn["type_id"])
        require(origin["kind"] == 3 and origin["origin"] == origin["third"] == origin["captures"] == -1
                and origin["token"] == fn["token"] and origin["flags"] == fn["flags"]
                and bound(origin, -1, 1) and bound(fn, -1, 1)
                and row(self.nodes, origin["right"])["token"] == row(self.nodes, fn["right"])["token"]
                and row(self.types, origin["type_id"]) == dict(signature, id=origin["type_id"],
                                                              declaration=origin["id"], first=origin["first"]),
                "wrong read-only specialization origin")
        form = list(chain(self.nodes, origin["first"]))
        require(len(form) == len(params)
                and all(a["kind"] == 4 and a["token"] == b["token"] and a["right"] == b["right"] == -1
                        and bound(a, origin["id"], 4) and bound(b, fn["id"], 4)
                        for a, b in zip(form, params))
                and [p["type_id"] for p in form[1:]] == entry["params"][1:],
                "wrong read-only specialization parameters")
        declared = row(self.types, form[0]["type_id"])
        receiver = row(self.types, params[0]["type_id"])
        require(declared["kind"] == 7 and declared["flags"] == declared["storage"] == 0
                and declared["size"] == self.pointer_bytes and receiver["flags"] == 4
                and receiver == dict(declared, id=receiver["id"], flags=4),
                "wrong read-only specialization receiver")
        old = row(self.nodes, form[0]["left"])
        name = row(self.nodes, annotation["left"])
        base = row(self.nodes, old["left"])
        record = row(self.nodes, entry["projected"]["declaration"])
        spelling = self.record(name)["text"] + "&"
        # The cloned annotation can omit its symbol. Its checked type must
        # still name exactly the record bound by the original annotation.
        require(old["kind"] == annotation["kind"] == 40 and old["flags"] == annotation["flags"] == 0
                and old["symbol"] == annotation["symbol"] == -1
                and old["type_id"] == annotation["type_id"] == declared["id"]
                and old["token"] == annotation["token"] and self.record(annotation)["text"] == "&"
                and base["kind"] == name["kind"] == 38 and base["flags"] == name["flags"] == 0
                and base["token"] == name["token"] and bound(record, -1, 16)
                and base["symbol"] == record["symbol"] and name["symbol"] in (-1, base["symbol"])
                and base["type_id"] == name["type_id"] == receiver["element"]
                and entry["projected"]["name"] == "const " + spelling,
                "wrong read-only specialization annotation")
        entry["frozen_receiver"] = spelling

    def scalar_template(self, fn, params, entry):
        """Recover an inferred scalar instantiation from its checked template."""
        origin = row(self.nodes, fn["origin"])
        if not origin["flags"] & 128:
            return
        self.record(origin)
        require(origin["kind"] == 3 and origin["token"] == fn["token"] and origin["origin"] == -1
                and origin["flags"] & (4 | 8 | 65536) == 0 and origin["third"] >= 0
                and row(self.nodes, origin["right"])["token"] == row(self.nodes, fn["right"])["token"],
                "wrong generic declaration")
        formals = {}
        for formal in chain(self.nodes, origin["third"]):
            name = self.record(formal)["text"]
            symbol = row(self.symbols, formal["symbol"])
            ty = row(self.types, formal["type_id"])
            require(formal["kind"] == 42 and name not in formals
                    and (symbol["owner"], symbol["node"], symbol["type_id"], symbol["flags"]) ==
                    (origin["id"], formal["id"], formal["type_id"], 16)
                    and ty["kind"] == 11 and ty["declaration"] == formal["id"], "invalid type parameter")
            formals[name] = formal
        inferred = {}

        def annotation(declared, actual, concrete, result=False):
            word = self.record(declared)["text"]
            self.record(actual)
            require(declared["token"] == actual["token"] and declared["kind"] == actual["kind"] == 38
                    and concrete == actual["type_id"] and concrete in TYPES and concrete != 12,
                    "invalid specialized scalar annotation")
            if word in formals:
                variable = formals[word]
                require(declared["symbol"] == variable["symbol"] and declared["type_id"] == variable["type_id"]
                        and (not result or word in inferred) and inferred.setdefault(word, concrete) == concrete,
                        "inconsistent scalar type argument")
            else:
                require(word == TYPES[concrete][0] and declared["type_id"] == concrete,
                        "specialized concrete type changed")

        form = list(chain(self.nodes, origin["first"]))
        require(len(form) == len(params), "wrong generic parameter count")
        for old, new in zip(form, params):
            self.record(old)
            require(old["kind"] == 4 and old["right"] == new["right"] == -1 and old["token"] == new["token"],
                    "wrong specialized parameter")
            annotation(row(self.nodes, old["left"]), row(self.nodes, new["left"]), new["type_id"])
        results = list(chain(self.nodes, origin["left"]))
        require(len(results) == len(entry["results"]), "wrong generic return count")
        for old, new in zip(results, chain(self.nodes, fn["left"])):
            annotation(old, new, new["type_id"], True)
        require(formals.keys() == inferred.keys(), "not all scalar type arguments are inferred")
        entry["type_args"] = [[key, inferred[key]] for key in formals]

    def slice_groups(self, fn, statements, params, scope):
        """Recognize the two bounded base-128 loops, including both cursor writes."""
        require(len(statements) == 4, "expected a slice writer with a final byte")
        decl, loop, final, advance = statements
        out, at, word = params
        ty = decl["type_id"]
        signed = ty == 5
        require(ty in (5, 9) and decl["flags"] == 257 and decl["left"] == decl["first"] == -1
                and all(v["right"] == -1 for v in params), "expected a mutable word and three arguments")
        self.bind(fn, decl, 10, scope, mutable=True)
        for t in (1, 5, 6, ty):
            self.check_type(t)

        def ref(v):
            return 17, v["type_id"], None, v["symbol"]

        def number(x, t=5):
            return 12, t, x, -1

        def op(code, kind, a, b=None):
            return 19 if b else 18, kind, code, -1, a, b

        def cast(t, value):
            return 45, t, 0, -1, value, (38, t, 0, -1)

        def assignment(code, left, right=None):
            return 36, 0, code, -1, left, right

        def check(n, expected):
            kind, t, code, sym, *children = expected
            token = self.record(n)
            require(n["kind"] == kind and n["type_id"] == t and n["symbol"] == sym
                    and n["coerced_type"] == n["captures"] == n["first"] == n["third"] == -1
                    and n["integer"] == (n["token"] if code is None else code),
                    "wrong operand, cursor or operation in slice writer")
            if kind == 12:
                require(token["kind"] == 2 and token["text"] == str(code), "wrong group literal")
            elif kind == 45:
                require(bool(n["flags"] & 512) == (t == 9) and token["text"] == "as",
                        "wrong group conversion")
            elif kind == 18 and code == 23:
                require(n["flags"] & (1 << 34) and n["token"] == row(self.nodes, n["left"])["token"],
                        "expected implicit offset dereference")
            elif kind == 36:
                require(token["text"] == {36: "=", 34: "++", 46: ">>="}[code], "wrong cursor update")
            for key, child in zip(("left", "right"), children or (None, None), strict=True):
                if child:
                    part = row(self.nodes, n[key])
                    require(part["next"] == -1, "unexpected sibling in byte expression")
                    check(part, child)
                else:
                    require(n[key] == -1, "unexpected byte operand")

        check(row(self.nodes, decl["right"]), ref(word) if signed else cast(9, ref(word)))
        r = ref(decl)
        guard = (op(53, 1, op(39, 1, r, op(22, 5, number(64))), op(42, 1, r, number(64)))
                 if signed else op(42, 1, r, number(128, 9)))
        block = row(self.nodes, loop["right"])
        self.record(loop)
        self.record(block)
        require(loop["kind"] == 28 and block["kind"] == 11 and loop["type_id"] == block["type_id"] == 0
                and loop["third"] == loop["first"] == block["next"] == loop["coerced_type"] == -1,
                "expected a guarded slice writer")
        check(row(self.nodes, loop["left"]), guard)
        store, inc, shift = chain(self.nodes, block["first"])
        place = 22, 6, 0, -1, ref(out), op(23, 5, ref(at))
        low = op(49, ty, r, number(127, ty))
        check(store, assignment(36, place, cast(6, op(50, ty, low, number(128, ty)))))
        check(inc, assignment(34, ref(at)))
        check(shift, assignment(46, r, number(7)))
        check(final, assignment(36, place, cast(6, low if signed else r)))
        check(advance, assignment(34, ref(at)))
        slots = ",".join(f"{self.bindings[p['symbol']]['slot']}n" for p in params)
        return f"G.SliceGroups{{{signed}{{}},{slots}}}"

    def output_constant(self, ref, token):
        sym = ref["symbol"]
        symbol = row(self.symbols, sym)
        decl = row(self.nodes, symbol["node"])
        name = self.record(decl)
        require(symbol["owner"] == -1 and symbol["flags"] == 2 and symbol["type_id"] == 12
                and decl["kind"] == 10 and decl["symbol"] == sym and decl["flags"] == 256
                and decl["token"] == symbol["name_token"] and name["text"] == token["text"]
                and ref["integer"] == ref["token"] and decl["type_id"] == 12
                and decl["coerced_type"] == decl["captures"] == decl["first"] == decl["third"] == -1,
                "expected an immutable module byte view")
        value = row(self.nodes, decl["right"])
        require(value["kind"] == 14 and value["type_id"] == 12 and all(value[k] == -1 for k in
                ("first", "next", "left", "right", "third", "coerced_type", "captures")),
                "expected a byte literal initializer")
        slot = self.constants.setdefault(sym, {"slot": len(self.constants), "name": name["text"],
                                               "declaration": decl["id"], "literal": value["id"]})
        self.output_globals[sym] = {"symbol": sym, **slot}
        return value, self.record(value)

    def output_trace(self, statements, scope):
        """Project one event per external write. Preserve payload and call order."""
        events = []
        tail = "G.Boolean{True{}}"
        for n in statements:
            token = self.record(n)
            require(n["kind"] == 20 and n["type_id"] == 0
                    and n["right"] == n["third"] == n["coerced_type"] == n["captures"] == -1,
                    "expected an output call")
            symbol = row(self.symbols, n["symbol"])
            ref = row(self.nodes, n["left"])
            fn = row(self.nodes, symbol["node"])
            self.record(ref)
            name = self.record(fn)
            require(symbol["flags"] & 1 and symbol["owner"] == -1 and symbol["name_token"] == fn["token"]
                    and ref["kind"] == 17 and ref["symbol"] == symbol["id"] == fn["symbol"]
                    and ref["token"] == n["token"] and token["text"] == name["text"]
                    and all(ref[k] == -1 for k in ("left", "right", "third", "first", "next", "coerced_type")),
                    "wrong output target")
            if not fn["flags"] & 8:
                require(n["next"] == -1, "expected output call in tail position")
                tail = self.call(n, scope, results=[], effect=True, output=True)
                break
            sig = row(self.types, fn["type_id"])
            param = row(self.nodes, fn["first"])
            self.record(param)
            require(fn["kind"] == 3 and fn["flags"] & (8 | 128 | 256 | 65536 | (1 << 54)) == 264
                    and fn["right"] == fn["third"] == fn["left"] == fn["captures"] == -1
                    and symbol["type_id"] == sig["id"] and sig["kind"] == 10 and sig["element"] == 0
                    and sig["declaration"] == fn["id"] and sig["first"] == param["id"]
                    and param["kind"] == 4 and param["type_id"] == 12 and param["next"] == param["right"] == -1,
                    "wrong external output signature")
            link = row(self.tokens, fn["integer"])
            streams = {'"gs_os_write_stdout"': "False", '"gs_os_write_stderr"': "True"}
            require(link["kind"] == 4 and link["text"] in streams and link["source"] == name["source"],
                    "unsupported output service")
            self.intrinsics[fn["id"]] = link
            a = row(self.nodes, n["first"])
            spelling = self.record(a)
            require(a["kind"] in (14, 17) and a["type_id"] == 12
                    and all(a[k] == -1 for k in ("left", "right", "third", "first", "next",
                                               "coerced_type", "captures")), "expected one byte view")
            self.check_type(12)
            if a["kind"] == 17 and a["symbol"] not in scope:
                a, spelling = self.output_constant(a, spelling)
            if a["kind"] == 14:
                require(a["symbol"] == -1 and a["integer"] == 0 and spelling["kind"] == 4,
                        "invalid output literal")
                data = output_bytes(spelling["text"])
                payload = "G.Literal{" + "".join(f"Con{{{b}n, " for b in data)
                payload += "Nil{}" + "}" * (len(data) + 1)
            else:
                require(a["symbol"] in scope and a["integer"] == a["token"], "expected a byte parameter")
                payload = self.term(a["id"], scope)
            events.append(f"G.Pair{{G.Pair{{G.Boolean{{{streams[link['text']]}{{}}}}, {payload}}}, ")
        return "G.Return{" + "".join(events) + tail + "}" * (len(events) + 1)

    def reporter(self, fn):
        """The function named in REPORTERS that this one reaches, if any.

        Its body is not read. A theorem about the caller ends at the call.
        """
        if fn["id"] in self.reporters:
            return self.reporters[fn["id"]]
        self.reporters[fn["id"]] = None
        todo, seen, found = [fn["right"]], set(), None
        while todo and found is None:
            for n in chain(self.nodes, todo.pop()):
                require(n["id"] not in seen, "cyclic node")
                seen.add(n["id"])
                todo += [n[k] for k in ("left", "right", "third", "first") if n[k] != -1]
                symbol = row(self.symbols, n["symbol"]) if n["kind"] == 20 and n["symbol"] != -1 else None
                if symbol and symbol["flags"] & 1 and symbol["node"] != -1:
                    callee = row(self.nodes, symbol["node"])
                    if callee["kind"] == 3 and not callee["flags"] & 8:
                        named = row(self.tokens, callee["token"])["text"] in REPORTERS
                        found = found or (callee if named else self.reporter(callee))
        self.reporters[fn["id"]] = found
        return found

    def local_text_name(self, ref, local):
        require(ref["kind"] == 17 and ref["symbol"] == local["symbol"] and ref["type_id"] == local["type_id"]
                and all(ref[k] == -1 for k in ("left", "right", "third", "first", "captures", "coerced_type"))
                and self.record(ref)["text"] == self.bindings[local["symbol"]]["name"], "expected the local text")

    def text_builtin(self, call, local, name):
        sym = row(self.symbols, call["symbol"])
        ref = row(self.nodes, call["left"])
        self.record(ref)
        require(call["kind"] == 20 and call["type_id"] == (5 if name == "len" else 0)
                and all(call[k] == -1 for k in ("right", "third", "captures", "coerced_type"))
                and ref["kind"] == 17 and ref["symbol"] == sym["id"] and ref["token"] == call["token"]
                and all(ref[k] == -1 for k in ("left", "right", "third", "first", "next", "coerced_type", "captures"))
                and sym["flags"] == 65 and sym["node"] == sym["owner"] == -1
                and self.record(call)["text"] == row(self.tokens, sym["name_token"])["text"] == name,
                f"expected local text {name}")
        args = list(chain(self.nodes, call["first"]))
        require(len(args) == (1 if name == "len" else 2), "wrong local text argument count")
        self.local_text_name(args[0], local)
        return args[-1]

    def text_report(self, fn, statements, scope, prefixes):
        """An empty text, appends of borrowed slices, then one report by value."""
        local, *writes, report = statements
        ty = row(self.types, local["type_id"])
        init = row(self.nodes, local["right"])
        label = row(self.nodes, local["left"])
        elem = row(self.nodes, label["left"])
        for n in (init, label, elem):
            self.record(n)
        require(ty["kind"] == 5 and ty["array_kind"] == 3 and ty["element"] == 6 and ty["count"] == -1
                and ty["storage"] == ty["flags"] == 0 and ty["size"] == 24
                and label["kind"] == 39 and label["integer"] == 3 and elem["kind"] == 38 and elem["type_id"] == 6
                and not local["flags"] & 8388608 and local["third"] == local["first"] == local["captures"] == -1
                and label["right"] == label["third"] == label["first"] == -1
                and init["kind"] == 24 and init["type_id"] == label["type_id"] == local["type_id"]
                and all(init[k] == -1 for k in ("first", "left", "right", "third", "coerced_type", "captures")),
                "expected an empty growing local text")
        self.components[ty["id"]] = ty
        self.check_type(6)
        # No appended expression can read or alias the unfinished message.
        slot = self.bind(fn, local, 10, set(scope), {"name": "u8[>..]"}, mutable=True)
        appends, seen = [], set()

        def apply(value, items):
            for write in items:
                require(write["id"] not in seen, "a repeated local text update")
                seen.add(write["id"])
                if write["kind"] == 27:
                    # Bind the prefix once. Only the selected branch appends.
                    test = row(self.nodes, write["left"])
                    require(self.record(write)["text"] == "if" and write["type_id"] == 0
                            and test["type_id"] == 1 and test["next"] == -1
                            and all(write[k] == -1 for k in ("symbol", "first", "coerced_type", "captures")),
                            "expected a local text guard")
                    self.text_guard = (scope, local)
                    guard = self.term(test["id"], scope)
                    self.text_guard = None
                    yes = arm(write["right"])
                    no = arm(write["third"]) if write["third"] != -1 else current
                    value = f"G.Let{{{slot}n, {value}, G.If{{{guard}, {yes}, {no}}}}}"
                else:
                    appends.append(write["id"])
                    value = f"G.Append{{{value}, G.Part{{{piece(write)}}}}}"
            return value

        def arm(i):
            block = row(self.nodes, i)
            self.record(block)
            require(block["kind"] == 11 and block["type_id"] == 0
                    and all(block[k] == -1 for k in ("left", "right", "third", "next", "coerced_type", "captures")),
                    "expected a block of local text updates")
            return apply(current, chain(self.nodes, block["first"]))

        def piece(write):
            arg = self.text_builtin(write, local, "append")
            require(arg["kind"] in (14, 17, 20, 23) and arg["coerced_type"] == arg["captures"] == -1
                    and byte_view(row(self.types, arg["type_id"])), "expected an appended byte slice")
            if arg["kind"] == 20:
                self.record(arg)
                # A helper declared u8[:] may return a frozen slice. This
                # expression only reads it, using the resolved call type.
                callee = row(self.nodes, row(self.symbols, arg["symbol"])["node"])
                result = row(self.nodes, callee["left"])
                before = row(self.types, result["type_id"])
                after = row(self.types, arg["type_id"])
                require(callee["kind"] == 3 and result["next"] == -1 and byte_view(before)
                        and (before["id"] == after["id"] or before["array_kind"] == after["array_kind"] == 5
                             and before["flags"] == 0 and after["flags"] == 4)
                        and row(self.types, callee["type_id"])["element"] == arg["type_id"],
                        "expected one byte slice from the appended call")
                piece = self.call(arg, scope, results=[result["type_id"]])
            else:
                piece = self.term(arg["id"], scope)
            return piece

        current = f"G.Name{{{slot}n}}"
        value = apply("G.EmptyBytes{}", writes)
        prefixes.append(f"G.Let{{{slot}n, {value},")
        entry = self.functions[fn["id"]]
        entry["local_text"] = {"node": local["id"], "slot": slot, "appends": appends}
        self.record(report)
        return self.reported(fn, report, [], [], scope, f"G.Return{{{NO_REPORT}}}", local)

    def report_body(self, fn, statements, results, scope, prefixes):
        """A read-only body in which an error report can only come last."""
        require(statements, "empty reporting body")
        last = statements[-1]
        value = row(self.nodes, last["first"]) if last["kind"] == 33 and last["first"] != -1 else None
        if value and value["type_id"] == 0:
            # The checker wraps a final void expression in a return.
            self.record(last)
            require(not results and last["symbol"] == fn["symbol"] and value["next"] == -1,
                    "expected a final void action")
            statements = [*statements[:-1], value]
        first = statements[0]
        if first["kind"] == 10 and row(self.types, first["type_id"])["array_kind"] == 3:
            require(not results and len(statements) >= 2 and not self.functions[fn["id"]]["index"],
                    "expected one local text in the reporting root")
            return self.text_report(fn, statements, scope, prefixes)
        return self.statements(fn, statements, results, scope, prefixes,
                               after=None if results else f"G.Return{{{NO_REPORT}}}")

    def reported(self, fn, call, rest, results, scope, after, local=None):
        """List the token and the message of an error. No read can follow."""
        require(call["kind"] == 20 and call["type_id"] == 0 and call["right"] == call["third"] == call["coerced_type"] == call["captures"] == -1,
                "expected an error report")
        symbol, ref = row(self.symbols, call["symbol"]), row(self.nodes, call["left"])
        callee = row(self.nodes, symbol["node"])
        entry = self.functions[fn["id"]]
        if callee["id"] != entry["report"]:
            require(local is None, "expected a direct report of the local text")
            trace = self.call(call, scope, results=[], effect=True, output=True)
            require(self.functions[callee["id"]].get("report") == entry["report"], "expected one kind of error report")
        else:
            self.record(ref)
            self.record(callee)
            sig = row(self.types, callee["type_id"])
            params, args = list(chain(self.nodes, callee["first"])), list(chain(self.nodes, call["first"]))
            for param in params:
                self.record(param)
            require(symbol["flags"] & 1 and symbol["owner"] == -1 and ref["kind"] == 17
                    and ref["symbol"] == symbol["id"] == callee["symbol"]
                    and callee["flags"] & (8 | 128 | 256 | 65536 | (1 << 54)) == 256
                    and callee["left"] == callee["third"] == callee["captures"] == -1
                    and sig["kind"] == 10 and sig["element"] == 0 and sig["declaration"] == callee["id"]
                    and sig["first"] == callee["first"]
                    and [p["type_id"] for p in params[:-1]] == [entry["projected"]["id"], 5]
                    and all(p["kind"] == 4 and p["right"] == -1 for p in params)
                    and len(params) == len(args) == 3 and args[1]["type_id"] in (4, 5)
                    and byte_view(row(self.types, params[2]["type_id"]))
                    and (local is not None or byte_view(row(self.types, args[2]["type_id"]))), "unsupported error reporter")
            require(self.ref_name(args[0], scope)[0] == entry["slots"][0], "expected a report to the same record")
            if local is not None:
                self.local_text_name(args[2], local)
                message = f"G.AsSlice{{G.Name{{{entry['local_text']['slot']}n}}}}"
            if local is not None and args[1]["kind"] == 20:
                self.text_builtin(args[1], local, "len")
                token = f"G.Length{{{message}}}"
            else:
                token = self.term(args[1]["id"], scope)
            if args[1]["type_id"] == 4:
                token = f"G.Widen32{{{token}}}"
            self.memory = True
            if local is None:
                message = self.term(args[2]["id"], scope)
            trace = f"G.Pair{{G.Pair{{{token}, {message}}}, {NO_REPORT}}}"
        if not rest:
            require(not results and after == f"G.Return{{{NO_REPORT}}}", "expected an error report at the end")
            return f"G.Return{{{trace}}}"
        self.record(rest[0])
        values = list(chain(self.nodes, rest[0]["first"]))
        require(len(rest) == 1 and rest[0]["kind"] == 33 and rest[0]["symbol"] == fn["symbol"]
                and rest[0]["next"] == -1 and [v["type_id"] for v in values] == results
                and all(v["kind"] in (12, 15, 17) for v in values), "expected a fixed result after an error report")
        return self.report_result(trace, values, results, scope)

    def report_result(self, trace, values, results, scope):
        require([v["type_id"] for v in values] == results, "wrong return types")
        parts = [self.term(v["id"], scope) for v in values]
        return f"G.Return{{{f'G.Pair{{{trace}, {parts[0]}}}' if parts else trace}}}"

    def status(self, fn, call, ret, scope):
        """Keep the complete callee trace next to the returned status code."""
        self.record(call)
        self.record(ret)
        value = row(self.nodes, ret["first"])
        require(call["type_id"] == 0 and call["right"] == call["third"] == -1
                and call["coerced_type"] == call["captures"] == -1 and ret["symbol"] == fn["symbol"]
                and ret["type_id"] == 0 and value["kind"] == 12 and value["type_id"] == 5
                and value["next"] == -1, "expected a final i64 status")
        trace = self.call(call, scope, results=[], effect=True, output=True)
        return "G.Return{G.Pair{" + trace + ", " + self.term(value["id"], scope) + "}}"

    def rebuilds(self, fn):
        """A void function of one record that ends in a loop which does not only push."""
        params, body = (list(chain(self.nodes, fn[k])) for k in ("first", "right"))
        last = list(chain(self.nodes, body[0]["first"]))[-1:] if len(body) == 1 and body[0]["kind"] == 11 else []
        # The checker wraps the last statement in a return.
        if last and last[0]["kind"] == 33:
            last = list(chain(self.nodes, last[0]["first"]))
        return (fn["left"] == -1 and len(params) == 1 and self.record_parameter(params[0]["type_id"])
                and bool(last) and last[0]["kind"] == 28 and not self.only_pushes(last[0]))

    def own_frame(self, fn, stream):
        """Number the slots of a rebuild from zero, as when it is the entry.

        Its only argument is the caller's record, which is evaluated before the
        frame binds anything, so the numbers may repeat. Everything that is
        recorded by slot belongs to one of the two frames.
        """
        kept = ("editable", "read_tables", "edits", "flag_columns", "pushes")
        saved = {k: getattr(self, k) for k in kept}
        for k, held in saved.items():
            setattr(self, k, type(held)())
        frame, self.frame = self.frame, len(self.bindings)
        entry = self.function(fn, stream=stream, framed=True)
        self.frame = frame
        for k, held in saved.items():
            setattr(self, k, held)
        return entry

    def function(self, fn, *, stream=False, group_writer=False, framed=False):
        key = fn["id"]
        if self.is_known(fn) and key not in self.functions:
            return self.known_function(fn, self.own_reading)
        if self.functions and key not in self.functions and not framed and self.rebuilds(fn):
            return self.own_frame(fn, stream)
        require(key not in self.active, "recursive call graph")
        for caller in self.active:
            self.reached[caller] |= {key} | self.reached.get(key, set())
            self.field_uses[caller] |= self.field_uses.get(key, set())
            self.callees[caller].append(key)
        if key in self.functions:
            for caller in self.active:
                self.callees[caller].extend(self.callees[key])
            return self.functions[key]
        self.active.append(key)
        # A callee is finished while its caller is still being read.
        before = self.idle_loops, self.inner_tables, len(self.free_rows)
        self.reached[key], self.field_uses[key] = set(), set()
        self.callees[key] = []
        token = self.record(fn)
        sig = row(self.types, fn["type_id"])
        sym = row(self.symbols, fn["symbol"])
        require(fn["kind"] == 3 and fn["flags"] & (8 | 128 | 256 | 65536 | (1 << 54)) == 256
                and fn["third"] == -1 and fn["captures"] == -1 and sym["owner"] == -1
                and sym["node"] == key and sig["kind"] == 10 and sig["declaration"] == key
                and sig["first"] == fn["first"], "unsupported function signature")
        results = []
        product = built = slice_result = None
        for n in chain(self.nodes, fn["left"]):
            self.record(n)
            ty = n["type_id"]
            if not results and row(self.types, ty)["kind"] == 8:
                if [f["type_id"] for f in chain(self.nodes, row(self.types, ty)["first"])] == [12, 5]:
                    product = self.products[ty] = self.cursor_value(ty)
                else:
                    require(not self.functions and n["next"] == -1, "expected one record result of the checked function")
                    built = self.built[ty] = self.built_record(ty)
            elif not results and mutable_bytes(row(self.types, ty)):
                require(byte_view(row(self.types, ty)) and n["next"] == -1, "expected one mutable slice")
                slice_result = ty
                self.memory = True
            elif not results and self.functions and row(self.types, ty)["kind"] == 7:
                self.row_results[key] = {"type": self.const_row(ty), "table": None}
                require(n["next"] == -1, "expected one row as a result")
            else:
                self.check_type(ty)
            results.append(ty)
        require(len(results) <= 2, "expected at most two results")
        if not results:
            require(sig["element"] == 0, "expected void signature")
        elif len(results) == 1:
            if slice_result and sig["element"] != slice_result:
                # The resolved function can freeze a declared u8[:] result
                # (e.g. a branch returns ""). We only observe the bytes.
                resolved = row(self.types, sig["element"])
                require(byte_view(resolved) and resolved["array_kind"] == 5 and resolved["flags"] == 4,
                        "invalid read-only slice result")
            else:
                require(sig["element"] == results[0], "result type mismatch")
        else:
            pair = row(self.types, sig["element"])
            require(pair["kind"] == 13 and pair["first"] == fn["left"]
                    and pair["count"] == 2, "result tuple mismatch")
        self.memory |= 12 in results
        params = list(chain(self.nodes, fn["first"]))
        scope = set()
        ref = writer = projected = None
        output = (not results and (not self.functions or stream) and [p["type_id"] for p in params] in ([], [5], [12])
                  and all(p["right"] == -1 for p in params))
        offset_ref = word_cell = None
        borrowed = [i for i, p in enumerate(params) if row(self.types, p["type_id"])["kind"] == 7]
        if not self.steps and results and len(borrowed) == 1 and row(self.types, params[borrowed[0]]["type_id"])["element"] == 5:
            # One exclusive scalar cell beside ordinary values and byte views.
            # Its address is distinct from every input and from the results.
            word_cell = [borrowed[0], params[borrowed[0]]["type_id"]]
            cell = row(self.types, word_cell[1])
            require(cell["size"] == 4 and cell["flags"] == cell["storage"] == 0
                    and params[word_cell[0]]["right"] == -1, "expected an exclusive i64 cursor")
            self.components[word_cell[1]] = cell
            self.memory = True
            self.signed_ranges.add(fn["id"])
        elif (not results and (not self.functions or group_writer) and len(params) == 3 and params[2]["type_id"] == 5
                and mutable_bytes(row(self.types, params[0]["type_id"]))):
            offset_ref = params[1]["type_id"]
            cell = row(self.types, offset_ref)
            require(cell["kind"] == 7 and cell["element"] == 5 and cell["size"] == 4
                    and cell["flags"] == cell["storage"] == 0, "expected exclusive i64 offset")
            self.components[offset_ref] = cell
        elif (not results and not output and any(self.record_parameter(p["type_id"]) for p in params)
              and (outputs := [i for i, p in enumerate(params) if self.output_buffer(p["type_id"])])):
            # The function reads its records and appends to one buffer.
            require(len(outputs) == 1, "expected one output buffer")
            projected = self.record_reference(next(p for p in params if self.record_parameter(p["type_id"]))["type_id"])
            ty = row(self.types, params[outputs[0]]["type_id"])
            self.components[ty["id"]] = ty
            self.components[ty["element"]] = row(self.types, ty["element"])
            self.check_type(6)
            self.memory = True
            writer = {"name": "u8[>..]&", "id": ty["id"], "element": ty["element"], "position": outputs[0]}
        elif not results and not output:
            require(params, "expected an exclusive reference for a void function")
            leader = params[0] if row(self.types, params[0]["type_id"])["kind"] == 7 else next(
                (p for p in params if self.record_parameter(p["type_id"])), params[0])
            ty = row(self.types, leader["type_id"])
            require(ty["kind"] == 7, "expected a leading reference")
            buf = row(self.types, ty["element"])
            if buf["kind"] == 8 and (growth := self.growth_field(fn, ty, buf)):
                require(leader is params[0], "expected leading array owner")
                writer, buf, elem = growth
                self.memory = True
            elif buf["kind"] == 8:
                projected = self.record_reference(ty["id"])
            else:
                require(ty["flags"] == 0, "expected a leading exclusive reference")
                require(buf["kind"] == 5 and buf["array_kind"] == 3
                        and buf["flags"] == buf["storage"] == 0 and buf["count"] == -1,
                        "expected an ordinary dynamic buffer")
                elem = row(self.types, buf["element"])
                if elem["id"] != 6 and not self.only_grows(fn):
                    # Its rows are edited like those of a table in a record.
                    projected = self.record_reference(ty["id"])
                elif elem["kind"] == 8:
                    decl = row(self.nodes, elem["declaration"])
                    writer = {"name": self.record(decl)["text"] + "[>..]&", "id": ty["id"], "element": buf["id"],
                              "record": elem["id"]}
                else:
                    require(elem["id"] in (4, 5, 6), "unsupported dynamic array element")
                    self.check_type(elem["id"])
                    writer = {"name": TYPES[elem["id"]][0] + "[>..]&", "id": ty["id"], "element": buf["id"]}
                self.memory = True
        elif not word_cell and params and row(self.types, params[0]["type_id"])["kind"] == 7:
            ty = row(self.types, params[0]["type_id"])
            table = row(self.types, ty["element"])
            if (ty["flags"] == 0 and table["kind"] == 8 and
                    not row(self.nodes, table["declaration"])["flags"] & (1 << 43) and
                    [f["type_id"] for f in chain(self.nodes, table["first"])] == [12, 5]):
                ref = self.reference(ty["id"])
            else:
                projected = self.record_reference(ty["id"])
        elif not word_cell and (found := [p for p in params if self.record_parameter(p["type_id"])
                                          or (results or self.steps) and self.value_parameter(p["type_id"])]):
            projected = self.record_reference(found[0]["type_id"])
        leading = projected if projected and writer else ref or writer or projected
        references = [leading] if leading else []
        positions = [0] if leading else []
        cells, same = False, None
        if projected:
            positions = [next(i for i, p in enumerate(params) if p["type_id"] == projected["id"])]
            same = self.same_table(fn) if self.steps else None
            if same is not None and same[1] == positions[0] < same[0] and params[same[0]]["right"] == -1:
                field = row(self.nodes, same[2])
                require(field["type_id"] == params[same[0]]["type_id"] and field["id"] in projected["fields"],
                        "expected a table of the same record")
                self.same[params[same[0]]["symbol"]] = params[same[1]]["symbol"], field
            else:
                same = None
            for i, param in enumerate(params[positions[0] + 1:], positions[0] + 1):
                ty = row(self.types, param["type_id"])
                if same and i == same[0]:
                    continue
                # References to other types are only known beside a leading record.
                value = (bool(results) and self.value_parameter(ty["id"]) and not self.pushed(fn, param)
                         or self.steps and self.value_parameter(ty["id"]))
                if not value and (ty["kind"] != 7 or positions[-1] != i - 1 and not self.record_parameter(ty["id"])):
                    continue
                if writer and i == writer["position"]:
                    continue
                if (not results and not self.functions and len(references) == 1 and ty["element"] == 5
                        and [p["type_id"] for p in params[1:]] == [ty["id"], ty["id"], 5]):
                    require(ty["flags"] == ty["storage"] == 0 and ty["size"] == 4, "expected exclusive i64 cells")
                    self.components[ty["id"]] = ty
                    cells = True
                    break
                references.append(self.record_reference(ty["id"]))
                positions.append(i)
            if len(references) > 1:
                projected = {**projected, "others": references[1:]}
        slots = []
        slice_id = frozen_slice_id = None
        argument = None
        integer_slices, row_slices = {}, {}
        for i, p in enumerate(params):
            desc = references[positions.index(i)] if i in positions else None
            if writer and projected and i == writer["position"]:
                desc = writer
            if cells and i in (1, 2):
                desc = {"name": "i64&"}
            if p["symbol"] in self.same:
                desc = {"name": self.array_label(p["type_id"])}
            if (i == 1 and i not in positions and len(params) == 2 and projected and len(references) == 1
                    and not self.functions and results == [5] and row(self.types, p["type_id"])["kind"] == 8):
                record = row(self.types, p["type_id"])
                decl = row(self.nodes, record["declaration"])
                require(p["right"] == -1, "unexpected default record argument")
                argument = desc = {"id": record["id"], "name": self.record(decl)["text"]}
            if offset_ref and i == 1 or word_cell and i == word_cell[0]:
                desc = {"name": "i64&"}
            elif writer and desc is None and p["type_id"] not in TYPES:
                t = row(self.types, p["type_id"])
                if mutable_bytes(t):
                    require(writer.setdefault("slice_id", t["id"]) == t["id"], "mixed slice representations")
                    desc = {"name": "u8[:]"}
                elif ((self.functions or self.specialization and fn["origin"] >= 0)
                      and byte_view(t) and t["array_kind"] == 5 and t["flags"] == 4):
                    # A read-only specialization of u8[:], for example
                    # for the bytes of a local.
                    require(frozen_slice_id in (None, t["id"]), "mixed read-only slice representations")
                    frozen_slice_id = t["id"]
                    desc = {"name": "u8[:]"}
            elif not (ref or writer) and i not in positions and p["type_id"] not in TYPES:
                t = row(self.types, p["type_id"])
                if integer_slice(t) or slice_loan(t):
                    self.table_layout(t["id"])
                    self.memory = True
                    integer_slices[t["id"]] = t["element"]
                    desc = {"name": ("const " if t["flags"] else "") + TYPES[t["element"]][0] + "[:]"}
                elif t["kind"] == 6 and text_slice(t, row(self.types, t["element"])):
                    require(not self.functions and len(params) == 2 and i == 0 and positions == [1]
                            and read_only(projected) and results == [12],
                            "expected a byte slice table and a shared record returning a view")
                    self.check_type(6)
                    self.components[t["id"]] = t
                    self.components[t["element"]] = row(self.types, t["element"])
                    self.components[6] = row(self.types, 6)
                    self.text_slices[t["id"]] = t["element"]
                    self.memory = True
                    desc = {"name": "u8[:][:]"}
                elif row_slice(t, self.types):
                    desc = row_slices[t["id"]] = self.row_slice(t)
                elif mutable_bytes(t):
                    require(slice_id in (None, t["id"]), "mixed slice representations")
                    slice_id = t["id"]
                    desc = {"name": "u8[:]"}
                    self.memory = True
                elif ((self.functions or self.specialization and fn["origin"] >= 0)
                      and byte_view(t) and t["array_kind"] == 5 and t["flags"] == 4):
                    # An inferred read-only specialization of u8[:]. The
                    # raw declaration is checked again by syntax.py.
                    require(frozen_slice_id in (None, t["id"]), "mixed read-only slice representations")
                    frozen_slice_id = t["id"]
                    desc = {"name": "u8[:]"}
                    self.memory = True
            slots.append(self.bind(fn, p, 4, scope, desc))
        entry = {"root": key, "function": token["text"], "source": token["source"],
                 "index": len(self.functions), "params": [p["type_id"] for p in params],
                 "slots": slots, "results": results, "reference": ref}
        if key in self.named:
            entry["names"] = self.named[key]
        if (fn["origin"] >= 0 and (entry["index"] or self.specialization) and
                all(t in TYPES and t != 12 for t in entry["params"] + results)):
            self.scalar_template(fn, params, entry)
        if word_cell:
            entry["word_cell"] = word_cell
        if integer_slices:
            entry["integer_slices"] = [[k, v] for k, v in integer_slices.items()]
            if any(slice_loan(row(self.types, k)) for k in integer_slices):
                require(not entry["index"] and len(params) >= 2 and len(references) == 1
                        and row(self.types, references[0]["id"])["flags"] == 0
                        and references[0]["id"] == params[0]["type_id"] and not results
                        and slice_loan(row(self.types, params[1]["type_id"]))
                        and all(p["type_id"] == 5 for p in params[2:]),
                        "expected an exclusive leading record and a single mutable word slice")
                entry["slice_write"] = 1
        if not self.functions and self.text_slices:
            entry["text_slices"] = [list(pair) for pair in self.text_slices.items()]
        if row_slices:
            entry["row_slices"] = list(row_slices.values())
        if slice_id is not None:
            entry["slice_id"] = slice_id
        if frozen_slice_id is not None:
            entry["frozen_slice_id"] = frozen_slice_id
        if writer:
            entry["writer"] = writer
        if product:
            entry["product"] = product
        if built:
            entry["built"] = built
        if slice_result is not None:
            entry["slice_result"] = slice_result
        if key in self.row_results:
            item = row(self.types, row(self.types, results[0])["element"])
            entry["row_result"] = [results[0], f"const {self.record(row(self.nodes, item['declaration']))['text']}&"]
        if projected:
            entry["projected"] = projected
            if same:
                entry["same"] = [same[0], projected["fields"].index(same[2]), self.array_label(params[same[0]]["type_id"])]
            # For a non-inline cursor walk, check the loop shape after reading its body.
            if ((entry["index"] or self.specialization) and not self.steps and fn["origin"] >= 0
                    and fn["flags"] & (4 | 1 << 21) == 1 << 21
                    and positions == [0] and projected["name"].startswith("const ") and not projected.get("variables")
                    and len(results) == 1 and all(t in TYPES and t != 12 for t in entry["params"][1:] + results)):
                self.frozen_receiver(fn, params, entry)
        if argument:
            entry["row_argument"] = argument
        self.functions[key] = entry
        block = row(self.nodes, fn["right"])
        self.record(block)
        require(block["kind"] == 11, "expected function body")
        statements = list(chain(self.nodes, block["first"]))
        # In a signed range, computing an end position is not a
        # byte read. A guard may reject it before any load is due.
        if self.ranged(statements):
            self.signed_ranges.add(fn["id"])
        prefixes = []
        if self.steps and (not entry["index"] or self.emitting and self.emitting[-1] == key) and not writer:
            changed = {positions[0] if at in entry.get("same", [])[:1] else at for at in self.written_parameters(fn)}
            require(projected and not (offset_ref or word_cell or cells or product or slice_result is not None)
                    and changed and changed <= set(positions), "expected one written record")
            tree = self.procedure(fn, statements, scope, entry, sorted(map(positions.index, changed)) if len(references) > 1 else [])
        elif offset_ref:
            entry["offset_ref"] = offset_ref
            tree = self.slice_groups(fn, statements, params, scope)
        elif output:
            entry["output"] = True
            self.memory |= bool(statements or 12 in entry["params"])
            tree = self.output_trace(statements, scope)
        elif results and self.has_general_loop(fn) and not (projected and not entry["index"] and self.written_parameters(fn)):
            tree = self.loop_function(fn, statements, results, scope)
        elif (not entry["index"] and not params and results == [5]
              and [n["kind"] for n in statements] == [20, 33] and statements[0]["type_id"] == 0):
            entry["output"] = True
            tree = self.status(fn, *statements, scope)
        elif writer and projected:
            tree = self.writer_body(fn, statements, scope, slots[writer["position"]], writer)
            require(not any(k in writer for k in ("loop_bound", "scratch_blocks", "scratch_loops")),
                    "unsupported loop or scratch array beside a record")
            if not entry["index"] and any("scratch_blocks" in f.get("writer", {}) for f in self.functions.values()):
                # The scratch array of a callee is a frame above the caller's.
                writer["frames"] = True
        elif (projected and not results and not entry["index"] and len(references) == 1
                and entry["params"][1:] == [5, 5]
                and [v["kind"] for v in statements] == [27, 10, 10, 27, 10, 10, 28, 36]):
            require(row(self.types, projected["id"])["flags"] == 0
                    and all(p["right"] == -1 for p in params), "expected an exclusive link table")
            entry["link"] = "chain"
            entry["traversal"] = True
            tree = self.chain_body(fn, statements, scope, entry)
        elif (not entry["index"] and not results and len(references) == 2 and positions == [0, 1]
              and all(self.exclusive_array(r["id"]) for r in references)):
            tree = self.update_pair(fn, entry, params, scope)
        elif cells or (projected and not results and not entry["index"] and len(params) == 3
                     and len(references) == 2 and params[-1]["type_id"] == 5
                     and [v["kind"] for v in statements] == [10, 20, 27, 36, 36]):
            require(all(row(self.types, r["id"])["flags"] == 0 for r in references)
                    and all(p["right"] == -1 for p in params), "expected exclusive link inputs")
            entry["link"] = "cells" if cells else "list"
            tree = self.link_body(fn, statements, scope, entry, cells)
        elif projected and (reporter := self.reporter(fn)) is not None:
            require(len(references) == 1 and leading_records(entry) and results in ([], [5])
                    and all(p["right"] == -1 or (not entry["index"] and p is params[-1] and p["type_id"] == 12
                        and statements and statements[0]["kind"] == 10 and row(self.types, statements[0]["type_id"])["array_kind"] == 3)
                            for p in params), "expected one leading record beside an error report")
            entry["report"] = reporter["id"]
            tree = self.report_body(fn, statements, results, scope, prefixes)
        # Longer top-level sequences use the ordinary procedure plan below.
        # It keeps the same captured tree but proves each call separately.
        # The six-call node-address proof still uses the direct sequence.
        elif (projected and (not entry["index"] or self.emitting and self.emitting[-1] == key)
                and (entry["index"] or len(statements) <= 6)
                and self.is_emission_sequence(statements)):
            require(len(references) == 1 and row(self.types, projected["id"])["flags"] == 0,
                    "expected an exclusive leading record")
            tree = self.emission_sequence(fn, statements, scope, entry)
        elif projected and self.emitting and self.emitting[-1] == key and self.is_record_writer(statements):
            tree = self.record_writer(fn, statements, scope, entry)
        elif (projected and not results and not entry["index"] and len(references) == 1
              and row(self.types, projected["id"])["flags"] == 0
              and not self.is_record_writer(statements) and self.is_field_writer(statements) and self.only_bytes(statements)
              or projected and key in self.appending):
            tree = self.field_writer(fn, statements, scope, entry)
        elif (projected and results == [5] and len(references) == 1
              and row(self.types, projected["id"])["flags"] == 0 and self.counted(fn, statements) is not None
              and not (self.emitting and self.emitting[-1] == key)):
            tree = self.field_counter(fn, statements, scope, entry)
        elif (projected and results == [5] and not entry["index"] and len(references) == 2 and positions == [0, 1]
              and all(row(self.types, r["id"])["flags"] == 0 for r in references) and self.counter_choice(fn, statements)):
            tree = self.queried_counter(fn, statements, scope, entry)
        elif (projected and (not entry["index"] or self.emitting and self.emitting[-1] == key)
                and (len(references) == 1 and row(self.types, projected["id"])["flags"] == 0
                     or len(references) > 1 and len(changed := self.written_parameters(fn)) == 1
                     and changed <= set(positions))
                and not self.is_record_writer(statements) and self.is_procedure(fn, statements)):
            tree = self.procedure(fn, statements, scope, entry, [positions.index(*changed)] if len(references) > 1 else [])
        elif projected and not entry["index"] and self.is_record_writer(statements):
            require(len(references) == 1 and row(self.types, projected["id"])["flags"] == 0,
                    "expected an exclusive leading record")
            tree = self.record_writer(fn, statements, scope, entry)
        elif projected and not results and self.is_guarded_push(statements):
            require(len(references) == 1 and row(self.types, projected["id"])["flags"] == 0,
                    "expected an exclusive leading record")
            entry["guarded_push"] = True
            tree = self.guarded_push(fn, statements[0], scope, entry)
        elif (projected and not results and not entry["index"] and len(references) == 1
              and (plan := self.is_row_slot(statements, params[0]))):
            tree = self.row_slot(fn, statements, plan, scope, entry)
        elif "slice_write" in entry:
            # Give the table its own slot, including on an arm with no
            # store. A later read sees the exact table that arm returned.
            owned = entry["slots"][:2]
            self.editable.update(owned)
            result = f"G.Pair{{G.Name{{{owned[0]}n}}, G.Name{{{owned[1]}n}}}}"
            tree = self.store_actions(fn, statements, scope, set(owned), result, result)
            require(len(self.functions) == 1 and not self.guard_reads
                    and self.edits.get(owned[1]) == {"slice"} and self.edits.get(owned[0]) == {None},
                    "expected updates to a plain record and its companion slice")
        elif projected and not results and (self.mixed_writes(fn, statements, references) or
                                            len(self.edit_owners(fn, statements, references, record_slots(entry))) > 1):
            stores = [0] if len(references) == 1 else self.edit_owners(fn, statements, references, record_slots(entry))
            require(not entry["index"], "nested update of several records")
            entry["stores"] = stores
            tree = self.store_body(fn, statements, scope, entry, references)
            require(not self.guard_reads, "table read by a guard outside a slot write")
        elif projected and (not results or self.has_general_loop(fn)):
            require(statements, "empty record body")
            writable = [i for i, r in enumerate(references) if row(self.types, r["id"])["flags"] == 0]
            require(writable, "expected one writable record")
            require(len(results) <= 1, "several results beside a written record")
            if len(writable) > 1 or results:
                entry["receiver"] = self.edit_owner(fn, statements, writable, record_slots(entry)) if len(writable) > 1 else writable[0]
            output = record_slots(entry)[record_output(entry)]
            if references[record_output(entry)]["declaration"] == -1:
                require(not entry["index"] and len({r["id"] for r in references}) == len(references),
                        "expected distinct types of records beside an array")
                entry["collected"] = []
                self.editable.add(output)
            # A loop beside a byte slice reads that slice. Without one it walks linked rows.
            general = self.has_general_loop(fn)
            looping = not general and any(n["kind"] == 28 for n in self.actions(statements))
            blocks = looping and 12 in entry["params"]
            if len(references) == 1:
                self.editable.add(output)
                if looping and not blocks and any(n["kind"] == 28 and not self.only_pushes(n) for n in self.actions(statements)):
                    entry["lists"] = []
            else:
                self.read_tables.update(slot for slot in record_slots(entry) if slot != output)
            if blocks:
                require(leading_records(entry), "expected a leading record for a block loop")
                self.separate = True
                tree = self.block_updates(fn, statements, scope, output)
            elif general:
                tree = self.loop_writer(fn, statements, scope, output)
            for n in [] if blocks or general else self.edit_prefix(fn, statements, scope, output, prefixes):
                if n["kind"] == 33:
                    self.record(n)
                    actions = list(chain(self.nodes, n["first"]))
                    require(n["next"] == -1 and n["symbol"] == fn["symbol"] and len(actions) == 1,
                            "expected a final record action")
                    n = actions[0]
                tree = self.edit_action(n, scope, output)
                if n["next"] != -1:
                    prefixes.append(f"G.Let{{{output}n, {tree},")
            observed = references[record_output(entry)]["observed"]
            if "collected" in entry:
                require(self.edits.get(output) == {0} and len(entry["collected"]) < 2, "expected pushes to one array")
                observed = []
            require("extension" in entry or not self.guard_reads, "table read by a guard outside a slot write")
            require("extension" in entry or "row_search" not in entry, "expected a slot write after the search")
            if "extension" in entry:
                require(self.edits[output] == {"extension"} and [f["type"] for f in observed if "table" not in f] == [5]
                        and len(observed) == 2 and len(references) == 1 and "revision" not in entry,
                        "expected only a slot write to one table and its count")
            elif any("table" in f for f in observed):
                edited = self.edits.get(output, set())
                tables = [f for f in observed if "table" in f]
                keys = edited - {None}
                if any(f["table"].get("grow") for f in tables):
                    # Every observed array is enlarged or assigned. No fixed
                    # table or scalar takes part.
                    for f in tables:
                        if f["ordinal"] in edited:
                            f["table"]["grow"] = True
                    grown = [f["ordinal"] for f in tables if f["table"].get("grow")]
                    # The caller of a helper owns the arrays left unchanged.
                    nested = entry["index"] and "lists" in self.functions[next(iter(self.functions))]
                    require(len(references) == 1 and output not in self.pushes and (edited <= set(grown) if nested else
                                                      not entry["index"] and edited == set(grown)
                                                      and len(grown) == len(observed)),
                            "expected updates to enlarged arrays only")
                    # A push keeps the existing rows, so a borrowed row stays valid.
                    changed = {f"G.Member{{{output}n, {f['ordinal']}n}}" for f in tables if f["table"].get("revise")}
                    require(not changed & set(self.borrowed_rows.get(key, [])), "a row is borrowed from a table that changes")
                    require(all(f["table"]["row"] == 4 or f["table"]["fields"] for f in tables), "unsupported array assignment")
                    entry["resized"] = sorted(edited)
                elif "extent" in entry:
                    # One table bounds the loops and never changes. Another is
                    # filled again with default rows, and a third gains rows.
                    cleared = [f["ordinal"] for f in tables if f["table"].get("refill")]
                    scalars = [f["ordinal"] for f in observed if "table" not in f]
                    extent, pushed = entry["extent"]["field"], self.pushes.get(output)
                    require(len(references) == 1 and len(cleared) == len(scalars) == 1
                            and {f["ordinal"] for f in tables} == {extent, cleared[0], pushed}
                            and len(tables) == 3 and edited == {None, cleared[0], pushed}
                            and all(f["table"]["mode"] == "dynamic" for f in tables),
                            "expected a rebuilt table, a table with new rows and a fixed table")
                    entry["rebuild"] = {"table": cleared[0], "rows": pushed, "count": scalars[0], "extent": extent}
                elif (entry["index"] and None not in edited and len(keys) > 1
                      and "extent" in self.functions[self.active[-2]]):
                    # The caller rebuilds these tables, so its own evidence
                    # covers every table that both functions use.
                    require(len(references) == 1 and not self.reached[key]
                            and all(f["table"]["mode"] == "dynamic" for f in tables if f["ordinal"] in keys),
                            "expected updates to separate dynamic tables only")
                    entry["rewrites"] = sorted(keys)
                elif ("loops" not in entry and output not in self.pushes and None not in edited and len(keys) > 1
                      and all(f["table"]["mode"] == "dynamic" for f in tables)):
                    # Rows of several fixed-length lists change in turn. Each
                    # field keeps its own rows, so no write can reach another.
                    require(len(references) == 1 and not entry["index"] and len(tables) == len(observed)
                            and keys == {f["ordinal"] for f in tables},
                            "expected updates to separate dynamic tables only")
                    require(len(self.functions) == 1, "updates to several tables cannot use a call")
                    entry["rewrites"] = sorted(keys)
                else:
                    if output in self.pushes:
                        # The arena row and the fixed slice are disjoint. Only the
                        # entry reserves storage, so a caller cannot nest this effect.
                        require(not entry["index"] and self.pushes[output] not in keys,
                                "expected a push to a separate table in the entry")
                        entry["edit_append"] = self.pushes[output]
                        tables = [f for f in tables if f["ordinal"] != self.pushes[output]]
                    require((len(references) == 1 or "loops" in entry) and (keys or None in edited),
                            "expected one exclusive fixed-length table")
                    require("walk" not in entry, "expected a list search beside updates to two tables")
                    inline = all(f["table"]["mode"] == "inline" for f in tables if "through" not in f)
                    # Exclusive tables behind references never share rows, so
                    # they can change together with the record's own fields.
                    mixed = (not inline and all(f["table"]["mode"] in ("inline", "dynamic") for f in tables)
                             and (None in edited or len(keys) != 1 or output in self.flag_columns))
                    scalar = any(f["table"]["row"] in TYPES for f in tables if f["ordinal"] in keys)
                    # A borrowed row is read once, at its binding. This matches
                    # the source only while no store can reach its table.
                    held = {f"G.Member{{{output}n, {f['ordinal']}n}}" for f in tables if f["ordinal"] not in keys}
                    borrowed = self.borrowed_rows.get(key, [])
                    require(set(borrowed) <= held, "a row is borrowed from a table that changes")
                    for f in tables:
                        # An element store does not know yet whether the array also grows.
                        if f["ordinal"] in keys and f["table"]["mode"] == "inline" and f["table"]["row"] in TYPES:
                            f["table"]["revise"] = True
                    if mixed and output not in self.pushes or inline and output not in self.pushes and ("loops" in entry or None in edited or len(keys) > 1 or scalar or borrowed
                                   or self.idle_loops or self.inner_tables or self.free_rows or output in self.flag_columns):
                        # Every store names its table by the header's offset, so
                        # several tables and scalar fields can change together.
                        entry["keyed"] = sorted(keys)
                        if self.idle_loops:
                            entry["idle_loops"] = self.idle_loops
                        if self.free_rows:
                            entry["pushes"] = sorted(self.free_rows)
                    else:
                        require(len(keys) == 1, "expected one exclusive fixed-length table")
                        entry["revision"], = keys
                    if "revision" in entry and (None in edited or any(f["table"]["mode"] == "mutable" for f in tables)):
                        require(len(tables) == 1 and tables[0]["table"]["mode"] == "mutable",
                                "scalar edits require a single writable record slice")
                    require(output not in self.pushes or tables[0]["table"]["mode"] == "mutable",
                            "expected a mutable slice beside the push")
        elif (projected and (results == [1] or results in ([4], [5], [9]) and self.plain_update(statements))
              and (owner := self.answer_owner(statements, [params[i] for i in positions])) is not None):
            require(row(self.types, references[owner]["id"])["flags"] == 0, "expected a writable record")
            entry["receiver"] = owner
            tree = self.answer(fn, statements, scope, record_slots(entry)[owner], None)
            require(all("table" not in f for f in references[owner]["observed"]),
                    "table access through a published record")
        elif (projected and results == [5] and not entry["index"] and len(references) == 1
              and row(self.types, projected["id"])["flags"] == 0 and self.places_rows(statements)):
            output = record_slots(entry)[0]
            entry["placed"] = {"literals": []}
            self.editable.add(output)
            tree = self.place(fn, statements, scope, set(), output, None)
            rows, edited = self.pushes.get(output), self.edits.get(output, set())
            arrays = sorted(edited - {None})
            tables = {f["ordinal"]: f["table"] for f in projected["observed"] if "table" in f}
            scalars = [f["ordinal"] for f in projected["observed"] if "table" not in f]
            require(rows is not None and rows not in edited and arrays and len(scalars) <= 1
                    and all(t["mode"] == "dynamic" and bool(t.get("grow")) == (k in arrays) for k, t in tables.items())
                    and tables[rows]["fields"], "expected index arrays beside one table with new rows")
            entry["placed"].update(rows=rows, arrays=arrays, scalars=scalars)
        elif writer and (buf["element"] != 6 or
                         (len(statements) == 1 and statements[0]["kind"] == 33 and statements[0]["first"] >= 0
                          and row(self.nodes, statements[0]["first"])["kind"] == 28)):
            require(len(self.functions) == 1 and buf["size"] == 24 and len(params) == 2
                    and params[1]["type_id"] == 5 and all(p["right"] == -1 for p in params),
                    "expected exclusive array and i64 target")
            writer["growth"] = elem["size"] if "record" in writer else TYPES[elem["id"]][3] // 8
            tree = self.growth_loop(fn, statements, params, slots, writer)
        elif writer:
            tree = self.writer_body(fn, statements, scope, slots[0], writer)
        elif (projected and [v["kind"] for v in statements] == [10, 20, 33]
              and row(self.tokens, statements[1]["token"])["text"] == "push"):
            tree = self.push_return(fn, statements, scope)
        else:
            require(not argument, "expected a direct by-value row push")
            require(statements and (statements[-1]["kind"] == 33 or
                    (statements[-1]["kind"] == 30 and projected and len(statements) >= 2
                     and statements[-2]["kind"] == 10 and statements[-2]["flags"] & 1)),
                    "missing final return")
            if (projected and len(references) == 1 and results in ([5], [1])
                    and row(self.types, projected["id"])["flags"] == 0
                    and self.returns_receiver(fn, statements)):
                # Early hits precede the first write, but must return the
                # original receiver through the same ABI as a cache miss.
                self.revising.add(key)
                if fn["flags"] & 16 and entry["params"] == [projected["id"], 5] and results == [5]:
                    if not any("frame" in self.functions.get(k, {}) for k in self.active) and self.indirect(fn, statements):
                        entry["frame"] = {"loops": [], "targets": []}
                if fn["flags"] & 16 and entry["params"] == [projected["id"], 5] and results == [1]:
                    if plan := self.descent_query(fn, statements):
                        entry["descent_query"] = plan
            if (projected and fn["flags"] & 16 and key not in self.revising
                    and entry["params"] == [projected["id"], 5] and results == [1]
                    and len(statements) >= 4 and statements[0]["kind"] == 10
                    and statements[-2]["kind"] == 28 and statements[-3]["kind"] == 27):
                entry["descent"] = {"loop": statements[-2]["id"], "targets": [],
                                    "row": statements[0]["symbol"]}
            elif (projected and fn["flags"] & 16 and key not in self.revising and results in ([1], [5])
                    and entry["params"] == [projected["id"], 5, 5] and (last := self.last_depth(params, statements)) is not None):
                entry["deep"] = {"last": last, "targets": []}
            elif (projected and fn["flags"] & 16 and key not in self.revising and results in ([1], [5])
                    and 1 < len(entry["params"]) < 6 and set(entry["params"][1:]) == {5} and "descent" not in entry
                    and (len(params) < 4 or self.depth_limit(statements[0], params[-1]) is None)
                    and (index := self.row_bound(params, statements)) is not None):
                tab, _ = self.row_index(index, scope)
                entry["deep"] = {"table": next(f["ordinal"] for f in projected["observed"]
                                               if tab == f"G.Member{{{entry['slots'][0]}n, {f['ordinal']}n}}"),
                                 "targets": []}
            elif (projected and fn["flags"] & 16 and key not in self.revising and len(references) == 1
                    and results == [1] and (index := self.marked_rows(entry["params"], params, statements)) is not None):
                tab, _ = self.row_index(index, scope)
                entry["deep"] = {"table": next(f["ordinal"] for f in projected["observed"]
                                               if tab == f"G.Member{{{entry['slots'][0]}n, {f['ordinal']}n}}"),
                                 "targets": [], "marks": True}
            elif (projected and fn["flags"] & 16 and key not in self.revising and len(references) == 1
                    and results == [1] and len(entry["params"]) > 2 and set(entry["params"][1:]) == {5}):
                limit = self.depth_limit(statements[0], params[-1])
                require(limit is not None, "expected a recursion depth cutoff")
                entry["nest"] = {"limit": limit, "calls": []}
            tree = self.statements(fn, statements, results, scope, prefixes)
        # The array ends with the function, so its bytes cannot be the answer.
        require("G.FloatBytes{" not in tree or all(ty in range(1, 12) for ty in results),
                "expected no view as the result beside the bytes of a local")
        found = (self.idle_loops, self.inner_tables, len(self.free_rows)) != before
        require(self.idle_loops == before[0] or key == next(iter(self.functions)) and "idle_loops" in entry,
                "a growth loop needs the entry condition of the checked function")
        stepped = "steps" in entry.get("emission", {})
        found = found and not (self.inner_reads and results)
        require(not (self.flag_columns & set(slots) or found) or "keyed" in entry or stepped,
                "expected fixed-length embedded tables")
        # A row of a record that this update only reads stays as it is.
        read = tuple(f"G.Member{{{s}n, " for s in self.read_tables)
        require("keyed" in entry or "resized" in entry or stepped
                or all(tab.startswith(read) for tab in self.borrowed_rows.get(key, [])),
                "expected fixed-length embedded tables")
        # A record passed by value may be the caller's own row. Without a
        # write, a copy and the original can't be told apart.
        require(not any(map(by_value, projected_records(entry))) or stepped or results and not self.revising
                and only_reads(self.functions.values()), "expected no writes beside a record passed by value")
        require(not built or not self.revising and only_reads(self.functions.values()),
                "expected no writes beside a returned record")
        # A joined caller resolves the callee's writable argument by
        # position. Older profiles still find it in the first slot.
        joined_call = entry["index"] and stepped and joined_records(self.functions[next(iter(self.functions))])
        require(leading_records(entry) or key not in self.revising and not any(
            k in entry and not (k == "emission" and ("written" in entry[k] or joined_call))
            for k in ("revision", "resized", "extension", "guarded_push", "append_field", "descent",
                      "descent_query", "tail_query", "fold", "nest", "link", "emission", "row_argument")),
                "expected a leading record for a table update")
        if key in self.revising and "rebuild" in entry:
            # Only the call to the rebuild changes the record.
            require("revision" not in entry and "append_field" not in entry and len(references) == 1
                    and results == [5] and not self.edits.get(entry["slots"][0]), "expected no other update beside a rebuild")
        elif key in self.revising or "revision" in entry:
            # Observations are shared across reborrows. Only an assignment
            # or a checked call determines which field the function writes.
            changed = [f["ordinal"] for f in projected["observed"] if f.get("table", {}).get("revise")]
            if any(f.get("table", {}).get("mode") == "mutable" for f in projected["observed"]):
                require(not results and sum("table" in f for f in projected["observed"]) == 1 + ("edit_append" in entry),
                        "expected a single mutable record slice and a void result")
            require(changed == [entry.get("revision")] and "append_field" not in entry
                    and [f["ordinal"] for f in projected["observed"] if f.get("table", {}).get("append")]
                    == [entry[k] for k in ("edit_append",) if k in entry],
                    "expected one revised receiver table")
        if "extent" in entry:
            require("rebuild" in entry, "record loops outside a table rebuild")
            prefixes.insert(0, f"G.Let{{{entry['extent']['slot']}n, G.Name{{{slots[0]}n}},")
        for prefix in reversed(prefixes):
            tree = f"{prefix}\n    {tree}}}"
        # Count call sites, including repeated calls to the same constructor.
        # Keep the original one-row evidence stable for archived receipts.
        if self.append_counts.get(key, 0) > 1:
            entry["append_count"] = self.append_counts[key]
        label = "tree" if entry["index"] == 0 else f"body{entry['index']}"
        if "descent" in entry:
            plan = entry["descent"]
            require(len(plan["targets"]) == 2 and "keys" in plan and "links" in plan and "revision" not in entry
                    and plan["links"] != plan["keys"], "expected two recursive search edges")
            tree = (f"G.Ranked{{{entry['slots'][0]}n, {plan['keys']}n, "
                    f"{plan['links']}n, {tree}}}")
        if "descent_query" in entry:
            # Every level enters one row of the revised table. The nested
            # field loops keep the link table's own budget.
            plan = entry["descent_query"]
            if "walk" not in entry:
                # Without a nested loop, the child's link names the table.
                others = [f["ordinal"] for f in projected["observed"]
                          if "table" in f and f["ordinal"] != entry["revision"]]
                require(len(others) == 1, "expected one link table")
                entry["walk"] = [entry["slots"][0], others[0]]
            require("fold" not in entry and "descent" not in entry and tree.count("G.Recur{}") == 1
                    and entry.get("walk", [None])[0] == entry["slots"][0] and entry["walk"][1] != entry["revision"],
                    "expected one recursive edge between separate key and link tables")
            plan.update(keys=entry["revision"], links=entry["walk"][1])
            tree = f"G.Ranked{{{entry['slots'][0]}n, {plan['keys']}n, {plan['links']}n, {tree}}}"
        # A query that never calls itself needs no bound.
        if "deep" in entry and not entry["deep"]["targets"]:
            del entry["deep"]
        if "deep" in entry:
            targets = entry["deep"]["targets"]
            require(len(set(targets)) == len(targets) and "revision" not in entry and "fold" not in entry,
                    "expected recursive calls of a read-only query")
            if "table" in entry["deep"]:
                tree = f"G.LimitedRows{{{entry['slots'][0]}n, {entry['deep']['table']}n, {tree}}}"
            else:
                tree = f"G.Limited{{{entry['deep']['last']}n, {entry['slots'][2]}n, {tree}}}"
        if "nest" in entry:
            plan = entry["nest"]
            require(len(set(plan["calls"])) == len(plan["calls"]) > 0 and "revision" not in entry
                    and entry.get("walk", [None])[0] == entry["slots"][0],
                    "expected nested calls and a loop over one table")
            tree = f"G.Deep{{{entry['slots'][0]}n, {entry['walk'][1]}n, {plan['limit']}n, {tree}}}"
        if "tail_query" in entry:
            # The recursive call takes one row of the revised table. Each
            # query and the field search keep the link table's own budget.
            plan = entry["tail_query"]
            plan.update(keys=entry["revision"])
            tail_queries([entry, *(f for k, f in self.functions.items() if k in self.callees[key])])
            fold = f"fold{entry['index']}()"
            require(tree.count("G.Recur{}") == 1 and tree.count(fold) == 1 and plan["links"] != plan["keys"],
                    "expected one recursive query and one field search")
            self.definitions.append(f"def region{entry['index']}(fields: G.Expr) -> G.Expr:\n  "
                                    + tree.replace(fold, "fields"))
            tree = (f"G.RankedTree{{{entry['slots'][0]}n, {plan['keys']}n, "
                    f"{plan['links']}n, region{entry['index']}({fold})}}")
        if "frame" in entry:
            plan = entry["frame"]
            plan.update(keys=entry["revision"])
            frame_queries(list(self.functions.values()), reading=True)
            folds = {f"fold{entry['index']}{x}()": f"fields{x}" for x in "abcd"[:len(plan["loops"])]}
            region = tree
            for call, param in folds.items():
                require(tree.count(call) == 1, "expected exactly one occurrence of each field traversal")
                region = region.replace(call, param)
            params_ = ", ".join(f"{param}: G.Expr" for param in folds.values())
            self.definitions.append(f"def region{entry['index']}({params_}) -> G.Expr:\n  {region}")
            tree = (f"G.RankedTree{{{entry['slots'][0]}n, {plan['keys']}n, "
                    f"{plan['links']}n, region{entry['index']}({', '.join(folds)})}}")
        if "fold" in entry:
            require("links" in entry["fold"], "expected a recursive field loop")
            require(entry["fold"]["links"] != entry["revision"], "recursive fold cannot mutate its links")
            index = entry["index"]
            rank = "Ranked"
            folds = {f"fold{index}()": "fields"}
            below = [entry, *(f for k, f in self.functions.items() if k in self.callees[key])]
            if "depth" in entry["fold"]:
                nested_queries(list(self.functions.values()))
                rank = "DepthTree"
                folds = {"fold0a()": "fields", "fold0b()": "variants", "fold0c()": "items"}
            elif "branches" in entry["fold"]:
                rank = "RankedTree"
                self.aggregate_root(fn, statements, entry)
                nested_queries(below)
                folds = {f"fold{index}a()": "fields", f"fold{index}b()": "items", f"fold{index}c()": "variants"}
            elif "stop" in entry["fold"] and nested_queries(below):
                rank = "RankedTree"
            region = tree
            for call, param in folds.items():
                require(tree.count(call) == 1, "expected exactly one occurrence of each field traversal")
                region = region.replace(call, param)
            params = ", ".join(f"{param}: G.Expr" for param in folds.values())
            self.definitions.append(f"def region{index}({params}) -> G.Expr:\n  {region}")
            tree = (f"G.{rank}{{{entry['slots'][0]}n, {entry['revision']}n, "
                    f"{entry['fold']['links']}n, region{index}({', '.join(folds)})}}")
        self.definitions.append(f"def {label}() -> G.Expr:\n  G.Block{{{tree}}}")
        # Writers with no value argument can fold constants into direct
        # byte appends. Keep those on the ordinary execution path.
        if (writer and not projected and len(params) == 2 and len(self.active) == 1 and not writer.get("scratch_blocks")
                and any(f.get("writer", {}).get("scratch_blocks") for f in self.functions.values())):
            writer["scratch_call"] = True
        # A caller that hands its own buffer to a decimal writer sets those
        # calls aside, like a caller that owns the buffer in a record.
        if (writer and len(self.active) == 1 and "scratch_loops" not in writer and "loop_bound" not in writer
                and any(f is not entry and f.get("writer", {}).get("scratch_loops") for f in self.functions.values())):
            writer["deferred"] = True
        # A long body with no value argument passes literals to outlined
        # writers whose frames are live together. Short ones fold away.
        if writer and len(params) == 1 and len(self.active) == 1 and len(statements) > 16:
            writer["fixed"] = True
        if (projected and (entry["index"] or self.specialization) and not self.steps and fn["origin"] >= 0
                and fn["flags"] & (4 | 1 << 21) == 0 and positions == [0] and receiver_walk(entry)):
            self.frozen_receiver(fn, params, entry)
        self.active.pop()
        return entry

    @staticmethod
    def plain_statements(statements, *, guarded=False):
        """Only tests, returns, bindings that never change, and loops with a cursor of their own."""
        for i, n in enumerate(statements):
            if n["kind"] == 10 and n["flags"] & 1:
                j = i + 1
                if guarded and j < len(statements) and statements[j]["kind"] == 27:
                    j += 1
                if j >= len(statements) or statements[j]["kind"] != 28:
                    return False
            elif n["kind"] not in (10, 27, 28, 33):
                return False
        return True

    def row_bound(self, params, statements):
        """Find the row that a query binds, or reads its first local from, after any entry guards."""
        first = next((n for n in statements if n["kind"] != 27), None)
        if first is None or first["kind"] != 10 or first["right"] < 0:
            return None
        if not self.plain_statements(statements, guarded=len(params) == 3):
            return None
        index = row(self.nodes, first["right"])
        if index["kind"] == 18 and index["integer"] == 49 or index["kind"] == 21:
            index = row(self.nodes, index["left"])
        if index["kind"] != 22 or index["type_id"] in (4, 5, 8, 9):
            return None
        at = row(self.nodes, index["right"])
        return index if at["kind"] == 17 and at["symbol"] in {p["symbol"] for p in params[1:]} else None

    def skips(self, guard):
        """Whether a guard only moves on to the next row."""
        block = row(self.nodes, guard["right"]) if guard["kind"] == 27 and guard["third"] == -1 else None
        if block is None or block["kind"] != 11 or block["first"] == -1:
            return False
        jump = row(self.nodes, block["first"])
        return jump["kind"] == 35 and jump["next"] == -1

    def marked_rows(self, types, params, statements):
        """Find the row that a query marks in its last parameter before it calls itself.

        The query tries each row up to a count of its record. A row with its
        bit set in the last parameter is skipped, and a nested call sets the
        bit of the current row. So the rows bound the calls. This only sizes
        the expansion. A call past the bound faults, and the entry condition
        has to exclude that.
        """
        get = lambda i: row(self.nodes, i)
        if set(types[1:]) != {5} or len(types) > 6 or len(statements) < 2:
            return None
        *guards, loop, last = statements
        if any(n["kind"] != 27 for n in guards) or loop["kind"] != 29 or last["kind"] != 33 or get(loop["left"])["kind"] != 46:
            return None
        body = list(chain(self.nodes, get(loop["right"])["first"]))
        if len(body) < 3 or body[0]["kind"] != 10 or not self.skips(body[1]):
            return None
        test = get(body[1]["left"])
        if test["kind"] != 19 or row(self.tokens, test["token"])["text"] != "!=":
            return None
        both = get(test["left"])
        if both["kind"] != 19 or row(self.tokens, both["token"])["text"] != "&":
            return None
        seen, bit = get(both["left"]), get(both["right"])
        if not (seen["kind"] == bit["kind"] == 17 and seen["symbol"] == params[-1]["symbol"] and bit["symbol"] == body[0]["symbol"]):
            return None
        name, = chain(self.nodes, loop["first"])
        return self.cursor_index(body, name["symbol"])

    def last_depth(self, params, statements):
        """Read the last depth before a recursive query stops.

        A separate guard uses either `>=` or `>`. The last depth
        that can recurse is K-1 or K respectively. The proof must
        still establish that the resulting number of calls suffices.
        """
        if not self.plain_statements(statements, guarded=True):
            return None
        test = row(self.nodes, statements[0]["left"]) if statements[0]["kind"] == 27 else None
        if test is not None and len(statements) > 1 and statements[1]["kind"] == 27 and statements[1]["third"] == -1:
            guard = row(self.nodes, statements[1]["left"])
            if guard["kind"] == 19 and (guard["integer"], self.record(guard)["text"]) in ((42, ">="), (40, ">")):
                depth, stop = row(self.nodes, guard["left"]), row(self.nodes, guard["right"])
                last = stop["integer"] - (guard["integer"] == 42)
                if (depth["kind"] == 17 and depth["symbol"] == params[2]["symbol"]
                        and stop["kind"] == 12 and stop["type_id"] == 5 and 0 <= last < 254):
                    return last
        if any(n["kind"] == 28 for n in statements):
            return None
        if test is None or test["kind"] != 19 or test["integer"] != 53:
            return None
        over = row(self.nodes, test["right"])
        if over["kind"] != 19 or row(self.tokens, over["token"])["text"] != ">":
            return None
        depth, last = row(self.nodes, over["left"]), row(self.nodes, over["right"])
        if depth["kind"] != 17 or depth["symbol"] != params[2]["symbol"] or last["kind"] != 12:
            return None
        return last["integer"] if 0 <= last["integer"] < 254 else None

    def byte_bits(self, value, scope):
        """The bits of a signed byte, which a row holds."""
        require(value["kind"] in (17, 21), "expected a signed byte from a local or a column")
        cell = self.term(value["id"], scope)
        return cell[len("G.WrapI8{"):-1] if cell.startswith("G.WrapI8{") else f"G.Unsigned{{{cell}}}"

    def push_cell(self, part, field, scope, unsigned=False):
        """Check the expanded initializer against its column and literal default."""
        ty = field["type_id"]
        self.check_type(ty)
        label = self.record(part)
        size = 1 if ty == 1 else TYPES[ty][3] // 8
        copied = self.steps and row(self.nodes, part["right"])["kind"] in ((17, 21) if ty == 2 else (21,))
        require(ty in ((1, 2, 4, 5, 6, 8) if copied else (1, 4, 5, 6, 8) if unsigned else (1, 4, 5, 6)) and row(self.types, ty)["size"] == size
                and part["kind"] == 48 and part["symbol"] == field["id"]
                and part["type_id"] == ty and part["flags"] in (0, 1 << 24)
                and part["captures"] == part["coerced_type"] == -1
                and label["text"] == self.record(field)["text"], "wrong push initializer field")
        value = row(self.nodes, part["right"])
        token = self.record(value)
        require(value["captures"] == value["coerced_type"] == -1, "implicit initializer conversion")
        default = bool(part["flags"] & (1 << 24))
        if default:
            # Generated entries point back to the declaration, including
            # when the record lives in a different module from the call.
            original = row(self.nodes, field["right"])
            self.record(original)
            require(part["token"] == field["token"] and value["kind"] == original["kind"]
                    and value["token"] == original["token"] and value["integer"] == original["integer"],
                    "push default differs from declaration")
        if ty == 1:
            # A flag occupies one byte that holds zero or one.
            require(value["type_id"] == 1 and value["kind"] in ((15,) if default else (15, 17, 21)),
                    "expected a flag from a local, a literal or a column")
            flag = self.term(value["id"], scope)
            if value["kind"] == 15:
                return f"G.Integer{{{int(flag == 'G.Boolean{True{}}')}n}}"
            return f"G.If{{{flag}, G.Integer{{1n}}, G.Integer{{0n}}}}"
        if value["kind"] == 12 and value["type_id"] == ty and value["integer"] == 0:
            require(token["text"] == "0", "expected zero initializer")
            return "G.Integer{0n}"
        call = value["kind"] == 20 and ty == 5 and ("extent" in self.functions[self.active[-1]]
                                                    or self.steps and self.builtin(value, "len"))
        if not default and ty == value["type_id"] and (call or (value["kind"], ty) in ((17, 4), (17, 5), (17, 8), (21, 5))):
            return self.term(value["id"], scope)
        if not default and self.steps and ty == value["type_id"] == 2:
            return self.byte_bits(value, scope)
        if not default and self.steps and value["kind"] == 21 and ty == value["type_id"] and ty in (4, 6, 8):
            # A cell of another row, unchanged.
            return self.term(value["id"], scope)
        if value["kind"] == 18 and ty in (4, 5):
            one = row(self.nodes, value["left"])
            require(value["type_id"] == 5 and value["integer"] == 22 and token["text"] == "-"
                    and one["kind"] == 12 and one["type_id"] == 5 and one["integer"] == 1
                    and one["captures"] == one["coerced_type"] == -1
                    and self.record(one)["text"] == "1", "expected signed minus one")
            if default:
                literal = row(self.nodes, original["left"])
                self.record(literal)
                require(literal["kind"] == 12 and literal["integer"] == 1 and literal["token"] == one["token"],
                        "push default magnitude differs from declaration")
            return f"G.MaskWord{{{TYPES[ty][3]}n}}"
        require(not default and ty == value["type_id"] and ty in (4, 6) and value["kind"] == 45
                and token["text"] == "as" and not value["flags"] & 512, "unsupported push initializer")
        operand = row(self.nodes, value["left"])
        require(operand["type_id"] == 5 and (operand["kind"] == 17 or
                (operand["kind"] == 20 and row(self.symbols, operand["symbol"])["flags"] == 65)),
                "unsupported push initializer")
        if ty == 6:
            require(operand["kind"] == 17, "expected a byte cast of an i64 parameter")
            return "G.Narrow{8n, G.CheckedSigned{8n, " + self.term(operand["id"], scope) + "}}"
        return self.term(value["id"], scope)

    def push_item(self, item, table, scope, entry):
        require(item["type_id"] == table["row"] and item["captures"] == item["coerced_type"] == -1,
                "push item type mismatch")
        if argument := entry.get("row_argument"):
            first = row(self.nodes, row(self.nodes, entry["root"])["first"])
            param = row(self.nodes, first["next"])
            require(table["fields"] and table["row"] == argument["id"] and item["kind"] == 17
                    and item["symbol"] == param["symbol"] and item["symbol"] in scope
                    and self.record(item)["text"] == self.record(param)["text"],
                    "expected the by-value row parameter")
            return f"G.Name{{{entry['slots'][1]}n}}"
        if self.steps and table["fields"] and item["kind"] == 17:
            result = "G.EmptyRow{}"
            for cell in reversed(self.given_cells(item, table, scope)):
                result = f"G.RowCell{{{cell}, {result}}}"
            return result
        if table["row"] == 5:
            root = self.functions[next(iter(self.functions))]
            require(item["kind"] == 17 or root.get("emission", {}).get("procedure"),
                    "expected i64 name for scalar push")
            return "G.RowCell{" + self.term(item["id"], scope) + ", G.EmptyRow{}}"
        if table["row"] == 4 and self.steps and item["kind"] == 17:
            return "G.RowCell{" + self.term(item["id"], scope) + ", G.EmptyRow{}}"
        if table["row"] == 4:
            source = row(self.nodes, item["left"]) if item["kind"] == 45 else item
            require(item["kind"] == 45 and self.record(item)["text"] == "as" and not item["flags"] & 512
                    and source["kind"] == 17 and source["type_id"] == 5
                    and source["coerced_type"] == source["captures"] == -1,
                    "expected a checked i32 conversion of an i64 name in push")
            return "G.RowCell{" + self.term(item["id"], scope) + ", G.EmptyRow{}}"
        require(table["fields"] and item["kind"] == 26 and self.record(item)["text"] == "{",
                "expected a record constructor in push")
        self.row_constructor(item, table, entry)
        cells = [self.push_cell(part, field, scope) for part, field in self.row_parts(item, table)]
        result = "G.EmptyRow{}"
        for cell in reversed(cells):
            result = f"G.RowCell{{{cell}, {result}}}"
        return result

    def suffix_cells(self, slot, ordinal, decl, table):
        """Store the members of a final record field in consecutive columns."""
        inner = self.built[decl["type_id"]]
        prefix = self.record(decl)["text"]
        for i, index in enumerate(inner["fields"]):
            field = row(self.nodes, index)
            self.components[field["type_id"]] = row(self.types, field["type_id"])
            info = {"ordinal": ordinal + i, "offset": decl["integer"] + field["integer"],
                    "type": field["type_id"], "name": prefix + "." + self.record(field)["text"]}
            if info not in table["columns"]:
                table["columns"].append(info)
            # Shadow the local only for this cell. The next column
            # still reads the original record.
            value = f"G.Let{{{slot}n, G.Share{{G.Member{{{slot}n, {ordinal}n}}}}, G.Member{{{slot}n, {i}n}}}}"
            yield f"G.If{{{value}, G.Integer{{1n}}, G.Integer{{0n}}}}" if field["type_id"] == 1 else value

    def given_cells(self, item, table, scope):
        """Every field of a record passed by value, which becomes a row of a table as a whole."""
        slot, ref = self.ref_name(item, scope)
        require(self.value_parameter(item["type_id"]) and ref["element"] == table["row"] and ref["fields"] == table["fields"],
                "expected a record parameter passed by value")
        cells = []
        for ordinal, field in enumerate(ref["fields"]):
            decl = row(self.nodes, field)
            if decl["type_id"] in self.built and decl["type_id"] not in TYPES:
                require(item["symbol"] in self.drafts and decl["next"] == -1, "expected a final record field of a local")
                cells.extend(self.suffix_cells(slot, ordinal, decl, table))
                continue
            self.check_type(decl["type_id"])
            require(self.observe_field(decl, table) == ordinal, "wrong column order")
            if item["symbol"] not in self.drafts:
                for user in self.active:
                    self.field_uses[user].add((ref["element"], ordinal))
            info = {"ordinal": ordinal, "type": decl["type_id"], "name": self.record(decl)["text"], "offset": decl["integer"]}
            if info not in ref["observed"]:
                ref["observed"].append(info)
                ref["observed"].sort(key=lambda f: f["ordinal"])
            value = f"G.Member{{{slot}n, {ordinal}n}}"
            cells.append(f"G.If{{{value}, G.Integer{{1n}}, G.Integer{{0n}}}}" if decl["type_id"] == 1 else value)
        return cells

    def row_constructor(self, item, table, entry):
        """Record that the item names the element type of the table."""
        target = row(self.nodes, item["left"])
        decl = row(self.nodes, row(self.types, table["row"])["declaration"])
        require(item["type_id"] == table["row"] and target["kind"] == 38 and target["type_id"] == table["row"]
                and target["symbol"] == decl["symbol"] and target["symbol"] >= 0
                and self.record(target)["text"] == self.record(decl)["text"],
                "push constructor differs from table element")
        entry["row_constructor"] = {"item": item["id"], "declaration": decl["id"]}

    def row_parts(self, item, table):
        """Pair each expanded initializer with its declared column."""
        parts = list(chain(self.nodes, item["first"]))
        require(len(parts) == len(table["fields"]), "incomplete push constructor")
        return [(part, row(self.nodes, field)) for part, field in zip(parts, table["fields"], strict=True)]

    def is_record_writer(self, statements):
        kinds = [s["kind"] for s in statements]
        if kinds == [33] and statements[0]["first"] >= 0:
            branch = row(self.nodes, statements[0]["first"])
            if branch["kind"] != 27 or branch["right"] < 0 or branch["third"] < 0:
                return False
            arms = [row(self.nodes, branch[k]) for k in ("right", "third")]
            if any(a["kind"] != 11 or a["first"] < 0 for a in arms):
                return False
            calls = [row(self.nodes, a["first"]) for a in arms]
            if any(c["kind"] != 20 or c["next"] >= 0 for c in calls):
                return False
            writer = calls[0]
        elif len(kinds) >= 3 and kinds[-2:] == [20, 20] and set(kinds[:-2]) == {27}:
            writer = statements[-2]
        elif kinds in ([20, 20], [27, 20], [10, 20, 20, 33]):
            if kinds == [20, 20] and self.is_field_writer(statements):
                return False
            writer = statements[2 if len(kinds) == 4 else 1]
        else:
            return False
        if writer["first"] < 0 or self.generic_helper(writer):
            return False
        arg = row(self.nodes, writer["first"])
        if arg["kind"] != 21:
            return False
        ty = row(self.types, arg["type_id"])
        if ty["kind"] != 7 or row(self.types, ty["element"])["kind"] != 5:
            return False
        if len(kinds) == 2:
            # The first statement records one event. Any other pair is a sequence.
            event = statements[0]
            if event["kind"] == 27:
                arm = row(self.nodes, event["right"]) if event["right"] >= 0 else event
                if arm["kind"] != 11 or arm["first"] < 0:
                    return False
                event = row(self.nodes, arm["first"])
            return self.records_event(event)
        if kinds[-1] == 33:
            return len(kinds) == 1 or self.records_event(statements[1])
        # Choices of one or two instructions, all written to the buffer.
        return self.emission_role(statements[-2]) == "code"

    def records_event(self, call):
        """A direct call of a function that only appends one guarded event."""
        if call["kind"] != 20 or call["next"] >= 0 and row(self.nodes, call["next"])["kind"] != 20 or call["symbol"] < 0:
            return False
        node = row(self.symbols, call["symbol"])["node"]
        if node < 0 or row(self.nodes, node)["kind"] != 3 or row(self.nodes, node)["right"] < 0:
            return False
        return self.is_guarded_push(list(chain(self.nodes, row(self.nodes, row(self.nodes, node)["right"])["first"])))

    def writes_event(self, call):
        """A call that may append one event and then writes its instruction."""
        if call["first"] < 0 or call["symbol"] < 0 or row(self.nodes, call["first"])["kind"] != 17:
            return False
        node = row(self.symbols, call["symbol"])["node"]
        if node < 0 or row(self.nodes, node)["kind"] != 3 or row(self.nodes, node)["right"] < 0:
            return False
        body = list(chain(self.nodes, row(self.nodes, row(self.nodes, node)["right"])["first"]))
        return [n["kind"] for n in body] in ([20, 20], [27, 20]) and self.is_record_writer(body)

    def is_emission_sequence(self, statements):
        if len(statements) < 2 or any(s["kind"] != 20 for s in statements):
            return False
        roles = [self.emission_role(s) for s in statements]
        return "record" in roles and set(roles) <= {"record", "code"}

    def emission_sequence(self, fn, statements, scope, entry):
        """Consecutive instructions written through one record.

        Each call gets the record left by the calls before it. The buffer is
        closed after every call, so the next event records the full length.
        """
        effect = entry["emission"] = {"allocates": False, "calls": []}
        receiver = entry["slots"][0]
        self.editable.add(receiver)
        steps, events = [], 0
        for node in statements:
            self.record(node)
            require(node["type_id"] == 0 and node["coerced_type"] == node["captures"] == -1,
                    "expected a direct emission call")
            target = row(self.symbols, node["symbol"])["node"] if node["symbol"] >= 0 else -1
            require(node["first"] >= 0 and target >= 0, "missing emission receiver")
            if self.writes_event(node):
                self.emitting.append(target)
                call = self.call(node, scope, results=[], effect=True, emission="record", owner=entry)
                self.emitting.pop()
                callee = self.functions[target]
                part = callee["emission"]
                require(all(effect.setdefault(k, part[k]) == part[k] for k in ("events", "code")),
                        "different output fields in emission calls")
                saved = self.next_slot()
                self.bindings[-1 - node["id"]] = {"slot": saved, "type": "effect", "owner": fn["id"],
                                                  "name": None, "node": node["id"]}
                steps += [f"G.Let{{{saved}n, G.Share{{{call}}}, ",
                          f"G.Let{{{receiver}n, G.Update{{{receiver}n, {part['events']}n, G.First{{G.Name{{{saved}n}}}}}}, ",
                          f"G.Let{{{receiver}n, G.Update{{{receiver}n, {part['code']}n, "
                          f"G.Settle{{G.Second{{G.Name{{{saved}n}}}}}}}}, "]
                events += 1
                kind = "events"
            else:
                call = self.call(node, scope, results=[], effect=True, emission="code", owner=entry)
                callee = self.functions[target]
                steps.append(f"G.Let{{{receiver}n, G.Update{{{receiver}n, {effect['code']}n, G.Settle{{{call}}}}}, ")
                scratch = any(self.functions[k].get("writer", {}).get("scratch_blocks") for k in self.reached[target])
                kind = "constant" if scratch and len(callee["params"]) == 2 else "bytes"
            effect["calls"].append({"function": callee["index"], "kind": kind,
                                    **({"fields": self.used_fields(target, entry)} if kind == "events" else {})})
        tables = {f["ordinal"]: f["table"] for f in entry["projected"]["observed"] if f.get("table")}
        require(tables.keys() == {effect["events"], effect["code"]}
                and all(t["mode"] == "dynamic" for t in tables.values())
                and tables[effect["code"]]["row"] == 6 and not tables[effect["code"]].get("append")
                and tables[effect["events"]]["stride"] == 9, "unrelated emission table")
        self.append_counts[fn["id"]] = events
        return "".join(steps) + f"G.Name{{{receiver}n}}" + "}" * len(steps)

    def used_fields(self, target, entry):
        """The fields of the written record that a callee and its callees use."""
        element = projected_records(entry)[record_output(entry)]["element"]
        return sorted(ordinal for ty, ordinal in self.field_uses[target] if ty == element)

    def written_parameters(self, fn):
        """Positions of the reference parameters that a function may write, by its syntax.

        This only selects the written record. Every statement still has to
        prove that it writes that record and no other.
        """
        if self.stops(fn):
            return set()
        if fn["id"] in self.written:
            return self.written[fn["id"]]
        self.written[fn["id"]] = set()
        params = list(chain(self.nodes, fn["first"])) if fn["first"] >= 0 else []
        names = {p["symbol"]: i for i, p in enumerate(params) if p["kind"] == 4 and self.exclusive(p["type_id"])}
        found, pending, seen = set(), [fn["right"]], set()

        def owner(n):
            passed = set()
            while n["kind"] in (18, 21, 22, 23) and n["left"] >= 0:
                require(n["id"] not in passed, "cyclic place")
                passed.add(n["id"])
                n = row(self.nodes, n["left"])
            if n["kind"] == 17 and n["symbol"] in names:
                found.add(names[n["symbol"]])

        while pending:
            i = pending.pop()
            if i < 0:
                continue
            # Each occurrence has its own syntax node. This walk follows
            # body edges only, with a fresh set for each called function.
            if i in seen:
                require(not self.steps, "repeated node in a procedure body")
                continue
            seen.add(i)
            n = row(self.nodes, i)
            if n["kind"] == 36:
                owner(row(self.nodes, n["left"]))
            if n["kind"] == 20 and n["first"] >= 0:
                args = list(chain(self.nodes, n["first"]))
                decl = row(self.symbols, n["symbol"])["node"] if n["symbol"] >= 0 else -1
                body = row(self.nodes, decl) if decl >= 0 else None
                known = body and body["kind"] == 3 and body["right"] >= 0
                changed = self.written_parameters(body) if known else range(len(args))
                for at, a in enumerate(args):
                    if at in changed and (self.exclusive(a["type_id"]) or decl < 0 and at == 0
                                          and row(self.tokens, n["token"])["text"] != "len"):
                        owner(a)
            pending += [n[k] for k in ("next", "left", "right", "third", "first")]
        self.written[fn["id"]] = found
        return found

    def stops(self, fn):
        """Whether this function always ends in an error report, such as `cg_fail` in `diagnose`.

        A statement procedure claims nothing about inputs that lead to its call.
        This only decides where a proof may end. The evidence names the called
        function itself, so no claim depends on what its body does.
        """
        if not self.steps or fn["kind"] != 3 or fn["right"] < 0:
            return False
        if row(self.tokens, fn["token"])["text"] in STOPS:
            return True
        if fn["id"] not in self.stopping:
            self.stopping[fn["id"]] = False
            first = row(self.nodes, fn["right"])["first"]
            body = list(chain(self.nodes, first)) if first >= 0 else []
            if body and not any(m["kind"] in LEAVES_EARLY for n in body[:-1] for m in self.below(n)):
                self.stopping[fn["id"]] = self.ends_claim(body[-1]) is not None
        return self.stopping[fn["id"]]

    def ends_claim(self, n):
        """The function that reports an error for this statement, if it is such a call or returns its value.

        The arguments can't leave the statement on their own: they hold no call and nothing that ends a loop or a function.
        """
        if n["kind"] == 33 and n["first"] >= 0:
            n = row(self.nodes, n["first"])
        if not self.steps or n["kind"] != 20 or n["symbol"] < 0:
            return None
        fn = row(self.symbols, n["symbol"])["node"]
        if fn < 0 or not self.stops(row(self.nodes, fn)) or any(
                m["kind"] in (20, 34, 35, *LEAVES_EARLY) for m in self.below(n) if m is not n):
            return None
        return row(self.tokens, row(self.nodes, fn)["token"])["text"]

    def stop(self, reporter, unread):
        """End the claim here, and note at whose call. The replay still compares the unread statements with the source."""
        self.stopped.add(reporter)
        for n in unread:
            for m in self.below(n):
                self.record(m)
                # A name of a call binds to a declaration, whose body stays unread.
                callee = row(self.nodes, row(self.symbols, m["symbol"])["node"]) if m["kind"] == 20 and row(self.symbols, m["symbol"])["node"] >= 0 else None
                if callee and callee["kind"] == 3 and callee["id"] not in self.projection:
                    row(self.types, callee["type_id"])
                    for part in [callee, *chain(self.nodes, callee["first"])]:
                        self.record(part)
        return "G.Abort{}"

    def exclusive(self, ty):
        ty = row(self.types, ty) if ty >= 0 else {"kind": 0}
        return ty["kind"] == 7 and not ty["flags"] & 4

    def record_argument(self, call):
        """The first argument whose record or buffer a call writes."""
        target = row(self.nodes, row(self.symbols, call["symbol"])["node"])
        changed = self.written_parameters(target)
        args = list(chain(self.nodes, call["first"]))
        return args[min(changed)] if changed and max(changed) < len(args) else args[0]

    def receives(self, function):
        """The name of the parameter that a function's record edits go to."""
        params = list(chain(self.nodes, row(self.nodes, function["root"])["first"]))
        return params[record_positions(function)[record_output(function)]]["symbol"]

    def emission_role(self, call, seen=()):
        """How a call in a procedure uses the record that it gets."""
        if call["kind"] != 20 or call["first"] < 0 or call["symbol"] < 0:
            return None
        fn = row(self.symbols, call["symbol"])["node"]
        if fn < 0 or fn in seen or row(self.nodes, fn)["kind"] != 3 or row(self.nodes, fn)["right"] < 0:
            return None
        fn = row(self.nodes, fn)
        arg = self.record_argument(call)
        if arg["kind"] == 21:
            ty = row(self.types, arg["type_id"])
            buffer = row(self.types, ty["element"]) if ty["kind"] == 7 else ty
            return "code" if buffer["kind"] == 5 and buffer["element"] == 6 else None
        if arg["kind"] != 17:
            return None
        if self.steps:
            # The callee is read by the same rule, whatever its shape.
            return "whole" if self.written_parameters(fn) else None
        body = list(chain(self.nodes, row(self.nodes, fn["right"])["first"]))
        kinds = [n["kind"] for n in body]
        if self.writes_event(call):
            return "record"
        if self.is_guarded_push(body):
            return "events"
        if kinds == [10, 20, 33] and row(self.tokens, body[1]["token"])["text"] == "push":
            return "local"
        if self.is_record_writer(body):
            return "saved" if len(kinds) == 4 and kinds[0] == 10 else "choice"
        return "whole" if self.is_procedure(fn, body, (*seen, fn["id"])) else None

    def is_procedure(self, fn, statements, seen=()):
        """Calls that write instructions, among branches, saved numbers and edits."""
        if fn["flags"] & 16 or len(statements) < 2 and (not statements or statements[0]["kind"] not in (27, 33)):
            return False
        found = False
        for n in statements:
            if n["kind"] == 33 and n["first"] >= 0:
                n = row(self.nodes, n["first"])
            if n["kind"] == 10 and n["right"] >= 0:
                n = row(self.nodes, n["right"])
            if n["kind"] == 27:
                found |= self.emits(row(self.nodes, n["left"]), seen)
                for side in ("right", "third"):
                    if n[side] >= 0:
                        arm = row(self.nodes, n[side])
                        inner = list(chain(self.nodes, arm["first"])) if arm["kind"] == 11 and arm["first"] >= 0 else [arm]
                        found |= any(self.emission_role(m, seen) in EMITTED for m in inner) \
                            or self.is_procedure({"flags": 0}, inner, seen)
            elif n["kind"] == 20:
                found |= self.emits(n, seen)
            else:
                found |= self.emits(n, seen)
        return found

    def operands(self, n):
        """The parts of an expression in the order of their evaluation."""
        if n["kind"] == 20:
            return list(chain(self.nodes, n["first"])) if n["first"] >= 0 else []
        links = {18: ("left",), 19: ("left", "right"), 45: ("left",)}.get(n["kind"], ())
        return [row(self.nodes, n[k]) for k in links if n[k] >= 0]

    def emits(self, n, seen=()):
        """Whether an expression contains a call that writes instructions."""
        return self.emission_role(n, seen) in EMITTED or any(self.emits(m, seen) for m in self.operands(n))

    def output_bytes(self, n):
        """Whether an operand is a byte array of a record, which is passed by reference."""
        ty = row(self.types, n["type_id"])
        buffer = row(self.types, ty["element"]) if ty["kind"] == 7 else ty
        return n["kind"] == 21 and n["coerced_type"] == -1 and buffer["kind"] == 5 and buffer["element"] == 6

    def lift(self, fn, n, scope, entry, steps, spend, *, whole=False):
        """Evaluate the calls inside an expression that change the record, in source order.

        Each one becomes a step. An operand that is evaluated before such a
        call keeps its value in a slot of its own, also if it contains
        an effect itself. The expression itself is
        left to term(), which reads those slots.
        """
        if not any(self.emits(m) for m in self.operands(n)) and (not whole or self.emission_role(n) not in EMITTED):
            return
        receivers = [record_slots(entry)[i] for i in joined_records(entry) or [record_output(entry)]]
        kept = general_loops.state(receivers)
        parts = self.operands(n)
        token = self.record(n)["text"]
        if n["kind"] == 19 and token in ("&&", "||") and self.emits(parts[1]):
            require(n["integer"] == {"&&": 52, "||": 53}[token] and n["type_id"] == 1
                    and n["symbol"] == n["coerced_type"] == -1, "expected a built-in condition")
            self.lift(fn, parts[0], scope, entry, steps, spend, whole=True)
            guard = self.term(parts[0]["id"], scope)
            inner, more = [], {}
            self.lift(fn, parts[1], scope, entry, inner, lambda x: more.update({k: more.get(k, 0) + v for k, v in x.items()}), whole=True)
            tree = f"G.Pair{{{self.term(parts[1]['id'], scope)}, {kept}}}"
            for step in reversed(inner):
                tree = f"{step}{tree}}}"
            skipped = f"G.Pair{{G.Boolean{{{'False' if token == '&&' else 'True'}{{}}}}, {kept}}}"
            arms = (tree, skipped) if token == "&&" else (skipped, tree)
            slot = self.temporary(fn, n)
            steps.append(f"G.Let{{{slot}n, G.Share{{G.If{{{guard}, G.Block{{{arms[0]}}}, G.Block{{{arms[1]}}}}}}}, ")
            for receiver, value in general_loops.parts(receivers, f"G.Second{{G.Name{{{slot}n}}}}"):
                steps.append(f"G.Let{{{receiver}n, G.Share{{{value}}}, ")
            steps.append(f"G.Let{{{slot}n, G.Share{{G.First{{G.Name{{{slot}n}}}}}}, ")
            self.lifted[n["id"]] = slot
            spend(more)
            return
        last = max((k for k, m in enumerate(parts) if self.emits(m)), default=-1)
        for k, m in enumerate(parts):
            if self.emits(m):
                self.lift(fn, m, scope, entry, steps, spend, whole=True)
            if k < last and m["id"] not in self.lifted and m["kind"] not in (12, 13, 15, 16, 17) and not self.output_bytes(m):
                require(1 <= m["type_id"] <= 9, "expected a number before an effect")
                slot = self.temporary(fn, m)
                steps.append(f"G.Let{{{slot}n, G.Share{{{self.term(m['id'], scope)}}}, ")
                self.lifted[m["id"]] = slot
        if self.emission_role(n) in EMITTED and whole:
            number = self.instruct(fn, n, self.emission_role(n), scope, entry, steps, spend, True)
            slot = self.temporary(fn, row(self.nodes, n["left"]))
            steps.append(f"G.Let{{{slot}n, G.Share{{{number}}}, ")
            self.lifted[n["id"]] = slot

    def procedure(self, fn, statements, scope, entry, written=()):
        """Run every statement on the record that the ones before it left.

        The buffer is closed after every write, so the next event records
        the full length. The result is the record, after the returned
        number if there is one. Other records may stand beside the
        written one. They are only read.
        """
        root = self.functions[next(iter(self.functions))]
        effect = entry["emission"] = {"allocates": False, "procedure": True, "calls": [], "pushes": [], "pops": [], "stores": []}
        if self.steps:
            effect.update(steps=True, revises=[], held=[], appends=[], clears=[], fits=[])
        if written:
            records = projected_records(entry)
            require(len({r["element"] for r in records}) == len(records), "expected records of different types")
            effect["written"] = written[0]
            if len(written) > 1:
                require(self.steps and not holds_variables(entry), "expected one written record")
                # A number behind a reference is no record.
                require(not any(self.scalar_output(row(self.types, records[i]["id"])) for i in written), "expected ordinary records")
                effect["joined"] = written
            self.read_tables.update(slot for i, slot in enumerate(record_slots(entry)) if i not in written)
        self.editable.update(record_slots(entry)[i] for i in written or [record_output(entry)])
        # A callee may be read while its caller evaluates an expression.
        outer, self.lifted, self.spent = (self.lifted, self.spent), {}, set()
        # A scan after a sizing loop must not need to evaluate the
        # resize merely to find its loop budget. Keep the entry record.
        frozen = (self.steps and not entry["index"] and
                  any(n["kind"] == 28 and self.doubling_table(n, self.node(n["right"])) for n in statements))
        if frozen:
            initial = record_slots(entry)[record_output(entry)]
            start = self.hidden_slot(fn, -1 - fn["right"], fn)
            self.first_versions[fn["id"]] = initial, start
        tree, room = self.procedure_body(fn, statements, scope, entry, True)
        if frozen:
            tree = f"G.Let{{{start}n, G.Name{{{initial}n}}, {tree}}}"
        self.lifted, self.spent = outer
        for key in STEP_EFFECTS:
            if key in effect:
                effect[key] = sorted(set(effect[key]))
        # A loop can add any number of rows.
        room |= dict.fromkeys(effect.pop("repeated", ()), UNLIMITED)
        effect["rows"] = sorted([k, v] for k, v in room.items())
        tables = {ordinal_shift(entry, i) + f["ordinal"]: f["table"] for i in written or [record_output(entry)]
                  for f in projected_records(entry)[i]["observed"] if f.get("table")}
        if self.steps:
            changed = {*effect["pushes"], *effect["pops"], *effect["revises"], *effect["clears"], *effect["fits"]}
            for k in effect["revises"]:
                tables[k]["revise"] = True
            # A name for a row stands for the values it had at its declaration.
            require(not changed & set(effect.pop("held")), "a row is borrowed from a table that changes")
            require(changed | set(effect["stores"]) or effect["calls"] or effect["appends"], "expected a change of the record")
            effect["appends"].sort()
            if not effect["appends"]:
                del effect["appends"]
            for key in ("clears", "fits"):
                if not effect[key]:
                    del effect[key]
            callee = (root is not entry and root.get("emission", {}).get("written") == 1
                      and slice_and_vector(entry, lent=self.used_fields(fn["id"], entry), nested=len(self.functions) == 3))
            # A wrapper can be captured before the caller reaches the probe.
            # Recheck the whole projection when the root finishes.
            caller = ((root is entry or len(self.functions) == 3)
                      and vector_caller(list(self.functions.values()), self.projection, pending=root is not entry))
            if callee or caller:
                return tree
            # The rows of a slice can lie in a table of the same kind, so none of these may change.
            moved = {tables[k]["row"] for k in {*changed, *([effect["code"]] if "code" in effect else [])}}
            require(not any(t["mode"] == "slice" and t["row"] in moved for t in tables.values()),
                    "a slice is read beside a table that changes")
            require((root is entry and slice_and_vector(entry) or all(
                        t["mode"] in ("dynamic", "slice") or t["mode"] == "inline" and k not in effect["pops"] for k, t in tables.items()))
                    and ("code" not in effect or tables[effect["code"]]["row"] == 6 and not tables[effect["code"]].get("append")
                         and effect["code"] not in changed), "unsupported table in a record procedure")
            return tree
        output = {effect[k] for k in ("events", "code") if k in effect}
        require("code" in effect and (root is not entry or "events" in effect)
                and tables[effect["code"]]["row"] == 6
                and not tables[effect["code"]].get("append")
                and ("events" not in effect or tables[effect["events"]]["stride"] == 9)
                and all(t["mode"] == "dynamic" for t in tables.values())
                and all(tables[k]["row"] == 5 for k in {*effect["pushes"], *effect["pops"], *room} - output),
                "unrelated emission table")
        require(root is not entry or tables.keys() == {*output, *effect["pushes"], *effect["pops"], *room},
                "unrelated emission table")
        return tree

    def written_place(self, entry, n):
        """The written record that a statement changes: its layout, its slot and the shift of its effects."""
        written = joined_records(entry)
        at = record_output(entry)
        if written:
            passed = set()
            while n["kind"] in (18, 21, 22, 23) and n["left"] >= 0:
                require(n["id"] not in passed, "cyclic place")
                passed.add(n["id"])
                n = row(self.nodes, n["left"])
            require(n["kind"] == 17 and n["symbol"] in self.bindings, "expected a written record")
            slot = self.bindings[n["symbol"]]["slot"]
            require(slot in [record_slots(entry)[i] for i in written], "expected a written record")
            at = record_slots(entry).index(slot)
        return projected_records(entry)[at], record_slots(entry)[at], ordinal_shift(entry, at)

    def procedure_body(self, fn, statements, scope, entry, final, place=None):
        """The value left by a statement list and the rows that it can add.

        A final list ends the function. Any other list leaves the record.
        """
        receivers = [record_slots(entry)[i] for i in joined_records(entry) or [record_output(entry)]]
        scope = dict(scope) if isinstance(scope, dict) else set(scope) if isinstance(scope, set) else list(scope)
        steps, room = [], {}

        def spend(more):
            for k, v in more.items():
                room[k] = UNLIMITED if UNLIMITED in (v, room.get(k)) else room.get(k, 0) + v

        def done(tree):
            for step in reversed(steps):
                tree = f"{step}{tree}}}"
            return tree, room

        def answer(value=None):
            result = general_loops.state(receivers)
            return result if value is None else f"G.Pair{{{value}, {result}}}"

        def leave(value=None):
            return f"G.Pair{{G.Boolean{{True{{}}}}, {answer(value)}}}" if place else f"G.Return{{{answer(value)}}}"

        for at, n in enumerate(statements):
            rest = statements[at + 1:]
            token = self.record(n)
            value = None
            self.lifted.clear()
            if reporter := self.ends_claim(n):
                return done(self.stop(reporter, [n, *rest]))
            if place and n["kind"] in (34, 35):
                require(final and not rest, "statement behind a jump")
                self.jump(n, place.loop)
                return done(place.leave if n["kind"] == 34 else place.again)
            if n["kind"] == 33:
                require(final and not rest and n["symbol"] == fn["symbol"] and n["type_id"] == 0
                        and all(n[k] == -1 for k in ("left", "right", "third", "coerced_type", "captures")),
                        "expected a final return")
                if n["first"] == -1:
                    require(not entry["results"], "missing returned number")
                    return done(leave())
                value = row(self.nodes, n["first"])
                require(value["next"] == -1, "expected one returned number")
                if not entry["results"]:
                    n, token = value, self.record(value)
                elif self.emission_role(value) is not None:
                    # Goose widens an i32 answer without a node of its own.
                    require([value["type_id"]] == entry["results"], "wrong return types")
                else:
                    self.lift(fn, value, scope, entry, steps, spend)
                    if self.steps and value["type_id"] == 4 and entry["results"] == [5] and value["kind"] == 17:
                        # Goose widens an i32 answer without a node of its own.
                        return done(leave(f"G.Widen32{{{self.term(value['id'], scope)}}}"))
                    require(value["type_id"] == 5 and entry["results"] == [5]
                            or self.steps and value["type_id"] in (1, 4) and entry["results"] == [value["type_id"]],
                            "expected a returned number")
                    return done(leave(self.term(value["id"], scope)))
            if self.steps and not place and (table := self.copied_table(n)):
                slot, data = self.snapshot(fn, entry, n, table, scope)
                steps.append(f"G.Let{{{slot}n, {data}, ")
                tail, extra = self.procedure_body(fn, rest[1:], scope, entry, final)
                spend(extra)
                return done(tail)
            if self.steps and (value is None or not entry["results"]) and self.only_computes(n):
                # The last statement of a function without results can stand in its return.
                self.compute_locals(fn, n, scope, entry, steps, answer, final, place)
                if place and value is not None:
                    return done(leave())
                continue
            if n["kind"] == 27:
                require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1 and n["right"] >= 0
                        and row(self.nodes, n["left"])["type_id"] == 1, "expected a boolean guard and a body")
                self.lift(fn, row(self.nodes, n["left"]), scope, entry, steps, spend, whole=True)
                guard = self.term(n["left"], scope)
                arms = []
                for side in ("right", "third"):
                    arm = row(self.nodes, n[side]) if n[side] >= 0 else None
                    if arm and arm["kind"] == 11:
                        self.record(arm)
                        arms.append(list(chain(self.nodes, arm["first"])) if arm["first"] >= 0 else [])
                    else:
                        arms.append([arm] if arm else [])
                leaves = [self.always_returns(a) for a in arms]
                if any(self.can_return(a) or self.steps and self.sets_local(a) for a in arms) or value is not None:
                    # A branch that returns takes the rest of the function
                    # with it, so nothing after it can run on that path. So
                    # does one that changes a local, which the rest then reads.
                    require(final and (value is None or not rest), "return inside a nested branch")
                    require(not (all(leaves) and rest), "unreachable statements")
                    require(not place or value is None, "return of a branch that returns")
                    trees, before = [], self.spent
                    for arm, leaf in zip(arms, leaves):
                        self.spent = set(before)
                        trees.append(self.procedure_body(fn, arm if leaf else [*arm, *rest], scope, entry, True, place))
                    for k in {*trees[0][1], *trees[1][1]}:
                        spend({k: UNLIMITED if any(t[1].get(k) == UNLIMITED for t in trees) else max(t[1].get(k, 0) for t in trees)})
                    # Each branch that changes a local doubles what follows it.
                    require(not rest or not (self.steps and any(map(self.sets_local, arms)))
                            or sum(len(t[0]) for t in trees) <= 65536, "too many paths behind a branch")
                    return done(f"G.If{{{guard}, G.Block{{{trees[0][0]}}}, G.Block{{{trees[1][0]}}}}}")
                trees = [self.procedure_body(fn, arm, scope, entry, False) for arm in arms]
                for k in {*trees[0][1], *trees[1][1]}:
                    spend({k: UNLIMITED if any(t[1].get(k) == UNLIMITED for t in trees) else max(t[1].get(k, 0) for t in trees)})
                both = f"G.Share{{G.If{{{guard}, G.Block{{{trees[0][0]}}}, G.Block{{{trees[1][0]}}}}}}}"
                slot = receivers[0] if len(receivers) == 1 else self.hidden_slot(fn, -1 - n["left"], n)
                steps.append(f"G.Let{{{slot}n, {both}, ")
                if len(receivers) > 1:
                    steps.extend(f"G.Let{{{k}n, {part}, " for k, part in general_loops.parts(receivers, f"G.Name{{{slot}n}}"))
                continue
            named = self.named_row(n) if n["kind"] == 36 else None
            if n["kind"] == 36 and self.steps and row(self.nodes, n["left"])["kind"] in (21, 22) \
                    and (named or 22 in (row(self.nodes, n["left"])["kind"], row(self.nodes, row(self.nodes, n["left"])["left"])["kind"])):
                # The address of the row is taken before the right side runs.
                require(n["right"] < 0 or not self.emits(row(self.nodes, n["right"])), "effect in an assignment to a row")
                _, receiver, shift = self.written_place(entry, named or row(self.nodes, n["left"]))
                action = self.edit_action(n, scope, receiver)
                key = re.match(rf"G\.Update\{{{receiver}n, (\d+)n, G\.Revise\{{", action)
                require(key, "expected an assignment to a row of the record")
                entry["emission"]["revises"].append(shift + int(key[1]))
                steps.append(f"G.Let{{{receiver}n, G.Share{{{action}}}, ")
                continue
            if n["kind"] == 36 and self.steps and self.changes_kept(n):
                # Goose loads the old value of `+=` before the right side runs.
                require(n["right"] >= 0 and (token["text"] == "=" or not self.emits(row(self.nodes, n["right"]))),
                        "effect in a compound assignment")
                self.lift(fn, row(self.nodes, n["right"]), scope, entry, steps, spend, whole=True)
                slot = self.bindings[row(self.nodes, row(self.nodes, n["left"])["left"])["symbol"]]["slot"]
                steps.append(f"G.Let{{{slot}n, G.Share{{{self.draft_change(fn, n, scope, slot)}}}, ")
                continue
            if n["kind"] == 36 and self.steps and self.changes_local(n):
                # A call can't change a local, so it may run before `+=` takes the old value.
                if n["right"] >= 0:
                    self.lift(fn, row(self.nodes, n["right"]), scope, entry, steps, spend, whole=True)
                slot, term = self.local_assign(n, scope)
                steps.append(f"G.Let{{{slot}n, G.Share{{{term}}}, ")
                continue
            if n["kind"] == 36:
                if n["right"] >= 0:
                    # Goose loads the old value of `+=` before the right side runs.
                    require(token["text"] == "=" or not self.emits(row(self.nodes, n["right"])), "effect in a compound assignment")
                    self.lift(fn, row(self.nodes, n["right"]), scope, entry, steps, spend, whole=True)
                target = row(self.nodes, n["left"])
                record, receiver, shift = self.written_place(entry, target)
                action, fields = self.edit_action(n, scope, receiver), record["fields"]
                key = target["symbol"] if target["kind"] == 21 else row(self.types, target["type_id"])["element"]
                require(key in fields, "expected a scalar field update")
                ordinal = fields.index(key)
                require("table" not in next(f for f in record["observed"] if f["ordinal"] == ordinal),
                        "expected a scalar field update")
                entry["emission"]["stores"].append(shift + ordinal)
                steps.append(f"G.Let{{{receiver}n, G.Share{{{action}}}, ")
                continue
            if n["kind"] == 20 and self.builtin(n, "push"):
                ref, item, tab, table = self.push_target(n, scope)
                require((table["row"] == 5 or self.steps and (table["fields"] or table["row"] == 4))
                        and table["mode"] in (("dynamic", "inline") if self.steps else ("dynamic",)),
                        "expected a push of an i64 number")
                self.lift(fn, item, scope, entry, steps, spend, whole=True)
                payload = self.push_item(item, table, scope, entry)
                record, receiver, shift = self.written_place(entry, ref)
                ordinal = record["fields"].index(self.field_node(ref))
                table["append"] = True
                if table["fields"] and item["kind"] == 26:
                    for part in chain(self.nodes, item["first"]):
                        self.observe_column(part, table)
                    # A function can build several rows.
                    constructor = entry.pop("row_constructor")
                    if constructor not in entry.setdefault("packed_constructors", []):
                        entry["packed_constructors"].append(constructor)
                elif not table["fields"]:
                    table["columns"] = [{"name": "value", "type": table["row"], "offset": 0, "ordinal": 0}]
                entry["emission"]["pushes"].append(shift + ordinal)
                spend({shift + ordinal: 1})
                steps.append(f"G.Let{{{receiver}n, G.Share{{G.Update{{{receiver}n, {ordinal}n, G.PushRow{{{tab}, {payload}}}}}}}, ")
                continue
            if n["kind"] == 20 and self.steps and self.builtin(n, "append"):
                steps.append(self.append_slice(n, scope, entry))
                continue
            if n["kind"] == 20 and self.builtin(n, "pop"):
                args = list(chain(self.nodes, n["first"]))
                self.record(row(self.nodes, n["left"]))
                require(len(args) == 1 and n["type_id"] == 5 and n["coerced_type"] == n["captures"] == -1,
                        "expected a pop of an i64 number")
                tab, table = self.member(args[0], scope, indexed=True)
                require(table["row"] == 5 and table["mode"] == "dynamic"
                        and row(self.types, args[0]["type_id"])["flags"] == 0, "expected an exclusive growing array")
                record, receiver, shift = self.written_place(entry, args[0])
                ordinal = record["fields"].index(args[0]["symbol"])
                table["columns"] = [{"name": "value", "type": 5, "offset": 0, "ordinal": 0}]
                entry["emission"]["pops"].append(shift + ordinal)
                steps.append(f"G.Let{{{receiver}n, G.Update{{{receiver}n, {ordinal}n, G.DropRow{{{tab}}}}}, ")
                continue
            if n["kind"] == 20 and self.steps and self.builtin(n, "clear"):
                args = list(chain(self.nodes, n["first"]))
                self.record(row(self.nodes, n["left"]))
                require(len(args) == 1 and n["type_id"] == 0 and n["third"] == n["right"] == n["coerced_type"] == n["captures"] == -1,
                        "expected an array update")
                tab, table = self.member(args[0], scope, indexed=True)
                record, receiver, shift = self.written_place(entry, args[0])
                fields = record["fields"]
                require(args[0]["symbol"] in fields and row(self.types, args[0]["type_id"])["flags"] == 0,
                        "expected an exclusive growing array")
                ordinal = fields.index(args[0]["symbol"])
                require(tab == f"G.Member{{{receiver}n, {ordinal}n}}", "expected a table of the written record")
                entry["emission"]["clears"].append(shift + ordinal)
                if table["row"] == 6:
                    # Its rows take the place of the view of its bytes.
                    table["clear"] = True
                    table["columns"] = [{"name": "value", "type": 6, "offset": 0, "ordinal": 0}]
                steps.append(f"G.Let{{{receiver}n, G.Update{{{receiver}n, {ordinal}n, G.Clear{{{tab}}}}}, ")
                continue
            if n["kind"] == 20 and self.steps and self.builtin(n, "resize"):
                steps.append(self.fit_table(n, scope, entry, steps, spend, fn))
                continue
            call, bound = n, None
            if n["kind"] == 10 and self.steps and self.keeps_record(n):
                self.lift(fn, row(self.nodes, n["right"]), scope, entry, steps, spend, whole=True)
                steps.extend(self.keep_record(fn, n, scope, entry))
                continue
            if n["kind"] == 10 and self.steps and self.copies_row(n):
                # The copy stays as it is when its table changes.
                slot, line = self.bind_row(fn, n, scope)
                steps.append(f"G.Let{{{slot}n, G.Share{{{line}}}, ")
                continue
            if n["kind"] == 10 and self.steps and row(self.types, n["type_id"])["kind"] == 7:
                slot, line = self.bind_row(fn, n, scope)
                table = self.local_rows[n["symbol"]][0]
                if n["symbol"] not in self.live_rows:
                    entry["emission"]["held"] += [
                        ordinal_shift(entry, i) + f["ordinal"] for i in joined_records(entry) or [record_output(entry)]
                        for f in projected_records(entry)[i]["observed"] if f.get("table") is table]
                steps.append(f"G.Let{{{slot}n, G.Share{{{line}}}, ")
                continue
            if n["kind"] == 10:
                require(n["right"] >= 0 and (n["type_id"] == 5 or self.steps and n["type_id"] in (1, 3, 4, 6, 7, 8, 9))
                        and (row(self.nodes, n["right"])["type_id"] == n["type_id"] or self.widens_name(n))
                        and not n["flags"] & ((0 if self.steps else 1) | (1 << 23)), "expected an immutable i64 name")
                call = row(self.nodes, n["right"])
                bound = n
            if value is not None and entry["results"]:
                call = value
            role = self.emission_role(call)
            self.lift(fn, call, scope, entry, steps, spend)
            if bound is not None and role is None:
                term = self.term(call["id"], scope)
                if call["type_id"] != n["type_id"]:
                    term = f"G.Widen32{{{term}}}" if call["type_id"] == 4 else f"G.WidenUnsigned{{{8 if call['type_id'] == 6 else 16}n, 64n, {term}}}"
                slot = self.bind(fn, bound, 10, scope, mutable=bool(bound["flags"] & 1))
                steps.append(f"G.Let{{{slot}n, G.Share{{{term}}}, ")
                continue
            require(role is not None, "expected a direct emission call")
            require(bound is None or call["type_id"] == n["type_id"], "a converted answer of a writer")
            number = self.instruct(fn, call, role, scope, entry, steps, spend, bound is not None or bool(value and entry["results"]))
            if bound is not None:
                slot = self.bind(fn, bound, 10, scope, mutable=bool(bound["flags"] & 1))
                steps.append(f"G.Let{{{slot}n, G.Share{{{number}}}, ")
            elif value is not None and entry["results"]:
                return done(leave(number))
        if place and final:
            return done(place.end)
        require(not final or not entry["results"], "missing final return")
        return done(answer())

    def widens_name(self, n):
        """Whether an i64 name starts from a narrower number. Goose needs its type written out then."""
        if not self.steps or n["type_id"] != 5 or row(self.nodes, n["right"])["type_id"] not in (4, 6, 7) or n["left"] < 0:
            return False
        label = row(self.nodes, n["left"])
        self.record(label)
        return label["kind"] == 38 and label["type_id"] == 5

    def keeps_record(self, n):
        """Whether a local holds a record of its own: a new one or a changeable copy."""
        value = row(self.nodes, n["right"]) if n["right"] >= 0 else None
        return (value is not None and self.value_parameter(n["type_id"]) and not n["flags"] & (1 << 23)
                and (value["kind"] == 26 or n["flags"] & 1 and value["kind"] in (17, 22)))

    def row_fields(self, layout, table, source):
        """Read a complete row, interpreting flags as Booleans."""
        require(layout["id"] == table["row"] and layout["fields"] == table["fields"]
                and layout["bytes"] == table["stride"], "wrong returned row layout")
        start = "G.EmptyFields{}"
        for i, (field, kind) in reversed(list(enumerate(zip(layout["fields"], layout["types"], strict=True)))):
            require(self.observe_field(row(self.nodes, field), table) == i, "wrong column order")
            start = f"G.Fields{{{i}n, {self.column_value(kind, f'G.Member{{{source}n, {i}n}}')}, {start}}}"
        return start

    def keep_record(self, fn, n, scope, entry):
        """Bind such a local. Every change of a field makes its next version."""
        value, ty = row(self.nodes, n["right"]), n["type_id"]
        require(n["left"] == n["first"] == n["third"] == -1 and value["type_id"] == ty
                and value["coerced_type"] == value["captures"] == -1, "conversion of a local record")
        layout = self.built.get(ty) or self.built_record(ty, local=True)
        self.built[ty] = layout
        if layout["types"][-1] not in TYPES:
            require(value["kind"] == 26 and not n["flags"] & 1, "expected a fixed record literal")
        steps = []
        if value["kind"] == 22:
            # The columns of the row become the fields of the record.
            tab, table = self.row_index(value, scope)
            source = self.hidden_slot(fn, -1 - n["id"], n)
            steps.append(f"G.Let{{{source}n, G.Share{{G.Index{{{tab}, {self.row_key(value, scope)}}}}}, ")
            start = self.row_fields(layout, table, source)
        else:
            start = self.term(value["id"], scope)
            if value["kind"] == 26:
                made = layout["literals"].pop()
                if made not in entry.setdefault("packed_constructors", []):
                    entry["packed_constructors"].append(made)
        slot = self.bind(fn, n, 10, scope, {"name": layout["name"]}, mutable=bool(n["flags"] & 1))
        self.drafts.setdefault(n["symbol"], {
            "id": ty, "name": layout["name"], "element": ty, "fields": layout["fields"],
            "sizes": [row(self.types, t)["size"] for t in layout["types"]], "observed": []})
        steps.append(f"G.Let{{{slot}n, G.Share{{{start}}}, ")
        return steps

    def changes_kept(self, n):
        """Whether an assignment changes a field of a local record."""
        field = row(self.nodes, n["left"])
        name = row(self.nodes, field["left"]) if field["kind"] == 21 else field
        return field["kind"] == 21 and name["kind"] == 17 and name["symbol"] in self.drafts

    def sets_field(self, n):
        """The same for a statement that is not read yet. The local has the type of a plain record."""
        field = row(self.nodes, n["left"])
        name = row(self.nodes, field["left"]) if field["kind"] == 21 else field
        return field["kind"] == 21 and name["kind"] == 17 and self.value_parameter(name["type_id"])

    def assigned(self, n):
        """The name that an assignment changes, also through a field of a local record."""
        target = row(self.nodes, n["left"])
        if self.fixed_target(target):
            return row(self.nodes, target["left"])["symbol"]
        return row(self.nodes, target["left"])["symbol"] if self.steps and self.sets_field(n) else target["symbol"]

    def copies_row(self, n):
        """Whether an immutable local starts as a copy of a row."""
        return (row(self.types, n["type_id"])["kind"] == 8 and n["right"] >= 0 and row(self.nodes, n["right"])["kind"] == 22
                and not n["flags"] & (1 | 1 << 23))

    def only_computes(self, n):
        """Whether a statement with a loop is read as one value."""
        if n["kind"] not in (27, 28, 29, 30, 36):
            return False
        inside = [*self.below(n)]
        if self.has_effects(inside):
            return n["kind"] in (28, 29, 30)
        return any(m["kind"] in (28, 29) for m in inside)

    def has_effects(self, inside):
        """Whether any of these calls adds or removes rows, or writes to a record."""
        return any(m["kind"] == 20 and (self.emission_role(m) in EMITTED or any(
            self.builtin(m, b) for b in ("push", "pop", "clear", "append", "resize"))) for m in inside)

    def compute_locals(self, fn, n, scope, entry, steps, answer, final, place=None):
        """Run such a statement as one value: the locals that it changes, and the changed fields of the record.

        If it can return, the value is a pair of a flag and either the answer
        or those parts. The statements behind it are read once.
        """
        inside = [*self.below(n)]
        names = {self.assigned(m) for m in inside if m["kind"] == 36}
        changed = sorted(self.bindings[s]["slot"] for s in names if s in scope)
        returns = any(m["kind"] == 33 for m in inside)
        require(final or not returns, "return inside a nested branch")
        if "loops" not in entry:
            self.start_loops(fn)
        receiver, written = record_slots(entry)[record_output(entry)], None
        state, parts = general_loops.state(changed), lambda value: general_loops.parts(changed, value)
        # The records as a whole, if a round calls a writer or adds rows.
        full = tuple(record_slots(entry)[i] for i in joined_records(entry) or [record_output(entry)]) if self.has_effects(inside) else ()
        if full:
            require(self.storing, "a loop that changes the record")
            written, changed = receiver, sorted({*changed, *full})
            state = general_loops.state(changed)
        elif self.written_parts(inside, receiver)[1]:
            require(self.storing, "a loop that changes the record")
            require(not returns or not entry["results"], "a loop that changes the record and returns a value")
            require(not joined_records(entry), "a loop that changes one of several written records")
            written, fields = receiver, self.changed_fields(inside, receiver, scope)
            changed = sorted({*changed, receiver})
            state = general_loops.state(changed)
            if fields is not None:
                state = general_loops.field_state(changed, receiver, fields)
                parts = lambda value: general_loops.field_parts(changed, receiver, fields, value)
        done = f"G.Pair{{G.Boolean{{False{{}}}}, {state}}}" if returns else state
        # The sentinel in place of an enclosing loop gives a loop found here a value.
        tree = self.loop_statements(fn, [n], scope.copy(), general_loops.Place(
            entry["results"], entry["loops"], end=done, loop=n, valued=returns, written=written, steps=full))
        self.open_loops[fn["id"]] = entry["loops"]
        slot = self.hidden_slot(fn, -1 - n["left"], n)
        steps.append(f"G.Let{{{slot}n, {tree}, ")
        value = f"G.Name{{{slot}n}}"
        if returns:
            value = f"G.Second{{{value}}}"
            result = value if written is not None else answer(value if entry["results"] else None)
            leave = f"G.Pair{{G.Boolean{{True{{}}}}, {result}}}" if place else f"G.Return{{{result}}}"
            steps.append(f"G.If{{G.First{{G.Name{{{slot}n}}}}, {leave}, ")
        steps.extend(f"G.Let{{{k}n, {part}, " for k, part in parts(value))

    def append_slice(self, call, scope, entry):
        """Append a whole byte slice parameter to a byte field of the record."""
        effect, args = entry["emission"], list(chain(self.nodes, call["first"]))
        self.record(row(self.nodes, call["left"]))
        require(len(args) == 2 and call["type_id"] == 0 and call["coerced_type"] == call["captures"] == -1
                and args[0]["kind"] == 21 and row(self.types, args[0]["type_id"])["flags"] == 0,
                "expected an append to a byte field")
        tab, table = self.member(args[0], scope, indexed=True)
        record, receiver, shift = self.written_place(entry, args[0])
        fields = record["fields"]
        require(table["row"] == 6 and table["mode"] == "dynamic" and args[0]["symbol"] in fields,
                "expected an append to a byte field")
        key = fields.index(args[0]["symbol"])
        require(tab == f"G.Member{{{receiver}n, {key}n}}", "append outside the written record")
        text = args[1]
        self.record(text)
        require(text["kind"] == 17 and text["symbol"] in scope and text["coerced_type"] == text["captures"] == -1
                and self.bindings[text["symbol"]]["type"] in ("const u8[:]", "u8[:]")
                and row(self.nodes, self.bindings[text["symbol"]]["node"])["kind"] == 4
                and row(self.nodes, self.bindings[text["symbol"]]["node"])["type_id"] == text["type_id"],
                "expected a byte slice parameter")
        require(effect.setdefault("code", shift + key) == shift + key, "different output fields in emission calls")
        effect["appends"].append(entry["slots"].index(self.bindings[text["symbol"]]["slot"]))
        return (f"G.Let{{{receiver}n, G.Update{{{receiver}n, {key}n, "
                f"G.Settle{{G.Append{{{tab}, G.Name{{{self.bindings[text['symbol']]['slot']}n}}}}}}}}, ")

    def branch_arms(self, n):
        """The statements of both arms of an if."""
        arms = [row(self.nodes, n[side]) if n[side] >= 0 else None for side in ("right", "third")]
        return [[] if a is None else [a] if a["kind"] != 11 else
                list(chain(self.nodes, a["first"])) if a["first"] >= 0 else [] for a in arms]

    def can_return(self, statements):
        """Whether a path through these statements ends the function."""
        return any(n["kind"] in (33, 34, 35) or n["kind"] == 27 and any(map(self.can_return, self.branch_arms(n))) for n in statements)

    def changes_local(self, n):
        """Whether an assignment changes a local name, not the number behind a reference."""
        name = row(self.nodes, n["left"])
        return name["kind"] == 17 and row(self.types, name["type_id"])["kind"] != 7

    def sets_local(self, statements):
        """Whether a path through these statements changes a local."""
        return any(n["kind"] == 36 and (self.changes_local(n) or self.steps and self.sets_field(n))
                   or n["kind"] == 27 and any(map(self.sets_local, self.branch_arms(n)))
                   or n["kind"] in (28, 29, 30) and self.steps and self.loop_sets_local(n) for n in statements)

    def loop_sets_local(self, n):
        """Whether a loop changes a local that it doesn't declare itself."""
        inside = [*self.below(n)]
        own = {m["symbol"] for m in inside if m["kind"] == 10}
        return any(m["kind"] == 36 and (self.changes_local(m) or self.sets_field(m)) and self.assigned(m) not in own
                   for m in inside)

    def always_returns(self, statements):
        """Whether every path through these statements ends the function."""
        return bool(statements) and (statements[-1]["kind"] in (33, 34, 35) or statements[-1]["kind"] == 27
                                     and all(map(self.always_returns, self.branch_arms(statements[-1]))))

    def instruct(self, fn, node, role, scope, entry, steps, spend, used):
        """Append one call's effect on the receiver. Return the term of its number."""
        joined = joined_records(entry)
        effect, receiver = entry["emission"], record_slots(entry)[record_output(entry)]
        if role != "code":
            self.record(node)
        target = row(self.symbols, node["symbol"])["node"]
        results = [5] if role in ("local", "saved") or role == "whole" and row(self.nodes, target)["left"] >= 0 else []
        if results and self.steps:
            results = [row(self.nodes, row(self.nodes, target)["left"])["type_id"]]
        require(node["coerced_type"] == node["captures"] == -1 and node["type_id"] == (results[0] if results else 0)
                and (not used or results), "expected a direct emission call")
        require(role != "code" or not used, "expected a direct emission call")
        self.emitting.append(target)
        call = self.call(node, scope, results=results, effect=not results,
                         emission={"saved": "record", "choice": "whole"}.get(role, role), owner=entry)
        self.emitting.pop()
        callee = self.functions[target]
        part = callee.get("emission", {})

        def field(key, ordinal):
            require(effect.setdefault(key, ordinal) == ordinal, "different output fields in emission calls")
            return ordinal

        def put(ordinal, value):
            return f"G.Let{{{receiver}n, G.Update{{{receiver}n, {ordinal}n, {value}}}, "

        fields = self.used_fields(target, entry)
        kind = role
        changed, moved, shift = [receiver], {}, 0
        if role == "code":
            _, receiver, shift = self.written_place(entry, row(self.nodes, node["first"]))
        elif joined:
            changed, moved = self.lent_records(node, callee, entry)
            fields = sorted(ordinal_shift(entry, i) + k for i in joined
                            for ty, k in self.field_uses[target] if ty == projected_records(entry)[i]["element"])
        if role in ("code", "choice"):
            if role == "choice":
                field("code", part["code"])
            steps.append(put(effect["code"] - shift, f"G.Settle{{{call}}}"))
            scratch = any(self.functions[k].get("writer", {}).get("scratch_blocks") for k in self.reached[target])
            if role == "code":
                kind = "constant" if scratch and len(callee["params"]) == 2 else "bytes"
            number = None
        elif role == "events":
            field("events", callee["append_field"])
            steps.append(f"G.Let{{{receiver}n, G.Share{{G.Update{{{receiver}n, {effect['events']}n, {call}}}}}, ")
            spend({effect["events"]: 1})
            number = None
        elif role == "whole" and not results and len(changed) == 1:
            receiver, = changed
            steps.append(f"G.Let{{{receiver}n, G.Share{{{call}}}, ")
            number = None
        else:
            saved = self.temporary(fn, node)
            steps.append(f"G.Let{{{saved}n, G.Share{{{call}}}, ")
            name = f"G.Name{{{saved}n}}"
            number = f"G.First{{{name}}}" if results else None
            if role == "local":
                steps.append(put(callee["append_field"], f"G.Second{{{name}}}"))
                effect["pushes"].append(callee["append_field"])
                spend({callee["append_field"]: 1})
            elif role in ("record", "saved"):
                pair = name
                if role == "saved":
                    steps.append(put(part["locals"], f"G.Second{{G.First{{{name}}}}}"))
                    effect["pushes"].append(part["locals"])
                    spend({part["locals"]: 1})
                    pair, number = f"G.Second{{{name}}}", f"G.First{{G.First{{{name}}}}}"
                steps.append(put(field("events", part["events"]), f"G.First{{{pair}}}"))
                steps.append(put(field("code", part["code"]), f"G.Settle{{G.Second{{{pair}}}}}"))
                spend({part["events"]: 1})
            else:
                for slot, value in general_loops.parts(changed, f"G.Second{{{name}}}" if results else name):
                    steps.append(f"G.Let{{{slot}n, G.Share{{{value}}}, ")
        if role == "whole":
            for key in ("events", "code"):
                if key in part:
                    field(key, moved.get(part[key], part[key]))
            for key in STEP_EFFECTS:
                if key in effect:
                    effect[key] += [moved.get(k, k) for k in part.get(key, [])]
            # The room for a slice that the callee appends comes from the caller.
            for at in part.get("appends", ()):
                given = list(chain(self.nodes, node["first"]))[at]
                binding = self.bindings.get(given["symbol"])
                require(given["kind"] == 17 and binding and binding["slot"] in entry["slots"],
                        "a called procedure appends a slice that is not a parameter")
                effect["appends"].append(entry["slots"].index(binding["slot"]))
            spend({moved.get(k, k): v for k, v in part["rows"]} if "rows" in part else
                  {part["events"]: sum(c["kind"] == "events" for c in part["calls"])})
        effect["calls"].append({"function": callee["index"], "kind": kind,
                                **({"fields": fields} if kind not in ("bytes", "constant") else {})})
        return number

    def lent_records(self, node, callee, entry):
        """The slots of the records that a call changes, and where its effects lie among the joined fields of the caller."""
        args, slots, moved = list(chain(self.nodes, node["first"])), record_slots(entry), {}
        changed = joined_records(callee) or [record_output(callee)]
        found = []
        for i in changed:
            given = args[record_positions(callee)[i]]
            slot = self.bindings[given["symbol"]]["slot"] if given["kind"] == 17 and given["symbol"] in self.bindings else None
            require(slot in slots and slots.index(slot) in joined_records(entry), "expected a written record")
            require(slot not in found, "a record handed on twice")
            found.append(slot)
            shift = ordinal_shift(entry, slots.index(slot))
            for k, _ in enumerate(projected_records(callee)[i]["fields"]):
                moved[ordinal_shift(callee, i) + k] = shift + k
        # What the callee only reads may not change under it.
        written = {record_positions(callee)[i] for i in changed}
        require(not any(a["kind"] == 17 and a["symbol"] in self.bindings and self.bindings[a["symbol"]]["slot"] in found
                        for at, a in enumerate(args) if at not in written), "a changed record handed on as a read-only one")
        return found, moved

    def is_field_writer(self, statements):
        """Find the first call in source order and look at its destination."""
        for n in statements:
            if n["kind"] == 27 and n["third"] == -1 and n["right"] >= 0:
                arm = row(self.nodes, n["right"])
                actions = list(chain(self.nodes, arm["first"]))
                if [a["kind"] for a in actions] == [33]:
                    continue
                return self.is_field_writer(actions)
            if n["kind"] == 33 and n["first"] >= 0:
                return self.is_field_writer([row(self.nodes, n["first"])])
            if n["kind"] == 27 and n["right"] >= 0:
                return self.is_field_writer(list(chain(self.nodes, row(self.nodes, n["right"])["first"])))
            if n["kind"] != 20 or n["first"] < 0 or row(self.symbols, n["symbol"])["flags"] & 64:
                return False
            arg = row(self.nodes, n["first"])
            ty = row(self.types, arg["type_id"])
            if arg["kind"] != 21 or ty["kind"] != 7:
                return False
            array = row(self.types, ty["element"])
            return array["kind"] == 5 and array["element"] == 6
        return False

    def passes_record(self, n, receiver):
        if n["first"] < 0 or row(self.symbols, n["symbol"])["flags"] & 64:
            return False
        target = row(self.nodes, row(self.symbols, n["symbol"])["node"])
        return (row(self.nodes, n["first"]).items() >= {"kind": 17, "symbol": receiver}.items()
                and target["kind"] == 3 and target["left"] == -1 and target["right"] >= 0
                and self.is_field_writer(list(chain(self.nodes, row(self.nodes, target["right"])["first"]))))

    def only_bytes(self, statements):
        """Whether every action passes a byte buffer. Any other one needs the procedure rule."""
        for n in statements:
            if n["kind"] == 33:
                if n["first"] >= 0 and not self.only_bytes([row(self.nodes, n["first"])]):
                    return False
            elif n["kind"] == 27:
                for side in ("right", "third"):
                    if n[side] >= 0 and not self.only_bytes(list(chain(self.nodes, row(self.nodes, n[side])["first"]))):
                        return False
            elif (n["kind"] != 20 or not self.is_field_writer([n])
                  or row(self.symbols, n["symbol"])["node"] in self.known):
                # The procedure rule reserves space for each use of a
                # separate writer proof, even for calls to the same writer.
                return False
        return True

    def counted(self, fn, statements, depth=4, receiver=None):
        """Position of the statement that takes the next number, or None.

        A field is saved and counted up, or another such function returns
        its number. Saved values and early returns can stand before it.
        """
        if (depth == 0 or fn["left"] < 0 or row(self.nodes, fn["left"])["type_id"] != 5
                or not statements or statements[-1]["kind"] != 33):
            return None
        for i, n in enumerate(statements[:-2]):
            if n["kind"] == 27:
                if n["third"] >= 0 or row(self.nodes, row(self.nodes, n["right"])["first"])["kind"] != 33:
                    return None
                continue
            if n["kind"] != 10 or n["right"] < 0:
                return None
            saved, follows = row(self.nodes, n["right"]), statements[i + 1]
            if (saved["kind"] == 21 and follows["kind"] == 36 and row(self.tokens, follows["token"])["text"] == "++"
                    and statements[i + 2]["kind"] == 20 and self.is_field_writer(statements[i + 2:])
                    and self.only_bytes(statements[i + 2:-1])):
                return i
            if saved["kind"] == 20 and follows["kind"] == 20 and not row(self.symbols, saved["symbol"])["flags"] & 64:
                target = row(self.nodes, row(self.symbols, saved["symbol"])["node"])
                body = list(chain(self.nodes, row(self.nodes, target["right"])["first"])) if target["right"] >= 0 else []
                if target["first"] >= 0 and self.counted(target, body, depth - 1) is not None:
                    rest = statements[i + 1:]
                    return i if (self.is_field_writer(rest) and self.only_bytes(rest[:-1])
                                 or self.passes_record(follows, receiver)) else None
        return None

    def counter_choice(self, fn, statements):
        """A cached query on the first record selects one of two counting writers of the second."""
        params = list(chain(self.nodes, fn["first"]))
        if len(params) < 2 or [n["kind"] for n in statements] != [27, 33] or statements[0]["third"] != -1:
            return False
        guard, ret = row(self.nodes, statements[0]["left"]), statements[1]
        body = list(chain(self.nodes, row(self.nodes, statements[0]["right"])["first"]))
        last = row(self.nodes, ret["first"]) if ret["first"] >= 0 else ret

        def first_argument(call, param):
            return (call["kind"] == 20 and call["first"] >= 0 and not row(self.symbols, call["symbol"])["flags"] & 64
                    and row(self.nodes, call["first"]).items() >= {"kind": 17, "symbol": param["symbol"]}.items())

        if not first_argument(guard, params[0]) or not first_argument(last, params[1]) or last["next"] != -1:
            return False
        target = row(self.nodes, row(self.symbols, last["symbol"])["node"])
        inner = list(chain(self.nodes, row(self.nodes, target["right"])["first"])) if target["right"] >= 0 else []
        return self.counted(fn, body, receiver=params[1]["symbol"]) is not None and self.counted(target, inner) is not None

    def queried_counter(self, fn, statements, scope, entry):
        """Run the query once, then count in the selected arm.

        The query returns the first record with its new cache. Neither arm
        gets that record, so both hand it on as the query left it.
        """
        choice, ret = statements
        records = record_slots(entry)
        self.record(choice)
        guard = row(self.nodes, choice["left"])
        body = row(self.nodes, choice["right"])
        self.record(guard)
        self.record(body)
        require(guard["coerced_type"] == guard["captures"] == -1 and choice["type_id"] == 0 and choice["coerced_type"] == choice["captures"] == -1
                and guard["type_id"] == 1 and body["kind"] == 11, "expected a condition on a cached query")
        self.revising.add(fn["id"])
        entry["emission"] = {"allocates": False, "record": 1}
        query = self.call(guard, scope, forward=(fn, None), paired=True)
        self.revising.remove(fn["id"])
        slot = self.temporary(fn, guard)
        query = f"G.Let{{{slot}n, {query},\n    G.Let{{{records[0]}n, G.Second{{G.Name{{{slot}n}}}},\n    "
        yes = self.field_counter(fn, list(chain(self.nodes, body["first"])), scope, entry)
        self.record(ret)
        source = row(self.nodes, ret["first"])
        self.record(source)
        require(ret["symbol"] == fn["symbol"] and source["type_id"] == 5
                and source["coerced_type"] == source["captures"] == -1, "expected return of a counting writer")
        call = self.call(source, scope, counting=True)
        target = self.functions[row(self.symbols, source["symbol"])["node"]]
        effect, nested = entry["emission"], target["emission"]
        require(all(effect[k] == nested[k] for k in ("code", "counted")), "different output fields in writer branches")
        if "search" in nested:
            effect["search"] = nested["search"]
        taken = self.temporary(fn, source)
        no = (f"G.Let{{{taken}n, {call},\n    G.Return{{G.Pair{{G.First{{G.Name{{{taken}n}}}}, "
              f"G.Pair{{G.Name{{{records[0]}n}}, G.Second{{G.Name{{{taken}n}}}}}}}}}}}}")
        self.output_field(entry, reads=True)
        # The inputs name a field by its number alone.
        require({f["ordinal"] for f in entry["projected"]["observed"]}.isdisjoint(
            {effect[k] for k in ("code", "counted", "search") if k in effect}), "expected different fields in the two records")
        # The links bound the query. The search has the bound of its own table.
        searched = [records[1], effect["search"]] if "search" in effect else None
        require(entry.pop("walks", None) == (searched and [entry.get("walk"), searched])
                and entry.get("walk", [records[0]])[0] == records[0], "expected one table walk in the query and one in the writer")
        return f"{query}G.If{{G.First{{G.Name{{{slot}n}}}}, G.Block{{{yes}}},\n    {no}}}}}}}"

    def field_counter(self, fn, statements, scope, entry):
        """Take the next number of an i64 field, append text and return the number.

        The number is bound before the update and every append comes after
        it, so a later read of the counter sees the new value. A number from
        another writer comes with that writer's final record.
        """
        position = entry.get("emission", {}).get("record", 0)
        receiver = list(chain(self.nodes, fn["first"]))[position]["symbol"]
        at = self.counted(fn, statements, receiver=receiver if position else None)
        before, saved, ret = statements[:at], statements[at], statements[-1]
        # A query on the first record can stand before the writes to the second.
        effect = entry.get("emission", {"allocates": False})
        record = record_slots(entry)[position]
        final = f"G.Pair{{G.Name{{{record_slots(entry)[0]}n}}, %s}}" if position else "%s"
        opening = []

        def number(n):
            require(n["type_id"] == 5 and n["coerced_type"] == n["captures"] == -1
                    and not n["flags"] & (1 | 1 << 23), "expected an immutable saved number")

        for n in before:
            self.record(n)
            if n["kind"] == 10:
                number(n)
                value = self.term(n["right"], scope)
                opening.append(f"G.Let{{{self.bind(fn, n, 10, scope)}n, {value}")
                continue
            guard = self.term(n["left"], scope)
            block = row(self.nodes, n["right"])
            self.record(block)
            leave, = chain(self.nodes, block["first"])
            self.record(leave)
            value = row(self.nodes, leave["first"])
            require(row(self.nodes, n["left"])["type_id"] == 1 and block["kind"] == 11
                    and leave["kind"] == 33 and leave["symbol"] == fn["symbol"] and value["next"] == -1
                    and value["type_id"] == 5, "expected an early return of a number")
            opening.append(f"G.If{{{guard}, G.Block{{G.Return{{G.Pair{{{self.term(value['id'], scope)}, {final % f'G.Name{{{record}n}}'}}}}}}}")
        number(saved)
        source = row(self.nodes, saved["right"])
        if source["kind"] == 20:
            self.record(source)
            args = list(chain(self.nodes, source["first"]))
            require(source["type_id"] == 5 and source["coerced_type"] == source["captures"] == -1
                    and len(args) == 1 and args[0]["kind"] == 17
                    and args[0]["symbol"] == receiver, "expected a counting writer of the same record")
            initial = self.call(source, scope, counting=True)
            target = self.functions[row(self.symbols, source["symbol"])["node"]]
            counted, code = target["emission"]["counted"], target["emission"]["code"]
            effect["code"] = code
            taken = self.temporary(fn, source)
            slot = self.bind(fn, saved, 10, scope)
            opening += [f"G.Let{{{taken}n, {initial}", f"G.Let{{{record}n, G.Second{{G.Name{{{taken}n}}}}",
                        f"G.Let{{{slot}n, G.First{{G.Name{{{taken}n}}}}"]
            writes = statements[at + 1:-1]
        else:
            step, writes = statements[at + 1], statements[at + 2:-1]
            initial = self.term(saved["right"], scope)
            slot = self.bind(fn, saved, 10, scope)
            self.editable.add(record)
            update = self.edit_action(step, scope, record)
            self.editable.remove(record)
            base, counted, projected = self.member(source, scope)
            target = self.member(row(self.nodes, step["left"]), scope)
            require(projected and base == record and target[:2] == (record, counted), "expected one step of the saved field")
            opening += [f"G.Let{{{slot}n, {initial}", f"G.Let{{{record}n, {update}"]
        self.record(ret)
        value = row(self.nodes, ret["first"])
        require(ret["symbol"] == fn["symbol"] and value["kind"] == 17 and value["next"] == -1
                and value["symbol"] == saved["symbol"], "expected return of the saved number")
        answer = self.term(value["id"], scope)
        text = self.temporary(fn, fn)
        entry["emission"] = effect
        effect.update(sequence=text, counted=counted)
        reads = []
        tree = self.field_actions(fn, writes, scope, text, reads, tail=False, after=lambda: (
            "G.Return{G.Pair{" + answer + ", " + final % f"G.Update{{{record}n, {effect['code']}n, G.Name{{{text}n}}}}" + "}}"))
        self.output_field(entry, reads=bool(before) or bool(entry["index"]))
        self.stable_reads(fn, reads, entry)
        if before:
            others = [f["ordinal"] for f in projected_records(entry)[position]["observed"]
                      if "table" in f and f["ordinal"] != effect["code"]]
            require(len(others) == 1, "expected a search of one table before the count")
            effect["search"], = others
        opening.append(f"G.Let{{{text}n, G.Member{{{record}n, {effect['code']}n}}")
        return ",\n    ".join([*opening, tree]) + "}" * len(opening)

    def stable_reads(self, fn, reads, entry):
        """No condition or argument between two appends can read the output."""
        position = entry["emission"].get("record", 0)
        receiver = list(chain(self.nodes, fn["first"]))[position]["symbol"]
        for n in reads:
            self.unchanged_read(n, receiver, projected_records(entry)[position]["fields"][entry["emission"]["code"]])

    def output_field(self, entry, reads=False):
        """The appended byte array has to be the only observed table.

        With `reads`, saved values can also read other tables of the record.
        """
        code = entry["emission"].get("code")
        tables = [f for f in projected_records(entry)[entry["emission"].get("record", 0)]["observed"] if "table" in f]
        output = [f for f in tables if f["ordinal"] == code]
        require(len(output) == 1 and output[0]["table"]["mode"] == "dynamic" and output[0]["table"]["row"] == 6
                and (reads or tables == output)
                and not any(f["table"].get("append") for f in tables), "unexpected output field")

    def field_actions(self, fn, statements, scope, out, reads, tail=True, after=None):
        """Thread one byte field through calls and conditions in source order.

        Only an arm in tail position can return, so no call after a
        condition is ever skipped without its guard. The expression made by
        `after` follows the last append.
        """
        name = f"G.Name{{{out}n}}"
        if not statements:
            return after() if after else name
        n, *rest = statements
        self.record(n)
        require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1, "unexpected field writer result")
        if n["kind"] == 33:
            require(tail and not rest and n["symbol"] == fn["symbol"], "expected a final return of the same writer")
            if n["first"] < 0:
                return f"G.Return{{{name}}}"
            last = row(self.nodes, n["first"])
            require(last["kind"] == 27 and last["next"] == -1, "expected return of a final writer condition")
            return f"G.Return{{{self.field_actions(fn, [last], scope, out, reads)}}}"
        if n["kind"] == 20:
            # The callee gets the field with every byte written so far.
            args = list(chain(self.nodes, n["first"]))
            reads += args[1:]
            passed = bool(args) and args[0]["kind"] == 17
            if passed:
                self.appending.add(row(self.symbols, n["symbol"])["node"])
            call = self.call(n, scope, results=[], effect=True, emission="text" if passed else "code", prior=out,
                             owner=self.functions[fn["id"]])
            return f"G.Let{{{out}n, {call},\n    {self.field_actions(fn, rest, scope, out, reads, tail, after)}}}" if rest or after else call
        require(n["kind"] == 27 and row(self.nodes, n["left"])["type_id"] == 1, "expected a field writer call")
        guard = self.term(n["left"], scope)
        reads.append(row(self.nodes, n["left"]))
        arms = []
        for side in ("right", "third"):
            if side == "third" and n[side] == -1:
                arms.append(None)
                continue
            body = row(self.nodes, n[side])
            self.record(body)
            actions = list(chain(self.nodes, body["first"]))
            returns = bool(actions) and actions[-1]["kind"] == 33 and actions[-1]["first"] < 0
            require(body["kind"] == 11 and body["type_id"] == (-1 if returns else 0)
                    and body["coerced_type"] == body["captures"] == -1, "expected a field writer block")
            arms.append(actions)
        yes, no = arms
        if no is None and yes and yes[-1]["kind"] == 33 and yes[-1]["first"] < 0:
            require(tail, "return below an enclosing condition")
            return (f"G.If{{{guard}, G.Block{{{self.field_actions(fn, yes, scope, out, reads)}}}, "
                    f"{self.field_actions(fn, rest, scope, out, reads)}}}")
        final = tail and not rest
        first = f"G.Block{{{self.field_actions(fn, yes, scope, out, reads, final)}}}"
        second = name if no is None else f"G.Block{{{self.field_actions(fn, no, scope, out, reads, final)}}}"
        choice = f"G.If{{{guard}, {first}, {second}}}"
        return f"G.Let{{{out}n, {choice},\n    {self.field_actions(fn, rest, scope, out, reads, tail, after)}}}" if rest or after else choice

    def unchanged_read(self, n, receiver, output):
        """Reject an operand that can read the output field.

        The record keeps the bytes it had on entry, and only the threaded
        field has the later ones. Other fields never change.
        """
        if n["kind"] == 21:
            deref = row(self.nodes, n["left"])
            if deref["kind"] == 18 and row(self.nodes, deref["left"]).items() >= {"kind": 17, "symbol": receiver}.items():
                require(n["symbol"] != output, "read of the output field between appends")
                return
        require(n["kind"] != 17 or n["symbol"] != receiver, "record used between appends")
        for side in ("left", "right", "third"):
            if n[side] >= 0:
                self.unchanged_read(row(self.nodes, n[side]), receiver, output)
        for item in chain(self.nodes, n["first"]):
            self.unchanged_read(item, receiver, output)

    def field_writer(self, fn, statements, scope, entry):
        """A sequence of appends to one byte array referenced by a record."""
        slot = self.temporary(fn, fn)
        effect = entry["emission"] = {"allocates": False, "sequence": slot}
        reads = []
        tree = self.field_actions(fn, statements, scope, slot, reads)
        self.output_field(entry)
        self.stable_reads(fn, reads, entry)
        return f"G.Let{{{slot}n, G.Member{{{entry['slots'][0]}n, {effect['code']}n}},\n    {tree}}}"

    def record_writer(self, fn, statements, scope, entry):
        """A guarded table append and a byte writer borrow disjoint fields.

        A saved-index producer, if present, must append to a third field.
        No subsequent call may read its old length or overwrite its result.
        """
        allocates = len(statements) == 4
        record = entry["projected"]
        effect = entry["emission"] = {"allocates": allocates}

        def direct(node, role, prior=None):
            self.record(node)
            require(node["kind"] == 20 and node["coerced_type"] == node["captures"] == -1,
                    "expected a direct emission call")
            args = list(chain(self.nodes, node["first"]))
            require(args and all(arg["kind"] in (12, 17) for arg in args[1:]),
                    "expected scalar names or literals in emission call")
            result = [5] if role == "local" else []
            call = self.call(node, scope, results=result, effect=not result, emission=role, prior=prior, owner=entry)
            callee = self.functions.get(row(self.symbols, node["symbol"])["node"])
            require(callee, "expected a direct emission call")
            require(callee["params"][1:] and all(ty == 5 for ty in callee["params"][1:])
                    and node["type_id"] == (5 if result else 0), "invalid emission call type")
            return call, callee

        if len(statements) >= 3 and statements[-1]["kind"] == 20:
            require(not entry["results"] and entry["params"][1:] == [5], "expected an i64 selector")
            slot = self.next_slot()
            self.bindings[-1 - fn["id"]] = {"slot": slot, "type": "effect", "owner": fn["id"],
                                               "name": None, "node": fn["id"]}

            def pair(actions):
                left, right = actions
                a, first = direct(left, "code")
                b, second = direct(right, "code", prior=slot)
                sequence = [first["index"], second["index"]]
                require(len(first["params"]) == len(second["params"]) == 2
                        and effect.setdefault("pair", sequence) == sequence,
                        "expected the same two unary field writers")
                return f"G.Let{{{slot}n, {a}, {b}}}"

            # Resolve the shared destination from the mandatory fallthrough.
            tree = pair(statements[-2:])
            for branch in reversed(statements[:-2]):
                self.record(branch)
                body = row(self.nodes, branch["right"])
                self.record(body)
                require(branch["kind"] == 27 and branch["type_id"] == 0 and branch["third"] == -1
                        and branch["coerced_type"] == branch["captures"] == -1
                        and body["kind"] == 11 and row(self.nodes, branch["left"])["type_id"] == 1,
                        "expected guarded field writes")
                *actions, ret = chain(self.nodes, body["first"])
                self.record(ret)
                require(ret["kind"] == 33 and ret["first"] == -1 and ret["symbol"] == fn["symbol"]
                        and ret["type_id"] == 0 and len(actions) in (0, 2), "expected early field return")
                guard = self.term(branch["left"], scope)
                old = f"G.Member{{{entry['slots'][0]}n, {effect['code']}n}}"
                result = pair(actions) if actions else old
                tree = f"G.If{{{guard}, G.Block{{G.Return{{{result}}}}}, {tree}}}"
            field, = [f for f in record["observed"] if f["ordinal"] == effect["code"]]
            require(self.emitting or len(record["observed"]) == 1, "unexpected output field")
            table = field["table"]
            require(field["ordinal"] == effect["code"] and table["mode"] == "dynamic"
                    and table["row"] == 6 and not table.get("append"), "unexpected output field")
            effect["capacity"] = 12
            return tree

        if len(statements) == 1:
            ret, = statements
            test = row(self.nodes, ret["first"])
            self.record(ret)
            self.record(test)
            require(ret["kind"] == 33 and ret["symbol"] == fn["symbol"] and ret["type_id"] == 0
                    and test["kind"] == 27 and test["next"] == -1 and test["type_id"] == 0
                    and test["coerced_type"] == test["captures"] == -1
                    and row(self.nodes, test["left"])["type_id"] == 1 and not entry["results"],
                    "expected return of a field writer choice")
            guard = self.term(test["left"], scope)
            terms, targets = [], []
            for side in ("right", "third"):
                body = row(self.nodes, test[side])
                self.record(body)
                require(body["kind"] == 11 and body["type_id"] == 0
                        and body["coerced_type"] == body["captures"] == -1,
                        "expected a field writer block")
                stmt, = chain(self.nodes, body["first"])
                call, target = direct(stmt, "code")
                require(len(target["params"]) == 2, "expected a single i64 operand")
                terms.append(f"G.Block{{{call}}}")
                targets.append(target["index"])
            field, = [f for f in record["observed"] if f["ordinal"] == effect["code"]]
            require(self.emitting or len(record["observed"]) == 1, "unexpected output field")
            table = field["table"]
            require(field["ordinal"] == effect["code"] and table["mode"] == "dynamic"
                    and table["row"] == 6 and not table.get("append"), "unexpected output field")
            effect.update(branches=targets, capacity=11)
            return f"G.Return{{G.If{{{guard}, {terms[0]}, {terms[1]}}}}}"

        before, send = statements[1:3] if allocates else statements
        require(entry["results"] == ([5] if allocates else []) and
                send["type_id"] == before["type_id"] == 0, "wrong emission result")
        if allocates:
            saved, ret = statements[0], statements[-1]
            require(saved["type_id"] == 5 and not saved["flags"] & (1 | (1 << 23)),
                    "expected an immutable saved index")
            allocation, local = direct(row(self.nodes, saved["right"]), "local")
            effect["locals"] = local["append_field"]
            slot = self.bind(fn, saved, 10, scope)
            self.record(ret)
            returned = row(self.nodes, ret["first"])
            require(ret["symbol"] == fn["symbol"] and returned["next"] == -1 and returned["kind"] == 17
                    and returned["symbol"] == saved["symbol"] and returned["type_id"] == 5,
                    "expected return of the saved index")
            self.term(returned["id"], scope)
        guard = None
        if before["kind"] == 27:
            self.record(before)
            body = row(self.nodes, before["right"])
            self.record(body)
            require(before["third"] == -1 and body["kind"] == 11 and row(self.nodes, before["left"])["type_id"] == 1,
                    "expected a guarded event call")
            guard = self.term(before["left"], scope)
            before, = chain(self.nodes, body["first"])
        update, events = direct(before, "events")
        effect["events"] = events["append_field"]
        if guard:
            old = f"G.Member{{{entry['slots'][0]}n, {effect['events']}n}}"
            update = f"G.If{{{guard}, {update}, {old}}}"
        output, writer = direct(send, "code")
        effect["writer"] = writer["index"]
        require(len(writer["params"]) in (2, 3), "expected a byte or instruction writer")
        effect["capacity"] = 1 if len(writer["params"]) == 2 else 11
        expected = {effect[k] for k in ("events", "code", "locals") if k in effect}
        tables = {field["ordinal"]: field["table"] for field in record["observed"] if field.get("table")}
        inside = self.functions[next(iter(self.functions))].get("emission", {}).get("procedure")
        require(len(expected) == 2 + allocates
                and (expected <= tables.keys() if inside else expected == tables.keys())
                and all(t["mode"] == "dynamic" for t in tables.values())
                and tables[effect["code"]]["row"] == 6 and tables[effect["events"]]["stride"] == 9
                and (not allocates or tables[effect["locals"]]["row"] == 5), "unrelated emission table")
        pair = f"G.Pair{{{update}, {output}}}"
        if not allocates:
            return pair
        tmp = self.next_slot()
        self.bindings[-1-saved["id"]] = {"slot": tmp, "type": "effect", "owner": fn["id"],
                                         "name": None, "node": saved["id"]}
        return (f"G.Let{{{tmp}n, {allocation}, G.Let{{{slot}n, G.First{{G.Name{{{tmp}n}}}}, "
                f"G.Pair{{G.Name{{{tmp}n}}, {pair}}}}}}}")

    def is_guarded_push(self, statements):
        if len(statements) != 1 or statements[0]["kind"] != 33 or statements[0]["first"] < 0:
            return False
        test = row(self.nodes, statements[0]["first"])
        if test["kind"] != 27 or test["right"] < 0:
            return False
        arm = row(self.nodes, test["right"])
        if arm["kind"] != 11 or arm["first"] < 0:
            return False
        call = row(self.nodes, arm["first"])
        return call["kind"] == 20 and row(self.tokens, call["token"])["text"] == "push"

    def guarded_push(self, fn, ret, scope, entry):
        test = row(self.nodes, ret["first"])
        arm = row(self.nodes, test["right"])
        call = row(self.nodes, arm["first"])
        for node in (ret, test, arm, call):
            self.record(node)
            require(node["coerced_type"] == node["captures"] == node["next"] == -1,
                    "expected one conditional append")
        require(ret["symbol"] == fn["symbol"] and test["type_id"] == 0 and test["third"] == -1
                and row(self.nodes, test["left"])["type_id"] == 1, "wrong conditional append guard")
        guard = self.term(test["left"], scope)
        receiver, item, tab, table = self.push_target(call, scope)
        require(table["fields"], "expected a mutable dynamic record array")
        payload = self.push_item(item, table, scope, entry)
        entry["append_field"] = entry["projected"]["fields"].index(receiver["symbol"])
        table["append"] = True
        for part in chain(self.nodes, item["first"]):
            self.observe_column(part, table)
        return f"G.If{{{guard}, G.PushRow{{{tab}, {payload}}}, {tab}}}"

    def push_target(self, call, scope):
        """Resolve the builtin and its receiver. The returned reference is unused."""
        label = row(self.nodes, call["left"])
        sym = row(self.symbols, call["symbol"])
        args = list(chain(self.nodes, call["first"]))
        require(self.record(label)["text"] == "push" and label["kind"] == 17
                and label["symbol"] == sym["id"] and sym["flags"] == 65 and sym["node"] == -1
                and row(self.tokens, sym["name_token"])["text"] == "push" and len(args) == 2,
                "expected the two-argument push builtin")
        receiver, item = args
        tab, table = self.member(receiver, scope, indexed=True)
        result = row(self.types, call["type_id"])
        require((table["mode"] == "dynamic" or self.steps and table["mode"] == "inline")
                and row(self.types, receiver["type_id"])["flags"] == 0
                and result["kind"] == 7 and result["element"] == table["row"] and result["flags"] == 0,
                "expected a mutable dynamic array")
        return receiver, item, tab, table

    def push_return(self, fn, statements, scope):
        """Return the saved index and the updated table as a single outcome."""
        saved, call, ret = statements
        entry = self.functions[fn["id"]]
        require(entry["results"] == [5], "expected an i64 append index")
        slot, initial, tab, payload = self.saved_append(fn, entry, saved, call, scope)
        self.record(ret)
        value = row(self.nodes, ret["first"])
        require(ret["kind"] == 33 and ret["symbol"] == fn["symbol"] and value["next"] == -1
                and value["kind"] == 17 and value["symbol"] == saved["symbol"]
                and value["type_id"] == 5, "expected return of the saved append index")
        index = self.term(value["id"], scope)
        update = f"G.PushRow{{{tab}, {payload}}}"
        return f"G.Let{{{slot}n, {initial}, G.Return{{G.Pair{{{index}, {update}}}}}}}"

    def saved_append(self, fn, entry, saved, call, scope):
        require(entry.get("projected")
                and row(self.types, entry["params"][0])["flags"] == 0
                and saved["type_id"] == 5 and not saved["flags"] & (1 | (1 << 23)),
                "expected an append with a saved i64 index")
        init = row(self.nodes, saved["right"])
        length = init
        if init["kind"] == 19:
            require(self.record(init)["text"] == "+" and init["integer"] == 21
                    and row(self.nodes, init["left"])["kind"] == 21, "expected a record offset")
            length = row(self.nodes, init["right"])
        require(init["type_id"] == 5 and length["kind"] == 20 and self.record(length)["text"] == "len"
                and row(self.symbols, length["symbol"])["flags"] == 65, "expected a saved table length")
        initial = self.term(init["id"], scope)
        slot = self.bind(fn, saved, 10, scope)
        label = row(self.nodes, call["left"])
        sym = row(self.symbols, call["symbol"])
        args = list(chain(self.nodes, call["first"]))
        require(self.record(call)["text"] == self.record(label)["text"] == "push"
                and label["kind"] == 17 and label["symbol"] == call["symbol"]
                and sym["flags"] == 65 and sym["node"] == -1
                and row(self.tokens, sym["name_token"])["text"] == "push"
                and call["coerced_type"] == call["captures"] == -1 and len(args) == 2,
                "expected the two-argument push builtin")
        receiver, item = args
        tab, table = self.member(receiver, scope, indexed=True)
        owner = row(self.nodes, row(self.nodes, receiver["left"])["left"])
        # The length read has already registered the table in the
        # observed fields of its owner. Match the IR links, not names.
        source = row(self.nodes, length["first"])
        if source["kind"] == 18:
            source = row(self.nodes, source["left"])
        source_owner = row(self.nodes, row(self.nodes, source["left"])["left"])
        result = row(self.types, call["type_id"])
        require(owner["symbol"] == source_owner["symbol"] == row(self.nodes, fn["first"])["symbol"]
                and receiver["symbol"] == source["symbol"]
                and table["mode"] in ("inline", "dynamic")
                and row(self.types, receiver["type_id"])["flags"] == 0
                and result["kind"] == 7 and result["element"] == table["row"] and result["flags"] == 0,
                "push must update the mutable table whose length was saved")
        require(table["row"] != 4, "a narrowed push cannot return its index")
        payload = self.push_item(item, table, scope, entry)
        # Bind every destination column, even when the source never reads it.
        entry["append_field"] = entry["projected"]["fields"].index(receiver["symbol"])
        table["append"] = True
        if table["row"] == 5:
            table["columns"] = [{"name": "value", "type": 5, "offset": 0, "ordinal": 0}]
        elif "row_argument" in entry:
            for field in table["fields"]:
                self.observe_field(row(self.nodes, field), table)
        else:
            for part in chain(self.nodes, item["first"]):
                self.observe_column(part, table)
        return slot, initial, tab, payload

    def chain_body(self, fn, statements, scope, entry):
        """A borrowed row survives two writes and an intervening successor walk."""
        early, borrow, tail, branch, last, nxt, loop, finish = statements
        get = lambda i: row(self.nodes, i)

        def action(n, kind):
            self.record(n)
            require(n["kind"] == kind and n["coerced_type"] == n["captures"] == -1,
                    "invalid chain action")
            return n

        def arm(test, side, kind):
            block = action(get(test[side]), 11)
            item = action(get(block["first"]), kind)
            require(item["next"] == -1, "expected one chain action")
            return item

        def guard(n, op, slot):
            action(n, 28 if n is loop else 27)
            condition = self.term(n["left"], scope)
            require(n["type_id"] == 0 and
                    condition == f"G.Binary{{S.{op}{{}}, G.Name{{{slot}n}}, G.Integer{{0n}}}}",
                    "expected a signed chain comparison")
            return condition

        def field(n, base):
            action(n, 21)
            require(n["type_id"] == 4, "expected an i32 link")
            owner = get(n["left"])
            if base is borrow:
                action(owner, 18)
                name = action(get(owner["left"]), 17)
                require(owner["type_id"] == tab["row"] and owner["integer"] == 23 and
                        name["symbol"] == borrow["symbol"] and name["type_id"] == borrow["type_id"],
                        "wrong borrowed row")
            else:
                other, t = self.row_index(owner, scope)
                require(t is tab and other == table and self.row_key(owner, scope) == base,
                        "wrong table or link index")
            return self.observe_column(n, tab)

        def write(n, base, slot):
            action(n, 36)
            require(n["symbol"] == -1 and n["type_id"] == 0 and n["integer"] == 36
                    and self.record(n)["text"] == "=", "expected chain field assignment")
            value = self.term(n["right"], scope)
            cast = action(get(get(n["right"])["right"]), 38)
            require(value == f"G.Cast32{{G.Name{{{slot}n}}}}" and cast["type_id"] == 4
                    and self.record(cast)["text"] == "i32", "expected a checked cast of a link")
            return field(get(n["left"]), base)

        def local(v, ty, slot, ref=None):
            require(v["type_id"] == ty and not v["flags"] & (1 << 23) and
                    self.bind(fn, v, 10, scope, ref, slot >= 5) == slot, "wrong link binding")

        skip = guard(early, "SignedLt", 2)
        ret = arm(early, "right", 33)
        require(early["third"] == ret["first"] == -1 and ret["symbol"] == fn["symbol"],
                "expected a bare return on a negative child")
        addr = action(get(borrow["right"]), 18)
        index = get(addr["left"])
        table, tab = self.row_index(index, scope)
        root = entry["projected"]
        require(len(root["observed"]) == 1 and root["observed"][0].get("table") is tab
                and row(self.types, root["observed"][0]["type"])["flags"] == 0
                and tab["mode"] == "dynamic" and self.row_key(index, scope) == "G.Name{1n}",
                "expected an exclusive parent table")
        ref = row(self.types, borrow["type_id"])
        self.components[ref["id"]] = ref
        require(addr["integer"] == 49 and addr["type_id"] == ref["id"] and
                (ref["kind"], ref["element"], ref["flags"], ref["size"]) == (7, tab["row"], 0, 4),
                "expected an exclusive parent row")
        require(addr["token"] == index["token"] and addr["symbol"] == -1 and ref["storage"] == 0
                and ref["tail"] == ref["length_storage"] == -1, "invalid parent row borrow")
        name = self.record(get(row(self.types, tab["row"])["declaration"]))["text"]
        local(borrow, ref["id"], 3, {"name": f"{name}&"})
        old = field(get(tail["right"]), borrow)
        local(tail, 4, 4)
        empty = guard(branch, "SignedLt32", 4)
        first = write(arm(branch, "right", 36), borrow, 2)
        patch = write(arm(branch, "third", 36), "G.Widen32{G.Name{4n}}", 2)
        require(self.term(last["right"], scope) == "G.Name{2n}", "wrong first child")
        local(last, 5, 5)
        key = field(get(nxt["right"]), "G.Name{5n}")
        local(nxt, 4, 6)
        guard(loop, "SignedGe32", 6)
        block = action(get(loop["right"]), 11)
        step = action(get(block["first"]), 36)
        reload = action(get(step["next"]), 36)
        require(loop["third"] == reload["next"] == -1 and step["integer"] == reload["integer"] == 36
                and self.local_assign(step, scope) == (5, "G.Widen32{G.Name{6n}}")
                and self.local_assign(reload, scope)[0] == 6
                and field(get(reload["right"]), "G.Name{5n}") == key, "wrong cursor or successor reload")
        end = write(finish, borrow, 5)
        require(len(self.functions) == 1 and not self.globals, "unexpected call or global in chain update")

        def change(base, pos, column, value):
            return (f"G.Revise{{{base}, G.Pair{{{pos}, G.Pair{{G.Integer{{{column}n}}, "
                    f"G.Cast32{{{value}}}}}}}}}")

        # A fresh load immediately precedes every test. No writes occur
        # between the test and the advance, so both may use this same read.
        subject = f"G.Column{{{table}, G.Pair{{G.Name{{1n}}, G.Integer{{{old}n}}}}}}"
        head = change(table, "G.Name{1n}", first, "G.Name{2n}")
        link = change(table, "G.Widen32{G.Name{4n}}", patch, "G.Name{2n}")
        updated = f"G.If{{{empty}, {head}, {link}}}"
        read = f"G.Column{{G.Name{{3n}}, G.Pair{{G.Name{{5n}}, G.Integer{{{key}n}}}}}}"
        test = f"G.Binary{{S.SignedGe32{{}}, {read}, G.Integer{{0n}}}}"
        bound = root["observed"][0]["ordinal"]
        walk = (f"G.Walk{{0n, {bound}n, 5n, {test}, G.Boolean{{False{{}}}}, G.Abort{{}}, "
                f"G.Widen32{{{read}}}, G.Name{{5n}}}}")
        result = change("G.Name{3n}", "G.Name{1n}", end, f"G.Let{{5n, G.Name{{2n}}, {walk}}}")
        return (f"G.If{{{skip}, G.Return{{{table}}}, G.Let{{4n, {subject}, "
                f"G.Let{{3n, {updated}, G.Return{{{result}}}}}}}}}")

    def link_body(self, fn, statements, scope, entry, cells):
        """Thread one table and the disjoint list endpoints through a tail update."""
        def action(node, kind):
            token = self.record(node)
            require(node["kind"] == kind and node["coerced_type"] == node["captures"] == -1,
                    "invalid list action")
            return token

        def arm(test, side):
            block = row(self.nodes, test[side])
            action(block, 11)
            item = row(self.nodes, block["first"])
            require(item["next"] == -1, "expected one list action per branch")
            return item

        def negative(test, subject):
            action(test, 27)
            guard = self.term(test["left"], scope)
            require(test["type_id"] == 0 and guard == f"G.Binary{{S.SignedLt{{}}, {subject}, G.Integer{{0n}}}}",
                    "wrong list sentinel test")
            return guard

        def assignment(node, op="="):
            token = action(node, 36)
            require(node["symbol"] == -1 and node["type_id"] == 0 and token["text"] == op
                    and node["integer"] == token["kind"] == (36 if op == "=" else 26),
                    "expected a built-in list assignment")
            lhs, rhs = row(self.nodes, node["left"]), row(self.nodes, node["right"])
            require(lhs["coerced_type"] == lhs["captures"] == rhs["coerced_type"] == rhs["captures"] == -1,
                    "list assignment conversion")
            return lhs, self.term(rhs["id"], scope)

        def endpoint(node, ordinal):
            if cells:
                action(node, 17)
                require(node["symbol"] in scope and self.bindings[node["symbol"]]["slot"] == ordinal + 1
                        and node["type_id"] == entry["params"][ordinal + 1], "wrong list cell")
            else:
                require(node["type_id"] == 5 and self.member(node, scope) == (1, ordinal, True),
                        "wrong list field")

        def pair(x, y):
            return f"G.Pair{{{x}, {y}}}"

        first, last = ("G.Name{1n}", "G.Name{2n}") if cells else ("G.Member{1n, 0n}", "G.Member{1n, 1n}")
        if cells:
            require(len(statements) == 3, "expected early exit, link and final assignment")
            skip, test, finish = statements
            early = negative(skip, "G.Name{3n}")
            ret = arm(skip, "right")
            action(ret, 33)
            require(skip["third"] == ret["first"] == -1 and ret["symbol"] == fn["symbol"],
                    "expected a bare return on a negative node")
        else:
            saved, call, test, finish, increment = statements
            slot, length, pushed, payload = self.saved_append(fn, entry, saved, call, scope)
            require(slot == 3 and length == f"G.Length{{{pushed}}}" and
                    payload == "G.RowCell{G.Name{2n}, G.RowCell{G.MaskWord{64n}, G.EmptyRow{}}}",
                    "expected a two-word list item with a negative next index")
        guard = negative(test, first if cells else last)
        head, start = assignment(arm(test, "right"))
        endpoint(head, 0)
        dest, value = assignment(arm(test, "third"))
        action(dest, 21)
        index = row(self.nodes, dest["left"])
        tab, table = self.row_index(index, scope)
        column = self.observe_column(dest, table)
        root = entry["projected"]
        require(len(root["observed"]) == 1 and root["observed"][0].get("table") is table
                and row(self.types, root["observed"][0]["type"])["flags"] == 0
                and self.row_key(index, scope) == last and table["mode"] == ("dynamic" if cells else "inline")
                and dest["type_id"] == (4 if cells else 5), "wrong list tail destination")
        end, new = assignment(finish)
        endpoint(end, 1)
        require(start == new == "G.Name{3n}" and value == (f"G.Cast32{{{new}}}" if cells else new),
                "list updates disagree on the new index")
        current, result = tab, new
        if cells:
            cast = row(self.nodes, row(self.nodes, arm(test, "third")["right"])["right"])
            require(action(cast, 38)["text"] == "i32" and cast["type_id"] == 4, "wrong list cast")
        else:
            count, one = assignment(increment, "+=")
            endpoint(count, 2)
            require(column == 1 and pushed == tab and one == "G.Integer{1n}"
                    and row(self.nodes, increment["right"])["type_id"] == 5,
                    "expected a unit list count increment")
            current = "G.Name{4n}"
            result = pair(new, f"G.Compute{{S.Plus{{}}, False{{}}, G.Member{{1n, 2n}}, {one}}}")
        require(len(self.functions) == 1 and not self.globals, "unexpected call or global in list update")
        change = pair(last, pair(f"G.Integer{{{column}n}}", value))
        revised = f"G.Revise{{{current}, {change}}}"
        yes = pair(current, pair(start, result))
        no = pair(revised, pair(first, result))
        branch = f"G.If{{{guard}, G.Return{{{yes}}}, G.Return{{{no}}}}}"
        if cells:
            old = pair(tab, pair(first, last))
            return f"G.If{{{early}, G.Return{{{old}}}, {branch}}}"
        return f"G.Let{{3n, {length}, G.Let{{4n, G.PushRow{{{tab}, {payload}}}, {branch}}}}}"

    def local_edit(self, n):
        """A branch can merge a local or a receiver. Its first write selects the rule."""
        seen = set()
        while n["kind"] in (27, 11):
            require(n["id"] not in seen, "cyclic edit block")
            seen.add(n["id"])
            if n["kind"] == 27:
                n = row(self.nodes, n["right"])
            else:
                actions = chain(self.nodes, n["first"])
                n = next((a for a in actions if a["kind"] != 10), None)
                if n is None:
                    return False
        return n["kind"] == 36 and row(self.nodes, n["left"])["kind"] == 17

    def edit_exit(self, fn, block, scope, slot):
        """Observe the receiver at a bare return, after any preceding edits."""
        self.record(block)
        require(block["kind"] == 11 and block["type_id"] == -1
                and block["coerced_type"] == block["captures"] == block["next"] == -1,
                "expected a terminal record block")
        actions = list(chain(self.nodes, block["first"]))
        require(actions, "empty record exit")
        ret = actions.pop()
        require(self.record(ret)["text"] == "return" and ret["kind"] == 33
                and ret["symbol"] == fn["symbol"] and ret["type_id"] == 0
                and all(ret[k] == -1 for k in ("next", "first", "left", "right", "third", "aux",
                                               "captures", "coerced_type")), "expected a bare return")
        if not actions:
            return f"G.Name{{{slot}n}}"
        return self.edit_block(actions, scope.copy(), slot)

    def edit_prefix(self, fn, statements, scope, slot, prefixes):
        """Place the remaining actions on the fall-through path of each guard."""
        for n in statements[:-1]:
            if n["kind"] == 10:
                if slot in self.editable:
                    self.record(n)
                if slot in self.editable and row(self.types, n["type_id"])["kind"] == 7:
                    require(not n["flags"] & ((1 << 23) | 1), "expected an immutable row borrow")
                    local, value = self.bind_row(fn, n, scope)
                    prefixes.append(f"G.Let{{{local}n, {value},")
                    continue
                require(n["type_id"] in TYPES and not n["flags"] & (1 << 23)
                        and row(self.nodes, n["right"])["type_id"] == n["type_id"],
                        "expected an unconverted scalar binding before the store")
                value = self.term(n["right"], scope)
                local = self.bind(fn, n, 10, scope, mutable=bool(n["flags"] & 1))
            elif n["kind"] == 27 and (block := row(self.nodes, n["right"]))["type_id"] == -1:
                require(self.record(n)["text"] == "if" and n["type_id"] == 0
                        and n["third"] == n["coerced_type"] == n["captures"] == -1
                        and row(self.nodes, n["left"])["type_id"] == 1, "expected a void return guard")
                done = self.edit_exit(fn, block, scope, slot)
                guard = self.term(n["left"], scope)
                prefixes.append(f"G.If{{{guard}, {done},")
                continue
            elif n["kind"] == 29:
                search = self.element_search if "collected" in self.functions[fn["id"]] else self.range_search
                prefixes.append(f"G.If{{{search(fn, n, scope, slot)}, G.Name{{{slot}n}},")
                continue
            elif n["kind"] == 28 and self.searches(n):
                # A trailing search only moves its cursors. Another one can also return.
                if row(self.nodes, row(self.nodes, n["right"])["first"])["kind"] == 36:
                    prefixes.extend(self.trailing_search(fn, n, scope, slot))
                    continue
                prefixes.append(f"G.If{{{self.list_search(fn, n, scope, slot)}, G.Name{{{slot}n}},")
                # The cursor has moved to the end of the list.
                scope.remove(row(self.nodes, row(self.nodes, n["left"])["left"])["symbol"])
                continue
            elif n["kind"] in (27, 36) and self.local_edit(n):
                local, value = self.local_choice(n, scope, fn, linked=True)
            else:
                local, value = slot, self.next_record(self.edit_action(n, scope, slot))
            prefixes.append(f"G.Let{{{local}n, {value},")
        return statements[-1:]

    def trailing_search(self, fn, loop, scope, slot):
        """Find a place in one linked list, keeping the index before it."""
        def action(n, kind, op):
            token = self.record(n)
            require(n["kind"] == kind and n["type_id"] == 0 and token["text"] == op
                    and n["coerced_type"] == n["captures"] == n["symbol"] == n["third"] == -1,
                    "invalid list search")
            return n

        action(loop, 28, "while")
        # A block has no text of its own beyond its brace.
        block = action(row(self.nodes, loop["right"]), 11, "{")
        steps = list(chain(self.nodes, block["first"]))
        require(len(steps) == 2 and all(n["kind"] == 36 for n in steps), "expected two list search steps")
        targets = []
        for n in steps:
            action(n, 36, "=")
            name = row(self.nodes, n["left"])
            require(name["kind"] == 17 and name["type_id"] == 5 and name["symbol"] in scope,
                    "expected a local list index")
            targets.append(self.bindings[name["symbol"]]["slot"])
        previous, at = targets
        limit = row(self.nodes, row(self.nodes, row(self.nodes, loop["left"])["right"])["right"])
        require(limit["kind"] == 17 and limit["type_id"] == 5 and limit["symbol"] in scope, "expected a local search limit")
        bound = self.bindings[limit["symbol"]]["slot"]
        require(len({slot, previous, at, bound}) == 4, "list search aliases its limit")
        condition = self.term(loop["left"], scope)
        test = next((below for below, op in ((True, "SignedLt"), (False, "Ne"))
                     if condition == (f"G.Binary{{S.And{{}}, G.Binary{{S.SignedGe{{}}, G.Name{{{at}n}}, G.Integer{{0n}}}}, "
                                      f"G.Binary{{S.{op}{{}}, G.Name{{{at}n}}, G.Name{{{bound}n}}}}}}")), None)
        require(test is not None, "expected a nonnegative list index and its limit")
        assigned = [self.local_assign(n, scope) for n in steps]
        access = row(self.nodes, steps[1]["right"])
        require(access["kind"] == 21 and access["type_id"] == 5, "expected an i64 link")
        tab, table = self.row_index(row(self.nodes, access["left"]), scope)
        key = self.observe_column(access, table)
        require(assigned == [(previous, f"G.Name{{{at}n}}"),
                             (at, f"G.Column{{{tab}, G.Pair{{G.Name{{{at}n}}, G.Integer{{{key}n}}}}}}")],
                "expected the link of the current row")
        prefix = f"G.Member{{{slot}n, "
        require(tab.startswith(prefix) and tab.endswith("n}"), "expected a list of the edited record")
        field = tab[len(prefix):-2]
        bound_field = [slot, int(field)]
        entry = self.functions[fn["id"]]
        require(entry.setdefault("walk", bound_field) == bound_field, "conflicting table walk bounds")
        pair = self.next_slot()
        self.bindings[-1-loop["id"]] = {"slot": pair, "type": "effect", "owner": fn["id"],
                                        "name": None, "node": loop["id"]}
        value = f"G.Trail{{{slot}n, {field}n, {key}n, {test}{{}}, {bound}n, {previous}n, {at}n}}"
        return [f"G.Let{{{pair}n, {value},", f"G.Let{{{previous}n, G.First{{G.Name{{{pair}n}}}},",
                f"G.Let{{{at}n, G.Second{{G.Name{{{pair}n}}}},"]

    def block_updates(self, fn, statements, scope, slot):
        """Record updates, scalar locals and byte loops in source order.

        Each statement continues into the ones after it. A guard has to be
        the last statement, so that no statement follows both of its paths.
        """
        if not statements:
            return f"G.Name{{{slot}n}}"
        n, *rest = statements
        self.record(n)
        if n["kind"] == 28:
            return self.block_loop(fn, n, rest, scope, slot)
        if n["kind"] == 33:
            actions = list(chain(self.nodes, n["first"]))
            require(not rest and n["symbol"] == fn["symbol"] and len(actions) == 1, "expected a final record action")
            return self.block_updates(fn, actions, scope, slot)
        if n["kind"] == 27:
            block = row(self.nodes, n["right"])
            self.record(block)
            require(not rest and n["type_id"] == block["type_id"] == 0
                    and n["third"] == n["coerced_type"] == n["captures"] == -1
                    and block["kind"] == 11 and block["coerced_type"] == block["captures"] == -1
                    and row(self.nodes, n["left"])["type_id"] == 1, "expected a final guard")
            guard = self.term(n["left"], scope)
            inner = list(chain(self.nodes, block["first"]))
            require(inner, "empty record branch")
            return f"G.If{{{guard},\n    {self.block_updates(fn, inner, scope.copy(), slot)}, G.Name{{{slot}n}}}}"
        if n["kind"] == 10:
            require(rest and n["type_id"] in TYPES and n["type_id"] != 12 and not n["flags"] & (1 << 23)
                    and row(self.nodes, n["right"])["type_id"] == n["type_id"],
                    "expected an unconverted scalar binding before the store")
            value = self.term(n["right"], scope)
            local = self.bind(fn, n, 10, scope, mutable=bool(n["flags"] & 1))
        elif n["kind"] == 36 and row(self.nodes, n["left"])["kind"] == 17:
            local, value = self.local_assign(n, scope)
        else:
            local, value = slot, self.edit_action(n, scope, slot)
            if not rest:
                return value
        return f"G.Let{{{local}n, {value},\n    {self.block_updates(fn, rest, scope, slot)}}}"

    def block_loop(self, fn, loop, rest, scope, slot):
        """A while loop that changes only scalar locals between record updates.

        The length of the only byte slice limits the trips. The test and all
        assignments remain ordinary expressions. Running out of trips faults.
        """
        body, guard = (row(self.nodes, loop[k]) for k in ("right", "left"))
        require(self.record(loop)["text"] == "while" and self.record(body)["text"] == "{" and body["kind"] == 11
                and loop["type_id"] == body["type_id"] == 0 and guard["type_id"] == 1 and body["next"] == -1
                and all(n["coerced_type"] == n["captures"] == -1 for n in (loop, body))
                and loop["first"] == loop["third"] == loop["symbol"] == -1
                and loop["next"] == (rest[0]["id"] if rest else -1), "expected a while loop over scalar locals")
        entry = self.functions[fn["id"]]
        views = [s for s, ty in zip(entry["slots"], entry["params"]) if ty == 12]
        require(len(views) == 1, "expected one byte slice")
        source, = views
        require(entry.setdefault("span", source) == source, "conflicting loop bounds")
        walk_parameter(entry)
        entry["cursor_span"] = True
        test = self.term(guard["id"], scope)
        inner = scope.copy()
        steps = []
        for n in chain(self.nodes, body["first"]):
            self.record(n)
            if n["kind"] == 10:
                require(not n["flags"] & (1 | 1 << 23) and n["type_id"] in TYPES and n["type_id"] != 12
                        and row(self.nodes, n["right"])["type_id"] == n["type_id"], "expected an immutable loop local")
                value = self.term(n["right"], inner)
                steps.append(f"G.Let{{{self.bind(fn, n, 10, inner)}n, {value},")
            else:
                require(n["kind"] == 36 and row(self.nodes, n["left"])["kind"] == 17,
                        "unsupported statement in a block loop")
                local, value = self.local_assign(n, inner)
                steps.append(f"G.Let{{{local}n, {value},")
        require(steps, "empty loop body")
        again = "G.Recur{}"
        for step in reversed(steps):
            again = f"{step}\n    {again}}}"
        finish = self.block_updates(fn, rest, scope, slot)
        entry["traversal"] = next(iter(self.functions.values()))["traversal"] = True
        self.memory = self.arithmetic = True
        return f"G.Across{{{source}n, G.If{{{test},\n    {again},\n    {finish}}}}}"

    def plain_update(self, statements):
        """Whether a body only binds scalars, assigns record fields, calls setters, branches and returns."""
        for n in statements:
            if n["kind"] == 11:
                if not self.plain_update(chain(self.nodes, n["first"]) if n["first"] >= 0 else []):
                    return False
            elif n["kind"] == 27:
                if not self.plain_update(row(self.nodes, n[k]) for k in ("right", "third") if n[k] >= 0):
                    return False
            elif n["kind"] == 36:
                if row(self.nodes, n["left"])["kind"] != 21 or row(self.nodes, row(self.nodes, n["left"])["left"])["kind"] == 22:
                    return False
            elif n["kind"] == 20:
                if n["type_id"] != 0 or n["symbol"] < 0 or row(self.symbols, n["symbol"])["node"] < 0:
                    return False
                # A callee that takes one of the record's arrays appends to it.
                if any(a["kind"] == 21 and row(self.types, a["type_id"])["kind"] in (6, 7) for a in chain(self.nodes, n["first"])):
                    return False
            elif n["kind"] not in (10, 33):
                return False
        return True

    def answer_owner(self, statements, params):
        """Find the record assigned directly by a query.

        This only selects the return shape. answer() still checks every
        statement, including that each write goes to this record.
        """
        symbols = [p["symbol"] for p in params]
        todo, owners = list(statements), set()
        while todo:
            n = todo.pop()
            if n["kind"] == 11:
                todo.extend(chain(self.nodes, n["first"]))
            elif n["kind"] == 27:
                todo.extend(row(self.nodes, n[k]) for k in ("right", "third") if n[k] >= 0)
            elif n["kind"] == 36 and (field := row(self.nodes, n["left"]))["kind"] == 21:
                base = row(self.nodes, field["left"])
                if base["kind"] == 18 and base["integer"] == 23:
                    name = row(self.nodes, base["left"])
                    if name["kind"] == 17 and name["symbol"] in symbols:
                        owners.add(symbols.index(name["symbol"]))
        require(len(owners) <= 1, "expected one writable record")
        return owners.pop() if owners else None

    def answer(self, fn, statements, scope, slot, after):
        """Pair the result of every exit with the record version it reached.

        A guard that falls off its block continues with the statements after
        it. Those are captured once in the outer scope and passed as `after`.
        """
        if not statements:
            require(after is not None, "missing return")
            return after
        n, *rest = statements
        token = self.record(n)
        require(n["coerced_type"] == n["captures"] == -1, "expected a plain statement")
        if n["kind"] == 33:
            values = list(chain(self.nodes, n["first"]))
            require(not rest and n["symbol"] == fn["symbol"]
                    and [v["type_id"] for v in values] == self.functions[fn["id"]]["results"],
                    "expected one final result")
            value = values[0]
            if value["kind"] == 20 and value["symbol"] >= 0:
                decl = row(self.symbols, value["symbol"])["node"]
                target = self.functions.get(decl)
                if target is None and decl >= 0 and row(self.nodes, decl)["kind"] == 3 \
                        and not row(self.nodes, decl)["flags"] & 8:
                    target = self.function(row(self.nodes, decl))
                if target and publishes(target):
                    self.record(value)
                    require(value["coerced_type"] == value["captures"] == -1, "unexpected query conversion")
                    self.same_receiver(list(chain(self.nodes, value["first"])), target, scope, slot)
                    return f"G.Return{{{self.call(value, scope, effect=True)}}}"
            return f"G.Return{{G.Pair{{{self.term(value['id'], scope)}, G.Name{{{slot}n}}}}}}"
        if n["kind"] == 10:
            require(n["type_id"] in TYPES and n["type_id"] != 12 and not n["flags"] & (1 | 1 << 23)
                    and row(self.nodes, n["right"])["type_id"] == n["type_id"],
                    "expected an immutable scalar without conversion")
            value = self.term(n["right"], scope)
            local = self.bind(fn, n, 10, scope)
            return f"G.Let{{{local}n, {value},\n    {self.answer(fn, rest, scope, slot, after)}}}"
        require(n["type_id"] == 0, "unsupported statement in a query that updates a record")
        if n["kind"] == 20:
            return (f"G.Let{{{slot}n, {self.edit_action(n, scope, slot)},\n    "
                    f"{self.answer(fn, rest, scope, slot, after)}}}")
        if n["kind"] == 27:
            block = row(self.nodes, n["right"])
            require(token["text"] == "if" and n["third"] == -1 and block["kind"] == 11
                    and row(self.nodes, n["left"])["type_id"] == 1,
                    "expected a guard without an alternative")
            guard = self.term(n["left"], scope)
            self.record(block)
            tail = self.answer(fn, rest, set(scope), slot, after)
            actions = list(chain(self.nodes, block["first"]))
            # Only a guard that can fall off its block repeats the tail.
            require(actions and actions[-1]["kind"] == 33 or len(tail) <= 16384, "too many paths in a Boolean query")
            body = self.answer(fn, actions, set(scope), slot, tail)
            return f"G.If{{{guard},\n    {body},\n    {tail}}}"
        require(n["kind"] == 36, "expected a plain field assignment")
        field = row(self.nodes, n["left"])
        rhs = row(self.nodes, n["right"]) if n["right"] >= 0 else None
        if token["text"] != "=" or (rhs["type_id"], field["type_id"]) == (5, 4):
            require(row(self.nodes, field["left"])["kind"] != 22, "table access through a published record")
            return (f"G.Let{{{slot}n, {self.edit_action(n, scope, slot)},\n    "
                    f"{self.answer(fn, rest, scope, slot, after)}}}")
        require(n["integer"] == token["kind"] and n["symbol"] == -1, "expected a plain field assignment")
        base, key, projected = self.member(field, scope)
        require(base == slot and projected, "write outside the returned record")
        value = self.term(rhs["id"], scope)
        if (rhs["type_id"], field["type_id"]) == (4, 5):
            value = f"G.Widen32{{{value}}}"
        else:
            require(rhs["type_id"] == field["type_id"], "assignment conversion")
        return (f"G.Let{{{slot}n, G.Update{{{slot}n, {key}n, {value}}},\n    "
                f"{self.answer(fn, rest, scope, slot, after)}}}")

    def nested(self, statements):
        """All statements of a body in order, including those inside branches and loops."""
        for n in statements:
            yield n
            blocks = [row(self.nodes, n[k]) for k in ("right", "third") if n["kind"] in (27, 28, 29) and n[k] >= 0]
            for block in blocks:
                yield from self.nested(chain(self.nodes, block["first"]))

    def places_rows(self, statements):
        """Whether a function records new rows in an index of i32 entries and returns their number."""
        stores = pushes = 0
        for n in self.nested(statements):
            if n["kind"] == 36:
                left = row(self.nodes, n["left"])
                stores += left["kind"] == 22 and left["type_id"] == 4
            elif n["kind"] == 20 and self.builtin(n, "push"):
                item = row(self.nodes, row(self.nodes, n["first"])["next"])
                pushes += item["kind"] == 26
        return stores > 0 and pushes > 0

    def place(self, fn, actions, scope, own, slot, after):
        """Pair the returned number with the version of the record at every exit.

        A branch that can end without a return goes on with the statements
        behind it. These are captured once and passed as `after`.
        """
        if not actions:
            require(after is not None, "missing return")
            return after
        n, *rest = actions
        number = lambda a: (a["kind"] == 33 and a["first"] >= 0
                            and row(self.nodes, a["first"])["type_id"] in (4, 5))
        if number(n):
            values = list(chain(self.nodes, n["first"]))
            self.record(n)
            require(not rest and n["symbol"] == fn["symbol"] and len(values) == 1
                    and values[0]["type_id"] in (4, 5) and n["coerced_type"] == n["captures"] == -1,
                    "expected one final row number")
            value = self.term(values[0]["id"], scope)
            if values[0]["type_id"] == 4:
                value = f"G.Widen32{{{value}}}"
            return f"G.Return{{G.Pair{{{value}, G.Name{{{slot}n}}}}}}"
        if n["kind"] == 27 and any(map(number, self.nested([n]))):
            guard, yes, no = self.place_test(n, scope)
            tail = self.place(fn, rest, scope, own, slot, after) if rest else after
            ways = [self.place(fn, part, set(scope), set(), slot, tail) for part in (yes, no)]
            return f"G.If{{{guard},\n    {ways[0]},\n    {ways[1]}}}"
        step = self.place_step(n, rest, scope, own, slot)
        return f"{step}\n    {self.place(fn, rest, scope, own, slot, after)}}}"

    def place_test(self, n, scope):
        """The condition and both blocks of an if statement."""
        require(n["kind"] == 27 and self.record(n)["text"] == "if" and n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1
                and row(self.nodes, n["left"])["type_id"] == 1, "expected an if statement")
        guard = self.term(n["left"], scope)
        parts = []
        for side in ("right", "third"):
            if n[side] == -1:
                parts.append([])
                continue
            block = row(self.nodes, n[side])
            self.record(block)
            require(block["kind"] == 11 and block["next"] == -1 and block["first"] >= 0, "expected a block")
            parts.append(list(chain(self.nodes, block["first"])))
        return guard, *parts

    def place_block(self, actions, scope, slot):
        """Thread the record through a block that does not return."""
        scope, own, parts, rest = set(scope), set(), [], list(actions)
        while rest:
            # A step may take the statement behind it along.
            n = rest.pop(0)
            parts.append(self.place_step(n, rest, scope, own, slot))
        body = f"G.Name{{{slot}n}}"
        for prefix in reversed(parts):
            body = f"{prefix} {body}}}"
        return body

    def place_step(self, n, rest, scope, own, slot):
        """One statement as a binding of a local or of the next version of the record."""
        fn = self.active_function(scope)
        if n["kind"] == 10 and row(self.types, n["type_id"])["kind"] == 5:
            return f"G.Let{{{slot}n, {self.zero_blocks(n, rest, scope, slot)},"
        if n["kind"] == 10:
            require(n["type_id"] == 5 and not n["flags"] & (1 << 23) and row(self.nodes, n["right"])["type_id"] == 5
                    or n["type_id"] == row(self.nodes, n["right"])["type_id"] == 4 and not n["flags"] & (1 | 1 << 23),
                    "expected an integer binding without conversion")
            value = self.term(n["right"], scope)
            local = self.bind(fn, n, 10, scope, mutable=bool(n["flags"] & 1))
            own.add(n["symbol"])
            return f"G.Let{{{local}n, {value},"
        if n["kind"] == 27 and self.local_edit(n):
            guard, yes, no = self.place_test(n, scope)
            require(len(yes) == 1 and not no, "expected a single assignment behind the test")
            local, value = self.local_assign(yes[0], scope)
            require(row(self.nodes, yes[0]["left"])["symbol"] in own, "expected a local of the same block")
            return f"G.Let{{{local}n, G.If{{{guard}, {value}, G.Name{{{local}n}}}},"
        return f"G.Let{{{slot}n, G.Share{{{self.place_edit(n, scope, slot)}}},"

    def place_edit(self, n, scope, slot):
        """The record after one statement."""
        if n["kind"] == 33:
            # The checker wraps a loop in the result of its block.
            loop = row(self.nodes, n["first"])
            self.record(n)
            require(loop["kind"] in (28, 29) and loop["next"] == -1, "expected a loop")
            n = loop
        if n["kind"] == 27:
            guard, yes, no = self.place_test(n, scope)
            ways = [self.place_block(part, scope, slot) for part in (yes, no)]
            return f"G.If{{{guard}, {ways[0]}, {ways[1]}}}"
        if n["kind"] == 28:
            return self.zero_pushes(n, scope, slot)
        if n["kind"] == 29:
            return self.place_loop(n, scope, slot)
        if n["kind"] == 20 and self.builtin(n, "push"):
            return self.edit_push(n, scope, slot)
        if n["kind"] == 36 and row(self.nodes, n["left"])["kind"] == 22:
            return self.place_entry(n, scope, slot)
        return self.edit_action(n, scope, slot)

    def entry_array(self, header, scope, slot):
        """An i32 array that the record borrows and the function enlarges or assigns."""
        tab, table = self.table(header, scope)
        field = row(self.nodes, header["left"]) if header["kind"] == 18 else header
        fields = self.functions[next(iter(self.functions))]["projected"]["fields"]
        key = fields.index(field["symbol"])
        require(tab == f"G.Member{{{slot}n, {key}n}}" and slot in self.editable and table["mode"] == "dynamic"
                and table["row"] == 4 and row(self.types, field["type_id"])["flags"] == 0,
                "expected a mutable i32 array of the record")
        table["columns"] = [{"name": "value", "type": 4, "offset": 0, "ordinal": 0}]
        table["grow"] = True
        self.edits.setdefault(slot, set()).add(key)
        return tab, key

    def place_entry(self, n, scope, slot):
        """Assign one i32 element."""
        token = self.record(n)
        index, value = row(self.nodes, n["left"]), row(self.nodes, n["right"])
        require(n["kind"] == n["integer"] == 36 and token["text"] == "=" and n["type_id"] == 0
                and n["symbol"] == n["coerced_type"] == n["captures"] == -1
                and index["type_id"] == value["type_id"] == 4, "expected an i32 element assignment")
        self.row_index(index, scope, scalar=True)
        tab, key = self.entry_array(row(self.nodes, index["left"]), scope, slot)
        change = f"G.Pair{{{self.row_key(index, scope)}, G.Pair{{G.Integer{{0n}}, {self.term(value['id'], scope)}}}}}"
        return f"G.Update{{{slot}n, {key}n, G.Revise{{{tab}, {change}}}}}"

    def zero(self, n):
        """The literal zero of an i32."""
        return (n["kind"] == 12 and n["type_id"] == 4 and n["integer"] == 0 and self.record(n)["text"] == "0"
                and n["coerced_type"] == n["captures"] == -1)

    def shorter(self, test, scope, slot):
        """The test of a loop that runs while an array is shorter than a local."""
        size, bound = row(self.nodes, test["left"]), row(self.nodes, test["right"])
        require(test["type_id"] == 1 and test["kind"] == 19 and self.record(test)["text"] == "<"
                and size["kind"] == 20 and size["first"] >= 0 and bound["kind"] == 17 and bound["type_id"] == 5,
                "expected a loop up to an array length")
        condition = self.term(test["id"], scope)
        tab, key = self.entry_array(row(self.nodes, size["first"]), scope, slot)
        length = self.term(bound["id"], scope)
        require(condition == f"G.Binary{{S.SignedLt{{}}, G.Length{{{tab}}}, {length}}}", "expected a loop up to an array length")
        cells = "G.RowCell{G.Integer{0n}, G.EmptyRow{}}"
        # Every visit appends at least one zero and none past the bound, so
        # the loop ends with exactly that many elements.
        return tab, bound, (f"G.If{{{condition}, G.Update{{{slot}n, {key}n, G.Resize{{{tab}, G.Pair{{{length}, {cells}}}}}}}, "
                            f"G.Name{{{slot}n}}}}")

    def whole_table(self, header, scope):
        """A table as an operand, with or without the implicit dereference of its field."""
        return self.table(header, scope) if header["kind"] == 18 else self.member(header, scope, indexed=True)

    def same_array(self, header, tab, scope):
        require(self.whole_table(header, scope)[0] == tab, "expected the array of the loop test")

    def zero_pushes(self, loop, scope, slot):
        """Push zeros until an array has the requested length."""
        action, = self.loop_parts(loop, 28, "while") if len(self.loop_parts(loop, 28, "while")) == 1 else [None]
        require(action is not None and action["kind"] == 20 and self.builtin(action, "push"), "expected one push of zero")
        tab, _, grown = self.shorter(row(self.nodes, loop["left"]), scope, slot)
        dest, item, *_ = self.push_target(action, scope)
        self.record(action)
        require(action["coerced_type"] == action["captures"] == -1 and self.zero(item), "expected one push of zero")
        self.same_array(dest, tab, scope)
        return grown

    def zero_blocks(self, block, rest, scope, slot):
        """Append slices of a zero array until an array has the requested length.

        The declaration and the loop are one step, so nothing else can read
        or change the zeros. The loop is the next statement.
        """
        fn = self.active_function(scope)
        self.record(block)
        require(block["coerced_type"] == block["captures"] == -1, "expected an array of zeros")
        kind, value = row(self.types, block["type_id"]), row(self.nodes, block["right"])
        self.components[kind["id"]] = kind
        size = kind["count"]
        sym = row(self.symbols, block["symbol"])
        self.record(value)
        count, item = row(self.nodes, value["right"]), row(self.nodes, value["first"])
        self.record(count)
        require(kind["element"] == 4 and kind["array_kind"] == 0 and 0 < size <= 1024 and kind["size"] == 4 * size
                and value["kind"] == 25 and value["type_id"] == kind["id"] and count["kind"] == 12
                and count["integer"] == size and item["next"] == -1 and self.zero(item)
                and sym["node"] == block["id"] and sym["owner"] == fn["id"] and rest, "expected an array of zeros")
        wrapped = rest.pop(0)
        self.record(wrapped)
        loop = row(self.nodes, wrapped["first"]) if wrapped["kind"] == 33 else wrapped
        parts = self.loop_parts(loop, 28, "while")
        require(len(parts) == 3, "expected a loop that appends zeros")
        tab, bound, grown = self.shorter(row(self.nodes, loop["left"]), scope, slot)
        chunk, cut, add = parts
        inner = set(scope)
        missing = self.term(chunk["right"], inner)
        limit = self.term(bound["id"], scope)
        require(chunk["type_id"] == 5 and missing == f"G.Compute{{S.Minus{{}}, False{{}}, {limit}, G.Length{{{tab}}}}}",
                "expected the number of missing elements")
        local = self.bind(fn, chunk, 10, inner, mutable=True)
        guard, yes, no = self.place_test(cut, inner)
        require(len(yes) == 1 and not no and guard == f"G.Binary{{S.SignedGt{{}}, G.Name{{{local}n}}, G.Integer{{{size}n}}}}"
                and self.local_assign(yes[0], inner) == (local, f"G.Integer{{{size}n}}"), "expected a limit of one zero array")
        label, args = row(self.nodes, add["left"]), list(chain(self.nodes, add["first"]))
        self.record(add), self.record(label)
        require(add["kind"] == 20 and self.builtin(add, "append") and len(args) == 2 and add["type_id"] == 0
                and add["right"] == add["third"] == add["coerced_type"] == add["captures"] == -1, "expected an append of zeros")
        self.same_array(args[0], tab, scope)
        view = args[1]
        name, end = row(self.nodes, view["left"]), row(self.nodes, view["third"])
        self.record(view), self.record(name)
        source = row(self.types, view["type_id"])
        self.components[source["id"]] = source
        require(view["kind"] == 23 and view["right"] == view["first"] == view["coerced_type"] == view["captures"] == -1
                and source["kind"] == 6 and source["element"] == 4 and name["kind"] == 17
                and name["symbol"] == block["symbol"] and name["type_id"] == kind["id"]
                and self.term(end["id"], inner) == f"G.Name{{{local}n}}", "expected the first zeros of the array")
        return f"G.Share{{{grown}}}"

    def place_loop(self, loop, scope, slot):
        """Clear an array, or visit every row of a table that the visits do not change."""
        fn = self.active_function(scope)
        actions = self.loop_parts(loop, 29, "for")
        span, item = row(self.nodes, loop["left"]), row(self.nodes, loop["first"])
        inner = set(scope)
        if span["kind"] == 46:
            self.record(span)
            start, end = (row(self.nodes, span[k]) for k in ("left", "right"))
            self.record(start)
            require(span["integer"] == 17 and span["type_id"] == 5 and start["kind"] == 12 and start["integer"] == 0
                    and end["kind"] == 20 and end["first"] >= 0 and len(actions) == 1 and item["next"] == item["right"] == -1
                    and item["type_id"] == 5, "expected a loop over all elements")
            tab, key = self.entry_array(row(self.nodes, end["first"]), scope, slot)
            at = self.bind(fn, item, 48, inner)
            length = self.term(end["id"], scope)
            store = self.place_entry(actions[0], inner, slot)
            require(length == f"G.Length{{{tab}}}" and store ==
                    f"G.Update{{{slot}n, {key}n, G.Revise{{{tab}, G.Pair{{G.Name{{{at}n}}, "
                    "G.Pair{G.Integer{0n}, G.Integer{0n}}}}}", "expected to clear every element")
            cells = "G.RowCell{G.Integer{0n}, G.EmptyRow{}}"
            cleared = f"G.Update{{{slot}n, {key}n, G.Resize{{G.Clear{{{tab}}}, G.Pair{{{length}, {cells}}}}}}}"
            return f"G.If{{G.Binary{{S.SignedLt{{}}, G.Integer{{0n}}, {length}}}, {cleared}, G.Name{{{slot}n}}}}"
        tab, table = self.whole_table(span, scope)
        index = row(self.nodes, item["next"])
        require(table["mode"] == "dynamic" and table["fields"] and item["type_id"] == table["row"]
                and item["kind"] == index["kind"] == 48 and item["right"] == index["right"] == index["next"] == -1
                and index["type_id"] == 5, "expected the rows of a table and their numbers")
        name = self.record(row(self.nodes, row(self.types, table["row"])["declaration"]))["text"]
        current = self.bind(fn, item, 48, inner, {"name": name})
        self.local_rows[item["symbol"]] = (table, False)
        at = self.bind(fn, index, 48, inner)
        before = set(self.edits.get(slot, ()))
        self.edits[slot] = set()
        step = self.place_block(actions, inner, slot)
        key = next(f["ordinal"] for f in self.functions[fn["id"]]["projected"]["observed"] if f.get("table") is table)
        require(key not in self.edits[slot] and self.pushes.get(slot) != key, "a visited table changes")
        require(None not in self.edits[slot] and "append" not in table, "expected visits that only store entries")
        self.edits[slot] |= before
        self.arithmetic = True
        return (f"G.Let{{{at}n, G.Integer{{0n}}, G.Passes{{{slot}n, {slot}n, {key}n, {at}n, "
                f"G.Binary{{S.SignedLt{{}}, G.Name{{{at}n}}, G.Length{{{tab}}}}}, "
                f"G.Let{{{current}n, G.Index{{{tab}, G.Name{{{at}n}}}}, {step}}}, "
                f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{at}n}}, G.Integer{{1n}}}}}}}}")

    def same_receiver(self, args, callee, scope, slot):
        """The updated record must be passed on, and only once."""
        positions = record_positions(callee)
        owner = positions[record_output(callee)]
        require(owner < len(args) and self.ref_name(args[owner], scope)[0] == slot,
                "update must reborrow the same receiver")
        for i in positions:
            require(i == owner or self.ref_name(args[i], scope)[0] != slot, "update aliases another argument")

    def edit_block(self, actions, scope, slot):
        """Thread the record through a branch. Its locals end with the branch."""
        require(actions, "empty record branch")
        outer, scope = scope, scope.copy()
        parts = []
        own = set()
        for n in actions:
            # A return may follow the last action, so next does not tell.
            if n["kind"] == 10 and n is not actions[-1]:
                # Beside other records, rows are only borrowed from those. No
                # store of this update can reach them.
                require(slot in self.editable or slot not in self.read_tables, "expected a local beside an exclusive update")
                local, value = self.edit_local(n, scope, slot)
                own.add(n["symbol"])
                parts.append(f"G.Let{{{local}n, {value},")
            elif n["kind"] == 28 and n is not actions[-1] and self.scalar_loop(n):
                parts.append(self.doubling(n, scope, slot, own))
            elif n is not actions[-1]:
                parts.append(f"G.Let{{{slot}n, {self.next_record(self.edit_action(n, scope, slot))},")
        body = self.edit_action(actions[-1], scope, slot)
        for prefix in reversed(parts):
            body = f"{prefix} {body}}}"
        # A list walk ends the use of its cursor in the outer blocks too.
        outer &= scope
        return body

    def edit_local(self, n, scope, slot):
        """Bind an immutable scalar or a const row before later actions.

        Only a size that the next loop doubles and the cursor of a list walk can be mutable.
        """
        self.record(n)
        following = row(self.nodes, n["next"]) if n["next"] >= 0 else None
        changing = bool(following and following["kind"] == 28 and n["type_id"] in TYPES
                        and (self.scalar_loop(following) or self.follows_list(following)))
        require(not n["flags"] & (1 << 23) and (changing or not n["flags"] & 1), "expected an immutable local in an update")
        if row(self.types, n["type_id"])["kind"] == 7:
            return self.bind_row(self.active_function(scope), n, scope)
        require(n["type_id"] in TYPES and row(self.nodes, n["right"])["type_id"] == n["type_id"],
                "expected an unconverted scalar binding before the store")
        value = self.term(n["right"], scope)
        return self.bind(self.active_function(scope), n, 10, scope, mutable=bool(n["flags"] & 1)), value

    def only_pushes(self, loop):
        """Tell a growth loop from a list search. Each form checks its own details."""
        body = list(chain(self.nodes, row(self.nodes, loop["right"])["first"]))
        return bool(body) and all(n["kind"] == 20 for n in body)

    def idle_growth(self, n, scope, slot):
        """Admit a growth loop only where its guard is false.

        A true guard aborts the model, so a law with a normal result needs
        an entry condition that rules the loop out. The pushes are checked
        to name the loop for what it is. They never contribute a value.
        """
        require(slot in self.editable and self.record(n)["text"] == "while"
                and n["third"] == n["first"] == n["aux"] == n["symbol"] == -1
                and row(self.nodes, n["left"])["type_id"] == 1, "expected a growth loop beside an update")
        block = row(self.nodes, n["right"])
        require(self.record(block)["text"] == "{" and block["kind"] == 11 and block["type_id"] == 0
                and block["next"] == block["coerced_type"] == block["captures"] == -1, "expected a growth body")
        pushes = list(chain(self.nodes, block["first"]))
        require(pushes, "empty growth body")
        for push in pushes:
            require(push["kind"] == 20 and push["symbol"] >= 0, "expected only pushes in a growth loop")
            sym, label = row(self.symbols, push["symbol"]), row(self.nodes, push["left"])
            args = list(chain(self.nodes, push["first"]))
            require(sym["flags"] == 65 and sym["node"] == -1 and label["kind"] == 17
                    and label["symbol"] == push["symbol"] and push["coerced_type"] == push["captures"] == -1
                    and self.record(push)["text"] == self.record(label)["text"] == "push"
                    and row(self.tokens, sym["name_token"])["text"] == "push" and len(args) == 2,
                    "expected only pushes in a growth loop")
            dest, zero = args
            require(dest["kind"] == 21 and dest["coerced_type"] == -1, "expected a push to a field")
            deref = row(self.nodes, dest["left"])
            require(deref["kind"] == 18 and deref["integer"] == 23, "expected a push to a field")
            base, ref = self.ref_name(row(self.nodes, deref["left"]), scope)
            table = row(self.types, dest["type_id"])
            require(base == slot and dest["symbol"] in ref["fields"]
                    and row(self.nodes, dest["symbol"])["type_id"] == dest["type_id"]
                    and self.record(dest)["text"] == self.record(row(self.nodes, dest["symbol"]))["text"],
                    "growth of another record")
            require(zero["kind"] == 12 and zero["integer"] == 0 and self.record(zero)["text"] == "0"
                    and zero["type_id"] == table["element"] and zero["coerced_type"] == -1,
                    "expected a zero push")
            for part in (deref, row(self.nodes, deref["left"])):
                self.record(part)
        # The compiled loop must have one exit test.
        require(self.record(row(self.nodes, n["left"]))["text"] in ("<", "<=", ">", ">="),
                "expected one comparison in a growth guard")
        guard = self.term(n["left"], scope)
        self.idle_loops += 1
        return f"G.If{{{guard}, G.Abort{{}}, G.Name{{{slot}n}}}}"

    def push_integer(self, n, scope, slot):
        """Append one integer to an embedded array of the updated record.

        The model always succeeds. The compiled code only does so without
        moving the array, which the layout assumes by one free row.
        """
        sym, label = row(self.symbols, n["symbol"]), row(self.nodes, n["left"])
        args = list(chain(self.nodes, n["first"]))
        self.record(n)
        require(slot in self.editable and n["coerced_type"] == n["captures"] == -1
                and sym["flags"] == 65 and sym["node"] == -1 and label["kind"] == 17
                and label["symbol"] == n["symbol"] and self.record(label)["text"] == "push"
                and row(self.tokens, sym["name_token"])["text"] == "push" and len(args) == 2,
                "expected the two-argument push builtin")
        dest, item = args
        tab, table = self.member(dest, scope, indexed=True)
        receiver, ref = self.ref_name(row(self.nodes, row(self.nodes, dest["left"])["left"]), scope)
        key = ref["fields"].index(dest["symbol"])
        require(receiver == slot and tab == f"G.Member{{{slot}n, {key}n}}" and table["mode"] == "inline"
                and table["row"] in (4, 5, 8, 9) and item["type_id"] == table["row"]
                and item["coerced_type"] == item["captures"] == -1, "expected a push of one integer to an embedded array")
        require(key not in self.free_rows, "expected one push to each array")
        self.free_rows.append(key)
        self.edits.setdefault(slot, set()).add(key)
        table["revise"] = table["push"] = True
        table["columns"] = [{"name": "value", "type": table["row"], "offset": 0, "ordinal": 0}]
        return f"G.Update{{{slot}n, {key}n, G.PushRow{{{tab}, G.RowCell{{{self.term(item['id'], scope)}, G.EmptyRow{{}}}}}}}}"

    def next_record(self, value):
        """Beside loops, match each new record once before the next action uses it."""
        return f"G.Share{{{value}}}" if "extent" in self.functions[self.active[-1]] else value

    def scalar_loop(self, loop):
        """Whether a loop only assigns one local. Its body is checked later."""
        block = row(self.nodes, loop["right"])
        steps = list(chain(self.nodes, block["first"]))
        return len(steps) == 1 and self.local_edit(steps[0])

    def loop_parts(self, n, kind, text):
        """The body of a loop without a result. Its own token has no other meaning."""
        block = row(self.nodes, n["right"])
        for node, tag, word in ((n, kind, text), (block, 11, "{")):
            require(node["kind"] == tag and node["type_id"] == 0 and self.record(node)["text"] == word
                    and node["coerced_type"] == node["captures"] == node["symbol"] == node["third"] == -1,
                    "expected an ordinary loop")
        actions = list(chain(self.nodes, block["first"]))
        require(actions, "empty loop")
        return actions

    def next_slot(self):
        return len(self.bindings) - self.frame

    def effect_slot(self, node, fn):
        """Reserve a slot without a source name."""
        slot = self.next_slot()
        self.bindings[-1-node["id"]] = {"slot": slot, "type": "effect", "owner": fn["id"], "name": None,
                                        "node": node["id"]}
        return slot

    def loop_extent(self, side, scope, slot):
        """The table whose length limits a loop. Its rows at entry bound the passes."""
        entry = self.functions[self.active[-1]]
        require(slot == entry["slots"][0] and not entry["results"] and len(entry["params"]) == 1,
                "expected a record loop in a function of the record alone")
        value = self.term(side["id"], scope)
        found = re.fullmatch(rf"(?:G\.Binary\{{S\.SignedMul\{{False\{{\}}\}}, G\.Integer\{{2n\}}, )?"
                             rf"G\.Length\{{G\.Member\{{{slot}n, (\d+)n\}}\}}\}}?", value)
        require(found and value.count("{") == value.count("}"), "expected a table length as the loop bound")
        field = int(found[1])
        extent = entry.setdefault("extent", {"field": field})
        require(extent["field"] == field, "expected one table to bound every loop")
        if "slot" not in extent:
            extent["slot"] = self.effect_slot(side, row(self.nodes, self.active[-1]))
        return extent["slot"], field

    def doubling(self, loop, scope, slot, own):
        """Double one local until it reaches a multiple of a table length.

        The new value lives until the end of the block, so the local must
        belong to this block. An outer one would keep its old value there.
        """
        step, = self.loop_parts(loop, 28, "while")
        test = row(self.nodes, loop["left"])
        extent, field = self.loop_extent(row(self.nodes, test["right"]), scope, slot)
        name = row(self.nodes, step["left"])
        require(name["kind"] == 17 and name["symbol"] in own, "expected a size declared in the same block")
        size = self.bindings[name["symbol"]]["slot"]
        condition = self.term(test["id"], scope)
        require(test["type_id"] == 1 and condition.startswith(f"G.Binary{{S.SignedLt{{}}, G.Name{{{size}n}}, "),
                "expected a signed size test")
        local, value = self.local_assign(step, scope)
        require((local, value) == (size, f"G.Binary{{S.ShiftLeft{{64n}}, G.Name{{{size}n}}, G.Integer{{1n}}}}"),
                "expected the size to double")
        return (f"G.Walk{{{extent}n, {field}n, {size}n, {condition}, G.Boolean{{False{{}}}}, G.Name{{{size}n}}, "
                f"{value},")

    def record_loop(self, n, scope, slot):
        """Repeat a record update while the test holds or over a range of indices."""
        fn = self.active_function(scope)
        inner = scope.copy()
        require(slot in self.editable, "expected an exclusive receiver")
        if n["kind"] == 28:
            actions = self.loop_parts(n, 28, "while")
            test = row(self.nodes, n["left"])
            require(test["type_id"] == 1, "expected a boolean loop test")
            extent, field = self.loop_extent(row(self.nodes, test["right"]), inner, slot)
            condition = self.term(test["id"], inner)
            counter = self.effect_slot(n, fn)
            step = self.edit_block(actions, inner, slot)
            return (f"G.Let{{{counter}n, G.Integer{{0n}}, G.Passes{{{slot}n, {extent}n, {field}n, {counter}n, "
                    f"{condition}, {step}, G.Name{{{counter}n}}}}}}")
        actions = self.loop_parts(n, 29, "for")
        extent = self.functions[self.active[-1]].get("extent", {})
        require("slot" in extent, "expected an earlier loop over a table length")
        span = row(self.nodes, n["left"])
        self.record(span)
        ends = [row(self.nodes, span[k]) for k in ("left", "right")]
        require(span["kind"] == 46 and span["integer"] == 17 and span["type_id"] == 5
                and span["coerced_type"] == span["captures"] == -1
                and all(e["type_id"] == 5 and e["coerced_type"] == e["captures"] == -1 for e in ends),
                "expected a half-open i64 range")
        start, end = (self.term(e["id"], inner) for e in ends)
        item = row(self.nodes, n["first"])
        require(item["next"] == item["right"] == -1 and item["type_id"] == 5, "expected one loop index")
        at = self.bind(fn, item, 48, inner)
        limit = self.effect_slot(n, fn)
        step = self.edit_block(actions, inner, slot)
        self.arithmetic = True
        return (f"G.Let{{{at}n, {start}, G.Let{{{limit}n, {end}, G.Passes{{{slot}n, {extent['slot']}n, {extent['field']}n, "
                f"{at}n, G.Binary{{S.SignedLt{{}}, G.Name{{{at}n}}, G.Name{{{limit}n}}}}, {step}, "
                f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{at}n}}, G.Integer{{1n}}}}}}}}}}")

    def table_reset(self, call, scope, slot):
        """Remove every row of a table, or give an array its default rows."""
        name = self.record(call)["text"]
        self.record(row(self.nodes, call["left"]))
        args = list(chain(self.nodes, call["first"]))
        require(call["third"] == call["right"] == -1 and len(args) == (1 if name == "clear" else 3),
                "expected an array update")
        tab, table = self.member(args[0], scope, indexed=True)
        entry = self.functions[self.active[-1]]
        fields = entry["projected"]["fields"]
        key = fields.index(args[0]["symbol"])
        require(tab == f"G.Member{{{slot}n, {key}n}}" and slot in self.editable and table["mode"] == "dynamic"
                and table["fields"] and row(self.types, args[0]["type_id"])["flags"] == 0,
                "expected a mutable array of records")
        self.edits.setdefault(slot, set()).add(key)
        require("extent" in entry, "expected an array update between record loops")
        if name == "clear":
            table["clear"] = True
            return f"G.Update{{{slot}n, {key}n, G.Clear{{{tab}}}}}"
        require(table.get("clear"), "expected a cleared array")
        table["refill"] = True
        target = args[1]
        require(target["type_id"] == 5 and target["captures"] == target["coerced_type"] == -1,
                "expected an i64 array length")
        length = self.term(target["id"], scope)
        cells = self.push_item(args[2], table, scope, entry)
        entry["fill_constructor"] = entry.pop("row_constructor")
        for part in chain(self.nodes, args[2]["first"]):
            self.observe_column(part, table)
        return f"G.Update{{{slot}n, {key}n, G.Resize{{{tab}, G.Pair{{{length}, {cells}}}}}}}"

    def mixed_writes(self, fn, statements, references):
        """Whether one exclusive record takes stores into a slice and into another field.

        The profile is for a loop, a constructed row or stores into two slices.
        Any other update of one record has an older form.
        """
        if len(references) != 1 or row(self.types, references[0]["id"])["flags"] or self.functions[fn["id"]]["index"]:
            return False
        fields, slices, special = set(), set(), False
        todo = list(statements)
        seen = set()
        while todo:
            n = todo.pop()
            if n["id"] in seen:
                return False
            seen.add(n["id"])
            if n["kind"] in (11, 33):
                todo.extend(chain(self.nodes, n["first"]))
            elif n["kind"] in (27, 28):
                special |= n["kind"] == 28
                todo.extend(row(self.nodes, n[k]) for k in ("right", "third") if n[k] >= 0)
            elif n["kind"] == 20:
                return False
            elif n["kind"] == 36:
                access = row(self.nodes, n["left"])
                if access["kind"] == 17:
                    continue
                item = row(self.nodes, access["left"]) if access["kind"] == 21 else access
                indexed = item["kind"] == 22
                if indexed:
                    access = row(self.nodes, item["left"])
                if access["kind"] != 21:
                    return False
                kind = row(self.types, access["type_id"])["kind"]
                if indexed and kind != 6:
                    return False
                if indexed:
                    slices.add(access["symbol"])
                    special |= row(self.nodes, n["right"])["kind"] == 26
                fields.add(access["symbol"])
        return len(slices) > 0 and len(fields) > 1 and (special or len(slices) > 1)

    def edit_owners(self, fn, statements, references, slots):
        """Suggest the written records. Each update still has to prove it uses its own slot."""
        candidates = [i for i, r in enumerate(references) if row(self.types, r["id"])["flags"] == 0]
        # Two references to one struct would share their observed fields.
        if len(candidates) < 2 or len({r["element"] for r in references}) != len(references):
            return candidates[:1]
        owners = self.written_slots(fn, statements)
        return [i for i in candidates if slots[i] in owners]

    def active_function(self, scope):
        """The function whose parameters are in scope owns any new local."""
        owner, = {self.bindings[sym]["owner"] for sym in scope}
        return row(self.nodes, owner)

    def edit_owner(self, fn, statements, candidates, slots):
        """Suggest one output. Each subsequent update still has to prove it uses that slot."""
        owners = self.written_slots(fn, statements)
        chosen = [i for i in candidates if slots[i] in owners]
        require(len(chosen) == 1, "expected one writable record")
        return chosen[0]

    def updating_guard(self, fn, n):
        """Whether the condition runs a query that updates the first record."""
        first = row(self.nodes, fn["first"])
        entry = self.functions[fn["id"]]
        return bool(entry.get("projected") and row(self.types, first["type_id"])["flags"] == 0
                    and self.returns_receiver(fn, [row(self.nodes, n["left"])]))

    def written_slots(self, fn, statements):
        todo = list(statements)
        seen = set()
        owners = set()
        while todo:
            n = todo.pop()
            if n["id"] in seen:
                continue
            seen.add(n["id"])
            if n["kind"] in (11, 33):
                todo.extend(chain(self.nodes, n["first"]))
            elif n["kind"] in (27, 28, 29, 30):
                todo.extend(row(self.nodes, n[k]) for k in ("right", "third") if n[k] >= 0)
                if n["kind"] == 27 and self.updating_guard(fn, n):
                    owners.add(self.bindings[row(self.nodes, fn["first"])["symbol"]]["slot"])
            elif n["kind"] == 36:
                base = row(self.nodes, n["left"])
                path = set()
                while base["kind"] in (21, 22) or base["kind"] == 18 and base["integer"] == 23:
                    require(base["id"] not in path, "cyclic edit operand")
                    path.add(base["id"])
                    base = row(self.nodes, base["left"])
                if base["kind"] == 17 and base["symbol"] in self.bindings:
                    owners.add(self.bindings[base["symbol"]]["slot"])
            elif n["kind"] == 20 and n["symbol"] >= 0:
                decl = row(self.symbols, n["symbol"])["node"]
                if decl < 0:
                    if row(self.tokens, n["token"])["text"] == "push" and n["first"] >= 0:
                        base = row(self.nodes, n["first"])
                        while base["kind"] == 21 or base["kind"] == 18 and base["integer"] == 23:
                            base = row(self.nodes, base["left"])
                        if base["kind"] == 17 and base["symbol"] in self.bindings:
                            owners.add(self.bindings[base["symbol"]]["slot"])
                    continue
                target = row(self.nodes, decl)
                if target["kind"] != 3 or target["left"] >= 0:
                    continue
                callee = self.function(target)
                if callee.get("projected"):
                    args = list(chain(self.nodes, n["first"]))
                    owner = record_positions(callee)[record_output(callee)]
                    require(owner < len(args), "missing reborrowed argument")
                    arg = args[owner]
                    if arg["kind"] == 17 and arg["symbol"] in self.bindings:
                        owners.add(self.bindings[arg["symbol"]]["slot"])
        return owners

    def store_body(self, fn, statements, scope, entry, references):
        """Write several disjoint records. The result holds all of them in parameter order."""
        require(statements, "empty record body")
        owned = [record_slots(entry)[i] for i in entry["stores"]]
        self.editable.update(owned)
        self.read_tables.update(slot for slot in record_slots(entry) if slot not in owned)
        result = f"G.Name{{{owned[-1]}n}}"
        for slot in reversed(owned[:-1]):
            result = f"G.Pair{{G.Name{{{slot}n}}, {result}}}"
        tree = self.store_actions(fn, statements, scope, set(owned), result, result)
        if len(owned) == 1:
            require(len(self.functions) == 1, "expected an update of one record without a query")
            tables = [f["table"]["row"] for f in references[0]["observed"] if "table" in f]
            require(len(set(tables)) == len(tables), "slices of one row type can share rows")
        written = {slot for slot in owned if self.edits.get(slot)}
        require(written == set(owned), "missing update of a writable record")
        for i in entry["stores"]:
            for field in references[i]["observed"]:
                if table := field.get("table"):
                    require(table["mode"] in ("dynamic", "mutable") and not packed_bytes(table) and not table.get("append"),
                            "unsupported table in a writable record")
        return tree

    def store_actions(self, fn, actions, scope, owned, rest, result):
        """Thread every record through the actions. Both sides of a branch
        over several records continue with the statements after it."""
        if not actions:
            return rest
        n, *later = actions
        if n["kind"] == 10 and n["flags"] & 1 and later and later[0]["kind"] == 28:
            return self.store_probe(fn, n, *later, scope=scope, owned=owned, rest=rest, result=result)
        if n["kind"] == 33:
            self.record(n)
            require(n["symbol"] == fn["symbol"] and n["next"] == n["coerced_type"] == -1
                    and all(n[k] == -1 for k in ("left", "right", "third", "aux", "captures")),
                    "expected a final record action")
            final = list(chain(self.nodes, n["first"]))
            require(len(final) < 2, "expected a final record action")
            # A return does not continue after the enclosing branch.
            return self.store_actions(fn, final, scope, owned, result, result)
        if n["kind"] == 10:
            self.record(n)
            require(n["type_id"] in TYPES and not n["flags"] & (1 << 23 | 1) and n["right"] >= 0
                    and row(self.nodes, n["right"])["type_id"] == n["type_id"],
                    "expected an unconverted immutable scalar")
            value = self.term(n["right"], scope)
            slot = self.bind(fn, n, 10, scope)
            return f"G.Let{{{slot}n, {value}, {self.store_actions(fn, later, scope, owned, rest, result)}}}"
        targets = self.written_slots(fn, [n])
        guarded = n["kind"] == 27 and self.updating_guard(fn, n)
        if len(targets) == 1 and not guarded and not self.continues(fn, n):
            slot, = targets
            require(slot in owned, "write outside the exclusive records")
            value = self.edit_action(n, scope, slot)
            return f"G.Let{{{slot}n, {value}, {self.store_actions(fn, later, scope, owned, rest, result)}}}"
        require(self.record(n)["text"] == "if" and n["kind"] == 27 and n["type_id"] == 0
                and n["coerced_type"] == n["captures"] == -1 and row(self.nodes, n["left"])["type_id"] == 1,
                "expected a branch over several records")
        prefixes = []
        if guarded:
            # The answer and the updated record are bound before either arm.
            test = row(self.nodes, n["left"])
            self.revising.add(fn["id"])
            guard = self.bind_answer(fn, test, self.query(fn, test, scope), prefixes)
            self.revising.remove(fn["id"])
        else:
            guard = self.term(n["left"], scope)
        if later:
            rest = self.store_actions(fn, later, scope, owned, rest, result)
            require(len(rest) <= 16384, "too many paths over several records")
        arms = []
        for key in ("right", "third"):
            if n[key] == -1:
                arms.append(rest)
                continue
            block = row(self.nodes, n[key])
            if key == "third" and block["kind"] == 27 and block["next"] == -1:
                arms.append(self.store_actions(fn, [block], scope, owned, rest, result))
                continue
            self.record(block)
            require(block["kind"] == 11 and block["coerced_type"] == block["captures"] == block["next"] == -1,
                    "expected a record block")
            arms.append(self.store_actions(fn, list(chain(self.nodes, block["first"])), scope, owned, rest, result))
        tree = f"G.If{{{guard}, {arms[0]}, {arms[1]}}}"
        for step in reversed(prefixes):
            tree = f"{step} {tree}}}"
        return tree

    def store_probe(self, fn, seed, loop, *later, scope, owned, rest, result):
        """Search the rows of one table with an i64 cursor.

        The body binds scalars, may update the record and return at the
        first match, and otherwise only moves the cursor. The statements
        after the loop run where its test fails.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        block = get(loop["right"])
        self.record(block)
        body = list(chain(self.nodes, block["first"]))
        require(self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["first"] == loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and seed["type_id"] == 5 and seed["captures"] == -1 and seed["right"] >= 0
                and get(seed["right"])["type_id"] == 5 and get(loop["left"])["type_id"] == 1
                and block["kind"] == 11 and block["next"] == block["coerced_type"] == block["captures"] == -1
                and len(body) >= 2 and [a["kind"] for a in body[-2:]] == [27, 36]
                and all(a["kind"] == 10 for a in body[:-2])
                and "probe" not in entry and "walk" not in entry and len(owned) == 1, "expected one probe of the record")
        *names, guard, move = body
        start = self.term(seed["right"], scope)
        inner = scope.copy()
        slot = self.bind(fn, seed, 10, inner, mutable=True)
        after = inner.copy()
        test = self.term(loop["left"], inner)
        # The first table read of the test at the cursor bounds the visits.
        read = get(get(loop["left"])["left"])
        require(get(loop["left"])["kind"] == 19 and read["kind"] == 22 and get(read["right"])["kind"] == 17
                and get(read["right"])["symbol"] == seed["symbol"], "expected a test of the row at the cursor")
        _, table = self.row_index(read, inner, scalar=True)
        root, field = self.walk_table(entry, table)
        require({root} == owned, "expected rows of the written record")
        entry["probe"] = {"loop": loop["id"], "cursor": seed["id"]}
        bound = []
        for name in names:
            require(name["type_id"] in TYPES and not name["flags"] & (1 << 23 | 1) and name["right"] >= 0
                    and get(name["right"])["type_id"] == name["type_id"], "expected an unconverted immutable scalar")
            value = self.term(name["right"], inner)
            bound.append((self.bind(fn, name, 10, inner), value))

        def visible(tree):
            for local, value in reversed(bound):
                tree = f"G.Let{{{local}n, {value}, {tree}}}"
            return tree

        hit = get(guard["right"])
        self.record(hit)
        actions = list(chain(self.nodes, hit["first"]))
        require(self.record(guard)["text"] == "if" and guard["type_id"] == 0 and get(guard["left"])["type_id"] == 1
                and guard["third"] == guard["coerced_type"] == guard["captures"] == -1
                and hit["kind"] == 11 and hit["next"] == hit["coerced_type"] == hit["captures"] == -1
                and actions and actions[-1]["kind"] == 33, "expected a returning match")
        stop = visible(self.term(guard["left"], inner))
        found = visible(self.store_actions(fn, actions, inner.copy(), owned, result, result))
        target = get(move["left"])
        self.record(target)
        require(self.record(move)["text"] == "=" and move["integer"] == 36 and move["type_id"] == 0
                and move["symbol"] == move["coerced_type"] == move["captures"] == -1
                and target["kind"] == 17 and target["symbol"] == seed["symbol"]
                and target["coerced_type"] == target["captures"] == -1
                and get(move["right"])["type_id"] == 5, "expected one move of the cursor")
        step = visible(self.term(move["right"], inner))
        finish = self.store_actions(fn, later, after, owned, rest, result)
        self.memory = True
        return (f"G.Let{{{slot}n, {start}, G.Walk{{{root}n, {field}n, {slot}n, {test}, {stop}, "
                f"{found}, {step}, {finish}}}}}")

    def edit_row(self, action, token, index, scope, slot):
        """Store one constructed row over an existing row of a slice."""
        entry = self.functions[next(iter(self.functions))]
        item = row(self.nodes, action["right"])
        base, table = self.row_index(index, scope)
        owner = row(self.nodes, index["left"])
        receiver, key, _ = self.table_field(owner, scope)
        if item["kind"] == 22 and (self.loop_writers or self.steps):
            self.copied_row = not self.steps
            return self.copy_row(action, token, index, item, scope, slot)
        require(slot in self.editable and (self.steps or "stores" in entry and "row_constructor" not in entry)
                and token["text"] == "=" and action["integer"] == 36 and action["symbol"] == -1
                and (item["kind"] == 26 and self.record(item)["text"] == "{" or self.steps and item["kind"] == 17)
                and item["captures"] == item["coerced_type"] == -1 and receiver == slot and base == f"G.Member{{{slot}n, {key}n}}"
                and table["mode"] in (("dynamic", "inline") if self.steps else ("mutable",))
                and row(self.types, owner["type_id"])["flags"] == 0,
                "expected a constructed row for an exclusive slice")
        self.edits.setdefault(slot, set()).add(key)
        table["revise"] = True
        at = self.row_key(index, scope)
        if item["kind"] == 17:
            if item["symbol"] == self.copied_item and item["symbol"] in self.local_rows:
                layout, borrowed = self.local_rows[item["symbol"]]
                binding = self.bindings[item["symbol"]]
                require(not borrowed and layout is table and item["symbol"] in scope
                        and row(self.nodes, binding["node"])["kind"] == 48 and item["type_id"] == table["row"]
                        and self.record(item)["text"] == binding["name"], "expected a copied element")
                for i, field in enumerate(table["fields"]):
                    require(self.observe_field(row(self.nodes, field), table) == i, "wrong column order")
                    cell = f"G.Member{{{binding['slot']}n, {i}n}}"
                    base = f"G.Revise{{{base}, G.Pair{{{at}, G.Pair{{G.Integer{{{i}n}}, {cell}}}}}}}"
                return f"G.Update{{{slot}n, {key}n, {base}}}"
            for ordinal, cell in enumerate(self.given_cells(item, table, scope)):
                base = f"G.Revise{{{base}, G.Pair{{{at}, G.Pair{{G.Integer{{{ordinal}n}}, {cell}}}}}}}"
            return f"G.Update{{{slot}n, {key}n, {base}}}"
        self.row_constructor(item, table, entry)
        for ordinal, (part, field) in enumerate(self.row_parts(item, table)):
            require(self.observe_column(part, table) == ordinal, "wrong column order")
            cell = self.push_cell(part, field, scope, unsigned=not self.steps)
            base = f"G.Revise{{{base}, G.Pair{{{at}, G.Pair{{G.Integer{{{ordinal}n}}, {cell}}}}}}}"
        if self.steps:
            constructor = entry.pop("row_constructor")
            if constructor not in entry.setdefault("packed_constructors", []):
                entry["packed_constructors"].append(constructor)
        return f"G.Update{{{slot}n, {key}n, {base}}}"

    def copy_row(self, action, token, index, item, scope, slot):
        """Store one row of a table over another row of the same table."""
        base, table = self.row_index(index, scope)
        source, other = self.row_index(item, scope)
        owner = row(self.nodes, index["left"])
        receiver, key, _ = self.table_field(owner, scope)
        require(slot in self.editable and token["text"] == "=" and action["integer"] == 36 and action["symbol"] == -1
                and item["type_id"] == index["type_id"] and item["captures"] == item["coerced_type"] == -1
                and receiver == slot and base == source == f"G.Member{{{slot}n, {key}n}}" and other is table
                and table["mode"] in ("dynamic", "inline") and row(self.types, owner["type_id"])["flags"] == 0,
                "expected a row of the same exclusive table")
        self.edits.setdefault(slot, set()).add(key)
        table["revise"] = True
        at, there = self.row_key(index, scope), self.row_key(item, scope)
        changed = base
        for ordinal, field in enumerate(table["fields"]):
            require(self.observe_field(row(self.nodes, field), table) == ordinal, "wrong column order")
            # Every column comes from the table as it was before the store.
            cell = f"G.Column{{{base}, G.Pair{{{there}, G.Integer{{{ordinal}n}}}}}}"
            changed = f"G.Revise{{{changed}, G.Pair{{{at}, G.Pair{{G.Integer{{{ordinal}n}}, {cell}}}}}}}"
        return f"G.Update{{{slot}n, {key}n, {changed}}}"

    def table_field(self, owner, scope):
        """The record and field that hold a table."""
        if owner["kind"] == 18:
            owner = row(self.nodes, owner["left"])
        access = row(self.nodes, owner["left"])
        receiver, ref = self.ref_name(row(self.nodes, access["left"]), scope)
        return receiver, ref["fields"].index(owner["symbol"]), ref

    def continues(self, fn, n):
        """Whether an action binds a local, returns or runs an updating query, and so needs what follows it."""
        todo = [n]
        while todo:
            n = todo.pop()
            if n["kind"] in (10, 33):
                return True
            if n["kind"] == 11:
                todo.extend(chain(self.nodes, n["first"]))
            elif n["kind"] == 27:
                if self.updating_guard(fn, n):
                    return True
                todo.extend(row(self.nodes, n[k]) for k in ("right", "third") if n[k] >= 0)
        return False

    def edit_push(self, call, scope, slot):
        """Append to one dynamic table and keep every other field of the record."""
        require(slot in self.editable and call["coerced_type"] == call["captures"] == -1
                and self.record(call)["text"] == "push", "expected a push to the edited record")
        receiver, item, tab, table = self.push_target(call, scope)
        entry = self.functions[self.bindings[row(self.nodes, row(self.nodes, receiver["left"])["left"])["symbol"]]["owner"]]
        key = entry["projected"]["fields"].index(receiver["symbol"])
        require(tab == f"G.Member{{{slot}n, {key}n}}" and "row_argument" not in entry
                and self.pushes.setdefault(slot, key) == key, "expected pushes to one table of the edited record")
        payload = self.push_item(item, table, scope, entry)
        table["append"] = True
        if table["fields"]:
            if "placed" in entry:
                # A function can push rows in several branches.
                found = {}
                self.row_constructor(item, table, found)
                entry["placed"]["literals"].append(found["row_constructor"])
            for part in chain(self.nodes, item["first"]):
                self.observe_column(part, table)
        else:
            table["columns"] = [{"name": "value", "type": table["row"], "offset": 0, "ordinal": 0}]
        return f"G.Update{{{slot}n, {key}n, G.PushRow{{{tab}, {payload}}}}}"

    def edit_trace(self, call, scope, slot):
        """Store the events of one stream helper in a field after the declared ones."""
        entry = self.functions[next(iter(self.functions))]
        require(slot in self.editable and len(self.active) == 1 and record_slots(entry) == [slot]
                and "trace" not in entry, "expected one output call in the entry")
        trace = self.call(call, scope, results=[], effect=True, output=True)
        entry["trace"] = len(entry["projected"]["fields"])
        self.edits.setdefault(slot, set()).add(None)
        return f"G.Update{{{slot}n, {entry['trace']}n, {trace}}}"

    def edit_action(self, n, scope, slot):
        if n["kind"] == 20 and self.builtin(n, "push"):
            # The array is part of the record or belongs to an arena.
            if n["first"] >= 0 and self.array_name(row(self.nodes, n["first"]), scope):
                return self.collect_row(n, scope, slot)
            embedded = n["first"] >= 0 and row(self.types, row(self.nodes, n["first"])["type_id"])["kind"] == 5
            if embedded and row(self.types, row(self.nodes, n["first"])["type_id"])["element"] in TYPES:
                return self.push_integer(n, scope, slot)
            return self.push_table(n, scope, slot) if embedded else self.edit_push(n, scope, slot)
        token = self.record(n)
        if n["kind"] == 20 and token["text"] == "push":
            return self.edit_push(n, scope, slot)
        require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1,
                "expected a void action")
        if n["kind"] == 20 and [a["type_id"] for a in chain(self.nodes, n["first"])] == [12]:
            return self.edit_trace(n, scope, slot)
        if n["kind"] == 11:
            actions = list(chain(self.nodes, n["first"]))
            return self.edit_block(actions, scope, slot)
        if n["kind"] == 27:
            require(row(self.nodes, n["left"])["type_id"] == 1, "expected a boolean guard")
            guard = self.term(n["left"], scope)
            yes = self.edit_action(row(self.nodes, n["right"]), scope, slot)
            no = (self.edit_action(row(self.nodes, n["third"]), scope, slot)
                  if n["third"] != -1 else f"G.Name{{{slot}n}}")
            return f"G.If{{{guard}, {yes}, {no}}}"
        if n["kind"] == 28 and self.only_pushes(n):
            return self.idle_growth(n, scope, slot)
        if n["kind"] == 28 and self.follows_list(n):
            return self.list_relay(self.active_function(scope), n, token, scope, slot)
        if n["kind"] in (28, 29):
            return self.record_loop(n, scope, slot)
        if n["kind"] == 20 and (self.builtin(n, "clear") or self.builtin(n, "resize")
                                and len(list(chain(self.nodes, n["first"]))) == 3
                                and row(self.nodes, row(self.nodes, n["first"])["next"])["next"] >= 0
                                and row(self.nodes, row(self.nodes, row(self.nodes, n["first"])["next"])["next"])["kind"] == 26):
            return self.table_reset(n, scope, slot)
        if n["kind"] == 20 and self.builtin(n, "resize"):
            return self.resize_table(n, scope, slot)
        if n["kind"] == 20 and self.updates_arrays(n):
            return self.inline_arrays(n, scope, slot)
        if n["kind"] == 20:
            if self.generic_helper(n):
                return self.slot_write(n, scope, slot)
            call = self.call(n, scope, results=[], effect=True)
            callee = self.functions[row(self.symbols, n["symbol"])["node"]]
            require(callee.get("projected") and not callee.get("guarded_push")
                    and ("resized" not in callee or "lists" in self.functions[next(iter(self.functions))])
                    and not callee.get("link"), "expected a record update call")
            args = list(chain(self.nodes, n["first"]))
            positions = record_positions(callee)
            owner = positions[record_output(callee)]
            inner = None
            if owner < len(args) and args[owner]["kind"] == 18:
                actual, inner, _ = self.embedded_record(args[owner], scope)
                require(callee.get("revision") is None and "keyed" not in callee and "rewrites" not in callee,
                        "expected scalar updates of an embedded record")
                require(actual == slot, "update must reborrow the same receiver")
                for i in positions:
                    require(i == owner or self.ref_name(args[i], scope)[0] != actual,
                            "update aliases another argument")
            else:
                self.same_receiver(args, callee, scope, slot)
            self.edits.setdefault(slot, set()).update(callee.get("resized", callee.get(
                "rewrites", callee.get("keyed", []) + [callee.get("revision")])))
            if inner is not None:
                # Put the callee's record back. The parent keeps every other field.
                return f"G.Update{{{slot}n, {inner}n, {call}}}"
            return call
        require(n["kind"] == 36 and n["integer"] == token["kind"], "expected a record update")
        field = row(self.nodes, n["left"])
        if field["kind"] == 21 and (row(self.nodes, field["left"])["kind"] == 22 or self.named_row(n)):
            return self.edit_column(n, token, field, row(self.nodes, field["left"]), scope, slot)
        if field["kind"] == 22 and (row(self.nodes, n["right"])["kind"] == 26
                                    or row(self.nodes, n["right"])["kind"] == 22 and row(self.types, field["type_id"])["kind"] == 8
                                    or self.steps and row(self.types, field["type_id"])["kind"] == 8):
            return self.edit_row(n, token, field, scope, slot)
        if field["kind"] == 22:
            header = row(self.nodes, field["left"])
            if header["kind"] == 17 and slice_loan(row(self.types, header["type_id"])):
                entry = next(iter(self.functions.values()))
                require(entry.get("slice_write") == 1 and header["symbol"] in scope
                        and header["type_id"] == entry["params"][1] and header["coerced_type"] == -1
                        and row(self.nodes, field["right"])["type_id"] == 5
                        and self.bindings[header["symbol"]]["slot"] == entry["slots"][1] == slot
                        and token["text"] == "=" and n["symbol"] == -1
                        and field["type_id"] == row(self.nodes, n["right"])["type_id"] == 5,
                        "expected an assignment to an exclusive i64 slice")
                base, _ = self.row_index(field, scope, scalar=True, store=True)
                require(base == f"G.Name{{{slot}n}}", "wrong slice base")
                idx = self.row_key(field, scope)
                rhs = self.term(n["right"], scope)
                self.edits.setdefault(slot, set()).add("slice")
                return f"G.Revise{{{base}, G.Pair{{{idx}, G.Pair{{G.Integer{{0n}}, {rhs}}}}}}}"
            name = row(self.nodes, header["left"]) if header["kind"] == 18 else header
            borrowed = name["kind"] == 17 and name["symbol"] in self.views
            if borrowed or row(self.types, header["type_id"])["kind"] == 5 and header["kind"] == 21:
                if not borrowed and (field["type_id"] != 4 or token["text"] != "="):
                    return self.edit_cell(n, token, field, scope, slot)
                return self.edit_element(n, token, field, scope, slot)
            self.element_store = True
            return self.edit_column(n, token, field, field, scope, slot)
        cell = self.scalar_name(field, scope)
        base, key, projected = self.member(field, scope) if cell is None else (cell, 0, True)
        require(base == slot and projected, "expected an exclusive record member")
        self.edits.setdefault(slot, set()).add(None)
        ty = field["type_id"] if cell is None else row(self.types, field["type_id"])["element"]
        op = token["text"]
        require(cell is None or op == "=" and n["symbol"] == -1 and row(self.nodes, n["right"])["type_id"] == ty,
                "expected a store of a number with the same type")
        if op in ("--", "++"):
            require(n["right"] == -1, "unexpected step operand")
            value = "G.Integer{1n}"
        else:
            kind = row(self.nodes, n["right"])["type_id"]
            narrow = (op, ty, kind) == ("=", 4, 5)
            require(kind == ty or narrow, "assignment conversion")
            value = self.low_literal(n["right"]) if narrow else self.term(n["right"], scope)
        if ty == 4 and op in ("+=", "-="):
            require(n["symbol"] == -1 and n["integer"] == (26 if op == "+=" else 27),
                    "expected built-in i32 field update")
            value = self.stepped(op, ty, f"G.Member{{{slot}n, {key}n}}", value)
        elif ty == 9 and op in ("+=", "^="):
            tag, code = ("WrapAdd", 26) if op == "+=" else ("BitXor", 33)
            require(n["symbol"] == -1 and n["integer"] == code, "expected built-in u64 field update")
            value = f"G.Binary{{S.{tag}{{64n}}, G.Member{{{slot}n, {key}n}}, {value}}}"
        elif op in ("+=", "++"):
            require(ty == 5 and n["symbol"] == -1 and n["integer"] == (26 if op == "+=" else 34),
                    "expected built-in i64 field addition")
            self.arithmetic = True
            value = f"G.Compute{{S.Plus{{}}, False{{}}, G.Member{{{slot}n, {key}n}}, {value}}}"
        elif op != "=":
            require(ty in (5, 9) and n["symbol"] == -1 and (op, n["integer"]) in (("-=", 27), ("--", 35)),
                    "unsupported record assignment")
            if ty == 5 and self.general:
                # The rounds of a loop bound the difference, which can be negative.
                self.arithmetic = True
                value = f"G.Compute{{S.Minus{{}}, False{{}}, G.Member{{{slot}n, {key}n}}, {value}}}"
            else:
                tag = "SignedSub" if ty == 5 else "Sub"
                value = f"G.Binary{{S.{tag}{{}}, G.Member{{{slot}n, {key}n}}, {value}}}"
        return f"G.Update{{{slot}n, {key}n, {value}}}"

    def generic_helper(self, call):
        """A template instance called with a table field, a borrowed count and an item."""
        decl = row(self.symbols, call["symbol"])["node"]
        if decl < 0 or call["first"] < 0 or row(self.nodes, call["first"])["kind"] != 21:
            return False
        borrow = row(self.nodes, call["first"])["next"]
        if borrow < 0 or row(self.nodes, borrow)["kind"] != 18 or row(self.nodes, borrow)["integer"] != 49:
            return False
        item = row(self.nodes, borrow)["next"]
        if item < 0 or row(self.nodes, item)["next"] != -1:
            return False
        origin = row(self.nodes, decl)["origin"]
        return origin >= 0 and bool(row(self.nodes, origin)["flags"] & 128)

    def slot_write(self, call, scope, slot):
        """Fill the spare row at the count, or append one, then count it."""
        entry = self.functions[next(iter(self.functions))]
        symbol = row(self.symbols, call["symbol"])
        fn = row(self.nodes, symbol["node"])

        def get(i):
            n = row(self.nodes, i)
            self.record(n)
            if n["kind"] == 20 and n["id"] != call["id"]:
                name = self.record(n)["text"]
                require(self.builtin(n, name) and self.record(row(self.nodes, n["left"]))["text"] == name,
                        "expected a builtin in a slot helper")
            return n

        require(len(self.active) == 1 and "extension" not in entry and slot in self.editable
                and symbol["flags"] & 1 and fn["symbol"] == symbol["id"]
                and row(self.nodes, call["left"])["symbol"] == symbol["id"]
                and self.record(row(self.nodes, call["left"]))["text"] == self.record(fn)["text"],
                "expected one slot helper on the only record")
        owner = row(self.nodes, row(self.nodes, entry["root"])["first"])["symbol"]
        data, count, item, word = slots.arguments(get, call, owner)

        def types(i):
            self.components[i] = row(self.types, i)
            return self.components[i]

        slots.body(get, lambda n: row(self.tokens, n["token"])["text"], types, fn,
                   types(data["type_id"]), types(word))
        tab, table = self.member(data, scope, indexed=True)
        base, key, _ = self.member(count, scope)
        whole = item["kind"] == 26
        require(base == slot and table["mode"] == "dynamic" and bool(table["fields"]) == whole
                and (whole or table["row"] == slots.ITEM), "expected a dynamic table of the receiver")
        table["append"] = table["revise"] = True
        if whole:
            parts = list(chain(self.nodes, item["first"]))
            payload = self.push_item(item, table, scope, entry)
            for part in parts:
                self.observe_column(part, table)
            cells = [self.push_cell(part, row(self.nodes, field), scope)
                     for part, field in zip(parts, table["fields"], strict=True)]
        else:
            table["columns"] = [{"name": "value", "type": 5, "offset": 0, "ordinal": 0}]
            cells = [self.term(item["id"], scope)]
            payload = f"G.RowCell{{{cells[0]}, G.EmptyRow{{}}}}"
        field = entry["projected"]["fields"].index(data["symbol"])
        entry["extension"] = {"table": field, "count": key, "helper": fn["id"], "call": call["id"]}
        self.edits.setdefault(slot, set()).add("extension")
        self.arithmetic = True
        at = f"G.Member{{{slot}n, {key}n}}"
        # The store replaces the whole row, so every column has its own change.
        reused = tab
        for column, value in enumerate(cells):
            reused = f"G.Revise{{{reused}, G.Pair{{{at}, G.Pair{{G.Integer{{{column}n}}, {value}}}}}}}"
        rows = (f"G.If{{G.Binary{{S.SignedLt{{}}, {at}, G.Length{{{tab}}}}}, "
                f"{reused}, G.PushRow{{{tab}, {payload}}}}}")
        step = f"G.Compute{{S.Plus{{}}, False{{}}, {at}, G.Integer{{1n}}}}"
        return f"G.Let{{{slot}n, G.Update{{{slot}n, {field}n, {rows}}}, G.Update{{{slot}n, {key}n, {step}}}}}"

    def is_row_slot(self, statements, owner):
        """Find a new row that is written at a count, after any returning guards."""
        return slots.row_write(lambda i: row(self.nodes, i), lambda n: row(self.tokens, n["token"])["text"],
                               statements[-3:], owner["symbol"])

    def row_slot(self, fn, statements, plan, scope, entry):
        """Build one row, then reuse the row at the count or append it."""
        slot, = record_slots(entry)
        self.editable.add(slot)
        guards = []
        for n in statements[:-3]:
            self.record(n)
            exit_ = row(self.nodes, n["right"])
            require(n["kind"] == 27 and n["type_id"] == 0 and n["third"] == n["coerced_type"] == n["captures"] == -1
                    and self.record(n)["text"] == "if" and row(self.nodes, n["left"])["type_id"] == 1
                    and self.edit_exit(fn, exit_, scope, slot) == f"G.Name{{{slot}n}}", "expected a guard without an update")
            guards.append(self.term(n["left"], scope))
        for n in plan.values():
            if isinstance(n, dict):
                self.record(n)
        require(self.builtin(plan["push"], "push"), "expected the push builtin")
        for n in (plan["push"], row(self.nodes, plan["test"]["right"])):
            self.record(row(self.nodes, n["left"]))
        for block in (plan["choice"]["right"], plan["choice"]["third"]):
            self.record(row(self.nodes, block))
        test = self.term(plan["test"]["id"], scope)
        base, key, _ = self.member(plan["count"], scope)
        tab, table = self.member(row(self.nodes, plan["push"]["first"]), scope, indexed=True)
        header = row(self.types, plan["table"]["type_id"])
        result = row(self.types, plan["push"]["type_id"])
        if header["kind"] == 7:
            require(header["flags"] == 0, "expected an exclusive table")
        require(base == slot and table["mode"] in ("dynamic", "inline") and table["fields"]
                and table["row"] == plan["local"]["type_id"] == plan["place"]["type_id"]
                and result["kind"] == 7 and result["element"] == table["row"] and result["flags"] == 0,
                "expected a table of the exclusive record")
        payload = self.push_item({**plan["literal"]}, table, scope, entry)
        for part in chain(self.nodes, plan["literal"]["first"]):
            self.observe_column(part, table)
        name = row(self.types, table["row"])
        local = self.bind(fn, plan["local"], 10, scope, {"name": self.record(row(self.nodes, name["declaration"]))["text"]})
        for arm in (row(self.nodes, plan["push"]["first"])["next"], plan["store"]["right"]):
            self.record(row(self.nodes, arm))
        # The store and the increment name the same table and count.
        require(self.row_index(plan["place"], scope)[0] == tab
                and self.row_key(plan["place"], scope) == self.term(plan["count"]["id"], scope)
                and self.member(row(self.nodes, plan["step"]["left"]), scope)[:2] == (base, key), "row slot differs")
        if plan["step"]["right"] >= 0:
            self.record(row(self.nodes, plan["step"]["right"]))
        table["append"] = table["revise"] = True
        field = entry["projected"]["fields"].index(plan["table"]["symbol"])
        # The model of the compiled code changes one table, so no other one may be read.
        require([f["ordinal"] for f in entry["projected"]["observed"] if "table" in f] == [field],
                "row slot beside a second table")
        entry["extension"] = {"table": field, "count": key, "row": plan["literal"]["id"]}
        self.edits.setdefault(slot, set()).add("extension")
        self.arithmetic = True
        at = f"G.Member{{{slot}n, {key}n}}"
        push = f"G.PushRow{{{tab}, G.Name{{{local}n}}}}"
        store = f"G.Revise{{{tab}, G.Pair{{{at}, G.Name{{{local}n}}}}}}"
        yes, no = (push, store) if plan["equal"] else (store, push)
        step = f"G.Compute{{S.Plus{{}}, False{{}}, {at}, G.Integer{{1n}}}}"
        tree = (f"G.Let{{{local}n, {payload}, G.Let{{{slot}n, G.Update{{{slot}n, {field}n, G.If{{{test}, {yes}, {no}}}}}, "
                f"G.Update{{{slot}n, {key}n, {step}}}}}}}")
        for guard in reversed(guards):
            tree = f"G.If{{{guard}, G.Name{{{slot}n}}, {tree}}}"
        return tree

    def updates_arrays(self, call):
        """Whether a direct callee starts with an exclusive i32 array."""
        node = row(self.symbols, call["symbol"])["node"] if call["symbol"] >= 0 else -1
        if node < 0:
            return False
        fn = row(self.nodes, node)
        return fn["kind"] == 3 and fn["first"] >= 0 and self.exclusive_array(row(self.nodes, fn["first"])["type_id"])

    def exclusive_array(self, ty):
        ref = row(self.types, ty)
        if ref["kind"] != 7 or ref["flags"]:
            return False
        array = row(self.types, ref["element"])
        return array["kind"] == 5 and array["array_kind"] == 3 and array["element"] == 4

    def borrowed_array(self, n, scope, slot):
        """Reborrow one i32 array stored inside the exclusive record."""
        token = self.record(n)
        member = row(self.nodes, n["left"])
        ref = row(self.types, n["type_id"])
        require(n["kind"] == 18 and n["integer"] == 49 and n["flags"] & (1 << 34)
                and n["coerced_type"] == n["captures"] == n["symbol"] == -1
                and all(n[k] == -1 for k in ("right", "third", "first"))
                and self.exclusive_array(ref["id"]) and ref["storage"] == 0 and ref["size"] == 4
                and member["kind"] == 21 and member["token"] == n["token"]
                and member["type_id"] == ref["element"]
                and self.record(member) == token, "expected an implicit borrow of an embedded array")
        _, table, key = self.owned_array(member, scope, slot)
        self.components[ref["id"]] = ref
        return key, table

    def update_pair(self, fn, entry, params, scope):
        """Bind two exclusive headers as fields 1 and 2, as in an inlined array update."""
        require(all(p["right"] == -1 for p in params) and all(1 <= t <= 9 for t in entry["params"][2:])
                and entry["slots"][:2] == [0, 1], "expected two array parameters followed by scalars")
        self.editable.add(0)
        # Inputs remain independent one-field records. The array body
        # can access these arguments only through its two views.
        tables = [record["observed"][0]["table"] for record in projected_records(entry)]
        for i, p in enumerate(params[:2]):
            self.views[p["symbol"]] = 0, i + 1, tables[i], p["type_id"]
        body = self.array_actions(fn, [row(self.nodes, fn["right"])], scope - self.views.keys(), 0)
        self.views.clear()
        require(self.edits.get(0) == {1, 2} and any(t.get("grow") for t in tables)
                and len(self.functions) == 1 and not self.inlined, "expected updates to both arrays and a resize")
        for table in tables:
            table["grow"] = True
        entry["resized"] = [1, 2]
        return "G.Let{0n, G.Fields{1n, G.Member{0n, 0n}, G.Fields{2n, G.Member{1n, 0n}, G.EmptyFields{}}}, " + body + "}"

    def inline_arrays(self, call, scope, slot):
        """Run a void helper on distinct arrays embedded in the edited record.

        Each array parameter stands for one field of the caller's record. The
        scalar arguments are evaluated once, in order, before the body.
        """
        entry = self.functions[next(iter(self.functions))]
        symbol = row(self.symbols, call["symbol"])
        label = row(self.nodes, call["left"])
        self.record(call)
        self.record(label)
        fn = row(self.nodes, symbol["node"])
        token = self.record(fn)
        sig = row(self.types, fn["type_id"])
        require(len(self.active) == 1 and entry["index"] == 0 and fn["id"] not in self.functions
                and all(fn["id"] != f["root"] for f in self.inlined), "expected one array update from the entry")
        require(symbol["flags"] & 1 and symbol["owner"] == -1 and symbol["id"] == fn["symbol"]
                and label["kind"] == 17 and label["symbol"] == symbol["id"]
                and call["right"] == call["third"] == -1, "expected direct function symbol")
        require(fn["flags"] & (8 | 16 | 128 | 256 | 65536 | (1 << 54)) == 256 and fn["left"] == fn["third"] == fn["captures"] == -1
                and sig["kind"] == 10 and sig["declaration"] == fn["id"] and sig["first"] == fn["first"]
                and sig["element"] == 0, "unsupported function signature")
        params, args = list(chain(self.nodes, fn["first"])), list(chain(self.nodes, call["first"]))
        require(len(params) == len(args) and all(p["right"] == -1 and p["type_id"] == a["type_id"]
                                                 for p, a in zip(params, args)), "array update argument mismatch")
        arrays = next((i for i, p in enumerate(params) if not self.exclusive_array(p["type_id"])), len(params))
        views, fields = {}, []
        for p, a in zip(params[:arrays], args):
            key, table = self.borrowed_array(a, scope, slot)
            self.record(p)
            sym = row(self.symbols, p["symbol"])
            require(p["kind"] == 4 and p["coerced_type"] == -1 and not p["flags"] & 1 and sym["node"] == p["id"]
                    and sym["owner"] == fn["id"] and sym["type_id"] == p["type_id"] and key not in fields,
                    "expected distinct arrays")
            views[p["symbol"]] = slot, key, table, p["type_id"]
            fields.append(key)
        values = [self.term(a["id"], scope) for a in args[arrays:]]
        inner = set()
        slots = [self.bind(fn, p, 4, inner) for p in params[arrays:]]
        self.inlined.append({"root": fn["id"], "function": token["text"], "source": token["source"], "call": call["id"],
                             "params": [p["type_id"] for p in params], "results": [],
                             "arrays": sorted({p["type_id"] for p in params[:arrays]}), "fields": fields})
        block = row(self.nodes, fn["right"])
        self.views.update(views)
        tree = self.array_actions(fn, [block], inner, slot)
        for sym in views:
            del self.views[sym]
        for local, value in reversed(list(zip(slots, values))):
            tree = f"G.Let{{{local}n, {value}, {tree}}}"
        return tree

    def array_actions(self, fn, todo, scope, slot):
        """Give each branch its own copy of the statements that follow it.

        An assignment rebinds the slot of its local, so a branch passes on
        its value together with the record.
        """
        if not todo:
            return f"G.Name{{{slot}n}}"
        n, *rest = todo
        if n["kind"] == 11:
            self.record(n)
            require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1, "expected a void block")
            return self.array_actions(fn, [*chain(self.nodes, n["first"]), *rest], scope, slot)
        if n["kind"] == 10:
            value = row(self.nodes, n["right"])
            require(n["type_id"] in TYPES and not n["flags"] & (1 << 23) and value["type_id"] == n["type_id"],
                    "expected an unconverted scalar binding")
            initial = self.term(value["id"], scope)
            if n["symbol"] in self.bindings:
                # The same statement on the other side of an earlier branch.
                require(self.bindings[n["symbol"]]["node"] == n["id"], "local binding mismatch")
                local = self.bindings[n["symbol"]]["slot"]
            else:
                local = self.bind(fn, n, 10, set(), mutable=bool(n["flags"] & 1))
            return f"G.Let{{{local}n, {initial}, {self.array_actions(fn, rest, scope | {n['symbol']}, slot)}}}"
        if n["kind"] == 27:
            token = self.record(n)
            require(token["text"] == "if" and n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1
                    and row(self.nodes, n["left"])["type_id"] == 1, "expected a boolean guard")
            guard = self.term(n["left"], scope)
            other = [row(self.nodes, n["third"])] if n["third"] >= 0 else []
            yes = self.array_actions(fn, [row(self.nodes, n["right"]), *rest], scope, slot)
            return f"G.If{{{guard}, {yes}, {self.array_actions(fn, [*other, *rest], scope, slot)}}}"
        if n["kind"] == 36 and row(self.nodes, n["left"])["kind"] == 17:
            local, value = self.local_assign(n, scope)
            return f"G.Let{{{local}n, {value}, {self.array_actions(fn, rest, scope, slot)}}}"
        require(n["kind"] == 36 or self.builtin(n, "resize"), "expected an array update")
        action = self.edit_action(n, scope, slot)
        if not rest:
            return action
        return f"G.Let{{{slot}n, {action}, {self.array_actions(fn, rest, scope, slot)}}}"

    def builtin(self, call, name):
        """Whether a call names the built-in array operation, not a user function."""
        label = row(self.nodes, call["left"]) if call["left"] >= 0 else None
        if label is None or call["symbol"] < 0:
            return False
        sym = row(self.symbols, call["symbol"])
        return (label["kind"] == 17 and label["symbol"] == sym["id"] and sym["flags"] == 65 and sym["node"] == -1
                and row(self.tokens, sym["name_token"])["text"] == name)

    def owned_array(self, header, scope, slot):
        """An i32 array embedded in the record behind the exclusive reference."""
        require(slot in self.editable, "expected an exclusive receiver")
        tab, table = self.table(header, scope)
        name = row(self.nodes, header["left"]) if header["kind"] == 18 else header
        if name["kind"] == 17 and name["symbol"] in self.views:
            receiver, key = self.views[name["symbol"]][:2]
        else:
            member = row(self.nodes, header["left"])
            receiver, ref = self.ref_name(row(self.nodes, member["left"]), scope)
            key = ref["fields"].index(header["symbol"])
        require(receiver == slot and tab == f"G.Member{{{slot}n, {key}n}}"
                and table["mode"] == "inline" and table["row"] == 4, "expected an embedded i32 array of the receiver")
        table["columns"] = [{"name": "value", "type": 4, "offset": 0, "ordinal": 0}]
        self.edits.setdefault(slot, set()).add(key)
        return tab, table, key

    def fit_table(self, call, scope, entry, steps, spend, fn):
        """Give a table of the written record any new length.

        New rows hold the fill value. Without one the array can only become shorter.
        """
        self.record(row(self.nodes, call["left"]))
        args = list(chain(self.nodes, call["first"]))
        require(len(args) in (2, 3) and call["type_id"] == 0
                and call["third"] == call["right"] == call["coerced_type"] == call["captures"] == -1,
                "expected an array, a length and a fill value")
        header, target, *fill = args
        require(target["type_id"] == 5 and target["captures"] == target["coerced_type"] == -1,
                "expected an i64 array length")
        self.lift(fn, target, scope, entry, steps, spend, whole=True)
        length = self.term(target["id"], scope)
        tab, table = self.member(header, scope, indexed=True)
        record, receiver, shift = self.written_place(entry, header)
        require(header["symbol"] in record["fields"] and row(self.types, header["type_id"])["flags"] == 0,
                "expected an exclusive growing array")
        ordinal = record["fields"].index(header["symbol"])
        require(tab == f"G.Member{{{receiver}n, {ordinal}n}}" and table["mode"] == "inline", "expected a table of the written record")
        cells = "G.EmptyRow{}"
        if fill and table["fields"]:
            item = fill[0]
            require(item["kind"] == 26 and item["first"] >= 0, "expected a constant record for resize")
            for part in chain(self.nodes, item["first"]):
                require(row(self.nodes, part["right"])["kind"] in (12, 15, 18),
                        "expected a constant record field for resize")
            cells = self.push_item(item, table, scope, entry)
            for part in chain(self.nodes, item["first"]):
                self.observe_column(part, table)
            constructor = entry.pop("row_constructor")
            if constructor not in entry.setdefault("packed_constructors", []):
                entry["packed_constructors"].append(constructor)
        elif fill:
            cells = f"G.RowCell{{{self.fill_cell(fill[0], table, scope)}, {cells}}}"
        if not table["fields"]:
            table["columns"] = [{"name": "value", "type": table["row"], "offset": 0, "ordinal": 0}]
        if table["row"] == 6:
            table["clear"] = True
        if fill and entry.get("loops"):
            # Account separately for the fill loop emitted by the compiler.
            # It executes under the resize plan, without a source loop budget.
            statements = self.siblings(self.node(fn["right"])["first"])
            require(not entry["index"] and self.open_loops.get(fn["id"]) is entry["loops"]
                    and not entry["emission"]["fits"]
                    and (call in statements or guarded_call(statements, self.nodes) == call["id"]),
                    "expected one top-level fill after a loop")
            entry["loops"].append({"fill": shift + ordinal})
        entry["emission"]["fits"].append(shift + ordinal)
        return (f"G.Let{{{receiver}n, G.Share{{G.Update{{{receiver}n, {ordinal}n, "
                f"G.Fit{{{tab}, G.Pair{{{length}, {cells}}}}}}}}}, ")

    def fill_cell(self, item, table, scope):
        """The number that every new element of a plain array holds."""
        require(not table["fields"] and table["row"] in (1, 4, 5, 6, 8, 9)
                and item["captures"] == item["coerced_type"] == -1 and not self.emits(item), "expected a fill value")
        # The checked program can leave a constant as i64. Zero and minus one are the same number in every width.
        one = row(self.nodes, item["left"]) if item["kind"] == 18 and item["integer"] == 22 else None
        if item["type_id"] == 5 and table["row"] != 1 and (item["kind"] == 12 and item["integer"] == 0 or one is not None
                and one["kind"] == 12 and one["integer"] == 1 and one["type_id"] == 5 and table["row"] in (4, 5)):
            for n in (item, one or item):
                self.record(n)
                require(n["captures"] == n["coerced_type"] == -1, "implicit conversion of a fill value")
            return "G.Integer{0n}" if one is None else f"G.MaskWord{{{TYPES[table['row']][3]}n}}"
        require(item["type_id"] == table["row"], "expected a fill value")
        term = self.term(item["id"], scope)
        return f"G.If{{{term}, G.Integer{{1n}}, G.Integer{{0n}}}}" if table["row"] == 1 else term

    def resize_table(self, call, scope, slot):
        """Append copies of -1 until an array has the requested length."""
        self.record(row(self.nodes, call["left"]))
        args = list(chain(self.nodes, call["first"]))
        require(self.record(call)["text"] == "resize" and len(args) == 3
                and call["third"] == call["right"] == -1, "expected an array, a length and a fill value")
        header, target, fill = args
        tab, table, key = self.owned_array(header, scope, slot)
        require(target["type_id"] == 5 and target["captures"] == target["coerced_type"] == -1,
                "expected an i64 array length")
        one = row(self.nodes, fill["left"])
        require(fill["kind"] == 18 and fill["type_id"] == 5 and fill["integer"] == 22
                and self.record(fill)["text"] == "-" and fill["captures"] == fill["coerced_type"] == -1
                and one["kind"] == 12 and one["type_id"] == 5 and one["integer"] == 1
                and one["captures"] == one["coerced_type"] == -1 and self.record(one)["text"] == "1",
                "expected a fill value of minus one")
        table["grow"] = True
        length = self.term(target["id"], scope)
        cells = "G.RowCell{G.MaskWord{32n}, G.EmptyRow{}}"
        return f"G.Update{{{slot}n, {key}n, G.Resize{{{tab}, G.Pair{{{length}, {cells}}}}}}}"

    def push_table(self, call, scope, slot):
        """Append one constructed row to a table embedded in the exclusive receiver."""
        self.record(row(self.nodes, call["left"]))
        args = list(chain(self.nodes, call["first"]))
        require(self.record(call)["text"] == "push" and len(args) == 2
                and call["third"] == call["right"] == -1, "expected a table and a row")
        receiver, item = args
        tab, table = self.member(receiver, scope, indexed=True)
        base, ref = self.ref_name(row(self.nodes, row(self.nodes, receiver["left"])["left"]), scope)
        # The builtin yields a reference to the new row, which is discarded.
        result = row(self.types, call["type_id"])
        require(result["kind"] == 7 and result["element"] == table["row"] and result["flags"] == 0
                and call["coerced_type"] == call["captures"] == -1, "expected a discarded row reference")
        key = ref["fields"].index(receiver["symbol"])
        require(slot in self.editable and base == slot and table["mode"] == "inline" and table["fields"]
                and row(self.types, receiver["type_id"])["flags"] == 0, "expected an embedded record table of the receiver")
        payload = self.push_item(item, table, scope, self.functions[self.active_function(scope)["id"]])
        for part in chain(self.nodes, item["first"]):
            self.observe_column(part, table)
        table["grow"] = True
        self.edits.setdefault(slot, set()).add(key)
        return f"G.Update{{{slot}n, {key}n, G.PushRow{{{tab}, {payload}}}}}"

    def collect_row(self, call, scope, slot):
        """Append one element to a borrowed array. An i32 is widened as in an assignment to an i64."""
        self.record(row(self.nodes, call["left"]))
        args = list(chain(self.nodes, call["first"]))
        require(self.record(call)["text"] == "push" and len(args) == 2
                and call["third"] == call["right"] == call["coerced_type"] == call["captures"] == -1,
                "expected an array and an element")
        receiver, item = args
        base, table = self.array_name(receiver, scope)
        self.record(receiver)
        result = row(self.types, call["type_id"])
        entry = self.functions[next(iter(self.functions))]
        require("collected" in entry and len(self.active) == 1 and base == slot and slot in self.editable
                and receiver["coerced_type"] == receiver["captures"] == -1
                and result["kind"] == 7 and result["element"] == table["row"] and result["flags"] == 0,
                "expected a push to the collected array")
        if table["fields"]:
            payload = self.push_item(item, table, scope, entry)
            for part in chain(self.nodes, item["first"]):
                self.observe_column(part, table)
        else:
            require(table["row"] in (4, 5) and item["type_id"] in (4, table["row"])
                    and item["coerced_type"] == item["captures"] == -1, "expected a signed number")
            value = self.term(item["id"], scope)
            if item["type_id"] != table["row"]:
                value = f"G.Widen32{{{value}}}"
            payload = f"G.RowCell{{{value}, G.EmptyRow{{}}}}"
            table["columns"] = [{"name": "value", "type": table["row"], "offset": 0, "ordinal": 0}]
        table["grow"] = True
        self.edits.setdefault(slot, set()).add(0)
        return f"G.Update{{{slot}n, 0n, G.PushRow{{G.Member{{{slot}n, 0n}}, {payload}}}}}"

    def range_search(self, fn, loop, scope, slot):
        """A range over the rows of the record that returns at the first match.

        The body has no other effect, so the loop is the Boolean answer of
        a read-only walk. Only a slot write may follow it.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        source, block = get(loop["left"]), get(loop["right"])
        self.record(source)
        self.record(block)
        names = list(chain(self.nodes, loop["first"]))
        actions = list(chain(self.nodes, block["first"]))
        require(self.record(loop)["text"] == "for" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and len(names) == 1 and block["kind"] == 11 and [a["kind"] for a in actions] in ([10, 27], [10, 27, 27])
                and block["coerced_type"] == block["captures"] == -1
                and slot in self.editable and "row_search" not in entry and "extension" not in entry
                and len(self.active) == 1, "expected one search of the rows before a slot write")
        name, = names
        start, end = get(source["left"]), get(source["right"])
        require(name["first"] == name["left"] == name["right"] == name["third"] == name["captures"] == -1
                and source["kind"] == 46 and name["type_id"] == source["type_id"] == 5
                and start["type_id"] == end["type_id"] == 5 and source["integer"] == 17
                and not source["flags"] & 1024 and source["token"] == loop["token"]
                and source["first"] == source["third"] == source["next"] == source["symbol"] == -1
                and source["coerced_type"] == source["captures"] == -1
                and start["kind"] == 12 and start["integer"] == 0 and end["kind"] == 21,
                "expected a range from zero to a field")
        seed, limit = self.term(start["id"], scope), self.term(end["id"], scope)
        inner = scope.copy()
        at = self.bind(fn, name, 48, inner)
        entry["row_search"] = {"loop": loop["id"]}
        held = list(self.borrowed_rows.get(fn["id"], []))
        table, wrapper = self.scan_binding(fn, actions[0], inner, name["symbol"])
        # The borrow ends with the visit, before any write.
        self.borrowed_rows.pop(fn["id"], None)
        if held:
            self.borrowed_rows[fn["id"]] = held
        passed = self.passed_row(loop, actions[1], inner) if len(actions) == 3 else None
        guard = actions[-1]
        self.record(guard)
        require(guard["type_id"] == 0 and guard["third"] == guard["coerced_type"] == guard["captures"] == -1
                and get(guard["left"])["type_id"] == 1
                and self.edit_exit(fn, get(guard["right"]), inner, slot) == f"G.Name{{{slot}n}}",
                "expected a bare return at the first match")
        hit = self.term(guard["left"], inner)
        if passed is not None:
            hit = f"G.Binary{{S.And{{}}, G.Not{{{passed}}}, {hit}}}"
        root, field = self.walk_table(entry, table)
        require(root == slot, "expected rows of the written record")
        entry["row_search"]["table"] = field
        step = f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{at}n}}, G.Integer{{1n}}}}"
        self.memory = self.arithmetic = True
        return (f"G.Let{{{at}n, {seed}, G.Walk{{{root}n, {field}n, {at}n, "
                f"G.Binary{{S.SignedLt{{}}, G.Name{{{at}n}}, {limit}}}, {wrapper}{hit}}}, "
                f"G.Boolean{{True{{}}}}, {step}, G.Boolean{{False{{}}}}}}}}")

    def element_search(self, fn, loop, scope, slot):
        """Return from the function at the first element of the borrowed array that passes a test.

        The body has no effect, so the loop is a Boolean answer. The index
        starts at zero, or at a given i64 in the form over a range.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        source, block = get(loop["left"]), get(loop["right"])
        self.record(block)
        names = list(chain(self.nodes, loop["first"]))
        actions = list(chain(self.nodes, block["first"]))
        require(self.record(loop)["text"] == "for" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and block["kind"] == 11 and block["coerced_type"] == block["captures"] == -1
                and len(names) == 1 and [a["kind"] for a in actions] == [27]
                and slot in self.editable and "element_search" not in entry and len(self.active) == 1,
                "expected one search of the array before a push")
        name, = names
        require(all(name[k] == -1 for k in ("first", "left", "right", "third", "captures", "coerced_type")),
                "invalid traversal binding")
        table = projected_records(entry)[record_output(entry)]["observed"][0]["table"]
        tab = f"G.Member{{{slot}n, 0n}}"
        inner = scope.copy()
        wrapper = ""
        if source["kind"] == 46:
            self.record(source)
            start, end = get(source["left"]), get(source["right"])
            require(name["type_id"] == source["type_id"] == start["type_id"] == end["type_id"] == 5
                    and source["integer"] == 17 and not source["flags"] & 1024 and source["token"] == loop["token"]
                    and source["first"] == source["third"] == source["next"] == source["symbol"] == -1
                    and source["coerced_type"] == source["captures"] == -1 and start["kind"] in (12, 17),
                    "expected a range up to the length")
            seed, limit = self.term(start["id"], scope), self.term(end["id"], scope)
            require(limit == f"G.Length{{{tab}}}", "expected a range up to the length")
            at = self.bind(fn, name, 48, inner)
            test = f"G.Binary{{S.SignedLt{{}}, G.Name{{{at}n}}, {limit}}}"
        else:
            self.record(source)
            borrowed = self.array_name(source, scope)
            require(borrowed is not None and borrowed[0] == slot and name["type_id"] == table["row"]
                    and source["coerced_type"] == source["captures"] == -1, "expected the elements of the written array")
            seed, at = "G.Integer{0n}", self.effect_slot(loop, fn)
            test = f"G.Binary{{S.Lt{{}}, G.Name{{{at}n}}, G.Length{{{tab}}}}}"
            if table["fields"]:
                label = self.record(get(row(self.types, table["row"])["declaration"]))["text"]
                item = self.bind(fn, name, 48, inner, {"name": label})
                self.local_rows[name["symbol"]] = (table, False)
                value = f"G.Index{{{tab}, G.Name{{{at}n}}}}"
            else:
                item = self.bind(fn, name, 48, inner)
                value = f"G.Column{{{tab}, G.Pair{{G.Name{{{at}n}}, G.Integer{{0n}}}}}}"
            wrapper = f"G.Let{{{item}n, {value}, "
        guard, = actions
        self.record(guard)
        require(guard["type_id"] == 0 and guard["third"] == guard["coerced_type"] == guard["captures"] == -1
                and get(guard["left"])["type_id"] == 1
                and self.edit_exit(fn, get(guard["right"]), inner, slot) == f"G.Name{{{slot}n}}",
                "expected a bare return at the first match")
        hit = self.term(guard["left"], inner)
        entry["element_search"] = True
        step = f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{at}n}}, G.Integer{{1n}}}}"
        self.memory = self.arithmetic = True
        return (f"G.Let{{{at}n, {seed}, G.Walk{{{slot}n, 0n, {at}n, {test}, {wrapper}{hit}{'}' if wrapper else ''}, "
                f"G.Boolean{{True{{}}}}, {step}, G.Boolean{{False{{}}}}}}}}")

    def passed_row(self, loop, guard, scope):
        """The test of a guard that goes on to the next row."""
        block = row(self.nodes, guard["right"])
        jumps = list(chain(self.nodes, block["first"]))
        require(self.record(guard)["text"] == "if" and guard["type_id"] == 0
                and guard["third"] == guard["coerced_type"] == guard["captures"] == -1
                and row(self.nodes, guard["left"])["type_id"] == 1
                and self.record(block) and block["kind"] == 11
                and block["type_id"] == block["coerced_type"] == block["captures"] == block["next"] == -1 and len(jumps) == 1, "expected a row to be passed over")
        jump, = jumps
        require(self.record(jump)["text"] == "continue" and jump["kind"] == 35 and jump["symbol"] == loop["id"]
                and jump["type_id"] == 0 and all(jump[k] == -1 for k in ("left", "right", "first", "third", "captures", "coerced_type")),
                "expected a jump to the next row")
        return self.term(guard["left"], scope)

    def list_search(self, fn, loop, scope, slot):
        """Return from the function at the first list row with the given i32 columns."""
        get = lambda i: row(self.nodes, i)
        plain = lambda n: n["next"] == n["coerced_type"] == n["captures"] == -1
        require(self.record(loop)["text"] == "while" and loop["type_id"] == 0 and loop["third"] == -1
                and loop["coerced_type"] == loop["captures"] == -1, "expected a list search")
        test, body = get(loop["left"]), get(loop["right"])
        self.record(body)
        cursor = get(test["left"])
        require(test["kind"] == 19 and cursor["kind"] == 17 and cursor["type_id"] == 5
                and cursor["symbol"] in scope and self.bindings[cursor["symbol"]]["owner"] == fn["id"],
                "expected an i64 cursor")
        at = self.term(cursor["id"], scope)
        require(self.term(test["id"], scope) == f"G.Binary{{S.SignedGe{{}}, {at}, G.Integer{{0n}}}}",
                "expected a nonnegative cursor test")
        actions = list(chain(self.nodes, body["first"]))
        require(body["kind"] == 11 and plain(body) and [a["kind"] for a in actions] == [10, 27, 36],
                "expected one row, one early return and one link")
        view, guard, step = actions
        first = get(view["right"])
        index = get(first["left"]) if first["kind"] == 18 else first
        require(index["kind"] == 22 and get(index["right"])["symbol"] == cursor["symbol"], "expected the row at the cursor")
        table, layout = self.row_index(index, scope)
        inner = scope.copy()
        self.bind_row(fn, view, inner)
        self.record(guard)
        exit_ = get(guard["right"])
        require(guard["third"] == -1 and guard["type_id"] == 0 and self.edit_exit(fn, exit_, inner, slot) == f"G.Name{{{slot}n}}",
                "expected a return without an update")

        def fields(i):
            n = get(i)
            text = self.record(n)["text"]
            require(n["kind"] == 19 and n["type_id"] == 1 and plain({**n, "next": -1})
                    and (n["integer"], text) in ((37, "=="), (52, "&&")), "expected column equalities")
            if n["integer"] == 52:
                return fields(n["left"]) + fields(n["right"])
            column, value = get(n["left"]), get(n["right"])
            require(column["kind"] == 21 and value["kind"] == 17
                    and column["type_id"] == value["type_id"] == n["aux"] == 4
                    and get(get(column["left"])["left"])["symbol"] == view["symbol"], "expected an i32 column equality")
            self.term(column["id"], inner)
            return [(self.observe_column(column, layout), self.term(value["id"], scope))]

        probe = "G.Boolean{True{}}"
        for column, value in reversed(fields(guard["left"])):
            probe = f"G.Pair{{G.Pair{{G.Integer{{{column}n}}, {value}}}, {probe}}}"
        self.record(step)
        moved = get(step["left"])
        self.record(moved)
        widened = get(step["right"])
        self.record(widened)
        link = get(widened["left"])
        require(step["integer"] == 36 and self.record(step)["text"] == "=" and moved["kind"] == 17
                and moved["type_id"] == 5 and moved["symbol"] == cursor["symbol"] and plain(moved)
                and step["symbol"] == -1 and widened["kind"] == 45 and widened["type_id"] == 5
                and link["kind"] == 21 and link["type_id"] == 4 and get(get(link["left"])["left"])["symbol"] == view["symbol"],
                "expected the next row of the list")
        self.term(widened["id"], inner)
        key = self.observe_column(link, layout)
        owner = self.functions[next(iter(self.functions))]
        ordinal = next(f["ordinal"] for f in owner["projected"]["observed"] if f.get("table") is layout)
        lists = self.functions[fn["id"]]["lists"]
        lists.append(ordinal)
        return f"G.Linked{{{table}, G.Pair{{G.Pair{{G.Integer{{{key}n}}, {at}}}, {probe}}}}}"

    def actions(self, statements):
        """The statements of a record body. The last one can be the operand of a return."""
        for n in statements:
            yield from chain(self.nodes, n["first"]) if n["kind"] == 33 else (n,)

    def searches(self, loop):
        """Whether a list walk returns from the function in place of an update."""
        last = list(chain(self.nodes, row(self.nodes, loop["right"])["first"]))[-1:]
        return bool(last) and last[0]["kind"] == 36

    def follows_list(self, loop):
        """Whether a loop stops at a negative cursor, as a list walk does."""
        test = row(self.nodes, loop["left"])
        if test["kind"] == 19 and test["integer"] == 52:
            test = row(self.nodes, test["left"])
        return test["kind"] == 19 and test["integer"] == 42

    def list_relay(self, fn, loop, token, scope, slot):
        """Update the receiver at every row of a list, which one of its arrays links.

        A visit reads the row, moves the cursor and then runs one update, so
        the update may append to the array that holds the list.
        """
        get = lambda i: row(self.nodes, i)
        plain = lambda n: n["next"] == n["coerced_type"] == n["captures"] == -1
        require(token["text"] == "while" and loop["third"] == loop["symbol"] == -1
                and slot in self.editable and {"lists", "collected"} & self.functions[fn["id"]].keys(),
                "expected a list walk")
        test, body = get(loop["left"]), get(loop["right"])
        self.record(body)
        require(test["type_id"] == 1 and body["kind"] == 11 and plain(body), "expected a list walk")
        first = test
        if test["kind"] == 19 and test["integer"] == 52:
            first = get(test["left"])
        cursor = get(first["left"])
        require(first["kind"] == 19 and cursor["kind"] == 17 and cursor["type_id"] == 5 and plain({**cursor, "next": -1})
                and cursor["symbol"] in scope and self.bindings[cursor["symbol"]]["owner"] == fn["id"]
                and get(self.bindings[cursor["symbol"]]["node"])["flags"] & 1, "expected a mutable i64 cursor")
        at = self.term(cursor["id"], scope)
        require(self.term(first["id"], scope) == f"G.Binary{{S.SignedGe{{}}, {at}, G.Integer{{0n}}}}",
                "expected a nonnegative cursor test")
        gate = self.term(test["id"], scope)
        inner, lets, statements = scope.copy(), [], list(chain(self.nodes, body["first"]))
        while statements and statements[0]["kind"] == 10:
            n = statements.pop(0)
            if row(self.types, n["type_id"])["kind"] == 8:
                lets.append(self.bind_row(fn, n, inner))
                continue
            self.record(n)
            require(n["type_id"] in TYPES and not n["flags"] & (1 << 23 | 1)
                    and get(n["right"])["type_id"] == n["type_id"], "expected an unconverted immutable scalar")
            value = self.term(n["right"], inner)
            lets.append((self.bind(fn, n, 10, inner), value))
        # The update can only come first if it leaves the list alone.
        ahead = len(statements) == 2 and statements[1]["kind"] == 36 and "collected" in self.functions[fn["id"]]
        if ahead:
            statements.reverse()
        require(len(statements) == 2 and statements[0]["kind"] == 36, "expected the next row and one update")
        step, action = statements
        moved, link = get(step["left"]), get(step["right"])
        self.record(moved)
        if link["kind"] == 45:
            require(link["type_id"] == 5, "expected a signed cursor")
            following = self.term(link["id"], inner)
            link = get(link["left"])
        else:
            following = f"G.Widen32{{{self.term(link['id'], inner)}}}"
        require(step["integer"] == 36 and self.record(step)["text"] == "=" and step["type_id"] == 0
                and step["symbol"] == step["coerced_type"] == step["captures"] == -1
                and moved["kind"] == 17 and moved["type_id"] == 5 and moved["symbol"] == cursor["symbol"] and plain(moved)
                and link["kind"] == 21 and link["type_id"] == 4, "expected the next row of the list")
        # The link belongs to the row at the cursor, directly or as a copy.
        holder = get(link["left"])
        if holder["kind"] == 17:
            require(holder["symbol"] in inner and get(self.bindings[holder["symbol"]]["node"])["flags"] & 1 == 0
                    and holder["symbol"] in self.local_rows, "expected a copied row")
            holder = get(get(self.bindings[holder["symbol"]]["node"])["right"])
        require(holder["kind"] == 22 and get(holder["right"])["symbol"] == cursor["symbol"], "expected the row at the cursor")
        table, layout = self.row_index(holder, inner)
        entry = self.functions[next(iter(self.functions))]
        records = projected_records(entry)
        owner, ordinal = next((i, f["ordinal"]) for i, record in enumerate(records)
                              for f in record["observed"] if f.get("table") is layout)
        source = record_slots(entry)[owner] if "collected" in entry else slot
        require(table == f"G.Member{{{source}n, {ordinal}n}}" and (source != slot or "collected" not in entry),
                "expected a list in the exclusive record")
        self.observe_column(link, layout)
        # An update that runs after the cursor moved must not read it.
        if not ahead:
            inner.remove(cursor["symbol"])
        change = f"G.Pair{{{self.edit_action(action, inner, slot)}, {following}}}"
        # The walk does not hand back the cursor, so later code cannot read it.
        scope.remove(cursor["symbol"])
        for local, value in reversed(lets):
            change = f"G.Let{{{local}n, {value}, {change}}}"
        if "collected" in entry:
            entry["collected"].append([owner, ordinal])
        else:
            self.functions[fn["id"]]["lists"].append(ordinal)
        next(iter(self.functions.values()))["traversal"] = True
        pair = self.next_slot()
        return f"G.Relay{{{slot}n, {source}n, {ordinal}n, {self.bindings[cursor['symbol']]['slot']}n, {pair}n, {gate}, {change}}}"

    def edit_element(self, action, token, index, scope, slot):
        """Assign one i32 element of an array that this function also enlarges."""
        value = row(self.nodes, action["right"])
        require(action["integer"] == 36 and token["text"] == "=" and action["symbol"] == -1
                and value["type_id"] == index["type_id"] == 4, "expected an i32 element assignment")
        self.row_index(index, scope, scalar=True)
        tab, _, key = self.owned_array(row(self.nodes, index["left"]), scope, slot)
        at = self.row_key(index, scope)
        change = f"G.Pair{{{at}, G.Pair{{G.Integer{{0n}}, {self.term(value['id'], scope)}}}}}"
        return f"G.Update{{{slot}n, {key}n, G.Revise{{{tab}, {change}}}}}"

    def stepped(self, op, ty, old, amount):
        """The checked sum or difference that `+=` or `-=` stores in an i32 or i64 field."""
        sign = {"+=": "Plus", "-=": "Minus"}[op]
        if ty == 4:
            return f"G.Compute32{{S.{sign}{{}}, {old}, {amount}}}"
        self.arithmetic = True
        return f"G.Compute{{S.{sign}{{}}, False{{}}, {old}, {amount}}}"

    def named_row(self, action):
        """The row behind a name that a statement assigns to."""
        field = row(self.nodes, action["left"])
        base = row(self.nodes, field["left"]) if self.steps and field["kind"] == 21 else field
        if base["kind"] != 18 or base["integer"] != 23:
            return None
        name = row(self.nodes, base["left"])
        found = self.live_rows.get(name["symbol"]) if name["kind"] == 17 and name["coerced_type"] == name["captures"] == -1 else None
        return None if isinstance(found, str) else found

    def edit_column(self, action, token, field, index, scope, slot):
        """A store through the unique mutable borrow changes one existing row.
        The element of an integer table is its own row."""
        element = field["id"] == index["id"]
        # A name for a row stands for the index that its declaration checked.
        named = self.named_row(action)
        if named is not None:
            require(index["kind"] == 18 and index["coerced_type"] == index["captures"] == -1, "expected a row in scope")
            self.record(index)
            name = row(self.nodes, index["left"])
            self.record(name)
            require(name["symbol"] in scope and name["type_id"] == row(self.nodes, self.bindings[name["symbol"]]["node"])["type_id"],
                    "expected a row in scope")
            index = named
        value = row(self.nodes, action["right"])
        merge = action["integer"] == 32 and token["text"] == "|="
        mark = merge and field["type_id"] == 8
        union = merge and field["type_id"] == value["type_id"] == 5
        join = merge and field["type_id"] == value["type_id"] == 6
        step = ((token["text"], action["integer"]) in (("+=", 26), ("-=", 27))
                and field["type_id"] == value["type_id"] in (4, 5))
        plain = action["integer"] == 36 and token["text"] == "=" and field["type_id"] == value["type_id"] in ((1, 2, 4, 5, 6, 8) if self.steps else (1, 4, 5, 6, 8))
        several = "stores" in self.functions[self.active_function(scope)["id"]]
        clear = (action["integer"] == 31 and token["text"] == "&=" and field["type_id"] == value["type_id"] == 5
                 and value["kind"] == 18 and value["integer"] == 48)
        widen = (action["integer"] == 36 and token["text"] == "="
                 and field["type_id"] == 5 and value["type_id"] == 4)
        # A negated literal in the i32 range keeps its i64 type.
        narrow = (action["integer"] == 36 and token["text"] == "="
                  and field["type_id"] == 4 and value["type_id"] == 5)
        # A field of a slice row keeps its type under a built-in += or |=.
        mixed = "stores" in self.functions[next(iter(self.functions))]
        total = mixed and action["integer"] == 26 and token["text"] == "+=" and field["type_id"] == value["type_id"] == 4
        mask = mark and mixed and value["type_id"] == 8
        require(slot in self.editable and action["symbol"] == -1
                and (plain or mark or union or clear or widen or narrow or total or (step or join) and not several)
                and field["coerced_type"] == field["captures"] == -1
                and index["third"] == -1, "expected an integer or Boolean column assignment")
        base, table = self.row_index(index, scope, scalar=element, store=element)
        owner = row(self.nodes, index["left"])
        if owner["kind"] == 18:
            owner = row(self.nodes, owner["left"])
        access = row(self.nodes, owner["left"])
        receiver, ref = self.ref_name(row(self.nodes, access["left"]), scope)
        key = ref["fields"].index(owner["symbol"])
        require(receiver == slot and base == f"G.Member{{{slot}n, {key}n}}"
                and table["mode"] in ("inline", "dynamic", "mutable")
                and row(self.types, owner["type_id"])["flags"] == 0, "write outside exclusive table")
        self.edits.setdefault(slot, set()).add(key)
        table["revise"] = True
        if element:
            column = 0
            table["columns"] = [{"name": "value", "type": field["type_id"], "offset": 0, "ordinal": 0}]
        else:
            column = self.observe_column(field, table)
        i = self.row_key(index, scope) if named is None else f"G.Name{{{self.bindings[name['symbol']]['slot']}n}}"
        if mark or union or total:
            require(named is not None or row(self.nodes, index["right"])["kind"] == 17, "expected an immutable index expression")
        if mark:
            old = self.term(field["id"], scope)
            other = self.term(value["id"], scope) if mask else self.flag_mask(value)
            rhs = f"G.Binary{{S.BitOr{{32n}}, {old}, {other}}}"
        elif total:
            rhs = f"G.Compute32{{S.Plus{{}}, {self.term(field['id'], scope)}, {self.term(value['id'], scope)}}}"
        elif join or union:
            old = self.term(field["id"], scope)
            width = 8 if join else 64
            rhs = f"G.Binary{{S.BitOr{{{width}n}}, {old}, {self.term(value['id'], scope)}}}"
        elif step:
            # The index is pure, so reading the old value selects the same row.
            old = self.term(field["id"], scope)
            rhs = self.stepped(token["text"], field["type_id"], old, self.term(value["id"], scope))
        elif narrow:
            rhs = self.low_literal(value["id"])
        elif clear:
            token = self.record(value)
            mask = row(self.nodes, value["left"])
            require(row(self.nodes, index["right"])["kind"] == 17, "expected an immutable index expression")
            require(token["kind"] == 48 and token["text"] == "~" and mask["type_id"] == 5
                    and all(value[k] == -1 for k in ("symbol", "coerced_type", "first", "aux",
                                                     "right", "third", "next", "captures")),
                    "expected a complemented word mask")
            old = self.term(field["id"], scope)
            rhs = f"G.Binary{{S.AndNot64{{}}, {old}, {self.term(mask['id'], scope)}}}"
        else:
            rhs = self.byte_bits(value, scope) if field["type_id"] == 2 else self.term(value["id"], scope)
            if widen:
                rhs = f"G.Widen32{{{rhs}}}"
        if field["type_id"] == 1:
            # Rows hold integers. A bool is stored as the byte 1 or 0.
            self.flag_columns.add(slot)
            rhs = f"G.If{{{rhs}, G.Integer{{1n}}, G.Integer{{0n}}}}"
        if (rhs.startswith(("G.Literal32{", "G.Boundary{"))
                and rhs != "G.Boundary{True{}, 0n}"):
            # The number behind such a constant is too large for a proof to
            # compare. A pair with zero keeps its compact form. A stored
            # i64 of -1 has a rule of its own.
            rhs = f"G.Pair{{{rhs}, G.Integer{{0n}}}}"
        change = f"G.Pair{{{i}, G.Pair{{G.Integer{{{column}n}}, {rhs}}}}}"
        return f"G.Update{{{slot}n, {key}n, G.Revise{{{base}, {change}}}}}"

    def edit_cell(self, action, token, index, scope, slot):
        """Replace one existing element of a scalar table in the exclusive record."""
        value = row(self.nodes, action["right"])
        ty = index["type_id"]
        op = {("=", 36): "=", ("|=", 32): "BitOr", ("&=", 31): "BitAnd"}.get((token["text"], action["integer"]))
        require(slot in self.editable and action["symbol"] == -1 and op is not None
                and value["type_id"] == ty in ((5, 9) if op != "=" else (1, 4, 5, 8, 9))
                and index["coerced_type"] == index["captures"] == index["third"] == -1,
                "expected an existing scalar element assignment")
        base, table = self.row_index(index, scope, scalar=True)
        owner = row(self.nodes, index["left"])
        access = row(self.nodes, owner["left"])
        receiver, ref = self.ref_name(row(self.nodes, access["left"]), scope)
        key = ref["fields"].index(owner["symbol"])
        require(receiver == slot and base == f"G.Member{{{slot}n, {key}n}}" and table["mode"] == "inline"
                and row(self.types, owner["type_id"])["flags"] == 0, "write outside exclusive table")
        self.edits.setdefault(slot, set()).add(key)
        table["revise"] = True
        table["columns"] = [{"name": "value", "type": ty, "offset": 0, "ordinal": 0}]
        i = self.row_key(index, scope)
        rhs = self.term(value["id"], scope)
        if op != "=":
            # The element is read and written at one index. The expression
            # is pure, so evaluating it again selects the same element.
            old = f"G.Column{{{base}, G.Pair{{{i}, G.Integer{{0n}}}}}}"
            if op == "BitAnd" and value["kind"] == 18 and value["integer"] == 48 and not self.separate_masks:
                rhs = f"G.Binary{{S.AndNot64{{}}, {old}, {self.term(value['left'], scope)}}}"
            else:
                rhs = f"G.Binary{{S.{op}{{64n}}, {old}, {rhs}}}"
        if ty == 1:
            # Rows hold integers. A bool is stored as the byte 1 or 0.
            self.flag_columns.add(slot)
            rhs = f"G.If{{{rhs}, G.Integer{{1n}}, G.Integer{{0n}}}}"
        change = f"G.Pair{{{i}, G.Pair{{G.Integer{{0n}}, {rhs}}}}}"
        return f"G.Update{{{slot}n, {key}n, G.Revise{{{base}, {change}}}}}"

    def packed_value(self, value, ty, constructors, active):
        """Check field bindings, sizes and literal types before packing a growth row."""
        t = row(self.types, ty)
        token = self.record(value)
        kind = value["kind"]
        require(0 < t["size"] <= 127 and ty not in active and value["coerced_type"] == value["captures"] == -1
                and (value["type_id"] == ty or (kind == 18 and ty == 4 and value["type_id"] == 5)),
                "wrong packed initializer type")
        if kind == 26:
            decl = row(self.nodes, t["declaration"])
            label = row(self.nodes, value["left"])
            require(t["kind"] == 8 and t["flags"] == 0 and decl["kind"] == 5 and decl["type_id"] == ty
                    and t["first"] == decl["first"] and not decl["flags"] & (1 << 43)
                    and label["kind"] == 38 and label["type_id"] == ty
                    and self.record(decl)["text"] == self.record(label)["text"], "wrong packed constructor")
            constructors.append({"item": value["id"], "declaration": decl["id"]})
            data = bytearray()
            fields = chain(self.nodes, t["first"])
            for field, part in zip(fields, chain(self.nodes, value["first"]), strict=True):
                self.record(field)
                self.record(part)
                require(field["kind"] == 6 and field["integer"] == len(data) and part["kind"] == 48
                        and part["symbol"] == field["id"] and part["type_id"] == field["type_id"]
                        and part["flags"] in (0, 1 << 24) and part["coerced_type"] == -1,
                        "wrong packed field order or offset")
                child = row(self.nodes, part["right"])
                if part["flags"]:
                    default = row(self.nodes, field["right"])
                    require(default["kind"] == child["kind"] and default["token"] == child["token"],
                            "wrong packed field default")
                data.extend(self.packed_value(child, part["type_id"], constructors, active | {ty}))
        elif kind == 24:
            items = list(chain(self.nodes, value["first"]))
            require(t["kind"] == 5 and t["storage"] == t["flags"] == t["array_kind"] == 0
                    and len(items) == t["count"] and t["element"] in TYPES, "wrong packed fixed array")
            data = b"".join(self.packed_value(v, t["element"], constructors, active | {ty}) for v in items)
        else:
            self.check_type(ty)
            require(1 <= ty <= 9 and t["size"] == max(1, TYPES[ty][3] // 8), "wrong packed scalar width")
            if kind == 18:
                one = row(self.nodes, value["left"])
                require(ty in (4, 5) and token["text"] == "-" and value["integer"] == 22
                        and one["kind"] == 12 and one["integer"] == 1 and self.record(one)["text"] == "1",
                        "expected packed minus one")
                data = bytes([255]) * t["size"]
            else:
                if kind == 17:
                    require(ty == 6, "expected byte constant")
                    self.term(value["id"], set())
                    value = row(self.nodes, self.constants[value["symbol"]]["literal"])
                    token = self.record(value)
                x = value["integer"]
                require(x in (0, 1) and ((ty == 1 and value["kind"] == 15
                        and token["text"] == ("true" if x else "false")) or
                        (ty != 1 and value["kind"] == 12 and token["text"] == str(x))),
                        "expected packed zero or one")
                data = x.to_bytes(t["size"], "little")
        require(len(data) == t["size"], "wrong packed initializer size")
        return data

    def growth_loop(self, fn, statements, params, slots, writer):
        """Recognize the complete signed length guard and one constant push."""
        def node(index, kind):
            n = row(self.nodes, index)
            self.record(n)
            require(n["kind"] == kind and n["captures"] == n["coerced_type"] == -1,
                    "unexpected growth expression")
            return n

        def builtin(call, name):
            label = node(call["left"], 17)
            sym = row(self.symbols, call["symbol"])
            require(label["symbol"] == call["symbol"] and sym["flags"] == 65 and sym["node"] == -1
                    and label["token"] == call["token"] and self.record(call)["text"] == name
                    and row(self.tokens, sym["name_token"])["text"] == name, "wrong growth builtin")

        def parameter(n, p):
            require(n["symbol"] == p["symbol"] and n["type_id"] == p["type_id"],
                    "wrong growth parameter")

        field = writer.get("growth_field")

        def address(index):
            if field:
                access = node(index, 21)
                base = node(access["left"], 18)
                require(access["symbol"] == field["id"] and access["type_id"] == field["pointer"]
                        and self.record(access)["text"] == field["name"] and base["integer"] == 23
                        and base["type_id"] == field["owner"], "wrong growth field")
                parameter(node(base["left"], 17), params[0])
            else:
                access = node(index, 17)
                parameter(access, params[0])
            return access

        require(len(statements) == 1, "expected only a growth loop")
        ret = node(statements[0]["id"], 33)
        loop = node(ret["first"], 28)
        test = node(loop["left"], 19)
        require(ret["flags"] & 2048 and ret["symbol"] == fn["symbol"]
                and loop["next"] == loop["third"] == -1 and test["type_id"] == 1
                and test["aux"] == 5 and (test["integer"], self.record(test)["text"]) ==
                ((41, "<=") if field else (39, "<")), "wrong growth guard")
        length = node(test["left"], 20)
        builtin(length, "len")
        arg = node(length["first"], 18)
        require(length["type_id"] == 5 and arg["next"] == -1 and arg["integer"] == 23
                and arg["type_id"] == writer["element"], "wrong growth length")
        require(address(arg["left"])["next"] == -1, "extra growth source")
        parameter(node(test["right"], 17), params[1])
        block = node(loop["right"], 11)
        push = node(block["first"], 20)
        builtin(push, "push")
        dest = address(push["first"])
        if "record" in writer:
            value = node(dest["next"], 26)
            result = row(self.types, push["type_id"])
            require(push["next"] == value["next"] == -1 and result["kind"] == 7
                    and result["flags"] == 0 and result["element"] == value["type_id"] == writer["record"],
                    "expected one record push")
            constructors = []
            payload = self.packed_value(value, writer["record"], constructors, set())
            self.functions[fn["id"]]["packed_constructors"] = constructors
            data = "Nil{}"
            for byte in reversed(payload):
                data = f"Con{{{byte}n, {data}}}"
            op = "GrowThrough" if field else "GrowRecord"
            return f"G.{op}{{{slots[0]}n,{slots[1]}n,{data}}}"
        value = node(dest["next"], 12)
        result = row(self.types, push["type_id"])
        require(push["next"] == value["next"] == -1 and result["kind"] == 7
                and result["flags"] == 0
                and result["element"] == value["type_id"] == row(self.types, writer["element"])["element"]
                and value["integer"] == 0 and self.record(value)["text"] == "0", "expected one scalar zero push")
        return f"G.GrowScalar{{{slots[0]}n,{slots[1]}n}}"

    def writes_through(self, n):
        """Whether a condition writes the buffer and always continues after it."""
        if n["kind"] != 27:
            return False
        calls, pending = False, [n]
        while pending:
            n = pending.pop()
            if n["kind"] == 33 or n["kind"] == 10:
                return False
            calls |= n["kind"] == 20
            if n["kind"] == 11:
                pending.extend(chain(self.nodes, n["first"]))
            elif n["kind"] == 27:
                pending.extend(row(self.nodes, n[k]) for k in ("right", "third") if n[k] >= 0)
        return calls

    def writer_body(self, fn, statements, scope, out, writer, state=None):
        """Keep loop control and all updates in the captured syntax tree."""
        prefixes = []
        tree = (f"G.Pair{{G.Name{{{out}n}}, G.Name{{{state}n}}}}"
                if state is not None else f"G.Name{{{out}n}}")
        for n in statements:
            k = n["kind"]
            if k == 33:
                self.record(n)
                branch = row(self.nodes, n["first"])
                require(state is None and n["next"] == -1 and n["symbol"] == fn["symbol"]
                        and n["type_id"] == 0 and branch["kind"] == 27 and branch["next"] == -1,
                        "expected return of a terminal writer condition")
                tree = f"G.Return{{{self.writer_choice(fn, branch, scope, out)}}}"
                break
            if k == 30:
                self.record(n)
                require(state is None and n["next"] == n["third"] == n["left"] == -1
                        and n["type_id"] == 0, "expected a final writer loop")
                block = row(self.nodes, n["right"])
                self.record(block)
                require(block["kind"] == 11, "expected a loop body")
                writer["loop_bound"] = 10
                live = [self.bindings[s]["slot"] for s in scope
                        if row(self.nodes, self.bindings[s]["node"])["flags"] & 1]
                require(len(live) == 1, "expected one mutable local carried by the writer loop")
                body = self.writer_body(fn, chain(self.nodes, block["first"]), scope.copy(), out, writer, live[0])
                tree = f"G.Loop{{10n, {out}n, {live[0]}n, G.Block{{{body}}}}}"
                break
            if k == 27:
                self.record(n)
                if self.writes_through(n):
                    # Both arms run on to the next statement with the buffer
                    # they leave behind.
                    prefixes.append(f"G.Let{{{out}n, {self.writer_choice(fn, n, scope, out)},")
                    continue
                block = row(self.nodes, n["right"])
                self.record(block)
                require(n["type_id"] == 0 and n["third"] == -1 and block["kind"] == 11
                        and row(self.nodes, n["left"])["type_id"] == 1, "expected a guarded writer action")
                test = self.term(n["left"], scope)
                actions = list(chain(self.nodes, block["first"]))
                if len(actions) == 1 and actions[0]["kind"] in (27, 36):
                    slot, update = self.local_choice(actions[0], scope)
                    value = f"G.If{{{test}, {update}, G.Name{{{slot}n}}}}"
                elif len(actions) > 1 and all(action["kind"] == 36 for action in actions):
                    # Test once. Each update is then chosen in source order,
                    # so a later value sees the earlier ones.
                    require(state is None, "several conditional updates in a writer loop")
                    saved = self.temporary(fn, n)
                    prefixes.append(f"G.Let{{{saved}n, {test},")
                    for action in actions:
                        slot, update = self.local_assign(action, scope)
                        prefixes.append(f"G.Let{{{slot}n, G.If{{G.Name{{{saved}n}}, {update}, G.Name{{{slot}n}}}},")
                    continue
                else:
                    require(actions, "expected an early writer return")
                    *actions, ret = actions
                    self.record(ret)
                    require(ret["kind"] == 33 and ret["first"] == -1 and ret["symbol"] == fn["symbol"],
                            "expected a void return from the same writer")
                    if actions and actions[0]["kind"] == 10:
                        require(state is None, "nested scratch loop")
                        result = self.scratch_suffix(fn, actions, scope, out)
                    else:
                        values = [self.write_action(action, scope) for action in actions]
                        result = values.pop() if values else f"G.Name{{{out}n}}"
                        for value in reversed(values):
                            result = f"G.Let{{{out}n, {value}, {result}}}"
                    prefixes.append(f"G.If{{{test}, G.Block{{G.Return{{{result}}}}},")
                    continue
            elif k == 10:
                if row(self.nodes, n["right"])["kind"] == 25:
                    require(state is None, "nested scratch loop")
                    tree = self.scratch_suffix(fn, chain(self.nodes, n["id"]), scope, out)
                    break
                if "position" in writer and row(self.types, n["type_id"])["kind"] in (7, 8):
                    slot, value = self.bind_row(fn, n, scope)
                else:
                    slot, value = self.writer_local(fn, n, scope)
            elif k == 36:
                slot, value = self.local_assign(n, scope)
            else:
                slot, value = out, self.write_action(n, scope)
            prefixes.append(f"G.Let{{{slot}n, {value},")
        for prefix in reversed(prefixes):
            tree = f"{prefix}\n    {tree}}}"
        return tree

    def choice_loop(self, branch):
        """Detect a loop inside the block of an if/else update."""
        pending = [branch]
        seen = set()
        while pending:
            n = pending.pop()
            if n["id"] in seen:
                continue
            seen.add(n["id"])
            if n["kind"] == 28:
                return True
            if n["kind"] == 11:
                pending.extend(chain(self.nodes, n["first"]))
            if n["kind"] == 27:
                pending.extend(row(self.nodes, n[k]) for k in ("right", "third") if n[k] >= 0)
        return False

    def temporary(self, fn, n):
        """Allocate one unnamed slot for the value of a source node."""
        if self.functions[fn["id"]].get("emission", {}).get("procedure"):
            # The statements after a branch are read once for each path.
            # On one path, a step still runs only once.
            require(n["id"] not in self.spent, "shared stateful expression")
            self.spent.add(n["id"])
            if -1 - n["id"] in self.bindings:
                return self.bindings[-1 - n["id"]]["slot"]
        temp = self.next_slot()
        require(-1 - n["id"] not in self.bindings, "shared stateful expression")
        self.bindings[-1 - n["id"]] = {"slot": temp, "type": "effect", "owner": fn["id"],
                                         "name": None, "node": n["id"]}
        return temp

    def bind_answer(self, fn, n, value, prefixes):
        """Split a strict pair. A fault at either projection stops the continuation."""
        receiver = self.functions[fn["id"]]["slots"][0]
        temp = self.temporary(fn, n)
        prefixes.extend([f"G.Let{{{temp}n, {value},",
                         f"G.Let{{{receiver}n, G.Second{{G.Name{{{temp}n}}}},"])
        return f"G.First{{G.Name{{{temp}n}}}}"

    def save_result(self, fn, n, slot, value, prefixes):
        first = self.bind_answer(fn, n, value, prefixes)
        prefixes.append(f"G.Let{{{slot}n, {first},")

    def changes_receiver(self, fn, item):
        return fn["id"] in self.revising and self.returns_receiver(fn, [item])

    def query(self, fn, n, scope):
        """An expression returning (answer, receiver), evaluated left to right."""
        receiver = self.functions[fn["id"]]["slots"][0]
        name = f"G.Name{{{receiver}n}}"
        pair = lambda x: f"G.Pair{{{x}, {name}}}"
        if not self.changes_receiver(fn, n):
            return pair(self.term(n["id"], scope))
        t = self.record(n)
        require(n["coerced_type"] == n["captures"] == -1, "unexpected query conversion")
        if n["kind"] == 20:
            plan = self.functions[fn["id"]].get("descent_query")
            if plan and n["symbol"] == fn["symbol"]:
                require(plan["target"] == n["id"], "recursive call graph")
                return self.call(n, scope, recursive=fn)
            if self.framed(n) is not None:
                return self.frame_call(fn, n, scope)
            if n["symbol"] == fn["symbol"] and "tail_query" in self.functions[fn["id"]]:
                plan = self.functions[fn["id"]]["tail_query"]
                args = list(chain(self.nodes, n["first"]))
                require("target" not in plan and "loop" not in plan and len(args) == 2
                        and args[1]["kind"] == 17 and args[1]["type_id"] == 5, "expected one query of the tail type")
                plan["target"] = n["id"]
                return self.call(n, scope, recursive=fn)
            arg = self.query_argument(fn, n)
            if arg is None:
                return self.call(n, scope, forward=(fn, None), paired=True)
            # The callee sees the receiver returned by its final argument.
            prefixes = []
            answer = self.query_value(fn, arg, scope, prefixes)
            result = self.call(n, scope, forward=(fn, None), paired=True, answer=answer)
            for step in reversed(prefixes):
                result = f"{step} {result}}}"
            return result
        sign = {("+", 21): "Plus", ("-", 22): "Minus"}.get((t["text"], n["integer"]))
        if n["kind"] == 19 and sign and "frame" in self.functions[fn["id"]]:
            # Both operands of an i64 sum, strictly from left to right.
            sides = [row(self.nodes, n[k]) for k in ("left", "right")]
            require(t["kind"] == n["integer"] and n["type_id"] == 5 and all(x["type_id"] == 5 for x in sides),
                    "expected signed query arithmetic")
            prefixes = []
            x, y = (self.query_value(fn, side, scope, prefixes) for side in sides)
            self.arithmetic = True
            result = pair(f"G.Compute{{S.{sign}{{}}, False{{}}, {x}, {y}}}")
            for step in reversed(prefixes):
                result = f"{step} {result}}}"
            return result
        require(n["kind"] in (18, 19) and n["type_id"] == 1 and n["integer"] == t["kind"],
                "expected a Boolean receiver query")
        prefixes = []

        def operand(item):
            value = self.query(fn, item, scope)
            return self.bind_answer(fn, item, f"G.Share{{{value}}}", prefixes)

        left = row(self.nodes, n["left"])
        op = t["text"]
        if n["kind"] == 18:
            require(op == "!" and n["integer"] == 47 and left["type_id"] == 1, "expected Boolean negation")
            result = pair("G.Not{" + operand(left) + "}")
        else:
            right = row(self.nodes, n["right"])
            require(op in OPS and left["type_id"] == right["type_id"] in (1, 5), "expected predicate operands")
            if op in ("&&", "||"):
                require(left["type_id"] == 1 and n["integer"] == (52 if op == "&&" else 53),
                        "expected Boolean short circuit")
                test = operand(left) if self.changes_receiver(fn, left) else self.term(left["id"], scope)
                branch = self.query(fn, right, scope)
                if op == "&&":
                    result = f"G.If{{{test}, {branch}, {pair('G.Boolean{False{}}')}}}"
                else:
                    result = f"G.If{{{test}, {pair('G.Boolean{True{}}')}, {branch}}}"
            else:
                require((op in ("==", "!=") and (left["type_id"] == 5 or n["aux"] == -1))
                        or (op in ("<", ">", "<=", ">=") and left["type_id"] == 5),
                        "expected a built-in query comparison")
                x = operand(left)
                y = operand(right) if self.changes_receiver(fn, right) else self.term(right["id"], scope)
                prefix = "" if op in ("==", "!=") else "Signed"
                result = pair(f"G.Binary{{S.{prefix}{OPS[op]}{{}}, {x}, {y}}}")
        for step in reversed(prefixes):
            result = f"{step} {result}}}"
        return result

    def query_argument(self, fn, call):
        """The final argument, if it updates the caller's receiver.

        The other arguments are locals or literals. Their values cannot
        depend on when that update runs.
        """
        if call["kind"] != 20 or call["first"] < 0:
            return None
        args = list(chain(self.nodes, call["first"]))
        if len(args) < 2 or not self.changes_receiver(fn, args[-1]):
            return None
        require(args[0]["kind"] == 17 and args[0]["symbol"] == row(self.nodes, fn["first"])["symbol"]
                and all(a["kind"] in (12, 17) and a["type_id"] == 5 and a["coerced_type"] == -1 for a in args[1:-1])
                and args[-1]["type_id"] == 1 and args[-1]["coerced_type"] == -1,
                "expected a local or literal before a nested receiver query")
        return args[-1]

    def descent_query(self, fn, statements):
        """Match return set(p, id, .., test || fn(p, child)) in a recursive query."""
        last = statements[-1]
        if last["kind"] != 33 or last["first"] < 0:
            return None
        arg = self.query_argument(fn, row(self.nodes, last["first"]))
        if arg is None or arg["kind"] != 19 or row(self.tokens, arg["token"])["text"] != "||":
            return None
        child = row(self.nodes, arg["right"])
        if child["kind"] != 20 or child["symbol"] != fn["symbol"]:
            return None
        args = list(chain(self.nodes, child["first"]))
        require(len(args) == 2 and args[1]["kind"] == 17 and args[1]["type_id"] in (4, 5),
                "expected a local child key")
        return {"target": child["id"]}

    def tail_branch(self, fn, n):
        """Match a guarded search whose block ends in a conditional update.

        A search that calls its own function for each field is not one."""
        entry = self.functions[fn["id"]]
        if (n["kind"] != 27 or n["third"] >= 0 or not fn["flags"] & 16 or fn["id"] not in self.revising
                or (entry["index"] and not any("frame" in self.functions[k] for k in self.active[:-1]))
                or entry["results"] != [1] or entry["params"] != [entry["projected"]["id"], 5]
                or "tail_query" in entry or "descent_query" in entry):
            return False
        items = list(chain(self.nodes, row(self.nodes, n["right"])["first"]))
        return (bool(items) and items[-1]["kind"] == 27 and items[-1]["third"] == -1 and self.choice_loop(items[-1])
                and not self.calls_symbol(items[-1], fn["symbol"]))

    def calls_symbol(self, n, symbol):
        pending = [n["id"]]
        while pending:
            at = pending.pop()
            if at >= 0:
                n = row(self.nodes, at)
                if n["kind"] == 20 and n["symbol"] == symbol:
                    return True
                pending.extend(n[k] for k in ("left", "right", "third", "first", "next"))
        return False

    def indirect(self, fn, statements):
        """Find a call to a helper that calls this function back."""
        pending, seen = [*statements], set()
        while pending:
            n = pending.pop()
            if n["id"] in seen:
                continue
            seen.add(n["id"])
            if n["kind"] == 20 and n["symbol"] >= 0 and n["symbol"] != fn["symbol"]:
                target = row(self.symbols, n["symbol"])["node"]
                callee = row(self.nodes, target) if target >= 0 else None
                if callee and callee["kind"] == 3 and callee["right"] >= 0:
                    last = [s for s in chain(self.nodes, row(self.nodes, callee["right"])["first"])][-1:]
                    if last and last[0]["kind"] == 33 and last[0]["first"] >= 0:
                        call = row(self.nodes, last[0]["first"])
                        if call["kind"] == 20 and call["symbol"] == fn["symbol"]:
                            return True
            pending.extend(row(self.nodes, n[k]) for k in ("left", "right", "third", "first", "next") if n[k] >= 0)
        return False

    def framed(self, call):
        """The entry of the frame query that this call reaches, if it is running."""
        target = row(self.symbols, call["symbol"])["node"] if call["symbol"] >= 0 else -1
        entry = self.functions.get(target)
        return entry if entry and target in self.active and "frame" in entry else None

    def frame_call(self, fn, call, scope):
        """A recursive call from the frame query, or from its inlined helper.

        The key can be any i64. The budgets bound the depth, and a call
        beyond them faults, so the key needs no syntactic measure.
        """
        entry = self.framed(call)
        plan = entry["frame"]
        require(call["id"] not in plan["targets"] and (fn["id"] == entry["root"] or self.active_last(fn)),
                "expected a frame query from its own body or helper")
        require("revision" in entry, "expected a cached query before the frame queries")
        plan["targets"].append(call["id"])
        if fn["id"] != entry["root"]:
            helper = self.functions[fn["id"]]
            require(helper.setdefault("revision", entry["revision"]) == entry["revision"],
                    "expected an update to the same receiver")
            require(plan.setdefault("helper", helper["index"]) == helper["index"], "expected one helper of a frame query")
        return self.call(call, scope, recursive=row(self.nodes, entry["root"]), caller=fn)

    def active_last(self, fn):
        """Only one helper can stand between the query and its own call."""
        chain_ = list(self.active)
        return len(chain_) >= 2 and chain_[-1] == fn["id"] and "frame" in self.functions[chain_[-2]]

    def entered_helper(self, fn):
        """Read the helper of a frame query again below the query that it entered.

        The checked function then stands twice in the program: as the caller,
        and as the body behind each call in the query. The two have slots of
        their own. The caller is known by another key in the meantime.
        """
        key, outer = fn["id"], -1 - fn["id"]
        tables = ("functions", "reached", "field_uses", "callees")

        def rename(old, new):
            for name in tables:
                setattr(self, name, {new if k == old else k: v for k, v in getattr(self, name).items()})

        require(self.active[0] == key and len(self.active) == 2 and outer not in self.functions
                and "frame" in self.functions[self.active[1]], "recursive call graph")
        params = [p["symbol"] for p in chain(self.nodes, fn["first"])]
        held = {s: f"{s} caller" for s in params}
        require(set(params) == {s for s, b in self.bindings.items() if b["owner"] == key and s >= 0},
                "expected a caller without locals")
        rename(key, outer)
        self.bindings = {held.get(s, s): b for s, b in self.bindings.items()}
        self.active[0] = outer
        entry = self.function(fn)
        self.active[0] = key
        rename(key, None)
        rename(outer, key)
        rename(None, outer)
        names = {**{s: f"{s} helper" for s in params}, **{h: s for s, h in held.items()}}
        self.bindings = {names.get(s, s): b for s, b in self.bindings.items()}
        return entry

    def query_value(self, fn, item, scope, prefixes):
        value = self.query(fn, item, scope)
        return self.bind_answer(fn, item, f"G.Share{{{value}}}", prefixes)

    def setter(self, fn, call, scope):
        self.record(call)
        require(call["kind"] == 20 and call["type_id"] == 0
                and call["coerced_type"] == call["captures"] == -1, "expected a receiver update")
        return self.call(call, scope, results=[], effect=True, forward=(fn, []))

    def setter_choice(self, fn, n):
        """A conditional update to the same receiver, with no escaping locals."""
        if fn["id"] not in self.revising or n["kind"] != 27 or n["right"] < 0:
            return None
        arms = []
        for id_ in (n["right"], n["third"]):
            if id_ == -1:
                arms.append(None)
                continue
            block = row(self.nodes, id_)
            if block["kind"] != 11 or block["first"] < 0:
                return None
            action = row(self.nodes, block["first"])
            if action["kind"] != 20 or action["next"] >= 0:
                return None
            self.record(block)
            arms.append(action)
        return arms

    def loop_cursor(self, loop, symbol):
        """Require that nothing reads the cursor of a fold after its loop.

        A fold returns only its accumulator and receiver, so a later read
        would see the value from before the loop. The cursor has to live
        in the block of the loop, and the rest of that block cannot use it.
        """
        require(symbol in self.bindings, "expected a local loop cursor")
        item = row(self.nodes, self.bindings[symbol]["node"])
        require(item["kind"] == 10, "expected a local loop cursor")
        while item["id"] != loop["id"]:
            require(item["next"] >= 0, "loop cursor outlives its loop")
            item = row(self.nodes, item["next"])
        pending = [loop["next"]]
        while pending:
            if (at := pending.pop()) >= 0:
                n = row(self.nodes, at)
                require(n["symbol"] != symbol, "loop cursor outlives its loop")
                pending.extend(n[k] for k in ("left", "right", "third", "first", "next"))

    def field_fold(self, fn, loop, scope):
        """One link, optional stateful child query, one carried local."""
        entry = self.functions[fn["id"]]
        owner = entry["slots"][0]
        get = lambda part: row(self.nodes, part)
        require(fn["id"] in self.revising and fn["flags"] & 16 and entry["results"] in ([1], [5])
                and entry["params"][:2] == [entry["projected"]["id"], 5]
                and entry["params"][2:] in ([], [1] if entry["results"] == [1] else [])
                and ("fold" not in entry or (entry["results"] == [1]) != ("branches" in entry["fold"])),
                "expected one recursive receiver and signed key")
        require(self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1,
                "expected an unconverted field loop")
        gate, block = get(loop["left"]), get(loop["right"])
        test = self.term(gate["id"], scope)
        self.record(block)
        require(block["kind"] == 11 and gate["type_id"] == 1, "expected a boolean loop test")
        items = list(chain(self.nodes, block["first"]))
        if entry["results"] == [1]:
            return self.search_fold(fn, loop, scope, test, items)
        if len(items) == 2 or "fold" in entry:
            return self.aggregate_fold(fn, loop, scope, gate, test, items)
        require([i["kind"] for i in items] == [10, 27, 36], "expected a row, query guard and cursor step")
        decl, guard, advance = items
        inner = scope.copy()
        local, init = self.bind_row(fn, decl, inner)
        table, borrow = self.local_rows[decl["symbol"]]
        require(borrow and decl["symbol"] in self.live_rows, "expected a live row borrow")
        table_slot, links = self.walk_table(entry, table)
        require(table_slot == owner and not table.get("revise"), "expected immutable links on the receiver")
        self.record(guard)
        require(guard["third"] == guard["captures"] == guard["coerced_type"] == -1
                and guard["type_id"] == 0 and get(guard["left"])["type_id"] == 1,
                "expected a guarded child query")
        take = self.term(guard["left"], inner)
        body = get(guard["right"])
        self.record(body)
        work = list(chain(self.nodes, body["first"]))
        require(body["kind"] == 11 and [i["kind"] for i in work] == [10, 27],
                "expected a recursive binding and a local update")
        child, change = work
        invocation = get(child["right"])
        self.record(invocation)
        require(child["type_id"] == invocation["type_id"] == 5 and not child["flags"] & ((1 << 23) | 1)
                and invocation["symbol"] == fn["symbol"]
                and invocation["kind"] == 20 and invocation["coerced_type"] == invocation["captures"] == -1,
                "expected an unchanged child result")
        call = self.call(invocation, inner, recursive=fn)
        nested = inner.copy()
        bound = self.bind(fn, child, 10, nested)
        accumulator, update = self.local_choice(change, nested, fn)
        cursor, nxt = self.local_assign(advance, inner)
        self.loop_cursor(loop, get(advance["left"])["symbol"])
        outer = {self.bindings[s]["slot"] for s in scope if self.bindings[s]["type"] == "i64"}
        require(cursor != accumulator and {cursor, accumulator} <= outer,
                "expected separate signed cursor and accumulator")
        # Save the recursive pair before shadowing either input. Evaluation
        # of the rest of the caller never inherits the child's local slots.
        child_bindings = []
        self.save_result(fn, invocation, bound, call, child_bindings)
        selected = f"G.Pair{{{update}, G.Name{{{owner}n}}}}"
        for prefix in reversed(child_bindings):
            selected = f"{prefix}\n    {selected}}}"
        keep = f"G.Pair{{G.Name{{{accumulator}n}}, G.Name{{{owner}n}}}}"
        body = (f"G.Let{{{local}n, {init}, G.Pair{{G.If{{{take}, {selected}, {keep}}}, {nxt}}}}}")
        # The row local is no longer live after 'body', so its slot can
        # hold the triple used to start the next iteration.
        entry["fold"] = {"loop": loop["id"], "target": invocation["id"], "links": links,
                         "cursor": cursor, "accumulator": accumulator}
        index = entry["index"]
        self.definitions.extend([f"def gate{index}() -> G.Expr:\n  {test}",
                                 f"def step{index}() -> G.Expr:\n  {body}"])
        self.definitions.append(f"def fold{index}() -> G.Expr:\n  "
                                f"G.Fold{{{owner}n, {cursor}n, {accumulator}n, {local}n, "
                                f"gate{index}(), step{index}()}}")
        return accumulator, f"fold{index}()"

    def query_search(self, fn, loop, scope):
        """A field search in a tail query. Its children are other queries."""
        gate, block = row(self.nodes, loop["left"]), row(self.nodes, loop["right"])
        require(self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1,
                "expected an unconverted field loop")
        test = self.term(gate["id"], scope)
        self.record(block)
        require(block["kind"] == 11 and gate["type_id"] == 1, "expected a boolean loop test")
        return self.search_fold(fn, loop, scope, test, list(chain(self.nodes, block["first"])))

    def search_fold(self, fn, loop, scope, test, items):
        """A search of the fields that breaks on its first hit.

        An array query can precede it, and the guard can make other queries
        before the recursive one. The guard returns (hit, receiver). The next link is read through
        that receiver, and only on a miss. The assignment before the break
        is a Boolean literal, so apply it once to the flag after the loop.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        owner = entry["slots"][0]
        tail = entry.get("tail_query")
        plan = entry.setdefault("fold", {}) if tail is None else tail
        require((tail is None or "target" in plan) and "loop" not in plan
                and (tail is not None or loop["next"] == -1) and [i["kind"] for i in items] == [10, 27, 36],
                "expected one recursive field search")
        decl, guard, advance = items
        cursor = get(advance["left"])
        # A tail query also stops at the tail. Any other search compares
        # the cursor alone.
        bound = get(get(loop["left"])["left"])
        require(tail is not None or bound["kind"] == 17 and bound["symbol"] == cursor["symbol"],
                "expected a loop over the current cursor")
        inner = scope.copy()
        local, init = self.bind_row(fn, decl, inner)
        table, borrow = self.local_rows[decl["symbol"]]
        table_slot, links = self.walk_table(entry, table)
        key = get(get(get(decl["right"])["left"])["right"]) if borrow else cursor
        require(borrow and decl["symbol"] in self.live_rows and table_slot == owner
                and not table.get("revise") and cursor["kind"] == key["kind"] == 17
                and key["symbol"] == cursor["symbol"], "expected a live borrow of the current link row")
        # A tail query can test the padding bit in an outer guard.
        tests, actions = [], [guard]
        while [i["kind"] for i in actions] == [27] and len(tests) < (1 if tail is None else 2):
            branch, = actions
            self.record(branch)
            block = get(branch["right"])
            self.record(block)
            require(branch["type_id"] == 0 and get(branch["left"])["type_id"] == 1 and block["kind"] == 11
                    and branch["third"] == branch["captures"] == branch["coerced_type"] == -1
                    and block["next"] == block["captures"] == block["coerced_type"] == -1,
                    "expected a guarded search hit")
            tests.append(get(branch["left"]))
            actions = list(chain(self.nodes, block["first"]))
        require([i["kind"] for i in actions] == [36, 34], "expected an assignment and a break on a hit")
        change, stop = actions
        value = get(change["right"])
        accumulator, answer = self.local_assign(change, scope)
        require(change["integer"] == 36 and value["kind"] == 15 and value["type_id"] == 1,
                "expected a literal search result")
        require(self.record(stop)["text"] == "break" and stop["symbol"] == loop["id"] and stop["type_id"] == 0
                and all(stop[k] == -1 for k in ("left", "right", "third", "first", "coerced_type", "captures")),
                "expected a break from the current field loop")
        plan["row"] = decl["symbol"]
        prefixes = []
        if len(tests) == 1:
            hit = self.query_value(fn, tests[0], inner, prefixes)
        else:
            require(not self.changes_receiver(fn, tests[0]), "expected a read-only filter before the field queries")
            value = (f"G.If{{{self.term(tests[0]['id'], inner)}, {self.query(fn, tests[1], inner)}, "
                     f"G.Pair{{G.Boolean{{False{{}}}}, G.Name{{{owner}n}}}}}}")
            hit = self.bind_answer(fn, tests[1], f"G.Share{{{value}}}", prefixes)
        del plan["row"]
        slot, nxt = self.local_assign(advance, inner)
        self.loop_cursor(loop, cursor["symbol"])
        outer = {self.bindings[s]["slot"] for s in scope}
        link = get(advance["right"])
        require("target" in plan and advance["integer"] == 36 and slot != accumulator
                and slot == self.bindings[cursor["symbol"]]["slot"] and {slot, accumulator} <= outer
                and link["kind"] == 21 and get(link["left"])["kind"] == 18
                and get(get(link["left"])["left"])["symbol"] == decl["symbol"],
                "expected the successor of the borrowed row")
        # Two effect slots, one for the flag and one for the saved step.
        flag, step = self.next_slot(), self.next_slot() + 1
        for at, node in ((flag, stop), (step, guard)):
            require(-1 - node["id"] not in self.bindings, "reused search state")
            self.bindings[-1 - node["id"]] = {"slot": at, "type": "effect", "owner": fn["id"],
                                              "name": None, "node": node["id"]}
        body = (f"G.Let{{{flag}n, {hit}, G.Pair{{G.Pair{{G.Name{{{flag}n}}, G.Name{{{owner}n}}}}, "
                f"G.If{{G.Name{{{flag}n}}, G.Name{{{slot}n}}, {nxt}}}}}}}")
        for prefix in reversed(prefixes):
            body = f"{prefix} {body}}}"
        plan.update(loop=loop["id"], links=links, cursor=slot, accumulator=accumulator, stop=stop["id"])
        index = entry["index"]
        self.definitions.extend([f"def gate{index}() -> G.Expr:\n  {test}",
                                 f"def step{index}() -> G.Expr:\n  G.Let{{{local}n, {init}, {body}}}",
                                 f"def fold{index}() -> G.Expr:\n  G.ShortFold{{{owner}n, {slot}n, {flag}n, "
                                 f"{step}n, gate{index}(), step{index}()}}"])
        return accumulator, (f"G.Let{{{flag}n, G.Boolean{{False{{}}}}, G.Let{{{step}n, G.Share{{fold{index}()}}, "
                             f"G.Pair{{G.If{{G.First{{G.Name{{{step}n}}}}, {answer}, G.Name{{{accumulator}n}}}}, "
                             f"G.Second{{G.Name{{{step}n}}}}}}}}}}")

    def frame_fold(self, fn, loop, scope):
        """One field loop of a frame query, with a single i64 accumulator.

        The body can borrow the link row, then updates the accumulator and
        reads the next link through the receiver that the update returned.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        plan, owner = entry["frame"], entry["slots"][0]
        require(self.record(loop)["text"] == "while" and loop["type_id"] == 0 and len(plan["loops"]) < 4
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1,
                "expected an unconverted field loop")
        gate, block = get(loop["left"]), get(loop["right"])
        test = self.term(gate["id"], scope)
        self.record(block)
        items = list(chain(self.nodes, block["first"]))
        require(block["kind"] == 11 and block["coerced_type"] == block["captures"] == -1
                and gate["kind"] == 19 and gate["type_id"] == 1 and len(items) >= 2 and items[-1]["kind"] == 36,
                "expected a Boolean loop test and a link assignment")
        advance = items[-1]
        inner, prefix = scope.copy(), ""
        body = items[:-1]
        borrowed = None
        if body[0]["kind"] == 10 and body[0]["type_id"] not in TYPES:
            local, init = self.bind_row(fn, body[0], inner)
            table, borrow = self.local_rows[body[0]["symbol"]]
            require(borrow and body[0]["symbol"] in self.live_rows and not table.get("revise"),
                    "expected a live borrow of an immutable link row")
            prefix, borrowed = f"G.Let{{{local}n, {init}, ", body[0]["symbol"]
            body = body[1:]
        outer = {self.bindings[s]["slot"] for s in scope if self.bindings[s]["type"] == "i64"
                 and get(self.bindings[s]["node"])["flags"] & 1}
        require(body, "expected an accumulator update")
        accumulator, selected = self.choice_block(fn, body, inner, True)
        cursor, nxt = self.local_assign(advance, inner)
        current, link = get(advance["left"]), get(advance["right"])
        require(advance["integer"] == 36 and get(gate["left"])["symbol"] == current["symbol"]
                and link["kind"] == 21 and accumulator in outer and cursor != accumulator,
                "expected a signed cursor and one mutable accumulator")
        self.loop_cursor(loop, current["symbol"])
        # The link comes from the row at the cursor, either borrowed at the
        # start of this visit or indexed again after the update.
        base = get(link["left"])
        if borrowed is not None:
            require(base["kind"] == 18 and get(base["left"])["symbol"] == borrowed, "expected the borrowed row's link")
            source = get(get(row(self.nodes, self.bindings[borrowed]["node"])["right"])["left"])
        else:
            source, table = base, self.row_index(base, inner)[1]
        key = get(source["right"])
        slot, links = self.walk_table(entry, table)
        require(source["kind"] == 22 and key["kind"] == 17 and key["symbol"] == current["symbol"]
                and slot == owner and not table.get("revise") and plan.setdefault("links", links) == links,
                "expected a link indexed by the current cursor")
        temp = len(self.bindings)
        require(-1 - block["id"] not in self.bindings, "reused loop state")
        self.bindings[-1 - block["id"]] = {"slot": temp, "type": "effect", "owner": fn["id"],
                                           "name": None, "node": block["id"]}
        step = (f"{prefix}G.Let{{{temp}n, {selected}, G.Let{{{owner}n, G.Second{{G.Name{{{temp}n}}}}, "
                f"G.Pair{{G.Name{{{temp}n}}, {nxt}}}}}}}{'}' if prefix else ''}")
        suffix = f"{entry['index']}{'abcd'[len(plan['loops'])]}"
        plan["loops"].append(loop["id"])
        self.definitions.extend([f"def gate{suffix}() -> G.Expr:\n  {test}",
                                 f"def step{suffix}() -> G.Expr:\n  {step}",
                                 f"def fold{suffix}() -> G.Expr:\n  "
                                 f"G.Fold{{{owner}n, {cursor}n, {accumulator}n, {temp}n, "
                                 f"gate{suffix}(), step{suffix}()}}"])
        return accumulator, f"fold{suffix}()"

    def aggregate_root(self, fn, statements, entry):
        """The query, preparation and both publications use the same key."""
        get = lambda i: row(self.nodes, i)
        require([n["kind"] for n in statements] == [27, 27, 10, 27, 20, 36, 36, 33],
                "expected two guards, an aggregate query and cache publication")
        _, _, result, branch, prepare, store, mark, final = statements
        key = get(get(fn["first"])["next"])["symbol"]
        for call in (get(branch["left"]), prepare):
            args = list(chain(self.nodes, call["first"]))
            require(call["kind"] == 20 and len(args) == 2 and args[1]["kind"] == 17
                    and args[1]["symbol"] == key, "expected the original recursive query key")
        for action, op, ty in ((store, 36, 4), (mark, 32, 8)):
            column = get(action["left"])
            index = get(get(column["left"])["right"])
            require(action["integer"] == op and column["type_id"] == ty
                    and index["kind"] == 17 and index["symbol"] == key,
                    "expected a cache write at the query key")
        cast = get(store["right"])
        answer = get(final["first"])
        require(cast["kind"] == 45 and get(cast["left"])["kind"] == answer["kind"] == 17
                and get(cast["left"])["symbol"] == answer["symbol"] == result["symbol"]
                and self.bindings[result["symbol"]]["slot"] == entry["fold"]["branches"][0]["accumulator"],
                "expected to cache and return the aggregate accumulator")

    def aggregate_fold(self, fn, loop, scope, gate, test, items):
        """A guarded sum, an unguarded sum, then a maximum on the same links."""
        entry = self.functions[fn["id"]]
        owner = entry["slots"][0]
        get = lambda i: row(self.nodes, i)
        plan = entry.setdefault("fold", {"branches": []})
        branches = plan["branches"]
        mode = len(branches)
        require(mode < 3 and loop["next"] == -1
                and [n["kind"] for n in items] == ([27, 36], [36, 36], [10, 27, 36])[mode],
                "expected three terminal aggregate loops")
        advance = items[-1]
        cursor, nxt = self.local_assign(advance, scope)
        current = get(advance["left"])
        require(advance["integer"] == 36 and current["type_id"] == (4, 5, 4)[mode]
                and gate["kind"] == 19 and get(gate["left"])["symbol"] == current["symbol"]
                and get(self.bindings[current["symbol"]]["node"])["next"] == loop["id"],
                "expected a signed cursor test and link assignment")

        def link(access):
            require(access["kind"] == 21 and access["type_id"] == 4, "expected an i32 link column")
            index = get(access["left"])
            _, table = self.row_index(index, scope)
            key = get(index["right"])
            slot, ordinal = self.walk_table(entry, table)
            require(slot == owner and not table.get("revise") and plan.setdefault("links", ordinal) == ordinal
                    and key["kind"] == 17 and key["symbol"] == current["symbol"],
                    "expected a link indexed by the current cursor")

        link(get(advance["right"]))
        action = items[0]
        if mode == 0:
            self.record(action)
            cond, branch = get(action["left"]), get(action["right"])
            self.record(branch)
            require(action["third"] == action["captures"] == action["coerced_type"] == -1
                    and action["type_id"] == 0 and cond["type_id"] == 1 and branch["kind"] == 11,
                    "expected a guarded sum")
            take = self.term(cond["id"], scope)
            action = get(branch["first"])
            require(action["next"] == -1, "expected one guarded addition")
        call = get(action["right"])
        self.record(call)
        require(call["kind"] == 20 and call["symbol"] == fn["symbol"] and call["type_id"] == 5
                and call["coerced_type"] == call["captures"] == call["next"] == -1,
                "expected a direct recursive aggregate call")
        link(get(get(call["first"])["next"]))
        value = self.call(call, scope, recursive=fn)
        prefixes = []
        tmp = self.next_slot()
        answer = self.bind_answer(fn, call, value, prefixes)
        if mode == 2:
            nested = scope.copy()
            require(action["type_id"] == 5 and not action["flags"] & (1 << 23),
                    "expected the signed recursive result")
            bound = self.bind(fn, action, 10, nested)
            prefixes.append(f"G.Let{{{bound}n, {answer},")
            accumulator, update = self.local_choice(items[1], nested, fn, linked=True)
        else:
            token = self.record(action)
            lhs = get(action["left"])
            self.record(lhs)
            require(action["kind"] == 36 and action["type_id"] == 0 and token["text"] == "+="
                    and token["kind"] == action["integer"] == 26
                    and action["symbol"] == action["coerced_type"] == action["captures"] == -1
                    and lhs["kind"] == 17 and lhs["symbol"] in scope and lhs["type_id"] == 5
                    and lhs["coerced_type"] == lhs["captures"] == -1,
                    "expected a signed recursive addition")
            accumulator = self.bindings[lhs["symbol"]]["slot"]
            self.arithmetic = True
            update = f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{accumulator}n}}, {answer}}}"
        outer = {self.bindings[s]["slot"] for s in scope if self.bindings[s]["type"] == "i64"
                 and get(self.bindings[s]["node"])["flags"] & 1}
        require(accumulator in outer and cursor != accumulator
                and all(b["accumulator"] == accumulator for b in branches),
                "expected one mutable signed accumulator")
        # Strictly bind the child's (value, updated receiver) pair. Reload
        # the link through that receiver, then return the step triple.
        selected = f"G.Pair{{{update}, G.Name{{{owner}n}}}}"
        for prefix in reversed(prefixes):
            selected = f"{prefix}\n    {selected}}}"
        if mode == 0:
            keep = f"G.Pair{{G.Name{{{accumulator}n}}, G.Name{{{owner}n}}}}"
            selected = f"G.If{{{take}, {selected}, {keep}}}"
        body = (f"G.Let{{{tmp}n, {selected}, G.Let{{{owner}n, G.Second{{G.Name{{{tmp}n}}}}, "
                f"G.Pair{{G.Name{{{tmp}n}}, {nxt}}}}}}}")
        branches.append({"loop": loop["id"], "target": call["id"], "cursor": cursor,
                         "accumulator": accumulator})
        suffix = f"{entry['index']}{'abc'[mode]}"
        self.definitions.extend([f"def gate{suffix}() -> G.Expr:\n  {test}",
                                 f"def step{suffix}() -> G.Expr:\n  {body}",
                                 f"def fold{suffix}() -> G.Expr:\n  "
                                 f"G.Fold{{{owner}n, {cursor}n, {accumulator}n, {tmp}n, "
                                 f"gate{suffix}(), step{suffix}()}}"])
        return accumulator, f"fold{suffix}()"
    def depth_choice(self, fn, statements, scope):
        """Project a depth-limited Boolean query with ordered aggregate exits.

        The ordinary statement handler checks the prefix and both publication
        paths. Only the recursive calls and terminal field loops need new
        syntax. Keep the actual expressions for every test and argument.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        owner, key, depth = list(chain(self.nodes, fn["first"]))
        outside, hit, cached, image, cutoff, local, result, choice, publish, final = statements
        require(entry["index"] == 0 and "fold" not in entry and "descent" not in entry
                and local["symbol"] in self.local_rows and result["symbol"] in scope
                and result["type_id"] == 1 and result["flags"] & 1
                and get(result["right"])["kind"] == 15 and get(result["right"])["integer"] == 0,
                "expected a false accumulator after the depth cutoff")
        acc = self.bindings[result["symbol"]]["slot"]
        record = entry["slots"][0]
        plan = {"depth": entry["slots"][2], "branches": []}
        entry["fold"] = plan

        def name(n, decl):
            return n["kind"] == 17 and n["symbol"] == decl["symbol"] and n["type_id"] == decl["type_id"]

        def guard(n, alternative):
            require(self.record(n)["text"] == "if" and n["kind"] == 27 and n["type_id"] == 0
                    and n["coerced_type"] == n["captures"] == -1 and get(n["left"])["type_id"] == 1
                    and (n["third"] >= 0) == alternative, "expected a depth-query guard")
            return get(n["left"])

        def block(index, kinds):
            node = get(index)
            self.record(node)
            items = list(chain(self.nodes, node["first"]))
            require(node["kind"] == 11 and node["next"] == node["coerced_type"] == node["captures"] == -1
                    and [item["kind"] for item in items] == kinds, "unexpected depth-query block")
            return items

        def binary(n, op, code):
            require(n["kind"] == 19 and n["integer"] == code and self.record(n)["text"] == op
                    and n["captures"] == n["coerced_type"] == -1, "wrong depth-query operator")
            return get(n["left"]), get(n["right"])

        def literal(n, ty, value):
            return n["kind"] == 12 and n["type_id"] == ty and n["integer"] == value

        def args(n, count):
            values = list(chain(self.nodes, n["first"]))
            require(n["kind"] == 20 and n["captures"] == n["coerced_type"] == -1
                    and len(values) == count and name(values[0], owner), "wrong depth-query receiver")
            return values

        def publication(n, code):
            _, at, shift, value = args(n, 4)
            require(name(at, key) and literal(shift, 8, 18) and literal(value, 8, code),
                    "expected clone publication at the original key and shift")

        # Do not silently turn a different cutoff into the same unrolling
        # budget, or treat a recursive result as a top-level cache entry.
        require(all(n["third"] == -1 for n in (outside, cached, image, cutoff, publish))
                and name(get(final["first"]), result), "unexpected depth-query return")
        _, at, shift = args(get(hit["right"]), 3)
        require(name(at, key) and literal(shift, 8, 18) and name(args(guard(image, False), 2)[1], key),
                "expected the lookup and image query at the original key")
        positive, early = block(image["right"], [27, 33])
        for check in (positive, publish):
            a, b = binary(guard(check, False), "==", 37)
            require(name(a, depth) and literal(b, 5, 0), "expected a root-only publication")
        a, b = binary(guard(cutoff, False), ">", 40)
        require(name(a, depth) and literal(b, 5, 64), "expected the signed depth cutoff")
        for ret in (early, *block(cutoff["right"], [33])):
            value = get(ret["first"])
            require(value["kind"] == 15 and value["integer"] == 1, "expected a positive early return")
        first, = block(positive["right"], [20])
        select, = block(publish["right"], [27])
        require(name(guard(select, True), result), "expected publication of the current result")
        yes, = block(select["right"], [20])
        no, = block(select["third"], [20])
        require(first["symbol"] == yes["symbol"] == no["symbol"], "different clone setters")
        publication(first, 2)
        publication(yes, 2)
        publication(no, 1)
        types, borrowed = self.local_rows[local["symbol"]]
        row_index = get(get(local["right"])["left"])
        require(borrowed and row_index["kind"] == 22 and name(get(row_index["right"]), key)
                and any(f.get("table") is types and f["ordinal"] == entry["revision"]
                        for f in entry["projected"]["observed"]), "expected a borrow at the original query key")

        def recursive(call, inner, check_key):
            self.record(call)
            _, child, increment = args(call, 3)
            require(call["symbol"] == fn["symbol"] and call["type_id"] == 1 and call["next"] == -1,
                    "expected a direct recursive Boolean query")
            check_key(child)
            d, one = binary(increment, "+", 21)
            require(name(d, depth) and literal(one, 5, 1) and increment["type_id"] == 5,
                    "expected the next signed depth")
            return self.call(call, inner, recursive=fn)

        def borrowed_column(column, field):
            base = get(column["left"])
            require(column["kind"] == 21 and self.record(column)["text"] == field
                    and base["kind"] == 18 and name(get(base["left"]), local),
                    "expected a column of the borrowed type")

        def positive_assignment(action, inner):
            slot, value = self.local_assign(action, inner)
            yes = get(action["right"])
            require(slot == acc and action["integer"] == 36 and value == "G.Boolean{True{}}"
                    and yes["kind"] == 15 and yes["type_id"] == yes["integer"] == 1,
                    "expected a successful result assignment")
            return value

        def array(arm):
            case, = block(arm["right"], [27])
            test = guard(case, True)
            require(name(args(test, 2)[1], key), "expected an owner query on the current key")
            owned = self.term(test["id"], scope)
            accept, = block(case["right"], [36])
            value = positive_assignment(accept, scope)
            update, = block(case["third"], [36])
            lhs, call = get(update["left"]), get(update["right"])
            self.record(lhs)
            require(self.record(update)["text"] == "=" and update["integer"] == 36
                    and update["type_id"] == 0 and name(lhs, result)
                    and lhs["captures"] == lhs["coerced_type"] == update["captures"] == update["coerced_type"] == -1,
                    "expected the array child's result assignment")
            answer = recursive(call, scope, lambda n: borrowed_column(n, "element"))
            plan["array"] = call["id"]
            return f"G.If{{{owned}, G.Pair{{{value}, G.Name{{{record}n}}}}, {answer}}}"

        def fields(arm, mode):
            decl, loop = block(arm["right"], [10, 28])
            ty = 5 if mode == 2 else 4
            seed = get(decl["right"])
            require(decl["type_id"] == seed["type_id"] == ty and decl["captures"] == -1
                    and not decl["flags"] & (1 << 23), "expected a signed field cursor")
            inner = scope.copy()
            start = self.term(seed["id"], inner)
            cursor = self.bind(fn, decl, 10, inner, mutable=True)
            gate = get(loop["left"])
            require(self.record(loop)["text"] == "while" and loop["type_id"] == 0
                    and loop["third"] == loop["captures"] == loop["coerced_type"] == -1
                    and gate["type_id"] == 1, "expected a field loop")
            a, b = binary(gate, ">=", 42)
            require(name(a, decl) and literal(b, ty, 0), "expected a nonnegative cursor test")
            test = self.term(gate["id"], inner)

            def link(column, field):
                index = get(column["left"])
                require(column["kind"] == 21 and self.record(column)["text"] == field and index["kind"] == 22,
                        "wrong linked row column")
                _, table = self.row_index(index, inner)
                source, ordinal = self.walk_table(entry, table)
                require(not table.get("revise") and source == record and plan.setdefault("links", ordinal) == ordinal,
                        "wrong link table in depth query")
                return get(index["right"])

            def current(column, field):
                require(name(link(column, field), decl), "wrong row in recursive field search")

            if mode == 2:
                borrowed_column(seed, "first")
            else:
                borrowed_column(link(seed, "first"), "declaration")
            condition, advance = block(loop["right"], [27, 36])
            call = guard(condition, False)
            if mode == 0:
                pad, call = binary(call, "&&", 52)
                mask, zero = binary(pad, "==", 37)
                flags, bit = binary(mask, "&", 49)
                current(flags, "flags")
                require(literal(zero, 5, 0) and bit["kind"] == 17 and self.record(bit)["text"] == "F_PAD",
                        "expected a short-circuited padding test")
                take = self.term(pad["id"], inner)
            answer = recursive(call, inner, lambda n: current(n, "type_id"))
            accept, stop = block(condition["right"], [36, 34])
            positive_assignment(accept, inner)
            require(self.record(stop)["text"] == "break" and stop["symbol"] == loop["id"]
                    and stop["type_id"] == 0 and all(stop[k] == -1 for k in
                        ("left", "right", "third", "first", "coerced_type", "captures")),
                    "expected a break from the current field loop")
            slot, nxt = self.local_assign(advance, inner)
            require(slot == cursor and advance["integer"] == 36, "wrong successor assignment")
            current(get(advance["right"]), "next")
            if mode == 0:
                answer = f"G.If{{{take}, {answer}, G.Pair{{G.Boolean{{False{{}}}}, G.Name{{{record}n}}}}}}"
            # Bind the recursive pair once. A break preserves the current
            # cursor and suppresses both the link load and the next test.
            tmp = self.next_slot()
            prefixes = []
            found = self.bind_answer(fn, call, answer, prefixes)
            value = f"G.Pair{{G.Name{{{tmp}n}}, G.If{{{found}, G.Name{{{cursor}n}}, {nxt}}}}}"
            for prefix in reversed(prefixes):
                value = f"{prefix} {value}}}"
            plan["branches"].append({"loop": loop["id"], "target": call["id"], "cursor": cursor,
                                     "accumulator": acc, "stop": stop["id"]})
            suffix = "0" + "abc"[mode]
            self.definitions.extend([f"def gate{suffix}() -> G.Expr:\n  {test}",
                                     f"def step{suffix}() -> G.Expr:\n  {value}",
                                     f"def fold{suffix}() -> G.Expr:\n  "
                                     f"G.ShortFold{{{record}n, {cursor}n, {acc}n, {tmp}n, "
                                     f"gate{suffix}(), step{suffix}()}}"])
            return f"G.Block{{G.Let{{{cursor}n, {start}, fold{suffix}()}}}}"

        def branch(arm, mode):
            require(mode == 0 or arm["next"] == -1, "unexpected continuation inside aggregate choice")
            condition = guard(arm, mode != 3)
            test = self.term(condition["id"], scope)
            yes = array(arm) if mode == 0 else fields(arm, mode - 1)
            no = (branch(get(arm["third"]), mode + 1) if mode != 3
                  else f"G.Pair{{G.Name{{{acc}n}}, G.Name{{{record}n}}}}")
            return f"G.If{{{test}, {yes}, {no}}}"

        return acc, branch(choice, 0)

    def local_choice(self, n, scope, fn=None, *, linked=False, carry=False):
        """One outer scalar flows out of a conditional, including its unchanged arms."""
        if carry:
            receiver = self.functions[fn["id"]]["slots"][0]
            if not self.choice_loop(n) and not self.changes_receiver(fn, n):
                slot, value = self.local_choice(n, scope, fn, linked=linked)
                return slot, f"G.Pair{{{value}, G.Name{{{receiver}n}}}}"
        self.record(n)
        require((linked or n["next"] == -1) and n["coerced_type"] == n["captures"] == -1
                and n["type_id"] == 0, "expected a single unconverted local update")
        if n["kind"] == 36:
            return self.local_assign(n, scope, query=fn if carry else None)
        if n["kind"] == 11:
            actions = list(chain(self.nodes, n["first"]))
            if len(actions) == 1:
                return self.local_choice(actions[0], scope, fn, carry=carry)
            return self.choice_block(fn, actions, scope, carry)
        require(n["kind"] == 27 and row(self.nodes, n["left"])["type_id"] == 1
                and row(self.nodes, n["right"])["kind"] == 11, "expected a local update branch")
        prefixes = []
        guard = row(self.nodes, n["left"])
        test = (self.query_value(fn, guard, scope, prefixes) if carry and self.changes_receiver(fn, guard)
                else self.term(n["left"], scope))
        slot, yes = self.local_choice(row(self.nodes, n["right"]), scope, fn, carry=carry)
        no = f"G.Name{{{slot}n}}"
        if carry:
            no = f"G.Pair{{{no}, G.Name{{{receiver}n}}}}"
        if n["third"] >= 0:
            alternative = row(self.nodes, n["third"])
            require(alternative["kind"] in (11, 27), "expected an else block or conditional")
            other, no = self.local_choice(alternative, scope, fn, carry=carry)
            require(slot == other, "conditional branches change different locals")
        value = f"G.If{{{test}, {yes}, {no}}}"
        for step in reversed(prefixes):
            value = f"{step} {value}}}"
        return slot, value

    def choice_block(self, fn, actions, scope, carry):
        """Locals of one block, then the single outer scalar that it updates."""
        require(fn is not None, "expected one local writer update")
        receiver = self.functions[fn["id"]]["slots"][0] if carry else None
        inner = scope.copy()
        outer = {self.bindings[s]["slot"] for s in scope}
        result = None
        prefixes = []
        for item in actions:
            frame = carry and "frame" in self.functions[fn["id"]]
            tail = carry and "tail_query" in self.functions[fn["id"]] or frame
            if tail and (item["kind"] == 28 or item["kind"] in (27, 36) and self.changes_receiver(fn, item)):
                # The search flag is local to this block. Only the
                # conditional after it can assign the outer result.
                slot, value = ((self.frame_fold if frame else self.query_search)(fn, item, inner)
                               if item["kind"] == 28 else
                               self.local_choice(item, inner, fn, linked=True, carry=True))
                if slot in outer:
                    require(result in (None, slot), "expected one outer branch result")
                    result = slot
                self.save_result(fn, item, slot, f"G.Share{{{value}}}", prefixes)
                continue
            if tail and item["kind"] == 10 and self.changes_receiver(fn, row(self.nodes, item["right"])):
                init = row(self.nodes, item["right"])
                require(item["type_id"] == init["type_id"] == (5 if frame else 1) and not item["flags"] & (1 | 1 << 23),
                        "expected an immutable query answer")
                value = self.query_value(fn, init, inner, prefixes)
                slot = self.bind(fn, item, 10, inner)
                prefixes.append(f"G.Let{{{slot}n, {value},")
                continue
            if item["kind"] == 28 and carry:
                slot, value = self.field_fold(fn, item, inner)
                require(slot in outer and result in (None, slot), "expected the carried branch result")
                result = slot
                self.save_result(fn, item, slot, f"G.Share{{{value}}}", prefixes)
                continue
            if item["kind"] == 10:
                require(not item["flags"] & (1 << 23) and
                        row(self.nodes, item["right"])["type_id"] == item["type_id"],
                        "expected one branch binding without conversion")
                if item["type_id"] not in TYPES:
                    slot, value = self.bind_row(fn, item, inner)
                else:
                    value = self.term(item["right"], inner)
                    slot = self.bind(fn, item, 10, inner, mutable=bool(item["flags"] & 1))
            else:
                require(item["kind"] in (27, 36), f"unsupported branch statement {item['id']}")
                nested = carry and self.choice_loop(item)
                slot, value = self.local_choice(item, inner, fn, linked=True, carry=nested)
                if slot in outer:
                    require(result in (None, slot), "expected one outer branch result")
                    result = slot
                if nested:
                    require({"branches", "stop"} & self.functions[fn["id"]].get("fold", {}).keys(),
                            "expected a nested aggregate choice or field search")
                    self.save_result(fn, item, slot, f"G.Share{{{value}}}", prefixes)
                    continue
            prefixes.append(f"G.Let{{{slot}n, {value},")
        require(result is not None, "missing local branch result")
        tree = f"G.Name{{{result}n}}"
        if carry:
            tree = f"G.Pair{{{tree}, G.Name{{{receiver}n}}}}"
        for prefix in reversed(prefixes):
            tree = f"{prefix}\n    {tree}}}"
        return result, f"G.Block{{{tree}}}"

    def scratch_prefix(self, fn, block, statements, outer, out):
        """Pass both fresh locals to an actual checked callee, then consume its final cursor."""
        require(len(statements) == 5, "expected an initialized scratch array, cursor, call and append")
        dest, store, at, call, append = statements
        scope = outer.copy()

        def check(n, kind, ty, code=0):
            token = self.record(n)
            require(n["kind"] == kind and n["type_id"] == ty and n["integer"] == code
                    and n["coerced_type"] == n["captures"] == -1 and (kind == 20 or n["symbol"] == -1)
                    and (kind == 23 or n["third"] == -1) and (kind in (20, 25) or n["first"] == -1),
                    "wrong scratch operation")
            return token["text"]

        def name(n, decl):
            self.record(n)
            require(n["kind"] == 17 and n["symbol"] == decl["symbol"] and n["symbol"] in scope
                    and n["type_id"] == decl["type_id"] and n["integer"] == n["token"]
                    and n["coerced_type"] == n["captures"] == -1, "wrong scratch operand")
            return self.bindings[n["symbol"]]["slot"]

        def literal(index, ty, value):
            n = row(self.nodes, index)
            check(n, 12, ty, value)
            require(n["next"] == n["left"] == n["right"] == -1, "unexpected integer operand")

        def operands(n, count):
            check(n, 20, 0)
            label = row(self.nodes, n["left"])
            self.record(label)
            args = list(chain(self.nodes, n["first"]))
            require(label["kind"] == 17 and label["symbol"] == n["symbol"] and len(args) == count,
                    "invalid scratch call")
            return args

        ty = row(self.types, dest["type_id"])
        require(ty["kind"] == 5 and ty["array_kind"] == ty["flags"] == ty["storage"] == 0
                and ty["element"] == 6 and ty["count"] == ty["size"] == 11 and at["type_id"] == 5
                and dest["flags"] == at["flags"] == 257 and dest["first"] == at["first"] == -1,
                "expected eleven scratch bytes and a local i64 cursor")
        init = row(self.nodes, dest["right"])
        check(init, 25, ty["id"])
        literal(init["first"], 6, 0)
        literal(init["right"], 5, 11)
        self.bind(fn, dest, 10, scope, {"name": "u8[11]"}, mutable=True)
        require(check(store, 36, 0, 36) == "=", "expected opcode store")
        place = row(self.nodes, store["left"])
        check(place, 22, 6)
        name(row(self.nodes, place["left"]), dest)
        literal(place["right"], 5, 0)
        opcode = row(self.nodes, store["right"])
        require(opcode["type_id"] == 6 and opcode["symbol"] in outer, "expected a byte opcode")
        byte = name(opcode, row(self.nodes, self.bindings[opcode["symbol"]]["node"]))
        literal(at["right"], 5, 1)
        result = self.bind(fn, at, 10, scope, mutable=True)

        array, borrow, value = operands(call, 3)
        name(array, dest)
        sym = row(self.symbols, call["symbol"])
        callee = row(self.nodes, sym["node"])
        require(not sym["flags"] & 64 and callee["symbol"] == call["symbol"], "wrong slice writer")
        target = self.function(callee, group_writer=True)
        require(target.get("offset_ref") == borrow["type_id"] and borrow["flags"] & (1 << 34)
                and value["type_id"] == 5 and value["symbol"] in outer, "wrong cursor or word")
        check(borrow, 18, target["offset_ref"], 49)
        name(row(self.nodes, borrow["left"]), at)
        word = name(value, row(self.nodes, self.bindings[value["symbol"]]["node"]))
        base, part = operands(append, 2)
        builtin = row(self.symbols, append["symbol"])
        slot, ref = self.ref_name(base, scope)
        require(slot == out and ref["name"] == "u8[>..]&" and builtin["flags"] & 64
                and builtin["node"] == -1 and row(self.tokens, builtin["name_token"])["text"] == "append"
                and part["right"] == -1, "expected append of scratch prefix to this buffer")
        check(part, 23, target["slice_id"])
        name(row(self.nodes, part["left"]), dest)
        name(row(self.nodes, part["third"]), at)
        self.functions[fn["id"]]["writer"].setdefault("scratch_blocks", []).append(block["id"])

        args = [f"G.ScratchByte{{{byte}n,10n}}", "G.Integer{1n}", f"G.Name{{{word}n}}"]
        frame = f"body{target['index']}()"
        for slot, operand in reversed(list(zip(target["slots"], args, strict=True))):
            frame = f"G.Let{{{slot}n, {operand}, {frame}}}"
        run = f"G.Call{{{target['index']}n, {frame}}}"
        copy = f"G.Append{{G.Name{{{out}n}}, G.CursorPrefix{{{result}n}}}}"
        return f"G.Block{{G.Let{{{result}n, {run}, {copy}}}}}"

    def scratch_suffix(self, fn, statements, outer, out):
        """Fill a fresh zeroed array downward, then append its written suffix.

        The array, signed position and remaining word are all carried by
        the loop. Its budget is one test more than the number of elements,
        since a further store is out of bounds. Exhaustion is a fault.
        """
        statements = list(statements)
        require("scratch_loops" not in self.functions[fn["id"]]["writer"], "expected one scratch loop")
        require(len(statements) == 5, "expected scratch array, position, word, loop and append")
        dest, at, word, loop, append = statements
        scope = outer.copy()

        def check(n, kind, ty, code=0, unused=("first", "third")):
            token = self.record(n)
            require(n["kind"] == kind and n["type_id"] == ty and n["integer"] == code
                    and n["coerced_type"] == n["captures"] == -1 and (kind == 20 or n["symbol"] == -1)
                    and all(n[field] == -1 for field in unused), "wrong scratch loop operation")
            return token["text"]

        def name(index, decl):
            n = row(self.nodes, index)
            self.record(n)
            require(n["kind"] == 17 and n["symbol"] == decl["symbol"] and n["symbol"] in scope
                    and n["type_id"] == decl["type_id"] and n["coerced_type"] == n["captures"] == -1,
                    "wrong scratch loop operand")

        def builtin(n, text, ty, count):
            check(n, 20, ty, unused=("right", "third"))
            label = row(self.nodes, n["left"])
            self.record(label)
            sym = row(self.symbols, n["symbol"])
            args = list(chain(self.nodes, n["first"]))
            require(label["kind"] == 17 and label["symbol"] == n["symbol"] and sym["flags"] & 64
                    and sym["node"] == -1 and row(self.tokens, sym["name_token"])["text"] == text
                    and len(args) == count, f"expected builtin {text} in scratch loop")
            return args

        ty = row(self.types, dest["type_id"])
        size = ty["count"]
        require(ty["kind"] == 5 and ty["array_kind"] == ty["flags"] == ty["storage"] == 0
                and ty["element"] == 6 and 0 < size == ty["size"] < 128
                and all(n["kind"] == 10 and n["flags"] == 257 and n["first"] == n["third"] == -1
                        for n in (dest, at, word))
                and at["type_id"] == 5 and word["type_id"] == 9 == row(self.nodes, word["right"])["type_id"],
                "expected a byte array, i64 position and u64 word")
        self.check_type(6)
        init = row(self.nodes, dest["right"])
        check(init, 25, ty["id"], unused=("left", "third"))
        for index, kind, value in ((init["first"], 6, 0), (init["right"], 5, size)):
            check(row(self.nodes, index), 12, kind, value, ("first", "left", "right", "third", "next"))
        data = self.bind(fn, dest, 10, scope, {"name": f"u8[{size}]"}, mutable=True)
        length = row(self.nodes, at["right"])
        name(builtin(length, "len", 5, 1)[0]["id"], dest)
        position = self.bind(fn, at, 10, scope, mutable=True)
        # The two later locals cannot occur in the initial word.
        start = self.term(word["right"], outer)
        rest = self.bind(fn, word, 10, scope, mutable=True)

        temp = self.next_slot()
        require(-1 - loop["id"] not in self.bindings, "shared scratch loop")
        self.bindings[-1 - loop["id"]] = {"slot": temp, "type": "effect", "owner": fn["id"],
                                            "name": None, "node": loop["id"]}
        check(loop, 28, 0)
        block = row(self.nodes, loop["right"])
        check(block, 11, 0, unused=("left", "right", "third"))
        test = row(self.nodes, loop["left"])
        require(test["type_id"] == 1, "expected a scratch loop test")
        gate = self.term(test["id"], scope)
        steps = []
        for n in chain(self.nodes, block["first"]):
            place = row(self.nodes, n["left"])
            if place["kind"] != 22:
                steps.append(self.local_assign(n, scope))
                require(steps[-1][0] in (position, rest), "expected an update carried by the scratch loop")
                continue
            require(check(n, 36, 0, 36) == "=", "expected a scratch store")
            check(place, 22, 6)
            name(place["left"], dest)
            at_, value = (row(self.nodes, x) for x in (place["right"], n["right"]))
            require(at_["type_id"] == 5 and value["type_id"] == 6, "expected an indexed byte")
            change = f"G.Pair{{{self.term(at_['id'], scope)}, {self.term(value['id'], scope)}}}"
            steps.append((data, f"G.StoreByte{{G.Name{{{data}n}}, {change}}}"))
        again = f"G.Pair{{G.Name{{{data}n}}, G.Pair{{G.Name{{{position}n}}, G.Name{{{rest}n}}}}}}"
        for slot, value in reversed(steps):
            again = f"G.Let{{{slot}n, {value},\n    {again}}}"

        base, part = builtin(append, "append", 0, 2)
        slot, ref = self.ref_name(base, scope)
        require(slot == out and ref["name"] == "u8[>..]&" and byte_view(row(self.types, part["type_id"])),
                "expected append of scratch suffix to this buffer")
        check(part, 23, part["type_id"])
        name(part["left"], dest)
        name(part["right"], at)
        self.memory = True
        self.functions[fn["id"]]["writer"].setdefault("scratch_loops", []).append(
            {"loop": loop["id"], "append": append["id"], "bytes": size})
        done = f"G.Append{{G.Name{{{out}n}}, G.CursorSuffix{{{data}n, {position}n}}}}"
        body = (f"G.Let{{{position}n, G.First{{G.Name{{{temp}n}}}}, G.Let{{{rest}n, G.Second{{G.Name{{{temp}n}}}},\n"
                f"    G.If{{{gate}, G.Block{{{again}}},\n    {done}}}}}}}")
        tree = f"G.Loop{{{size + 1}n, {data}n, {temp}n, {body}}}"
        for slot, value in reversed([
                (data, f"G.ZeroBytes{{{size}n}}"), (position, f"G.Length{{G.Name{{{data}n}}}}"), (rest, start),
                (temp, f"G.Pair{{G.Name{{{position}n}}, G.Name{{{rest}n}}}}")]):
            tree = f"G.Let{{{slot}n, {value},\n    {tree}}}"
        return tree

    def writer_choice(self, fn, n, scope, out):
        self.record(n)
        require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1,
                "unexpected writer branch conversion")
        if n["kind"] == 27:
            first = row(self.nodes, n["right"])
            require(first["kind"] == 11 and row(self.nodes, n["left"])["type_id"] == 1,
                    "invalid terminal writer condition")
            test = self.term(n["left"], scope)
            yes = self.writer_choice(fn, first, scope, out)
            no = (self.writer_choice(fn, row(self.nodes, n["third"]), scope, out)
                  if n["third"] >= 0 else f"G.Name{{{out}n}}")
            return f"G.If{{{test}, {yes}, {no}}}"
        require(n["kind"] == 11, "expected writer actions in each branch")
        statements = list(chain(self.nodes, n["first"]))
        if statements and statements[0]["kind"] == 10 and row(self.nodes, statements[0]["right"])["kind"] == 25:
            return self.scratch_prefix(fn, n, statements, scope, out)
        beside = "position" in self.functions[fn["id"]]["writer"]
        scope, steps = scope.copy(), []
        for s in statements:
            if beside and s["kind"] == 10:
                bind = self.bind_row if row(self.types, s["type_id"])["kind"] in (7, 8) else self.writer_local
                steps.append(bind(fn, s, scope))
            elif beside and s["kind"] == 29:
                steps += self.counter_loop(fn, s, scope)
            elif self.writes_through(s):
                steps.append((out, self.writer_choice(fn, s, scope, out)))
            else:
                steps.append((out, self.write_action(s, scope)))
        tree = f"G.Name{{{out}n}}"
        for slot, value in reversed(steps):
            tree = f"G.Let{{{slot}n, {value}, {tree}}}"
        return f"G.Block{{{tree}}}"

    def counter_loop(self, fn, n, scope):
        """Two counters over a range of byte positions. The text bounds the turns."""
        actions = self.loop_parts(n, 29, "for")
        inner = scope.copy()
        span = row(self.nodes, n["left"])
        self.record(span)
        ends = [row(self.nodes, span[k]) for k in ("left", "right")]
        require(span["kind"] == 46 and span["integer"] == 17 and span["type_id"] == 5
                and span["coerced_type"] == span["captures"] == -1
                and all(e["type_id"] in (4, 5) and e["coerced_type"] == e["captures"] == -1 for e in ends),
                "expected a half-open i64 range")
        start, end = (f"G.Widen32{{{self.term(e['id'], inner)}}}" if e["type_id"] == 4 else self.term(e["id"], inner)
                      for e in ends)
        item, choice = row(self.nodes, n["first"]), actions[0]
        require(item["next"] == item["right"] == -1 and item["type_id"] == 5, "expected one loop index")
        at = self.bind(fn, item, 48, inner)
        limit = self.temporary(fn, n)
        self.record(choice)
        arms = [row(self.nodes, choice[k]) for k in ("right", "third")]
        test = row(self.nodes, choice["left"])
        require(len(actions) == 1 and choice["kind"] == 27 and choice["type_id"] == 0 and test["type_id"] == 1
                and choice["coerced_type"] == choice["captures"] == -1
                and all(arm["kind"] == 11 and arm["type_id"] == 0 for arm in arms), "expected one choice in a counter loop")
        updates = []
        for arm in arms:
            self.record(arm)
            updates.append(list(chain(self.nodes, arm["first"])))
            require(updates[-1] and all(u["kind"] == 36 for u in updates[-1]), "expected counter updates")
        changed = {row(self.nodes, u["left"])["symbol"] for arm in updates for u in arm}
        require(len(changed) == 2 and changed <= scope and all(self.bindings[s]["type"] == "i64" for s in changed),
                "expected two integer counters")
        first, second = sorted(self.bindings[s]["slot"] for s in changed)
        source = self.term(test["id"], inner)
        found = re.fullmatch(rf"G\.Binary\{{S\.Eq\{{\}}, G\.Index\{{G\.Member\{{(\d+)n, (\d+)n\}}, G\.Name\{{{at}n\}}\}}, "
                             r"G\.Integer\{\d+n\}\}", source)
        entry = self.functions[fn["id"]]
        require(found and int(found[1]) == entry["slots"][record_positions(entry)[0]],
                "expected a test of the byte at the loop index")
        # The compiled loop may turn once for each byte of this text.
        require(entry["writer"].setdefault("turns", int(found[2])) == int(found[2]), "expected loops over one text")
        pair = self.temporary(fn, choice)
        value = f"G.Pair{{G.Name{{{first}n}}, G.Name{{{second}n}}}}"
        opened = [(first, f"G.First{{G.Name{{{pair}n}}}}"), (second, f"G.Second{{G.Name{{{pair}n}}}}")]

        def lets(steps, tree):
            for slot, step in reversed(steps):
                tree = f"G.Let{{{slot}n, {step}, {tree}}}"
            return tree

        yes, no = (lets([self.local_assign(u, inner) for u in arm], value) for arm in updates)
        self.arithmetic = True
        turn = lets(opened, f"G.If{{{source}, {yes}, {no}}}")
        loop = (f"G.Passes{{{pair}n, {found[1]}n, {found[2]}n, {at}n, "
                f"G.Binary{{S.SignedLt{{}}, G.Name{{{at}n}}, G.Name{{{limit}n}}}}, {turn}, "
                f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{at}n}}, G.Integer{{1n}}}}}}")
        return [(at, start), (limit, end), (pair, value), (pair, loop), *opened]

    def local_assign(self, n, scope, *, query=None):
        token = self.record(n)
        lhs = row(self.nodes, n["left"])
        self.record(lhs)
        sym = lhs["symbol"]
        require(n["kind"] == 36 and n["integer"] == token["kind"] and n["type_id"] == 0
                and n["symbol"] == n["captures"] == n["coerced_type"] == -1
                and lhs["kind"] == 17 and sym in scope and lhs["captures"] == lhs["coerced_type"] == -1,
                "expected assignment to a local name")
        binding = self.bindings[sym]
        decl = row(self.nodes, binding["node"])
        step = {("--", 35): "Minus", ("++", 34): "Plus"}.get((token["text"], n["integer"]))
        if query is None and step:
            require(decl["kind"] == 10 and decl["flags"] & 1 and lhs["type_id"] == decl["type_id"] == 5
                    and n["right"] == n["first"] == n["third"] == -1, "expected a step of a mutable i64 local")
            self.arithmetic = True
            slot = binding["slot"]
            return slot, f"G.Compute{{S.{step}{{}}, False{{}}, G.Name{{{slot}n}}, G.Integer{{1n}}}}"
        rhs = row(self.nodes, n["right"])
        widen = n["integer"] == 36 and lhs["type_id"] == 5 and rhs["type_id"] == 4
        require(decl["kind"] == 10 and decl["flags"] & 1 and lhs["type_id"] in TYPES
                and lhs["type_id"] == decl["type_id"] and (widen or lhs["type_id"] == rhs["type_id"]),
                "expected a compatible mutable local assignment")
        slot = binding["slot"]
        if query is not None and (token["text"], n["integer"], lhs["type_id"]) == ("+=", 26, 5) and (
                "frame" in self.functions[query["id"]]):
            # The local cannot change during the call, so reading it after
            # the right side gives the value from before.
            prefixes = []
            value = self.query_value(query, rhs, scope, prefixes)
            self.arithmetic = True
            receiver = self.functions[query["id"]]["slots"][0]
            value = f"G.Pair{{G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{slot}n}}, {value}}}, G.Name{{{receiver}n}}}}"
            for step in reversed(prefixes):
                value = f"{step} {value}}}"
            return slot, value
        if query is not None:
            require(token["text"] == "=" and n["integer"] == 36 and not widen,
                    "expected an ordinary query assignment")
            return slot, self.query(query, rhs, scope)
        value = self.term(n["right"], scope, updating=sym if token["text"] == "=" else None)
        if token["text"] == "=":
            require(n["integer"] == 36, "expected ordinary assignment")
            return slot, f"G.Widen32{{{value}}}" if widen else value
        op = {("^=", 33): "BitXor", ("*=", 28): "Multiply", ("|=", 32): "BitOr"}.get(
            (token["text"], n["integer"]))
        ty = lhs["type_id"]
        if ty == 9 and (token["text"], n["integer"]) == ("+=", 26):
            op = "WrapAdd"
        signed = {("+=", 26): "Plus", ("-=", 27): "Minus"}.get((token["text"], n["integer"]))
        if ty == 5 and signed:
            self.arithmetic = True
            return slot, f"G.Compute{{S.{signed}{{}}, False{{}}, G.Name{{{slot}n}}, {value}}}"
        if (token["text"], n["integer"]) == ("<<=", 45):
            require(rhs["kind"] == 12 and rhs["type_id"] == 5 and 0 <= rhs["integer"] < TYPES[ty][3],
                    "expected an in-range constant shift")
            op = "ShiftLeft"
        if ty == 9 and (token["text"], n["integer"]) == ("/=", 29):
            self.arithmetic = True
            return slot, f"G.Binary{{S.UnsignedDiv{{False{{}}}}, G.Name{{{slot}n}}, {value}}}"
        require(op is not None and (ty in (6, 7, 8, 9) or ty == 5 and op in ("BitOr", "ShiftLeft")),
                "unsupported compound assignment")
        return slot, f"G.Binary{{S.{op}{{{TYPES[ty][3]}n}}, G.Name{{{slot}n}}, {value}}}"

    def writer_local(self, fn, n, scope):
        init = row(self.nodes, n["right"])
        require(not n["flags"] & (1 << 23) and n["type_id"] == init["type_id"],
                "expected a single writer local without conversion")
        if self.float_array(n["type_id"]):
            require(not n["flags"] & 1, "expected an array that never changes")
            return self.bind_float_array(fn, n, scope)
        if init["kind"] != 24:
            compact = (init["kind"] == 12 and init["type_id"] == 5 and bool(n["flags"] & 1)
                       and self.encoded_local(fn, n))
            value = self.term(init["id"], scope, compact=compact)
            return self.bind(fn, n, 10, scope, mutable=bool(n["flags"] & 1)), value
        self.record(init)
        ty = row(self.types, n["type_id"])
        items = list(chain(self.nodes, init["first"]))
        require(init["coerced_type"] == init["captures"] == -1
                and ty["kind"] == 5 and ty["array_kind"] == ty["flags"] == ty["storage"] == 0
                and ty["element"] == 6 and ty["count"] == len(items) == ty["size"] > 0,
                "expected fully initialized fixed byte array")
        self.check_type(6)
        value = "G.EmptyBytes{}"
        for item in items:
            require(item["type_id"] == 6, "expected byte array element")
            value = f"G.Push{{{value}, {self.term(item['id'], scope)}}}"
        desc = {"name": f"u8[{len(items)}]"}
        return self.bind(fn, n, 10, scope, desc), value

    def buffer_slot(self, deref, scope):
        self.record(deref)
        require(len(self.active) == 1 and not self.functions[next(iter(self.functions))].get("writer", {}).get("loop_bound"),
                "buffer indexing requires a non-looping root writer")
        require(deref["kind"] == 18 and deref["integer"] == 23
                and deref["symbol"] == deref["coerced_type"] == deref["captures"] == -1,
                "expected a buffer dereference")
        slot, ref = self.ref_name(row(self.nodes, deref["left"]), scope)
        require(ref["name"] == "u8[>..]&" and deref["type_id"] == ref["element"],
                "expected the exclusive byte buffer")
        return slot

    def write_action(self, n, scope):
        token = self.record(n)
        if n["kind"] == 36:
            target = row(self.nodes, n["left"])
            self.record(target)
            require(n["integer"] == token["kind"] == 36 and token["text"] == "="
                    and n["type_id"] == 0 and n["coerced_type"] == n["captures"] == n["symbol"] == -1
                    and target["kind"] == 22 and target["type_id"] == 6
                    and target["coerced_type"] == target["captures"] == target["symbol"] == -1
                    and row(self.nodes, target["right"])["type_id"] == 5
                    and row(self.nodes, n["right"])["type_id"] == 6, "expected indexed byte store")
            slot = self.buffer_slot(row(self.nodes, target["left"]), scope)
            at = self.term(target["right"], scope)
            value = self.term(n["right"], scope)
            return f"G.StoreByte{{G.Name{{{slot}n}}, G.Pair{{{at}, {value}}}}}"
        require(n["kind"] == 20 and n["coerced_type"] == n["captures"] == -1,
                "expected a byte write or void writer call")
        sym = row(self.symbols, n["symbol"])
        if not sym["flags"] & 64:
            require(n["type_id"] == 0, "expected a void writer call")
            tree = self.call(n, scope, results=[], effect=True)
            require("writer" in self.functions[sym["node"]], "expected a call that writes the buffer")
            return tree
        args = list(chain(self.nodes, n["first"]))
        ret = row(self.types, n["type_id"])
        label = row(self.nodes, n["left"])
        self.record(label)
        require(sym["node"] == -1 and label["kind"] == 17 and label["symbol"] == n["symbol"]
                and len(args) >= 2, "expected a byte writer builtin")
        slot, _ = self.ref_name(args[0], scope)
        name = row(self.tokens, sym["name_token"])["text"]
        if name == "format" and (len(args) > 2 or args[1]["kind"] != 17):
            require(n["type_id"] == 0, "expected a void format call")
            return self.format_parts(args, slot, scope)
        require(len(args) == 2, "expected a byte writer builtin")
        if name == "append":
            arg = args[1]
            if arg["kind"] == 14 and arg["type_id"] == 12:
                require(n["type_id"] == 0 and arg["captures"] == arg["coerced_type"] == -1, "invalid byte literal")
                return f"G.Append{{G.Name{{{slot}n}}, {self.term(arg['id'], scope)}}}"
            if arg["kind"] == 23 and byte_view(row(self.types, arg["type_id"])):
                # The bytes of a part of a record's text.
                require(n["type_id"] == 0, "expected a void append")
                return f"G.Append{{G.Name{{{slot}n}}, G.Part{{{self.term(arg['id'], scope)}}}}}"
            self.record(arg)
            require(n["type_id"] == 0 and arg["kind"] == 17 and arg["symbol"] in scope
                    and arg["captures"] == arg["coerced_type"] == -1, "expected a byte array or slice name")
            binding = self.bindings[arg["symbol"]]
            decl = row(self.nodes, binding["node"])
            require(decl["type_id"] == arg["type_id"], "array argument changed type")
            if decl["kind"] == 4:
                require(binding["type"] in ("const u8[:]", "u8[:]"), "expected a byte slice")
            else:
                require(decl["kind"] == 10 and row(self.nodes, decl["right"])["kind"] == 24,
                        "expected an initialized fixed array")
            return f"G.Append{{G.Name{{{slot}n}}, G.Name{{{binding['slot']}n}}}}"
        if name == "format":
            arg = args[1]
            self.record(arg)
            require(n["type_id"] == 0 and arg["kind"] == 17 and arg["symbol"] in scope and arg["type_id"] == 5
                    and self.bindings[arg["symbol"]]["type"] == "i64"
                    and arg["captures"] == arg["coerced_type"] == -1, "expected an i64 name in signed text")
            self.check_type(5)
            return f"G.Append{{G.Name{{{slot}n}}, G.SignedText{{{self.bindings[arg['symbol']]['slot']}n}}}}"
        require(name == "push" and args[1]["type_id"] == 6
                and ret["kind"] == 7 and ret["element"] == 6 and ret["flags"] == 0,
                "expected the byte push builtin")
        return f"G.Push{{G.Name{{{slot}n}}, {self.term(args[1]['id'], scope)}}}"

    def format_parts(self, args, slot, scope):
        """Append each literal and signed number in turn.

        Later parts are read after earlier ones are written, so none of
        them may look at the buffer.
        """
        buffer, *parts = args
        steps = []
        for part in parts:
            self.record(part)
            require(part["captures"] == part["coerced_type"] == -1, "format part conversion")
            pending = [part["id"]]
            while pending:
                item = row(self.nodes, pending.pop())
                require(item["kind"] != 17 or item["symbol"] != buffer["symbol"], "format part reads its buffer")
                pending.extend(item[k] for k in ("left", "right", "third") if item[k] >= 0)
                pending.extend(child["id"] for child in chain(self.nodes, item["first"]))
            if part["kind"] == 14 and part["type_id"] == 12:
                steps.append(f"G.Append{{G.Name{{{slot}n}}, {self.term(part['id'], scope)}}}")
                continue
            require(part["type_id"] == 5, "expected a literal or an i64 in formatted text")
            self.check_type(5)
            value = self.term(part["id"], scope)
            temp = self.temporary({"id": self.bindings[buffer["symbol"]]["owner"]}, part)
            steps.append(f"G.Let{{{temp}n, {value}, G.Append{{G.Name{{{slot}n}}, G.SignedText{{{temp}n}}}}}}")
        tree = steps.pop()
        for step in reversed(steps):
            tree = f"G.Let{{{slot}n, {step}, {tree}}}"
        return tree

    def guarded_scan(self, fn, arm, outer, saved):
        """A guarded local reduction with a cursor and Boolean flags.

        Carry the cursor and flags together. A pure step yields (again,
        state). The walk tests that bit before advancing, so break exits
        with the updated flags without charging a further loop test.
        A step that can update the receiver must instead run exactly once.
        ShortFold returns its state on either exhaustion of the list or break.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        items = list(chain(self.nodes, arm["first"]))
        require("guarded_scan" not in entry
                and arm["type_id"] == 0 and arm["next"] == arm["captures"] == arm["coerced_type"] == -1
                and len(items) >= 4 and items[-2]["kind"] == 28 and items[-1]["kind"] == 36,
                "expected a guarded field scan ending in a result assignment")
        initial, loop, final = items[:-2], items[-2], items[-1]
        scope = outer.copy()
        starts = []
        for pos, decl in enumerate(initial):
            require(decl["kind"] == 10 and decl["type_id"] == get(decl["right"])["type_id"] == (1 if pos else 4)
                    and decl["captures"] == -1 and not decl["flags"] & (1 << 23),
                    "expected a signed cursor and Boolean scan flags")
            value = self.term(decl["right"], scope)
            starts.append((self.bind(fn, decl, 10, scope, mutable=True), value))
        slots = [slot for slot, _ in starts]
        cursor = slots[0]
        gate, block = get(loop["left"]), get(loop["right"])
        require(self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["third"] == loop["captures"] == loop["coerced_type"] == -1
                and block["kind"] == 11 and block["type_id"] == 0
                and block["next"] == block["captures"] == block["coerced_type"] == -1
                and gate["kind"] == 19 and gate["type_id"] == 1
                and get(gate["left"])["kind"] == 17 and get(gate["left"])["symbol"] == initial[0]["symbol"]
                and get(gate["right"])["kind"] == 12 and get(gate["right"])["integer"] == 0
                and gate["integer"] == 42, "expected a nonnegative signed field cursor")
        self.record(block)
        condition = self.term(gate["id"], scope)
        actions = list(chain(self.nodes, block["first"]))
        require(len(actions) >= 3 and actions[0]["kind"] == 10 and actions[1]["kind"] == 36
                and actions[0]["captures"] == -1 and not actions[0]["flags"] & (1 << 23),
                "expected a borrowed row and an early link update")
        local, advance = actions[:2]
        inner = scope.copy()
        node, borrow = self.bind_row(fn, local, inner)
        table, borrowed = self.local_rows[local["symbol"]]
        owner, field = self.walk_table(entry, table)
        index = get(get(local["right"])["left"])
        require(borrowed and not table.get("revise") and owner == entry["slots"][0]
                and get(index["right"])["kind"] == 17 and get(index["right"])["symbol"] == initial[0]["symbol"],
                "expected a borrow of the current link row")
        target, value = self.local_assign(advance, inner)
        link = get(advance["right"])
        require(advance["integer"] == 36 and target == cursor and link["kind"] == 21
                and get(link["left"])["kind"] == 18 and get(get(link["left"])["left"])["symbol"] == local["symbol"],
                "expected the successor from the borrowed row")

        updating = self.changes_receiver(fn, block)
        if updating:
            require(entry["index"] == 0 and entry["results"] == [1] and entry["slots"] == [0, 1]
                    and entry["params"] == [entry["projected"]["id"], 5]
                    and entry.get("revision") is not None and entry["revision"] != field,
                    "expected an updating scan over a separate link table")

        def state(resume=None):
            tree = f"G.Name{{{slots[-1]}n}}"
            for slot in reversed(slots[:-1]):
                tree = f"G.Pair{{G.Name{{{slot}n}}, {tree}}}"
            if updating:
                tree = f"G.Pair{{G.Name{{{owner}n}}, {tree}}}"
                if resume is None:
                    return tree
                # ShortFold expects ((stop, packed state), successor).
                stop = not resume
                return f"G.Pair{{G.Pair{{G.Boolean{{{stop}{{}}}}, {tree}}}, G.Name{{{cursor}n}}}}"
            return tree if resume is None else f"G.Pair{{G.Boolean{{{resume}{{}}}}, {tree}}}"

        seen = set()
        jumps = []
        def sequence(items, scope, rest):
            if not items:
                return rest
            n, *tail = items
            require(n["id"] not in seen and n["coerced_type"] == n["captures"] == -1,
                    "invalid or repeated scan statement")
            seen.add(n["id"])
            token = self.record(n)
            if n["kind"] in (34, 35):
                keyword = "break" if n["kind"] == 34 else "continue"
                require(not tail and token["text"] == keyword and n["symbol"] == loop["id"]
                        and n["type_id"] == 0 and n["left"] == n["right"] == n["first"] == n["third"] == -1,
                        "expected a jump to the current scan")
                jumps.append(n["id"])
                return state(n["kind"] == 35)
            if n["kind"] == 10:
                require(not n["flags"] & (1 | (1 << 23)) and n["type_id"] == get(n["right"])["type_id"],
                        "expected an immutable scan binding")
                if n["type_id"] in TYPES:
                    init = self.term(n["right"], scope)
                    slot = self.bind(fn, n, 10, scope)
                else:
                    slot, init = self.bind_row(fn, n, scope)
                return f"G.Let{{{slot}n, {init}, {sequence(tail, scope, rest)}}}"
            if n["kind"] == 36:
                slot, init = self.local_assign(n, scope)
                require(slot in slots[1:] and n["integer"] == 36, "expected a scan flag assignment")
                return f"G.Let{{{slot}n, {init}, {sequence(tail, scope, rest)}}}"
            require(n["kind"] == 27 and n["type_id"] == 0 and get(n["left"])["type_id"] == 1,
                    "expected a local scan guard")
            prefixes = []
            guard = get(n["left"])
            if updating and self.changes_receiver(fn, guard):
                require(guard["next"] == -1, "unexpected continuation after a scan guard")
                test = self.query_value(fn, guard, scope, prefixes)
            else:
                test = self.term(n["left"], scope)
            after = sequence(tail, scope.copy(), rest)

            def branch(id_, alternative=False):
                child = get(id_)
                if alternative and child["kind"] == 27:
                    require(child["next"] == -1, "unexpected continuation after else-if")
                    return sequence([child], scope.copy(), after)
                self.record(child)
                require(child["kind"] == 11 and child["type_id"] in (-1, 0)
                        and child["next"] == child["captures"] == child["coerced_type"] == -1,
                        "expected a scan block")
                return sequence(list(chain(self.nodes, child["first"])), scope.copy(), after)

            yes = branch(n["right"])
            no = branch(n["third"], True) if n["third"] >= 0 else after
            choice = f"G.If{{{test}, {yes}, {no}}}"
            for prefix in reversed(prefixes):
                choice = f"{prefix} {choice}}}"
            return choice

        actions = sequence(actions[2:], inner, state(True))
        step = f"G.Let{{{node}n, {borrow}, G.Let{{{cursor}n, {value}, {actions}}}}}"
        result, finish = self.local_assign(final, scope)
        require(result in {self.bindings[s]["slot"] for s in outer} and get(final["left"])["type_id"] == 1
                and final["integer"] == 36, "expected a Boolean result assigned after the scan")

        # Use a fresh alias to bound the scan by the input link table.
        # The guard is allowed to revise the other table only.
        require(-1 - loop["id"] not in self.bindings, "reused scan state")
        tmp = self.next_slot()
        self.bindings[-1 - loop["id"]] = {"slot": tmp, "type": "effect", "owner": fn["id"],
                                         "name": None, "node": loop["id"]}
        packed = f"G.Name{{{tmp}n}}"
        part = f"G.Second{{{packed}}}" if updating else packed
        bindings = [(owner, f"G.First{{{packed}}}")] if updating else []
        for j, slot in enumerate(slots):
            bindings.append((slot, part if j == len(slots) - 1 else f"G.First{{{part}}}"))
            part = f"G.Second{{{part}}}"

        def bind(items, tree):
            for slot, init in reversed(items):
                tree = f"G.Let{{{slot}n, {init}, {tree}}}"
            return tree

        entry["guarded_scan"] = {"loop": loop["id"], "slots": slots, "owner": saved, "state": tmp,
                                 "result": result, "jumps": jumps}
        if updating:
            require(entry.get("walk") == [owner, field] and "walks" not in entry,
                    "expected one shared link table for all scan queries")
            entry["guarded_scan"]["updating"] = True
            flag, record = self.temporary(fn, block), self.temporary(fn, final)
            # Scope all the child queries to their own recursion before
            # expanding the field loop. The scan itself has no Recur edge.
            # Force each answer once before projecting its components.
            step = f"G.Share{{{bind(bindings, step)}}}"
            fold = f"G.ShortFold{{{tmp}n, {cursor}n, {flag}n, {record}n, {condition}, {step}}}"
            walk = f"G.RankedTree{{{saved}n, {entry['revision']}n, {field}n, {fold}}}"
            answer = bind(bindings, f"G.Pair{{{finish}, G.Name{{{owner}n}}}}")
            init = [*starts, (tmp, state()), (flag, "G.Boolean{False{}}"), (tmp, f"G.Share{{G.Second{{{walk}}}}}")]
            return result, f"G.Block{{{bind(init, answer)}}}"

        test = bind(bindings[:1], condition)
        move = bind(bindings, step)
        finish = bind(bindings, finish)
        # This fragment contains only reads and local flag assignments.
        # Projecting the same move into stop, exit and next has no effects.
        stop = f"G.Not{{G.First{{{move}}}}}"
        step = f"G.Second{{{move}}}"
        found = bind([(tmp, step)], finish)
        walk = f"G.Walk{{{saved}n, {field}n, {tmp}n, {test}, {stop}, {found}, {step}, {finish}}}"
        return result, f"G.Block{{{bind(starts, bind([(tmp, state())], walk))}}}"

    def loop_seed(self, decl, *, deep=False):
        # A plain local can also precede another local. Only consume
        # both here if they really introduce a two-variable while loop.
        second = row(self.nodes, decl["next"])
        if deep and second["kind"] == 27 and second["next"] != -1:
            return row(self.nodes, second["next"])["kind"] == 28
        return second["kind"] in (28, 30) or second["kind"] == 29 and not self.repeats(second) or (
            second["kind"] == 10 and second["flags"] & 1 and second["next"] != -1
            and row(self.nodes, second["next"])["kind"] == 28)

    def column_write(self, fn, n):
        """An assignment to a column of a table in the first formal."""
        if n["kind"] != 36 or n["left"] < 0:
            return False
        field = row(self.nodes, n["left"])
        if field["kind"] != 21 or row(self.nodes, field["left"])["kind"] != 22:
            return False
        base = row(self.nodes, field["left"])
        while base["kind"] in (18, 21, 22) and base["left"] >= 0:
            base = row(self.nodes, base["left"])
        return base["kind"] == 17 and base["symbol"] == row(self.nodes, fn["first"])["symbol"]

    def writes_after_walk(self, fn):
        """Whether a top-level loop is followed by a plain or guarded column write.

        This only selects the return shape. edit_action() must still
        check every write and its table.
        """
        after = False
        for n in chain(self.nodes, row(self.nodes, fn["right"])["first"]):
            if after and self.finish_write(fn, n):
                return True
            after |= n["kind"] == 28
        return False

    def finish_write(self, fn, n):
        if n["kind"] == 27 and n["third"] == -1:
            items = list(chain(self.nodes, row(self.nodes, n["right"])["first"]))
            return bool(items) and all(self.column_write(fn, item) for item in items)
        return self.column_write(fn, n)

    def returns_receiver(self, fn, statements):
        """Find a setter reached through the first formal, including predicates.

        This only selects the return shape. call() must still capture the
        callee, check the exact reborrow and identify the updated table.
        """
        pending = [(fn, item) for item in statements]
        seen = set()
        while pending:
            owner, item = pending.pop()
            receiver = row(self.nodes, owner["first"])["symbol"]
            marker = (receiver, item["id"])
            if marker in seen:
                continue
            seen.add(marker)
            kind = item["kind"]
            if kind == 11:
                pending.extend((owner, child) for child in chain(self.nodes, item["first"]))
                continue
            if kind in (18, 19, 27, 28):
                sides = {18: ("left",), 19: ("left", "right"), 27: ("left", "right", "third"),
                         28: ("right",)}
                for side in sides[kind]:
                    if item[side] >= 0:
                        pending.append((owner, row(self.nodes, item[side])))
                continue
            if kind in (10, 33, 36):
                if self.column_write(owner, item) and self.writes_after_walk(owner):
                    return True
                value = item["first" if kind == 33 else "right"]
                if value >= 0:
                    expr = row(self.nodes, value)
                    if kind != 33 or expr["next"] == -1:
                        pending.append((owner, expr))
                continue
            call = item
            if call["kind"] != 20 or call["symbol"] < 0 or call["first"] < 0:
                continue
            arg = row(self.nodes, call["first"])
            target = row(self.symbols, call["symbol"])["node"]
            if arg["kind"] != 17 or arg["symbol"] != receiver or target < 0:
                continue
            callee = row(self.nodes, target)
            if callee["kind"] != 3 or callee["first"] < 0 or callee["right"] < 0:
                continue
            if callee["left"] < 0:
                return True
            result = row(self.nodes, callee["left"])
            parameter = row(self.nodes, callee["first"])
            if (result["type_id"] in (1, 5) and result["next"] == -1
                    and row(self.types, parameter["type_id"])["flags"] == 0):
                pending.append((callee, row(self.nodes, callee["right"])))
        return False

    def ranged(self, statements, path=frozenset()):
        """Find a loop over a range, also inside the branches of a statement."""
        for n in statements:
            require(n["id"] not in path, "cyclic statement arm")
            if n["kind"] == 29 and row(self.nodes, n["left"])["kind"] == 46:
                return True
            if n["kind"] in (11, 33) and self.ranged(chain(self.nodes, n["first"]), path | {n["id"]}):
                return True
            if n["kind"] == 27 and self.ranged(
                    [row(self.nodes, side) for side in (n["right"], n["third"]) if side != -1], path | {n["id"]}):
                return True
        return False

    def statements(self, fn, statements, results, scope, prefixes, *, nested=False, after=None):
        """Capture a body that ends in a return. A block that can fall off its
        end continues with `after`, the tree of the statements behind it."""
        falls = after is not None and (not statements or statements[-1]["kind"] != 33)
        pending = iter(statements if falls else statements[:-1])
        early_appends = 0
        for n in pending:
            self.record(n)
            if n["kind"] == 20 and "report" in self.functions[fn["id"]]:
                return self.reported(fn, n, [*pending, *([] if falls else statements[-1:])], results, scope, after)
            if n["kind"] == 20 and fn["id"] in self.revising:
                value = self.setter(fn, n, scope)
                slot = self.functions[fn["id"]]["slots"][0]
                prefixes.append(f"G.Let{{{slot}n, {value},")
            elif n["kind"] == 10 and n["flags"] & (1 << 23):
                prefixes.extend(self.unpack(fn, n, scope))
            elif n["kind"] == 28 and "word_cell" in self.functions[fn["id"]]:
                require(not nested, "loop in returning guard")
                return self.cursor_loop(fn, n, [*pending, statements[-1]], results, scope)
            elif (n["kind"] == 10 and n["flags"] & 1 and "word_cell" not in self.functions[fn["id"]]
                  and self.loop_seed(n, deep="deep" in self.functions[fn["id"]])):
                if nested and len(statements) == 4 and statements[1] is n and statements[2]["kind"] == 29:
                    return self.counted_link(fn, statements, results, scope)
                if "deep" in self.functions[fn["id"]]:
                    require(not falls, "loop in a branch that falls through")
                    loop = next(pending, None)
                    guard = None
                    if loop is not None and loop["kind"] == 27:
                        guard, loop = loop, next(pending, None)
                    require(loop is not None and loop["kind"] == 28, "expected a walk in a recursive query")
                    return self.child_walk(fn, n, loop, [*pending, statements[-1]], results, scope, guard)
                inner = (nested and fn["id"] not in self.revising and not fn["flags"] & 16
                         and self.functions[fn["id"]].get("projected") and n["next"] >= 0
                         and row(self.nodes, n["next"])["kind"] == 28)
                require(not nested or inner, "loop in returning guard")
                if inner:
                    loop = next(pending, None)
                    require(loop is not None and loop["id"] == n["next"], "expected a table walk")
                    rest = [*pending] if falls else [*pending, statements[-1]]
                    return self.walk(fn, n, loop, rest, results, scope, after if falls else None)
                second = next(pending, None)
                if second is None and statements[-1]["kind"] == 30:
                    if n["type_id"] == 9:
                        return self.word_scan(fn, n, statements[-1], results, scope)
                    return self.probe(fn, n, statements[-1], results, scope)
                if second and second["kind"] == 29:
                    self.record(second)
                    if row(self.nodes, second["left"])["kind"] == 46:
                        return self.folded_scan(fn, n, second, statements[-1], results, scope)
                    ty = n["type_id"]
                    require(second["next"] == statements[-1]["id"] and ty in (6, 7, 8, 9)
                            and row(self.nodes, n["right"])["type_id"] == ty,
                            "expected one unsigned accumulator and a final traversal")
                    value = self.term(n["right"], scope)
                    slot = self.bind(fn, n, 10, scope, mutable=True)
                    prefixes.append(f"G.Let{{{slot}n, {value},")
                    return self.traverse(fn, second, statements[-1], results, scope, n)
                if (second and second["kind"] == 10 and second["flags"] & 1
                        and row(self.nodes, row(self.nodes, statements[-2]["right"])["first"])["kind"] == 10):
                    return self.rounds(fn, [n, second], next(pending), [statements[-1]], results, scope)
                if second and second["kind"] == 10 and second["flags"] & 1:
                    return self.counting_loop(fn, n, second, next(pending, None), statements[-1], results, scope)
                if second and second["kind"] == 28 and any(self.functions[fn["id"]].get(k) for k in ("projected", "row_slices")):
                    return self.walk(fn, n, second, [*pending, statements[-1]], results, scope)
                prefixes.append(self.scan(fn, n, second, scope))
            elif n["kind"] == 10 and n["type_id"] in self.built:
                require(not nested and not falls, "expected a local record outside of branches")
                return self.draft(fn, n, [*pending, statements[-1]], results, scope)
            elif n["kind"] == 10:
                if n["type_id"] not in TYPES and row(self.types, n["type_id"])["kind"] in (7, 8):
                    slot, value = self.bind_row(fn, n, scope)
                elif n["type_id"] not in TYPES and self.float_array(n["type_id"]):
                    slot, value = self.bind_float_array(fn, n, scope)
                else:
                    init = row(self.nodes, n["right"])
                    if init["kind"] != 20 and self.changes_receiver(fn, init):
                        value = self.query_value(fn, init, scope, prefixes)
                    else:
                        value = self.term(n["right"], scope, forward=(fn, prefixes))
                    require(row(self.nodes, n["right"])["type_id"] == n["type_id"], "implicit let cast")
                    if n["type_id"] in self.text_slices.values():
                        require(init["kind"] == 22 and value.startswith("G.AsSlice{G.Index{"),
                                "expected a local view of a byte slice table")
                        slot = self.bind(fn, n, 10, scope, {"name": "u8[:]"})
                    else:
                        slot = self.bind(fn, n, 10, scope, mutable=bool(n["flags"] & 1))
                prefixes.append(f"G.Let{{{slot}n, {value},")
            elif (fn["id"] in self.revising and self.finish_write(fn, n) and self.writes_after_walk(fn)):
                # Every write in the function selects the same table. The
                # guarded form keeps the incoming receiver when it is false.
                entry = self.functions[fn["id"]]
                slot = entry["slots"][0]
                self.editable.add(slot)
                updated = self.edit_action(n, scope, slot)
                self.editable.remove(slot)
                require(len(self.edits[slot]) == 1, "expected writes to one table after a walk")
                revision, = self.edits[slot]
                require(revision is not None and entry.setdefault("revision", revision) == revision,
                        "write outside the revised table")
                prefixes.append(f"G.Let{{{slot}n, {updated},")
            elif (arms := self.setter_choice(fn, n)) is not None:
                guard = row(self.nodes, n["left"])
                require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1
                        and guard["type_id"] == 1, "expected a Boolean guard on a receiver update")
                cond = (self.query_value(fn, guard, scope, prefixes) if self.changes_receiver(fn, guard)
                        else self.term(guard["id"], scope))
                slot = self.functions[fn["id"]]["slots"][0]
                yes, no = [self.setter(fn, a, scope) if a else f"G.Name{{{slot}n}}" for a in arms]
                prefixes.append(f"G.Let{{{slot}n, G.Share{{G.If{{{cond}, {yes}, {no}}}}},")
            elif (not nested and fn["flags"] & 16 and fn["id"] in self.revising
                  and results == [1] and self.functions[fn["id"]]["params"][1:] == [5, 5]
                  and [item["kind"] for item in statements] == [27, 10, 27, 27, 27, 10, 10, 27, 27, 33]
                  and n["id"] == statements[-3]["id"]):
                slot, value = self.depth_choice(fn, statements, scope)
                self.save_result(fn, n, slot, f"G.Share{{{value}}}", prefixes)
            elif ((tail := not nested and self.tail_branch(fn, n)) or n["kind"] == 27
                  and (n["third"] >= 0 or not nested and fn["flags"] & 16 and results == [1]
                       and fn["id"] in self.revising and self.choice_loop(n))):
                if tail:
                    self.functions[fn["id"]]["tail_query"] = {}
                carry = self.changes_receiver(fn, n)
                slot, value = self.local_choice(n, scope, fn, linked=True, carry=carry)
                if carry:
                    self.save_result(fn, n, slot, f"G.Share{{{value}}}", prefixes)
                else:
                    prefixes.append(f"G.Let{{{slot}n, {value},")
            elif n["kind"] == 27 and n["third"] == -1 and n["type_id"] == 0:
                require(row(self.nodes, n["left"])["type_id"] == 1, "non-boolean guard")
                guard = row(self.nodes, n["left"])
                before_guard = len(prefixes)
                cond = (self.query_value(fn, guard, scope, prefixes) if self.changes_receiver(fn, guard)
                        else self.term(n["left"], scope))
                branch = row(self.nodes, n["right"])
                self.record(branch)
                require(branch["kind"] == 11, "expected guard block")
                action = row(self.nodes, branch["first"])
                if (fn["id"] in self.revising and action["kind"] == 10 and self.choice_loop(branch)
                        and not nested and n["next"] != statements[-1]["id"]):
                    require(n["captures"] == n["coerced_type"] == -1 and -1 - n["id"] not in self.bindings,
                            "invalid guard on a field scan")
                    saved = self.next_slot()
                    owner = self.functions[fn["id"]]["slots"][0]
                    self.bindings[-1 - n["id"]] = {"slot": saved, "type": "effect", "owner": fn["id"],
                                                 "name": None, "node": n["id"]}
                    slot, updated = self.guarded_scan(fn, branch, scope, saved)
                    prefixes.insert(before_guard, f"G.Let{{{saved}n, G.Name{{{owner}n}},")
                    if self.functions[fn["id"]]["guarded_scan"].get("updating"):
                        keep = f"G.Pair{{G.Name{{{slot}n}}, G.Name{{{owner}n}}}}"
                        self.save_result(fn, branch, slot, f"G.Share{{G.If{{{cond}, {updated}, {keep}}}}}", prefixes)
                    else:
                        prefixes.append(f"G.Let{{{slot}n, G.If{{{cond}, {updated}, G.Name{{{slot}n}}}},")
                elif action["kind"] == 36 and action["next"] == -1:
                    slot, previous, updated = self.update(action, scope, (fn, None))
                    prefixes.append(f"G.Let{{{slot}n, G.If{{{cond}, {updated}, {previous}}},")
                else:
                    items = list(chain(self.nodes, branch["first"]))
                    deep = "deep" in self.functions[fn["id"]]
                    # In a bounded query a walk can also run past its last row.
                    shared = (items[-1]["kind"] == 27 or deep and items[-1]["kind"] == 28) and statements[-1]["kind"] == 33 and (
                        n["next"] == statements[-1]["id"] or n["next"] == -1 or deep)
                    if shared:
                        # A nested guard can fall off its block. Reuse the
                        # enclosing return on exactly that path. The same
                        # return is checked outside the branch as well, so
                        # it cannot depend on the arm's fresh bindings.
                        require(not self.append_counts.get(fn["id"]), "append before a nested guard")
                        # A bounded query has no effects, so it can repeat
                        # everything between the guard and that return.
                        items += statements[statements.index(n)+1:] if deep else [statements[-1]]
                    if items[-1]["kind"] != 33:
                        require(not early_appends, "append beside a branch that falls through")
                        rest = [*pending] if falls else [*pending, statements[-1]]
                        return self.fallthrough(fn, cond, items, rest, results, scope, after if falls else None)
                    inside = []
                    # An early return and the fallthrough path are alternatives.
                    before = self.append_counts.get(fn["id"], 0)
                    early = self.statements(fn, items, results, set(scope), inside, nested=True)
                    if shared:
                        require(not self.append_counts.get(fn["id"]), "append before a shared return")
                    early_appends = max(early_appends, self.append_counts.get(fn["id"], 0))
                    self.append_counts[fn["id"]] = before
                    for step in reversed(inside):
                        early = f"{step}\n    {early}}}"
                    prefixes.append(f"G.If{{{cond}, G.Block{{{early}}},")
            elif n["kind"] == 28 and "descent" in self.functions[fn["id"]]:
                require(not nested, "recursive field search in returning guard")
                return self.search_fields(fn, statements, n, results, scope)
            elif (n["kind"] == 29 and not nested and not falls
                  and "marks" in self.functions[fn["id"]].get("deep", {})):
                return self.try_rows(fn, n, statements[-1], results, scope)
            elif n["kind"] == 29 and self.repeats(n) and fn["id"] not in self.revising:
                self.repeated(fn, n, scope, prefixes)
            elif n["kind"] == 29:
                if nested and len(statements) == 2:
                    return self.rounds(fn, [], n, statements[1:], results, scope)
                require(not nested, "loop in returning guard")
                require(n["next"] == statements[-1]["id"], "expected a final slice traversal")
                if row(self.nodes, n["left"])["kind"] in (21, 46):
                    return self.forward_scan(fn, n, statements[-1], results, scope)
                return self.traverse(fn, n, statements[-1], results, scope)
            elif n["kind"] == 36:
                if self.changes_receiver(fn, n):
                    slot, value = self.local_assign(n, scope, query=fn)
                    self.save_result(fn, n, slot, f"G.Share{{{value}}}", prefixes)
                elif ("branches" in self.functions[fn["id"]].get("fold", {})
                      or "frame" in self.functions[fn["id"]]):
                    entry = self.functions[fn["id"]]
                    slot = entry["slots"][0]
                    field = row(self.nodes, n["left"])
                    require(not nested and fn["id"] in self.revising and field["kind"] == 21
                            and row(self.nodes, field["left"])["kind"] == 22,
                            "expected a cache column after the aggregate query")
                    self.editable.add(slot)
                    updated = self.edit_action(n, scope, slot)
                    self.editable.remove(slot)
                    require(self.edits[slot] == {entry["revision"]}, "write outside the revised table")
                    prefixes.append(f"G.Let{{{slot}n, {updated},")
                else:
                    slot, _, updated = self.update(n, scope, (fn, prefixes))
                    prefixes.append(f"G.Let{{{slot}n, {updated},")
            else:
                raise ValueError(f"IR capture: unsupported statement {n['id']}")
        result = after if falls else self.returned(fn, statements[-1], results, scope)
        if early_appends:
            self.append_counts[fn["id"]] = max(early_appends, self.append_counts.get(fn["id"], 0))
        return result

    def fallthrough(self, fn, cond, items, rest, results, scope, after):
        """A guard whose block can fall off its end.

        The statements behind it are captured once, in the outer scope, so
        they cannot use a binding of the block. Both arms end in that tree.
        """
        def block(items, after):
            steps = []
            tree = self.statements(fn, items, results, set(scope), steps, nested=True, after=after)
            for step in reversed(steps):
                tree = f"{step}\n    {tree}}}"
            return tree

        require(fn["id"] not in self.revising and "word_cell" not in self.functions[fn["id"]],
                "branch falls through in an update")
        tail = block(rest, after) if rest else after
        require(tail is not None, "missing final return")
        require(len(tail) <= 16384, "too many paths behind a branch")
        body = block(items, tail)
        require(not self.append_counts.get(fn["id"]), "append beside a branch that falls through")
        return f"G.If{{{cond}, G.Block{{{body}}}, {tail}}}"

    @staticmethod
    def bound_walk(entry, bound):
        """Record each table that supplies a search budget. The first is the default."""
        if entry.setdefault("walk", bound) != bound:
            walks = entry.setdefault("walks", [entry["walk"]])
            if bound not in walks:
                walks.append(bound)

    def walk_slice(self, entry, base):
        """A slice parameter bounds its own walk. No record names the table."""
        slot = self.bindings[base["symbol"]]["slot"]
        require(base["kind"] == 17 and slot in entry["slots"] and "walk" not in entry
                and entry["index"] == 0 and entry.setdefault("span", slot) == slot, "expected one direct slice parameter")
        walk_parameter(entry)
        entry["traversal"] = True
        return slot

    @staticmethod
    def walk_table(entry, table):
        source = Projection.table_source(entry, table)
        Projection.bound_walk(entry, list(source))
        entry["traversal"] = True
        return source

    @staticmethod
    def table_source(entry, table):
        # The actual load determines the input that supplies the budget.
        sources = [(s, f["ordinal"]) for r, s in zip(projected_records(entry), record_slots(entry))
                   for f in r["observed"] if f.get("table") is table]
        require(len(sources) == 1, "expected a unique table for the cursor link")
        return sources[0]

    def is_scalar(self, ty):
        return ty in TYPES and ty != 12

    def literal_length(self, n):
        """Length in bytes after decoding a string passed to a loop."""
        return len(output_bytes(self.record(n)["text"]))

    def is_bytes(self, ty):
        return ty in TYPES and ty == 12 or byte_view(row(self.types, ty))

    def counted_link(self, fn, statements, results, scope):
        """A returning guard walks one immutable table for an invariant i64 count."""
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        count, decl, loop, last = statements
        outer = list(chain(self.nodes, get(fn["right"])["first"]))
        require(fn["id"] == next(iter(self.functions)) and [n["kind"] for n in outer] == [27, 27, 33]
                and all(n["type_id"] == 0 and n["third"] == n["coerced_type"] == n["captures"] == -1
                        for n in outer[:2]), "expected a counted second guard between two returns")
        direct, gate = (get(n["right"]) for n in outer[:2])
        require(gate["first"] == count["id"] and all(
            b["kind"] == 11 and b["type_id"] == b["next"] == b["captures"] == b["coerced_type"] == -1
            and b["left"] == b["right"] == b["third"] == -1 for b in (direct, gate)),
            "expected ordinary returning guard blocks")
        require(all(r["kind"] == 33 and r["type_id"] == 0 and r["next"] == r["captures"] == r["coerced_type"] == -1
                    and r["left"] == r["right"] == r["third"] == -1 for r in (get(direct["first"]), last, outer[2])),
                "expected ordinary local returns")
        require(len(projected_records(entry)) == 1 and row(self.types, entry["params"][0])["flags"] == 4
                and fn["id"] not in self.revising and results == [5]
                and count["kind"] == 10 and not count["flags"] & (1 | 1 << 23)
                and count["type_id"] == decl["type_id"] == 5 and count["symbol"] in scope
                and all(v["left"] == v["first"] == v["third"] == v["captures"] == -1 for v in (count, decl))
                and loop["next"] == last["id"] and last["kind"] == 33,
                "expected an immutable count, one signed cursor and a local return")
        name, source, block = get(loop["first"]), get(loop["left"]), get(loop["right"])
        self.record(source)
        require(self.record(loop)["text"] == "for" and loop["type_id"] == 0
                and self.record(name)["text"] == "_" and name["type_id"] == 5
                and name["next"] == name["first"] == name["left"] == name["right"] == -1
                and source["kind"] == 46 and source["integer"] == 17 and source["type_id"] == 5
                and source["token"] == loop["token"] and source["first"] == source["next"] == -1
                and self.record(block)["text"] == "{" and block["kind"] == 11 and block["type_id"] == 0
                and block["next"] == block["left"] == block["right"] == -1
                and all(v["symbol"] == v["aux"] == -1 for v in (source, loop, block))
                and all(v["third"] == v["coerced_type"] == v["captures"] == -1 for v in (name, source, loop, block)),
                "expected a discarded i64 range variable and a single block")
        start, end = get(source["left"]), get(source["right"])
        require(start["kind"] == 12 and start["type_id"] == end["type_id"] == 5
                and self.term(start["id"], scope) == "G.Integer{0n}"
                and end["kind"] == 17 and end["symbol"] == count["symbol"],
                "expected a half-open range from zero to the immutable count")
        bound = self.term(end["id"], scope)
        seed = self.term(decl["right"], scope)
        slot = self.bind(fn, decl, 10, scope, mutable=True)
        self.bind(fn, name, 48, scope.copy())
        change = get(block["first"])
        require(change["next"] == change["first"] == change["third"] == -1 and change["integer"] == 36
                and self.record(change)["text"] == "=", "expected one plain cursor assignment")
        updated, move = self.local_assign(change, scope)
        require(updated == slot, "expected assignment to the walked cursor")
        finish = self.returned(fn, last, results, scope)

        # Validate each actual cast, column and subscript before projecting
        # the two uses of the cursor through the second component of state.
        def load(i, initial=False):
            cast = get(i)
            access, label = get(cast["left"]), get(cast["right"])
            index = get(access["left"])
            key = get(index["right"])
            require(cast["kind"] == 45 and cast["type_id"] == 5 and not cast["flags"] & 512
                    and self.record(cast)["text"] == "as" and label["kind"] == 38 and label["type_id"] == 5
                    and self.record(label)["text"] == "i64"
                    and access["kind"] == 21 and access["type_id"] == 4 and key["kind"] == 17
                    and key["type_id"] == 5 and key["symbol"] in scope,
                    "expected a signed i32 table read widened to i64")
            key_slot = self.bindings[key["symbol"]]["slot"]
            require(key_slot in entry["slots"] if initial else key_slot == slot,
                    "expected a parameter seed and cursor-indexed link and result")
            tab, table = self.row_index(index, scope)
            field = self.observe_column(access, table)

            def read(at):
                return f"G.Widen32{{G.Column{{{tab}, G.Pair{{{at}, G.Integer{{{field}n}}}}}}}}"

            return table, read(f"G.Name{{{key_slot}n}}"), read

        base, start_at, _ = load(decl["right"], initial=True)
        table, next_at, link = load(change["right"])
        final, result_at, result = load(last["first"])
        require(base is table is final and seed == start_at and move == next_at
                and finish == f"G.Return{{{result_at}}}", "expected three loads from the same immutable table")
        root, field = self.walk_table(entry, table)
        tmp = self.next_slot()
        require(-1 - loop["id"] not in self.bindings, "duplicate range state")
        self.bindings[-1 - loop["id"]] = {"slot": tmp, "type": "effect", "owner": fn["id"],
                                         "name": None, "node": loop["id"]}
        counter = f"G.First{{G.Name{{{tmp}n}}}}"
        cursor = f"G.Second{{G.Name{{{tmp}n}}}}"
        test = f"G.Binary{{S.SignedLt{{}}, {counter}, {bound}}}"
        step = f"G.Pair{{G.Compute{{S.Plus{{}}, False{{}}, {counter}, G.Integer{{1n}}}}, {link(cursor)}}}"
        self.arithmetic = True
        return (f"G.Let{{{tmp}n, G.Pair{{G.Integer{{0n}}, {seed}}}, G.Walk{{{root}n, {field}n, {tmp}n, "
                f"{test}, G.Boolean{{False{{}}}}, G.Abort{{}}, {step}, G.Return{{{result(cursor)}}}}}}}")

    def word_scan(self, fn, decl, loop, results, scope):
        """A masked seed followed by a loop over consecutive table words."""
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)

        def block(node):
            body = get(node["right"])
            self.record(body)
            require(body["kind"] == 11 and body["type_id"] == (0 if node is loop else -1)
                    and body["next"] == body["coerced_type"] == body["captures"] == -1,
                    "expected a word scan block")
            return list(chain(self.nodes, body["first"]))

        require(entry["index"] == 0 and entry.get("projected")
                and entry["params"] == [entry["projected"]["id"], 5]
                and results == [5] and fn["id"] not in self.revising
                and self.record(loop)["text"] == "loop" and loop["next"] == -1
                and loop["left"] == loop["first"] == loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and loop["type_id"] == 0 and decl["type_id"] == get(decl["right"])["type_id"] == 9
                and decl["captures"] == -1 and not decl["flags"] & (1 << 23),
                "expected a terminal word scan")
        seed = self.term(decl["right"], scope)
        words = self.bind(fn, decl, 10, scope, mutable=True)
        actions = block(loop)
        require([n["kind"] for n in actions] == [27, 36, 27, 36], "expected test, advance, bound and reload")
        hit, advance, done, reload = actions
        for test in (hit, done):
            self.record(test)
            require(test["type_id"] == 0 and test["third"] == test["coerced_type"] == test["captures"] == -1
                    and get(test["left"])["type_id"] == 1, "expected an early return in a word scan")
        require(all(n["first"] == n["third"] == n["aux"] == -1 for n in actions),
                "unexpected control or assignment operand in a word scan")
        cursor, step = self.local_assign(advance, scope)
        target, load = self.local_assign(reload, scope)
        index = get(reload["right"])
        tab, table = self.row_index(index, scope, scalar=True)
        root, field = self.walk_table(entry, table)
        key = get(index["right"])
        require(target == words and reload["integer"] == 36 and key["kind"] == 17
                and key["symbol"] == get(advance["left"])["symbol"]
                and advance["integer"] == 26 and get(advance["right"])["kind"] == 12
                and get(advance["right"])["integer"] == 1, "expected a unit cursor step and reload at that cursor")
        test = self.term(hit["left"], scope)
        bound = self.term(done["left"], scope)
        require(test == f"G.Binary{{S.Ne{{}}, G.Name{{{words}n}}, G.Integer{{0n}}}}"
                and bound == f"G.Binary{{S.SignedGe{{}}, G.Name{{{cursor}n}}, G.Length{{{tab}}}}}",
                "expected a nonempty word test and a bound on the same table")
        selected, exhausted = block(hit), block(done)
        require([n["kind"] for n in selected] == [10, 33] and not selected[0]["flags"] & (1 | (1 << 23))
                and selected[0]["captures"] == -1
                and selected[0]["type_id"] == get(selected[0]["right"])["type_id"] == 5 and len(exhausted) == 1,
                "expected an immutable found index and two returns")
        inner = scope.copy()
        value = self.term(selected[0]["right"], inner)
        local = self.bind(fn, selected[0], 10, inner)
        answer = self.returned(fn, selected[1], results, inner)
        finish = self.returned(fn, exhausted[0], results, scope)
        require(finish == "G.Return{G.Boundary{True{}, 0n}}", "expected -1 on exhaustion")
        # No break or fallthrough leaves this loop. goosew detaches the
        # following return before type checking it. Retain its parse rows
        # for the independent source match, never as a fuel fallback.
        one, neg, ret = [get(loop["id"] + offset) for offset in (1, 2, 3)]
        require([n["kind"] for n in (one, neg, ret)] == [12, 18, 33]
                and [self.record(n)["text"] for n in (one, neg, ret)] == ["1", "-", "return"]
                and one["integer"] == 1 and neg["integer"] == 22 and neg["left"] == one["id"]
                and ret["first"] == neg["id"] and one["first"] == one["left"] == neg["first"] == ret["left"] == -1
                and all(n[k] == -1 for n in (one, neg, ret) for k in
                        ("type_id", "next", "symbol", "right", "third", "coerced_type", "captures", "aux")),
                "expected the detached return -1 after a terminal word scan")
        entry["unreachable_return"] = ret["id"]
        found = f"G.Block{{G.Let{{{local}n, {value}, {answer}}}}}"
        again = f"G.Let{{{words}n, {load}, G.Recur{{}}}}"
        tail = f"G.Let{{{cursor}n, {step}, G.If{{{bound}, G.Block{{{finish}}}, {again}}}}}"
        visit = f"G.If{{{test}, {found}, {tail}}}"
        return f"G.Let{{{words}n, {seed}, G.Ranked{{{root}n, {field}n, {field}n, {visit}}}}}"

    def probe(self, fn, decl, loop, results, scope):
        """One load scoped to an exit test, followed by one cursor update."""
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        block = get(loop["right"])
        self.record(block)
        require((entry["index"] == 0 or "placed" in self.functions[next(iter(self.functions))])
                and len(results) == 1 and self.record(loop)["text"] == "loop"
                and loop["next"] == loop["left"] == loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and loop["type_id"] == 0 and block["kind"] == 11
                and decl["type_id"] == get(decl["right"])["type_id"] == 5,
                "expected a terminal probe with an i64 cursor")
        seed = self.term(decl["right"], scope)
        slot = self.bind(fn, decl, 10, scope, mutable=True)
        actions = list(chain(self.nodes, block["first"]))
        require(len(actions) == 3, "expected load, test and cursor update")
        item, guard, change = actions
        index = get(item["right"])
        _, table = self.row_index(index, scope, scalar=True)
        key = get(index["right"])
        require(key["kind"] == 17 and key["symbol"] == decl["symbol"]
                and item["type_id"] == index["type_id"] and not item["flags"] & (1 << 23),
                "expected an integer indexed by the cursor")
        value = self.term(index["id"], scope)
        inner = scope.copy()
        local = self.bind(fn, item, 10, inner)
        self.record(guard)
        branch = get(guard["right"])
        self.record(branch)
        require(guard["kind"] == 27 and guard["type_id"] == 0 and guard["third"] == -1
                and get(guard["left"])["type_id"] == 1 and branch["kind"] == 11,
                "expected an early return from the probe")
        stop = f"G.Let{{{local}n, {value}, {self.term(guard['left'], inner)}}}"
        # The load is evaluated once. Its binding cannot escape into
        # either the return expression or the assignment.
        found = "G.Block{" + self.returned(fn, get(branch["first"]), results, scope) + "}"
        updated, step = self.local_assign(change, scope)
        require(updated == slot and change["integer"] == 36, "expected a cursor assignment")
        root, field = self.walk_table(entry, table)
        return (f"G.Let{{{slot}n, {seed}, G.Walk{{{root}n, {field}n, {slot}n, "
                f"G.Boolean{{True{{}}}}, {stop}, {found}, {step}, G.Abort{{}}}}}}")

    def depth_limit(self, guard, param):
        """The first statement returns when the last parameter passes a literal.

        A call at depth zero can then nest this many calls. The literal only
        sizes the expansion. A call below it faults in the tree and traps in
        the linked Wasm. A wrong size can hide an answer, but not change it.
        The totality proof under an entry condition rules out such faults.
        Any other first statement gives no limit.
        """
        get = lambda i: row(self.nodes, i)
        if guard["kind"] != 27 or guard["third"] != -1:
            return None
        tests = [get(guard["left"])]
        while tests[-1]["kind"] == 19 and self.record(tests[-1])["text"] == "||":
            n = tests.pop()
            tests += [get(n["left"]), get(n["right"])]
        for n in tests:
            if n["kind"] == 19 and self.record(n)["text"] == ">":
                x, k = get(n["left"]), get(n["right"])
                if (x["kind"] == 17 and x["symbol"] == param["symbol"] and k["kind"] == 12
                        and k["type_id"] == 5 and 0 <= k["integer"] <= 1024):
                    return k["integer"] + 2
        return None

    def try_rows(self, fn, loop, last, results, scope):
        """A range over the rows of one table whose tests can call the query itself.

        The body binds immutable locals, skips rows and then tests returning
        guards with one answer. The loop has a budget of its own at every
        level of the recursion.
        """
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        source, block = get(loop["left"]), get(loop["right"])
        self.record(block)
        self.record(source)
        names = list(chain(self.nodes, loop["first"]))
        start, end = get(source["left"]), get(source["right"])
        require(self.record(loop)["text"] == "for" and loop["type_id"] == 0 and loop["next"] == last["id"]
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and len(results) == len(names) == 1 and block["kind"] == 11
                and block["next"] == block["coerced_type"] == block["captures"] == -1,
                "expected a range in a recursive query")
        name, = names
        require(name["first"] == name["left"] == name["right"] == name["third"] == name["captures"] == -1
                and name["type_id"] == source["type_id"] == start["type_id"] == end["type_id"] == 5
                and source["kind"] == 46 and source["integer"] == 17 and not source["flags"] & 1024
                and source["token"] == loop["token"] and source["first"] == source["third"] == source["next"] == -1
                and source["symbol"] == source["coerced_type"] == source["captures"] == -1
                and start["kind"] == 12 and start["integer"] == 0 and end["kind"] == 21,
                "expected rows from zero to a count in a recursive query")
        targets = entry["deep"]["targets"]
        calls = len(targets)
        seed = self.term(source["left"], scope)
        limit = self.term(source["right"], scope)
        inner = scope.copy()
        slot = self.bind(fn, name, 48, inner)
        seen = inner.copy()
        body = list(chain(self.nodes, block["first"]))
        steps, tests, found = [], [], None
        for item in body:
            if item["kind"] == 10 and found is None:
                self.record(item)
                require(not item["flags"] & (1 | (1 << 23)) and item["captures"] == -1, "expected an immutable binding for a row")
                if item["type_id"] in TYPES:
                    require(get(item["right"])["type_id"] == item["type_id"], "implicit let cast")
                    value = self.term(item["right"], inner)
                    local = self.bind(fn, item, 10, inner)
                else:
                    local, value = self.bind_row(fn, item, inner)
                steps.append((f"G.Let{{{local}n, {value}, ", "}"))
                continue
            self.record(item)
            branch = get(item["right"]) if item["kind"] == 27 else None
            require(branch is not None and item["type_id"] == 0 and item["third"] == -1
                    and item["coerced_type"] == item["captures"] == -1 and get(item["left"])["type_id"] == 1
                    and branch["kind"] == 11 and branch["next"] == branch["captures"] == branch["coerced_type"] == -1
                    and branch["first"] >= 0, "expected a guard for a row")
            self.record(branch)
            if found is None and self.skips(item):
                jump = get(branch["first"])
                require(self.record(jump)["text"] == "continue" and jump["symbol"] == loop["id"] and jump["type_id"] == 0
                        and jump["left"] == jump["right"] == jump["first"] == jump["third"] == -1,
                        "expected a jump to the next row")
                steps.append((f"G.If{{{self.term(item['left'], inner)}, G.Boolean{{False{{}}}}, ", "}"))
                continue
            require(found is not None or len(targets) == calls, "recursive call outside the tests of a row")
            # The answer cannot depend on the locals of the visit.
            before = len(targets)
            answer = f"G.Block{{{self.returned(fn, get(branch['first']), results, seen)}}}"
            require(found in (None, answer) and len(targets) == before, "expected the same answer from every guard")
            found = answer
            tests.append(self.term(item["left"], inner))
        require(found is not None, "expected a returning guard for a row")
        stop = tests[-1]
        for term in reversed(tests[:-1]):
            stop = f"G.If{{{term}, G.Boolean{{True{{}}}}, {stop}}}"
        for before, after in reversed(steps):
            stop = f"{before}{stop}{after}"
        _, table = self.row_index(self.cursor_index(body, name["symbol"]), inner)
        root, field = self.walk_table(entry, table)
        require(field == entry["deep"]["table"], "expected the marked rows to bound the calls")
        finish = self.returned(fn, last, results, scope)
        self.memory = self.arithmetic = True
        return (f"G.Let{{{slot}n, {seed}, G.Walk{{{root}n, {field}n, {slot}n, "
                f"G.Binary{{S.SignedLt{{}}, G.Name{{{slot}n}}, {limit}}}, {stop}, {found}, "
                f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{slot}n}}, G.Integer{{1n}}}}, {finish}}}}}")

    def child_walk(self, fn, decl, loop, rest, results, scope, guard=None):
        """A walk over linked rows whose tests can call the query itself.

        The body binds immutable locals, tests returning guards with one
        answer and then follows a link of the row at the cursor. The loop
        has a budget of its own at every level of the recursion.
        """
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        block = get(loop["right"])
        self.record(block)
        require(len(results) == 1 and (guard or decl)["next"] == loop["id"] and loop["next"] in (rest[0]["id"], -1)
                and self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and block["kind"] == 11 and block["next"] == -1 and get(loop["left"])["type_id"] == 1
                and decl["type_id"] in (4, 5) and get(decl["right"])["type_id"] == decl["type_id"],
                "expected a walk with a signed cursor in a recursive query")
        calls = len(entry["deep"]["targets"])
        seed = self.term(decl["right"], scope)
        slot = self.bind(fn, decl, 10, scope, mutable=True)
        if guard:
            # Evaluate the initializer once. Test the alternatives in order
            # and take just the first matching assignment to this cursor.
            require(decl["next"] == guard["id"], "expected a guard on the initial cursor")
            alternatives = []
            seen = set()
            while guard:
                token = self.record(guard)
                branch = get(guard["right"])
                self.record(branch)
                require(guard["id"] not in seen and guard["kind"] == 27 and token["text"] == "if"
                        and (not seen or guard["next"] == -1) and get(guard["left"])["type_id"] == 1
                        and guard["type_id"] == branch["type_id"] == 0 and branch["kind"] == 11 and branch["first"] >= 0
                        and guard["first"] == guard["coerced_type"] == guard["captures"] == -1
                        and branch["left"] == branch["right"] == branch["third"] == branch["next"] == -1,
                        "expected a guard on the initial cursor")
                seen.add(guard["id"])
                condition = self.term(guard["left"], scope)
                assignment = get(branch["first"])
                changed, value = self.local_assign(assignment, scope)
                require(changed == slot and assignment["integer"] == 36
                        and assignment["first"] == assignment["third"] == assignment["next"] == -1,
                        "expected one assignment to the initial cursor")
                alternatives.append((condition, value))
                guard = get(guard["third"]) if guard["third"] >= 0 else None
            choice = f"G.Name{{{slot}n}}"
            for condition, value in reversed(alternatives):
                choice = f"G.If{{{condition}, {value}, {choice}}}"
            seed = f"G.Let{{{slot}n, {seed}, {choice}}}"
        test = self.term(loop["left"], scope)
        require(len(entry["deep"]["targets"]) == calls, "recursive call outside the tests of a walk")
        body = list(chain(self.nodes, block["first"]))
        lets = [n for n in body if n["kind"] == 10]
        guards = body[len(lets):-1]
        require(body and guards and body[:len(lets)] == lets and body[-1]["kind"] == 36,
                "expected locals, returning guards and the next cursor")
        inner, wrappers = scope.copy(), []
        for item in lets:
            require(not item["flags"] & (1 | (1 << 23)) and item["captures"] == -1, "expected an immutable walk binding")
            if item["type_id"] in TYPES:
                require(get(item["right"])["type_id"] == item["type_id"], "implicit let cast")
                value = self.term(item["right"], inner)
                local = self.bind(fn, item, 10, inner)
            else:
                local, value = self.bind_row(fn, item, inner)
            wrappers.append(f"G.Let{{{local}n, {value}, ")
        require(len(entry["deep"]["targets"]) == calls, "recursive call outside the tests of a walk")
        found, tests = None, []
        for guard in guards:
            self.record(guard)
            branch = get(guard["right"])
            self.record(branch)
            require(guard["kind"] == 27 and guard["type_id"] == 0 and guard["third"] == -1
                    and guard["coerced_type"] == guard["captures"] == -1 and get(guard["left"])["type_id"] == 1
                    and branch["kind"] == 11 and branch["next"] == -1 and branch["first"] >= 0,
                    "expected a returning guard in a walk")
            # The answer cannot depend on the locals of the visit.
            answer = f"G.Block{{{self.returned(fn, get(branch['first']), results, scope)}}}"
            require(found in (None, answer), "expected the same answer from every guard")
            require(len(entry["deep"]["targets"]) == calls + sum(len(t[1]) for t in tests),
                    "recursive call in the answer of a walk")
            found = answer
            before = len(entry["deep"]["targets"])
            term = self.term(guard["left"], inner)
            tests.append((term, entry["deep"]["targets"][before:]))
        stop = tests[-1][0]
        for term, _ in reversed(tests[:-1]):
            stop = f"G.If{{{term}, G.Boolean{{True{{}}}}, {stop}}}"
        _, table = self.row_index(self.cursor_index(body, decl["symbol"]), inner)
        updated, step = self.local_assign(body[-1], inner)
        require(updated == slot and body[-1]["integer"] == 36, "expected the next cursor")
        require(len(entry["deep"]["targets"]) == calls + sum(len(t[1]) for t in tests),
                "recursive call outside the tests of a walk")
        for wrapper in reversed(wrappers):
            stop, step = f"{wrapper}{stop}}}", f"{wrapper}{step}}}"
        root, field = self.walk_table(entry, table)
        finish = self.nested_return(fn, rest, results, scope)
        return (f"G.Let{{{slot}n, {seed}, G.Walk{{{root}n, {field}n, {slot}n, "
                f"{test}, {stop}, {found}, {step}, {finish}}}}}")

    def walk_guards(self, fn, guards, results, scope):
        """Consecutive returning guards, tested in order before the next link."""
        stop, found = "G.Boolean{False{}}", None
        for guard in reversed(guards):
            self.record(guard)
            block = row(self.nodes, guard["right"])
            self.record(block)
            require(guard["kind"] == 27 and guard["type_id"] == 0 and guard["third"] == -1
                    and guard["coerced_type"] == guard["captures"] == -1
                    and row(self.nodes, guard["left"])["type_id"] == 1
                    and block["kind"] == 11 and block["next"] == -1 and block["first"] >= 0,
                    "expected an early return from a table walk")
            answer = f"G.Block{{{self.returned(fn, row(self.nodes, block['first']), results, scope)}}}"
            require(found in (None, answer), "expected the same answer from every guard")
            found = answer
        # Each test appears once. A guard can make a recursive call.
        for guard in reversed(guards):
            test = self.term(guard["left"], scope)
            stop = test if guard is guards[-1] else f"G.If{{{test}, G.Boolean{{True{{}}}}, {stop}}}"
        return stop, found

    def search_fields(self, fn, statements, loop, results, scope):
        """A search recurses at a type row or while testing a field row."""
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        plan = entry["descent"]
        local, last = statements[0], statements[-1]
        owner = entry["slots"][0]
        require(plan["loop"] == loop["id"] and loop["next"] == last["id"]
                and self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and get(loop["left"])["type_id"] == 1 and local["symbol"] in self.local_rows,
                "expected terminal recursive row search")
        types, borrowed = self.local_rows[local["symbol"]]
        first = get(get(local["right"])["left"]) if borrowed else get(local["right"])
        key = get(first["right"])
        observed = entry["projected"]["observed"]
        keys = [field["ordinal"] for field in observed if field.get("table") is types]
        require(len(keys) == 1 and key["kind"] == 17 and key["symbol"] == get(get(fn["first"])["next"])["symbol"],
                "expected initial row indexed by the recursive key")
        block = get(loop["right"])
        self.record(block)
        body = list(chain(self.nodes, block["first"]))
        require(block["kind"] == 11 and [item["kind"] for item in body] == [10, 27, 36]
                and len(plan["targets"]) == 1, "expected one child query before the row search")
        name = get(body[2]["left"])
        require(name["kind"] == 17 and name["symbol"] in scope, "missing search cursor")
        binding = self.bindings[name["symbol"]]
        decl = get(binding["node"])
        slot = binding["slot"]
        require(binding["owner"] == fn["id"] and decl["kind"] == 10
                and decl["type_id"] in (4, 5), "expected a local signed cursor")
        test = self.term(loop["left"], scope)
        plan["row"] = body[0]["symbol"]
        table, stop, found, step = self.row_walk(fn, decl, body, results, scope, slot)
        del plan["row"]
        root, field = self.walk_table(entry, table)
        require(root == owner and len(plan["targets"]) == 2, "expected one child query at the cursor")
        plan.update(keys=keys[0], links=field, cursor=slot)
        finish = self.returned(fn, last, results, scope)
        return (f"G.Walk{{{root}n, {field}n, {slot}n, {test}, {stop}, {found}, {step}, {finish}}}")

    def row_walk(self, fn, decl, body, results, scope, slot):
        """One checked row borrow, an early return and a guarded cursor update."""
        get = lambda i: row(self.nodes, i)
        item, guard, branch = body
        inner = scope.copy()
        local, source = self.bind_row(fn, item, inner)
        table, borrowed = self.local_rows[item["symbol"]]
        index = get(get(item["right"])["left"]) if borrowed else get(item["right"])
        key = get(index["right"])
        require(key["kind"] == 17 and key["symbol"] == decl["symbol"], "expected row at the cursor")
        direct = branch["kind"] == 36 and "descent" in self.functions[fn["id"]]
        for g in ((guard,) if direct else (guard, branch)):
            self.record(g)
            require(g["kind"] == 27 and g["type_id"] == 0 and g["coerced_type"] == g["captures"] == -1
                    and get(g["left"])["type_id"] == 1, "expected a row guard")
        require(guard["third"] == -1 and (direct or branch["third"] >= 0),
                "expected one early exit and a link or return")

        def action(i):
            block = get(i)
            self.record(block)
            require(block["kind"] == 11 and block["first"] >= 0 and get(block["first"])["next"] == -1,
                    "expected one action in a row branch")
            return get(block["first"])

        hit = self.term(guard["left"], inner)
        found = self.returned(fn, action(guard["right"]), results, inner)
        follow = None if direct else self.term(branch["left"], inner)
        update = branch if direct else action(branch["right"])
        updated, step = self.local_assign(update, inner)
        member = get(update["right"])
        base = get(member["left"])
        ref = get(base["left"]) if borrowed else base
        require(updated == slot and update["integer"] == 36 and member["kind"] == 21
                and ref["kind"] == 17 and ref["symbol"] == item["symbol"],
                "expected the next cursor from the borrowed row")
        # Walk evaluates the stop test before the result or the next link.
        # Each read of the immutable row uses the same checked index.
        def read(term):
            return f"G.Let{{{local}n, {source}, {term}}}"

        if direct:
            return table, read(hit), read("G.Block{" + found + "}"), read(step)
        other = self.returned(fn, action(branch["third"]), results, inner)
        stop = read(f"G.If{{{hit}, G.Boolean{{True{{}}}}, G.Not{{{follow}}}}}")
        answer = read(f"G.If{{{hit}, G.Block{{{found}}}, G.Block{{{other}}}}}")
        return table, stop, answer, read(step)

    def jump(self, n, loop):
        keyword = "break" if n["kind"] == 34 else "continue"
        require(self.record(n)["text"] == keyword and n["symbol"] == loop["id"]
                and n["type_id"] == 0 and n["next"] == n["coerced_type"] == n["captures"] == -1
                and n["left"] == n["right"] == n["first"] == n["third"] == -1,
                "expected an unlabelled jump to the current loop")

    def walk_exit(self, fn, loop, actions, results, outer):
        """One exit path, with immutable locals and short-circuiting nested guards."""
        scope = outer.copy()
        get = lambda i: row(self.nodes, i)
        wrappers = []
        seen = set()
        while True:
            require(actions, "missing walk exit test")
            *lets, guard = actions
            for item in lets:
                require(item["kind"] == 10 and not item["flags"] & (1 | (1 << 23))
                        and item["captures"] == -1, "expected a single immutable walk binding")
                init = get(item["right"])
                ty = item["type_id"]
                if ty not in TYPES:
                    local, value = self.bind_row(fn, item, scope)
                else:
                    require(ty == init["type_id"] and not self.changes_receiver(fn, init),
                            "expected a read-only walk initializer without conversion")
                    value = self.term(item["right"], scope)
                    local = self.bind(fn, item, 10, scope)
                wrappers.append((f"G.Let{{{local}n, {value}, ", "}"))
            self.record(guard)
            require(guard["kind"] == 27 and guard["type_id"] == 0 and guard["third"] == -1
                    and guard["coerced_type"] == guard["captures"] == -1
                    and get(guard["left"])["type_id"] == 1 and guard["id"] not in seen,
                    "expected an early return from a table walk")
            seen.add(guard["id"])
            test = self.term(guard["left"], scope)
            branch = get(guard["right"])
            self.record(branch)
            require(branch["kind"] == 11, "expected a walk exit block")
            actions = list(chain(self.nodes, branch["first"]))
            if len(actions) == 1 and actions[0]["kind"] in (33, 34):
                # The locals belong to the test. The answer and the next
                # cursor use the original scope. Never re-evaluate a let.
                # A break has no answer of its own. The caller runs the
                # statements after the loop at the current cursor.
                if actions[0]["kind"] == 34:
                    self.jump(actions[0], loop)
                    found = None
                else:
                    found = "G.Block{" + self.returned(fn, actions[0], results, outer) + "}"
                for prefix, suffix in reversed(wrappers):
                    test = prefix + test + suffix
                return test, found
            wrappers.append((f"G.If{{{test}, ", ", G.Boolean{False{}}}"))

    def walk_finish(self, fn, rest, results, scope, after=None):
        """Leave the loop with its cursor in scope and run every later statement.
        A walk in a block that can fall off its end continues with `after`."""
        if after is not None and not rest:
            return after
        if len(rest) == 1 and after is None:
            return self.returned(fn, rest[0], results, scope)
        for item in rest if after is not None else rest[:-1]:
            if self.finish_write(fn, item):
                require(self.writes_after_walk(fn) and fn["id"] in self.revising,
                        "expected a write to the exclusive receiver after a table walk")
            elif item["kind"] == 27:
                branch = row(self.nodes, item["right"])
                require(item["third"] == item["coerced_type"] == item["captures"] == -1
                        and branch["next"] == -1 and branch["first"] >= 0,
                        "expected a returning guard after a table walk")
                answer = row(self.nodes, branch["first"])
                require(answer["kind"] == 33 and answer["next"] == -1,
                        "expected a single return in a guard after a table walk")
            else:
                require(item["kind"] == 10 and not item["flags"] & (1 | (1 << 23)),
                        "expected an immutable local after a table walk")
        inside = []
        result = self.statements(fn, rest, results, scope.copy(), inside, nested=True, after=after)
        for step in reversed(inside):
            result = f"{step} {result}}}"
        return result

    def branching_walk(self, fn, decl, loop, body, rest, results, outer, slot, seed, test, after=None):
        """Use ranked tail calls for a walk with several exits and scoped reads."""
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        require(fn["id"] not in self.revising and "descent" not in entry and "fold" not in entry,
                "expected a read-only walk")
        # Count the table actually read at the cursor. A later assignment
        # can get its value through another table or through a scoped name.
        first = get(body[0]["right"])
        index = get(first["left"]) if first["kind"] in (18, 21) else first
        require(index["kind"] == 22 and get(index["right"])["kind"] == 17
                and get(index["right"])["symbol"] == decl["symbol"], "expected row at the cursor")
        _, table = self.row_index(index, outer)
        source = (self.walk_slice(entry, get(index["left"])) if any(s["table"] is table for s in self.row_slices.values())
                  else self.walk_table(entry, table))
        finish = self.walk_finish(fn, rest, results, outer, after)
        # A walk or fold in this body would get its number of visits from this table.
        require(not re.search(r"G\.(Walk|Fold|ShortFold)\{", finish), "loop after a walk with several exits")
        visit = self.loop_visit(fn, loop, body, outer.copy(), results, finish, {slot})
        if type(source) is int:
            return f"G.Let{{{slot}n, {seed}, G.Across{{{source}n, G.If{{{test}, {visit}, {finish}}}}}}}"
        root, field = source
        return (f"G.Let{{{slot}n, {seed}, G.Ranked{{{root}n, {field}n, {field}n, "
                f"G.If{{{test}, {visit}, {finish}}}}}}}")

    def loop_visit(self, fn, loop, body, outer, results, finish, slots, *, free=False, again=None, answers=None):
        """One visit of a loop. Every path returns, leaves or starts another visit.

        A walk assigns its cursor on each continuing path, either last or
        before the statements that follow. A free loop can assign any of
        its locals. With `answers`, a return is recorded there and gives
        true, so the caller can run its remaining statements otherwise.
        """
        get = lambda i: row(self.nodes, i)
        seen = set()
        recur = again or "G.Recur{}"

        def branch(i, scope, rest, moved):
            block = get(i)
            self.record(block)
            require(block["kind"] == 11 and block["next"] == -1, "expected a walk branch")
            return sequence(list(chain(self.nodes, block["first"])), scope.copy(), rest, moved)

        def sequence(items, scope, rest, moved):
            if not items:
                if rest is not None:
                    return rest
                require(moved or free, "walk path does not update the cursor or exit")
                return recur
            n, *tail = items
            require(n["id"] not in seen, "repeated statement in a walk")
            seen.add(n["id"])
            if n["kind"] == 10 and n["flags"] & 1 and tail and tail[0]["kind"] == 28:
                require(answers is None and not free, "loop nested too deeply")
                walk, answer = self.inner_walk(fn, n, tail[0], results, scope)
                seen.add(tail[0]["id"])
                after = sequence(tail[1:], scope, rest, moved)
                hit = self.next_slot()
                self.bindings[-1 - n["id"]] = {"slot": hit, "type": "effect", "owner": fn["id"],
                                              "name": None, "node": n["id"]}
                return f"G.Let{{{hit}n, {walk}, G.If{{G.Name{{{hit}n}}, G.Block{{{answer}}}, {after}}}}}"
            if n["kind"] == 10:
                value = get(n["right"])
                require(n["type_id"] == value["type_id"] and n["captures"] == -1
                        and not n["flags"] & (1 | (1 << 23)), "expected one immutable walk binding")
                if n["type_id"] in TYPES:
                    init = self.term(n["right"], scope)
                    local = self.bind(fn, n, 10, scope)
                else:
                    local, init = self.bind_row(fn, n, scope)
                return f"G.Let{{{local}n, {init}, {sequence(tail, scope, rest, moved)}}}"
            if n["kind"] == 27:
                self.record(n)
                require(n["type_id"] == 0 and n["coerced_type"] == n["captures"] == -1
                        and get(n["left"])["type_id"] == 1, "expected a Boolean walk guard")
                cond = self.term(n["left"], scope)
                after = sequence(tail, scope.copy(), rest, moved) if tail else rest
                yes = branch(n["right"], scope, after, moved)
                no = (branch(n["third"], scope, after, moved) if n["third"] >= 0 else
                      sequence([], scope, after, moved))
                return f"G.If{{{cond}, {yes}, {no}}}"
            if n["kind"] == 33:
                if answers is None:
                    return self.returned(fn, n, results, scope)
                require(not tail, "expected a final return in a nested walk")
                answers.append(n)
                return "G.Boolean{True{}}"
            if n["kind"] == 34:
                self.jump(n, loop)
                return finish
            if n["kind"] == 35 and (moved or free):
                require(not tail, "statement after a continue")
                self.jump(n, loop)
                return recur
            # A change in the middle of a sequence only resumes the loop
            # if an explicit continue discards the remaining statements.
            last = (not tail and rest is None) or (len(tail) == 1 and tail[0]["kind"] == 35)
            require(n["kind"] == 36 and (free or not moved and (n["integer"] == 36 or n["integer"] == 27 and not last)),
                    "expected a terminal link update")
            updated, step = self.local_assign(n, scope)
            require(updated in slots, "expected an update of the current cursor")
            if free or not last:
                return f"G.Let{{{updated}n, {step}, {sequence(tail, scope, rest, True)}}}"
            if tail:
                self.jump(tail[0], loop)
            return f"G.Let{{{updated}n, {step}, {recur}}}"

        return sequence(body, outer, None, False)

    def inner_walk(self, fn, decl, loop, results, scope):
        """A walk inside another walk. A return answers for both.

        The inner walk only tells whether it reached its return. The answer
        cannot depend on its locals, because it is checked in the scope of
        the outer walk.
        """
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        block = get(loop["right"])
        self.record(block)
        require(decl["next"] == loop["id"] and self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and block["kind"] == 11 and get(loop["left"])["type_id"] == 1 and decl["type_id"] in (4, 5)
                and get(decl["right"])["type_id"] == decl["type_id"], "expected a nested walk with a signed cursor")
        inner = scope.copy()
        seed = self.term(decl["right"], inner)
        slot = self.bind(fn, decl, 10, inner, mutable=True)
        test = self.term(loop["left"], inner)
        body = list(chain(self.nodes, block["first"]))
        index = self.cursor_index(body, decl["symbol"])
        _, table = self.row_index(index, inner)
        sources = [[s, f["ordinal"]] for r, s in zip(projected_records(entry), entry["slots"])
                   for f in r["observed"] if f.get("table") is table]
        require(len(sources) == 1 and entry.setdefault("inner_walk", sources[0]) == sources[0],
                "expected one table for the nested cursor")
        (root, field), = sources
        answers = []
        visit = self.loop_visit(fn, loop, body, inner, results, "G.Boolean{False{}}", {slot}, answers=answers)
        require(len(answers) == 1, "expected one return in a nested walk")
        answer = self.returned(fn, answers[0], results, scope)
        return (f"G.Let{{{slot}n, {seed}, G.Ranked{{{root}n, {field}n, {field}n, "
                f"G.If{{{test}, {visit}, G.Boolean{{False{{}}}}}}}}}}", answer)

    def cursor_index(self, body, symbol):
        """The first row read at the cursor. Every row at the cursor is in the same table."""
        found, visited = [], set()
        pending = [n["id"] for n in reversed(body)]
        while pending:
            n = row(self.nodes, pending.pop())
            if n["id"] in visited:
                continue
            visited.add(n["id"])
            if n["kind"] == 22:
                key = row(self.nodes, n["right"])
                if key["kind"] == 17 and key["symbol"] == symbol:
                    found.append(n)
            children = [n[k] for k in ("left", "right", "third") if n[k] >= 0]
            if n["first"] >= 0:
                children += [c["id"] for c in chain(self.nodes, n["first"])]
            pending += reversed(children)
        require(found, "expected a row at the nested cursor")
        base = lambda n: self.row_base(n)
        require(all(base(n) == base(found[0]) for n in found), "expected one table at the nested cursor")
        return found[0]

    def row_base(self, index):
        """The declared field that holds the indexed table."""
        base = row(self.nodes, index["left"])
        while base["kind"] == 18:
            base = row(self.nodes, base["left"])
        return base["kind"], base["symbol"], base["aux"], base["integer"]

    def repeats(self, loop):
        """The trips of a loop over constants from zero whose body only
        assigns to names, or 0. Such a loop is captured trip by trip."""
        if loop["next"] == -1:
            return 0
        source, block = row(self.nodes, loop["left"]), row(self.nodes, loop["right"])
        if source["kind"] != 46 or block["kind"] != 11 or block["first"] == -1:
            return 0
        start, end = row(self.nodes, source["left"]), row(self.nodes, source["right"])
        if not (start["kind"] == end["kind"] == 12 and start["integer"] == 0 and 1 <= end["integer"] <= 16
                and all(n["kind"] == 36 and row(self.nodes, n["left"])["kind"] == 17
                        for n in chain(self.nodes, block["first"]))):
            return 0
        return end["integer"]

    def repeated(self, fn, loop, scope, prefixes):
        name, source, block = (row(self.nodes, loop[key]) for key in ("first", "left", "right"))
        require(self.record(loop)["text"] == "for" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1, "expected a counted loop")
        self.record(source)
        self.record(block)
        require(name["type_id"] == source["type_id"] == 5 and name["next"] == name["left"] == name["right"] == -1
                and source["integer"] == 17 and source["token"] == loop["token"]
                and source["first"] == source["next"] == source["third"] == source["coerced_type"]
                == source["captures"] == source["symbol"] == -1, "expected a half-open i64 range")
        for i, side in enumerate(("left", "right")):
            bound = row(self.nodes, source[side])
            require(bound["type_id"] == 5 and self.term(bound["id"], scope) == f"G.Integer{{{(0, self.repeats(loop))[i]}n}}",
                    "expected constant i64 range bounds")
        inside = set(scope)
        slot = self.bind(fn, name, 48, inside)
        # Every trip binds the counter again, below the updated locals.
        for i in range(self.repeats(loop)):
            prefixes.append(f"G.Let{{{slot}n, G.Integer{{{i}n}},")
            for n in chain(self.nodes, block["first"]):
                self.record(n)
                target, value = self.local_assign(n, inside)
                prefixes.append(f"G.Let{{{target}n, {value},")

    def float_array(self, ty):
        """A local array type with one floating-point element."""
        t = row(self.types, ty)
        return (t["kind"] == 5 and t["element"] in (10, 11) and t["count"] == 1
                and t["array_kind"] == t["storage"] == t["flags"] == 0 and t["size"] == TYPES[t["element"]][3] // 8)

    def bind_float_array(self, fn, n, scope):
        """Bind the only element under the name of the array. Only bytes_of can read it."""
        init = row(self.nodes, n["right"])
        element = row(self.types, n["type_id"])["element"]
        self.check_type(element)
        require(self.record(init)["text"] == "[" and init["kind"] == 24 and init["type_id"] == n["type_id"]
                and all(init[key] == -1 for key in ("left", "right", "third", "symbol", "coerced_type", "captures")),
                "expected an array literal")
        value, = chain(self.nodes, init["first"])
        require(value["type_id"] == element and value["coerced_type"] == -1, "expected one floating-point element")
        tree = self.term(value["id"], scope)
        slot = self.bind(fn, n, 10, scope, reference={"name": TYPES[element][0] + "[1]"})
        return slot, tree

    def rounds(self, fn, decls, loop, rest, results, outer):
        """A loop over integers. It has a fixed number of rounds and changes only the given locals."""
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        block = get(loop["right"])
        self.record(block)
        require(len(results) == 1 and fn["id"] not in self.revising and "descent" not in entry
                and "fold" not in entry and "nest" not in entry and rest and loop["next"] == rest[0]["id"]
                and loop["type_id"] == 0 and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and block["kind"] == 11, "expected a read-only loop over integers")
        scope = outer.copy()
        body = list(chain(self.nodes, block["first"]))
        # A halving search of any i64 range takes at most 64 rounds and a
        # final test. A larger count would exhaust the rounds and fault.
        limit = entry["rounds"] = 65
        self.arithmetic = True
        if loop["kind"] == 29:
            require(not decls and self.record(loop)["text"] == "for", "expected a range of integers")
            name, source = get(loop["first"]), get(loop["left"])
            self.record(source)
            require(name["type_id"] == source["type_id"] == 5 and name["next"] == name["left"] == name["right"] == -1
                    and source["kind"] == 46 and source["integer"] == 17 and source["token"] == loop["token"]
                    and source["first"] == source["next"] == source["third"] == source["coerced_type"]
                    == source["captures"] == source["symbol"] == -1, "expected a half-open i64 range")
            start, end = get(source["left"]), get(source["right"])
            require(start["type_id"] == end["type_id"] == 5, "expected i64 range bounds")
            seeds = [self.term(start["id"], scope), self.term(end["id"], scope)]
            slot = self.bind(fn, name, 48, scope)
            stop = self.next_slot()
            self.bindings[-1 - loop["id"]] = {"slot": stop, "type": "effect", "owner": fn["id"],
                                             "name": None, "node": loop["id"]}
            slots = [slot, stop]
            test = f"G.Binary{{S.SignedLt{{}}, G.Name{{{slot}n}}, G.Name{{{stop}n}}}}"
            again = (f"G.Let{{{slot}n, G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{slot}n}}, G.Integer{{1n}}}}, "
                     "G.Recur{}}")
            changed = set()
        else:
            require(decls and self.record(loop)["text"] == "while" and loop["kind"] == 28
                    and get(loop["left"])["type_id"] == 1, "expected a loop over integers")
            slots, seeds = [], []
            for decl in decls:
                require(decl["type_id"] == get(decl["right"])["type_id"] == 5 and not decl["flags"] & (1 << 23),
                        "expected i64 locals in a loop over integers")
                seeds.append(self.term(decl["right"], scope))
                slots.append(self.bind(fn, decl, 10, scope, mutable=True))
            test = self.term(loop["left"], scope)
            again, changed = None, set(slots)
        finish = self.walk_finish(fn, rest, results, outer.copy())
        visit = self.loop_visit(fn, loop, body, scope, results, finish, changed, free=True, again=again)
        tree = f"G.Rounds{{{limit}n, G.If{{{test}, {visit}, {finish}}}}}"
        for slot, seed in reversed(list(zip(slots, seeds))):
            tree = f"G.Let{{{slot}n, {seed}, {tree}}}"
        return tree

    def walk(self, fn, decl, loop, rest, results, scope, after=None):
        """One mutable cursor, an optional early return and a table link."""
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        block = get(loop["right"])
        self.record(block)
        require(len(results) == 1 and loop["next"] == (rest[0]["id"] if rest else -1)
                and self.record(loop)["text"] == "while" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and block["kind"] == 11 and get(loop["left"])["type_id"] == 1
                and decl["type_id"] in (4, 5),
                "expected a terminal table walk with a signed cursor")
        # A narrow cursor stays narrow at the loop guard. Row subscripts
        # and a wider return independently sign-extend it when required.
        seed_type = get(decl["right"])["type_id"]
        require(seed_type == decl["type_id"] or (seed_type, decl["type_id"]) == (4, 5),
                "incompatible initial cursor width")
        seed = self.term(decl["right"], scope)
        if seed_type != decl["type_id"]:
            label = get(decl["left"])
            self.record(label)
            require(label["kind"] == 38 and label["type_id"] == 5,
                    "widened cursor requires a declared i64 type")
            seed = f"G.Widen32{{{seed}}}"
        slot = self.bind(fn, decl, 10, scope, mutable=True)
        test = self.term(loop["left"], scope)
        body = list(chain(self.nodes, block["first"]))
        if len(body) == 3 and body[0]["kind"] == 36 and body[0]["integer"] == 27:
            require(len(rest) == 1 and after is None, "expected a final return after a reverse scan")
            return self.reverse_scan(fn, decl, body, rest[0], results, scope, slot, seed, test)
        # The cursor can move right after the load, before the tests that
        # use the loaded row. A guard can also contain another walk.
        if (len(body) > 2 and body[0]["kind"] == 10
                and (body[1]["kind"] == 36 or any(n["kind"] == 27 and any(
                    c["kind"] == 28 for c in chain(self.nodes, get(n["right"])["first"])) for n in body)
                     or any(n["kind"] == 28 for n in body))):
            return self.branching_walk(fn, decl, loop, body, rest, results, scope, slot, seed, test, after)
        # A first cursor load followed by several tests (or an alternate
        # exit) needs a continuation that stays inside the binding scope.
        if body and body[0]["kind"] == 10:
            guard = next((a for a in body if a["kind"] != 10), None)
            if guard and guard["kind"] == 27 and guard["next"] >= 0:
                change = get(guard["next"])
                child = get(get(guard["right"])["first"])
                if ((change["kind"] != 36 and change["third"] < 0)
                        or guard["third"] >= 0 or child["kind"] == 34
                        or (child["kind"] == 27 and child["third"] >= 0)
                        or (change["kind"] == 36 and body[0]["type_id"] not in TYPES)):
                    return self.branching_walk(fn, decl, loop, body, rest, results, scope, slot, seed, test, after)
        if len(body) == 3 and body[0]["kind"] == 10 and body[0]["type_id"] not in TYPES:
            table, stop, found, step = self.row_walk(fn, decl, body, results, scope, slot)
            root, field = self.walk_table(entry, table)
            finish = self.walk_finish(fn, rest, results, scope, after)
            return (f"G.Let{{{slot}n, {seed}, G.Walk{{{root}n, {field}n, {slot}n, "
                    f"{test}, {stop}, {found}, {step}, {finish}}}}}")
        require(body, "expected a table link")
        if (len(body) == 2 and body[0]["kind"] == 27 and body[0]["left"] >= 0
                and self.changes_receiver(fn, get(body[0]["left"]))):
            require(len(rest) == 1, "expected a final return after a receiver walk")
            return self.receiver_walk(fn, decl, body, rest[0], results, scope, slot, seed, test)
        stop, found = "G.Boolean{False{}}", "G.Abort{}"
        if len(body) > 1:
            several = len(body) > 2 and all(n["kind"] == 27 for n in body[:-1])
            stop, found = (self.walk_guards(fn, body[:-1], results, scope) if several else
                           self.walk_exit(fn, loop, body[:-1], results, scope))
        change = body[-1]
        if change["kind"] == 36 and change["integer"] in (27, 35):
            # A post-decrement reads the current element before moving
            # to its predecessor. Keep the final 0 -> -1 transition.
            require(len(body) == 2 and body[0]["kind"] == 27 and decl["type_id"] == 5
                    and (self.record(change)["text"], self.record(change)["kind"]) in (("-=", 27), ("--", 35))
                    and self.record(change)["kind"] == change["integer"]
                    and change["type_id"] == 0 and change["first"] == change["third"] == -1
                    and change["symbol"] == change["aux"] == change["captures"] == change["coerced_type"] == -1
                    and get(change["left"])["symbol"] == decl["symbol"]
                    and self.term(change["left"], scope) == f"G.Name{{{slot}n}}"
                    and test == f"G.Binary{{S.SignedGe{{}}, G.Name{{{slot}n}}, G.Integer{{0n}}}}",
                    "expected an i64 cursor with a nonnegative test and one decrement")
            if change["integer"] == 27:
                amount = get(change["right"])
                require(amount["type_id"] == 5 and self.term(amount["id"], scope) == "G.Integer{1n}",
                        "expected subtraction of exactly one")
            else:
                require(change["right"] == -1, "unexpected operand on decrement")
            guard = get(body[0]["left"])
            require(guard["kind"] == 19, "expected a comparison on the current element")
            index = get(guard["left"])
            if index["kind"] == 45:
                index = get(index["left"])
            scalar = index["kind"] != 21
            if not scalar:
                index = get(index["left"])
            _, table = self.row_index(index, scope, scalar=scalar)
            step = f"G.Compute{{S.Minus{{}}, False{{}}, G.Name{{{slot}n}}, G.Integer{{1n}}}}"
            self.arithmetic = True
        else:
            updated, step = self.local_assign(change, scope)
            rhs = get(change["right"])
            require(updated == slot and change["integer"] == 36 and rhs["kind"] == 21,
                    "expected the next cursor from a table column")
            index = get(rhs["left"])
            _, table = self.row_index(index, scope)
        key = get(index["right"])
        require(index["kind"] == 22 and key["kind"] == 17 and key["symbol"] == decl["symbol"],
                "expected a load indexed by the cursor")
        root, field = self.walk_table(entry, table)
        finish = self.walk_finish(fn, rest, results, scope, after)
        if found is None:
            found = finish
            entry["search"] = True
        return (f"G.Let{{{slot}n, {seed}, G.Walk{{{root}n, {field}n, {slot}n, "
                f"{test}, {stop}, {found}, {step}, {finish}}}}}")

    def receiver_walk(self, fn, decl, body, last, results, outer, slot, seed, test):
        """A walk whose exit test can revise the receiver before each step.

        Its state is (cursor, receiver). The test, the exit and the step all
        start from the same state. The latter two name the query's result and
        continue with the receiver it returned. Every copy of the query has
        the same value, so a visit observes one update. An exit on the last
        permitted visit needs no additional step.
        """
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        owner = entry["slots"][0]
        guard, change = body
        self.record(guard)
        require(fn["id"] in self.revising and "descent" not in entry and "fold" not in entry
                and guard["type_id"] == 0 and guard["third"] == guard["captures"] == guard["coerced_type"] == -1
                and get(guard["left"])["type_id"] == 1, "expected one query and an early return")
        branch = get(guard["right"])
        self.record(branch)
        actions = list(chain(self.nodes, branch["first"]))
        require(branch["kind"] == 11 and branch["next"] == -1 and len(actions) == 1 and actions[0]["kind"] == 33,
                "expected a direct return from the walk")
        query = self.query(fn, get(guard["left"]), outer)
        found = self.returned(fn, actions[0], results, outer)
        updated, step = self.local_assign(change, outer)
        link = get(change["right"])
        require(updated == slot and change["integer"] == 36 and link["kind"] == 21,
                "expected the next cursor from a table column")
        index = get(link["left"])
        _, table = self.row_index(index, outer)
        key = get(index["right"])
        if key["kind"] == 21:
            # cursor -> row -> link -> cursor, through two tables of the
            # same receiver. Bound the walk by the table of links. Each
            # one determines the cursor of the following visit.
            index = get(key["left"])
            _, source = self.row_index(index, outer)
            require(source is not table, "expected a link through a second table")
            key = get(index["right"])
        require(index["kind"] == 22 and key["kind"] == 17 and key["symbol"] == decl["symbol"],
                "expected a load indexed by the cursor")
        root, field = self.walk_table(entry, table)
        require(root == owner and not table.get("revise"), "expected immutable links on the receiver")
        finish = self.returned(fn, last, results, outer)
        slots = []
        for n in (change, guard):
            require(-1 - n["id"] not in self.bindings, "shared stateful walk")
            slots.append(self.next_slot())
            self.bindings[-1 - n["id"]] = {"slot": slots[-1], "type": "effect", "owner": fn["id"],
                                             "name": None, "node": n["id"]}
        state, answer = slots
        pair = f"G.Name{{{state}n}}"

        def bind(tree):
            return (f"G.Let{{{slot}n, G.First{{{pair}}}, "
                    f"G.Let{{{owner}n, G.Second{{{pair}}}, {tree}}}}}")

        def after(tree):
            return bind(f"G.Let{{{answer}n, G.Share{{{query}}}, "
                        f"G.Let{{{owner}n, G.Second{{G.Name{{{answer}n}}}}, {tree}}}}}")

        entry["receiver_walk"] = {"loop": decl["next"], "cursor": slot, "state": state, "answer": answer}
        step = after(f"G.Pair{{{step}, G.Name{{{owner}n}}}}")
        return (f"G.Let{{{state}n, G.Pair{{{seed}, G.Name{{{owner}n}}}}, G.Walk{{{root}n, {field}n, {state}n, "
                f"{bind(test)}, {bind(f'G.First{{{query}}}')}, {after(found)}, {step}, {bind(finish)}}}}}")

    def scan_exit(self, fn, guard, results, scope):
        """One pure guard followed by a single terminal return."""
        get = lambda i: row(self.nodes, i)
        self.record(guard)
        require(guard["kind"] == 27 and guard["type_id"] == 0
                and guard["third"] == guard["next"] == guard["coerced_type"] == guard["captures"] == -1
                and get(guard["left"])["type_id"] == 1, "expected a terminal search guard")
        branch = get(guard["right"])
        self.record(branch)
        require(branch["kind"] == 11, "expected search return block")
        stop = self.term(guard["left"], scope)
        found = self.returned(fn, get(branch["first"]), results, scope)
        return stop, "G.Block{" + found + "}"

    def scan_binding(self, fn, local, scope, symbol):
        """The guard and return both see the row loaded at this cursor."""
        get = lambda i: row(self.nodes, i)
        require(local["kind"] == 10 and local["first"] == local["third"] == local["captures"] == -1,
                "expected one immutable scan binding")
        slot, source = self.bind_row(fn, local, scope)
        table, borrow = self.local_rows[local["symbol"]]
        init = get(local["right"])
        index = get(init["left"]) if borrow else init
        key = get(index["right"])
        require(key["kind"] == 17 and key["symbol"] == symbol, "expected row at the scan index")
        return table, f"G.Let{{{slot}n, {source}, "

    def forward_scan(self, fn, loop, last, results, scope):
        get = lambda i: row(self.nodes, i)
        source, block = get(loop["left"]), get(loop["right"])
        self.record(block)
        names = list(chain(self.nodes, loop["first"]))
        actions = list(chain(self.nodes, block["first"]))
        require(self.record(loop)["text"] == "for" and loop["type_id"] == 0
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and len(results) == len(names) == 1 and block["kind"] == 11 and actions
                and fn["id"] not in self.revising, "expected a read-only table traversal")
        name, = names
        require(name["first"] == name["left"] == name["right"] == name["third"] == name["captures"] == -1,
                "invalid traversal binding")
        inner = scope.copy()
        wrapper = ""
        if source["kind"] == 46:
            # The checked range points at 'for'. The syntax pass checks
            # the intervening '..' and both endpoint expressions.
            self.record(source)
            require(name["type_id"] == source["type_id"] == get(source["left"])["type_id"]
                    == get(source["right"])["type_id"] == 5 and source["integer"] == 17
                    and not source["flags"] & 1024 and source["token"] == loop["token"] and source["first"] == source["third"] == -1
                    and source["next"] == source["symbol"] == source["coerced_type"] == source["captures"] == -1
                    and get(source["left"])["kind"] in (12, 17)
                    and get(source["right"])["kind"] in (19, 20, 21) and len(actions) in (1, 2),
                    "expected an i64 range with an invariant bound")
            seed = self.term(source["left"], scope)
            end = self.term(source["right"], scope)
            slot = self.bind(fn, name, 48, inner)
            bound = get(source["right"])
            if bound["kind"] == 19:
                # The base is a pre-loop local, distinct from the cursor.
                base, count = get(bound["left"]), get(bound["right"])
                require(base["kind"] == get(source["left"])["kind"] == 17
                        and base["symbol"] == get(source["left"])["symbol"]
                        and base["symbol"] != name["symbol"] and bound["integer"] == 21
                        and count["kind"] == 12 and count["type_id"] == 5
                        and end == f"G.Compute{{S.Plus{{}}, False{{}}, {seed}, G.Integer{{{count['integer']}n}}}}",
                        "expected an invariant start plus a fixed width")
            if bound["kind"] == 20:
                arg = get(bound["first"])
                entry = self.functions[fn["id"]]
                require(seed == "G.Integer{0n}" and len(actions) == 1 and arg["kind"] == 17
                        and arg["symbol"] in scope, "expected a slice length and zero start")
                src = self.bindings[arg["symbol"]]["slot"]
                require(end == f"G.Length{{G.Name{{{src}n}}}}" and src in entry["slots"]
                        and entry.setdefault("span", src) == src, "expected a direct slice parameter")
                walk_parameter(entry)
                stop, found = self.scan_exit(fn, actions[0], results, inner)
                finish = self.returned(fn, last, results, scope)
                entry["traversal"] = True
                self.memory = self.arithmetic = True
                return f"G.Span{{{src}n, {slot}n, {stop}, {found}, {finish}}}"
            test = f"G.Binary{{S.SignedLt{{}}, G.Name{{{slot}n}}, {end}}}"
            if len(actions) == 2:
                table, wrapper = self.scan_binding(fn, actions[0], inner, name["symbol"])
            else:
                condition = get(actions[0]["left"])
                access = get(condition["left"])
                index = get(access["left"])
                _, table = self.row_index(index, inner)
                key = get(index["right"])
                require(condition["kind"] == 19 and access["kind"] == 21 and key["kind"] == 17
                        and key["symbol"] == name["symbol"], "expected indexed column in search guard")
        else:
            tab, table = self.member(source, scope, indexed=True)
            typ = row(self.types, table["row"])
            require(len(actions) == 1 and name["type_id"] == typ["id"] and typ["kind"] == 8,
                    "expected a single record item")
            label = self.record(get(typ["declaration"]))["text"]
            slot = self.next_slot()
            self.bindings[-1-loop["id"]] = {"slot": slot, "type": "i64", "owner": fn["id"],
                                             "name": None, "node": loop["id"]}
            item = self.bind(fn, name, 48, inner, {"name": label})
            self.local_rows[name["symbol"]] = (table, False)
            seed = "G.Integer{0n}"
            test = f"G.Binary{{S.Lt{{}}, G.Name{{{slot}n}}, G.Length{{{tab}}}}}"
            wrapper = f"G.Let{{{item}n, G.Index{{{tab}, G.Name{{{slot}n}}}}, "
        stop, found = self.scan_exit(fn, actions[-1], results, inner)
        if wrapper:
            # The record is immutable. Both clauses use the same checked
            # read, and a failed read faults before any branch is taken.
            stop, found = wrapper + stop + "}", wrapper + found + "}"
        root, field = self.walk_table(self.functions[fn["id"]], table)
        finish = self.returned(fn, last, results, scope)
        step = f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{slot}n}}, G.Integer{{1n}}}}"
        self.memory = self.arithmetic = True
        return (f"G.Let{{{slot}n, {seed}, G.Walk{{{root}n, {field}n, {slot}n, "
                f"{test}, {stop}, {found}, {step}, {finish}}}}}")

    def folded_scan(self, fn, decl, loop, last, results, scope):
        """A range over the rows of one table that updates one i64 local."""
        get = lambda i: row(self.nodes, i)
        source, block = get(loop["left"]), get(loop["right"])
        self.record(block)
        names = list(chain(self.nodes, loop["first"]))
        actions = list(chain(self.nodes, block["first"]))
        self.record(source)
        require(self.record(loop)["text"] == "for" and loop["type_id"] == 0 and loop["next"] == last["id"]
                and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and results == [5] and len(names) == 1 and block["kind"] == 11 and len(actions) >= 2
                and fn["id"] not in self.revising and decl["type_id"] == 5
                and decl["first"] == decl["third"] == decl["captures"] == -1
                and block["next"] == block["coerced_type"] == block["captures"] == -1
                and get(decl["right"])["type_id"] == 5, "expected one i64 accumulator over a table range")
        name, = names
        require(name["first"] == name["left"] == name["right"] == name["third"] == name["captures"] == -1
                and name["type_id"] == source["type_id"] == get(source["left"])["type_id"]
                == get(source["right"])["type_id"] == 5 and source["integer"] == 17
                and not source["flags"] & 1024 and source["token"] == loop["token"] and source["first"] == source["third"] == -1
                and source["next"] == source["symbol"] == source["coerced_type"] == source["captures"] == -1
                and get(source["left"])["kind"] == 12 and get(source["left"])["integer"] == 0
                and get(source["right"])["kind"] == 21, "expected a range from zero to a record field")
        initial = self.term(decl["right"], scope)
        seed = self.term(source["left"], scope)
        # The limit is read before the loop. The record is immutable here.
        end = self.term(source["right"], scope)
        best = self.bind(fn, decl, 10, scope, mutable=True)
        # One private slot pairs the index with the accumulator.
        state = self.next_slot()
        self.bindings[-1-loop["id"]] = {"slot": state, "type": "effect", "owner": fn["id"],
                                         "name": None, "node": loop["id"]}
        inner = scope.copy()
        index = self.bind(fn, name, 48, inner)
        opened = (f"G.Let{{{index}n, G.First{{G.Name{{{state}n}}}}, "
                  f"G.Let{{{best}n, G.Second{{G.Name{{{state}n}}}}, ")
        table, wrapper = self.scan_binding(fn, actions[0], inner, name["symbol"])
        root, field = self.walk_table(self.functions[fn["id"]], table)
        update = self.fold_step(fn, actions[1:], inner, decl["symbol"])
        test = f"G.Binary{{S.SignedLt{{}}, G.First{{G.Name{{{state}n}}}}, {end}}}"
        following = f"G.Compute{{S.Plus{{}}, False{{}}, G.Name{{{index}n}}, G.Integer{{1n}}}}"
        step = f"{opened}{wrapper}G.Pair{{{following}, {update}}}}}}}}}"
        finish = self.returned(fn, last, results, scope)
        self.memory = self.arithmetic = True
        return (f"G.Let{{{state}n, G.Pair{{{seed}, {initial}}}, G.Walk{{{root}n, {field}n, {state}n, {test}, "
                f"G.Boolean{{False{{}}}}, G.Abort{{}}, {step}, "
                f"G.Let{{{best}n, G.Second{{G.Name{{{state}n}}}}, {finish}}}}}}}")

    def fold_step(self, fn, actions, scope, target):
        """The accumulator after a block of local values and nested guards."""
        get = lambda i: row(self.nodes, i)
        scope = scope.copy()
        *locals_, last = actions
        prefix = ""
        for n in locals_:
            require(n["kind"] == 10 and n["type_id"] in TYPES and not n["flags"] & (1 | 1 << 23)
                    and n["first"] == n["third"] == n["captures"] == -1
                    and get(n["right"])["type_id"] == n["type_id"], "expected an immutable scalar in a fold")
            value = self.term(n["right"], scope)
            slot = self.bind(fn, n, 10, scope)
            prefix += f"G.Let{{{slot}n, {value}, "
        old = f"G.Name{{{self.bindings[target]['slot']}n}}"
        if last["kind"] == 36:
            slot, value = self.local_assign(last, scope)
            require(last["integer"] == 36 and slot == self.bindings[target]["slot"],
                    "expected an assignment to the loop accumulator")
        else:
            self.record(last)
            require(last["kind"] == 27 and last["type_id"] == 0 and get(last["left"])["type_id"] == 1
                    and last["third"] == last["coerced_type"] == last["captures"] == -1,
                    "expected a guarded accumulator update")
            branch = get(last["right"])
            self.record(branch)
            require(branch["kind"] == 11 and branch["first"] >= 0
                    and branch["next"] == branch["coerced_type"] == branch["captures"] == -1, "expected a block after the fold guard")
            guard = self.term(last["left"], scope)
            inside = self.fold_step(fn, list(chain(self.nodes, branch["first"])), scope, target)
            value = f"G.If{{{guard}, {inside}, {old}}}"
        return prefix + value + "}" * len(locals_)

    def reverse_scan(self, fn, decl, body, last, results, scope, slot, seed, test):
        change, local, guard = body
        entry = self.functions[fn["id"]]
        get = lambda i: row(self.nodes, i)
        require(decl["type_id"] == 5 and change["integer"] == self.record(change)["kind"] == 27
                and change["type_id"] == 0 and change["third"] == change["captures"] == change["coerced_type"] == -1
                and fn["id"] not in self.revising and get(change["left"])["symbol"] == decl["symbol"]
                and self.term(change["left"], scope) == f"G.Name{{{slot}n}}"
                and get(change["right"])["type_id"] == 5 and self.term(change["right"], scope) == "G.Integer{1n}"
                and test == f"G.Binary{{S.SignedGt{{}}, G.Name{{{slot}n}}, G.Integer{{0n}}}}",
                "expected a positive cursor and one decrement before the read")
        inner = scope.copy()
        table, wrapper = self.scan_binding(fn, local, inner, decl["symbol"])
        root, field = self.walk_table(entry, table)
        require(seed == f"G.Length{{G.Member{{{root}n, {field}n}}}}", "expected a reverse scan from table length")
        step = f"G.Compute{{S.Minus{{}}, False{{}}, G.Name{{{slot}n}}, G.Integer{{1n}}}}"
        self.arithmetic = True
        before = f"G.Let{{{slot}n, {step}, " + wrapper
        stop, found = self.scan_exit(fn, guard, results, inner)
        stop, found = before + stop + "}}", before + found + "}}"
        finish = self.returned(fn, last, results, scope)
        return (f"G.Let{{{slot}n, {seed}, G.Walk{{{root}n, {field}n, {slot}n, "
                f"{test}, {stop}, {found}, {step}, {finish}}}}}")

    def traverse(self, fn, loop, last, results, scope, accumulator=None):
        source = row(self.nodes, loop["left"])
        block = row(self.nodes, loop["right"])
        self.record(block)
        require(loop["type_id"] == 0 and loop["third"] == loop["coerced_type"] == loop["captures"] == -1
                and source["kind"] == 17 and source["symbol"] in scope and block["kind"] == 11
                and len(results) == 1, "expected a traversal of one slice")
        entry = self.functions[fn["id"]]
        self.term(source["id"], scope)
        src = self.bindings[source["symbol"]]["slot"]
        require(src in entry["slots"] and source["type_id"] in
                (12, entry.get("slice_id"), entry.get("frozen_slice_id")), "expected a byte slice parameter")
        names = list(chain(self.nodes, loop["first"]))
        require([v["type_id"] for v in names] in ([6], [6, 5]), "expected byte and optional i64 index")
        inner = scope.copy()
        slots = [self.bind(fn, v, 48, inner) for v in names]
        item = slots[0]
        # An omitted index is private to the loop. Its slot cannot be
        # named by the source body and is outside all live bindings.
        if len(slots) == 2:
            index = slots[1]
        else:
            index = self.next_slot()
            self.bindings[-1-loop["id"]] = {"slot": index, "name": None, "owner": fn["id"],
                                             "type": "i64", "node": loop["id"]}
        action = row(self.nodes, block["first"])
        token = self.record(action)
        require(action["type_id"] == 0 and action["next"] == action["third"] == -1,
                "expected a single loop action")
        if accumulator is None:
            require(action["kind"] == 27 and row(self.nodes, action["left"])["type_id"] == 1,
                    "expected a guarded loop return")
            then = row(self.nodes, action["right"])
            self.record(then)
            require(then["kind"] == 11, "expected a block after the loop guard")
            cond = self.term(action["left"], inner)
            early = self.returned(fn, row(self.nodes, then["first"]), results, inner)
            carry = item
            update = "G.Integer{0n}"
        else:
            lhs = row(self.nodes, action["left"])
            rhs = row(self.nodes, action["right"])
            require(action["kind"] == 36 and action["symbol"] == -1 and token["text"] == "="
                    and action["integer"] == token["kind"] == 36 and lhs["kind"] == 17
                    and lhs["symbol"] == accumulator["symbol"]
                    and lhs["type_id"] == rhs["type_id"] == accumulator["type_id"],
                    "expected an assignment to the loop accumulator")
            self.term(lhs["id"], inner)
            carry = self.bindings[lhs["symbol"]]["slot"]
            update = self.term(rhs["id"], inner)
        finish = self.returned(fn, last, results, scope)
        self.memory = True
        entry["traversal"] = True
        next(iter(self.functions.values()))["traversal"] = True
        body = f"G.Pair{{{update}, G.Endpoint{{G.Integer{{1n}}, G.Name{{{index}n}}}}}}"
        if accumulator is None:
            body = f"G.If{{{cond}, G.Block{{{early}}}, {body}}}"
        return f"G.Each{{{src}n, {item}n, {index}n, {carry}n, {body}, {finish}}}"

    def cell_name(self, i, scope):
        """A use of the i64& parameter itself, never of a copied value."""
        n = row(self.nodes, i)
        if n["kind"] != 17 or n["symbol"] not in scope:
            return None
        binding = self.bindings[n["symbol"]]
        owner = self.functions.get(binding["owner"], {})
        if cell_slot(owner) != binding["slot"] or "word_cell" not in owner:
            return None
        require(binding["type"] == "i64&" and n["type_id"] == owner["word_cell"][1]
                and n["coerced_type"] == n["captures"] == -1, "invalid i64 cursor name")
        self.record(n)
        return binding["slot"]

    def cell_call(self, caller, call):
        """Check whether a direct call updates the caller's i64 cursor."""
        if "word_cell" not in caller or call["kind"] != 20:
            return False
        symbol = row(self.symbols, call["symbol"])
        if not symbol["flags"] & 1:
            return False
        params = chain(self.nodes, row(self.nodes, symbol["node"])["first"])
        return any(p["type_id"] == caller["word_cell"][1] for p in params)

    def lent_local(self, fn, call, scope):
        """The mutable i64 local whose address a direct call receives, if any.

        The callee must hold the call's only reference, so the local has no
        other access until the result and its final value come back.
        """
        if "word_cell" in self.functions[fn["id"]] or call["kind"] != 20 or call["first"] == -1:
            return None
        cells = [a for a in chain(self.nodes, call["first"])
                 if row(self.types, a["type_id"])["kind"] == 7]
        if len(cells) != 1 or cells[0]["kind"] != 18:
            return None
        arg, ty = cells[0], row(self.types, cells[0]["type_id"])
        name = row(self.nodes, arg["left"])
        if arg["integer"] != 49 or ty["element"] != 5 or name["kind"] != 17 or name["symbol"] not in scope:
            return None
        binding = self.bindings[name["symbol"]]
        decl = row(self.nodes, binding["node"])
        require(ty["flags"] == ty["storage"] == 0 and ty["size"] == 4 and name["type_id"] == decl["type_id"] == 5
                and decl["kind"] == 10 and decl["flags"] & 1 and binding["owner"] == fn["id"]
                and binding["type"] == "i64"
                and arg["symbol"] == -1 and all(n["coerced_type"] == n["captures"] == -1 for n in (arg, name)),
                "expected an exclusive borrow of a mutable i64 local")
        self.record(arg)
        self.record(name)
        return binding["slot"]

    def cell_update(self, action, scope, slot):
        token = self.record(action)
        rhs = row(self.nodes, action["right"])
        op = {("=", 36): "", ("+=", 26): "Plus", ("-=", 27): "Minus"}.get((token["text"], action["integer"]))
        require(op is not None and action["integer"] == token["kind"] and action["type_id"] == 0
                and action["symbol"] == action["coerced_type"] == action["captures"] == -1
                and rhs["type_id"] == 5, "unsupported cursor assignment")
        previous, value = f"G.Name{{{slot}n}}", self.term(rhs["id"], scope)
        if op:
            self.arithmetic = True
            value = f"G.Compute{{S.{op}{{}}, False{{}}, {previous}, {value}}}"
        return slot, previous, value

    def forward_span(self, target, args, scope):
        """Bound a callee's trips by the caller's slice.

        A subslice is never longer than its base. The bound only limits how
        long execution may run, and running out of trips is a fault.
        For a text that a record holds, the statement counts the trips of the
        source instead, see `G.trips`.
        """
        if "cursor_span" not in target:
            return
        require(len(args) == len(target["slots"]), "missing slice argument")
        arg = args[target["slots"].index(target["span"])]
        if arg["kind"] == 23:
            arg = row(self.nodes, arg["left"])
        if arg["kind"] == 21:
            # A text that a borrowed record holds bounds the trips as well.
            _, table = self.member(arg, scope, indexed=True)
            require("cursor_loop" not in target and packed_bytes(table), "expected the bytes of a borrowed record")
            self.walk_table(self.functions[self.active[-1]], table)
            return
        require(arg["kind"] == 17 and arg["type_id"] == 12 and arg["symbol"] in scope, "expected a direct byte slice")
        binding = self.bindings[arg["symbol"]]
        entry = self.functions[binding["owner"]]
        require(binding["slot"] in entry["slots"] and entry.setdefault("span", binding["slot"]) == binding["slot"],
                "conflicting slice traversal bounds")
        walk_parameter(entry)
        entry["traversal"] = entry["cursor_span"] = True

    def cursor_bound(self, fn, test, scope):
        """The slice parameter in the leading cursor < bytes.len test."""
        while test["kind"] == 19 and test["integer"] == 52:
            test = row(self.nodes, test["left"])
        require(test["kind"] == 19 and test["integer"] == 39 and self.record(test)["text"] == "<",
                "expected a leading bound on the cursor")
        entry = self.functions[fn["id"]]
        length = row(self.nodes, test["right"])
        require(self.term(test["left"], scope) == f"G.Name{{{cell_slot(entry)}n}}" and length["kind"] == 20,
                "expected the shared cursor below a slice length")
        sources = [slot for slot, ty in zip(entry["slots"], entry["params"]) if ty == 12
                   and self.term(length["id"], scope) == f"G.Length{{G.Name{{{slot}n}}}}"]
        require(len(sources) == 1 and entry.setdefault("span", sources[0]) == sources[0],
                "expected a direct byte slice parameter")
        walk_parameter(entry)
        # Callers of this function inherit the same bound.
        entry["cursor_span"] = True
        return sources[0]

    def cursor_loop(self, fn, loop, after, results, scope):
        """A while loop that advances the shared cursor and other locals.

        The slice length only supplies the number of trips. The test, every
        statement and the exits remain ordinary expressions, evaluated in
        source order. Falling off the body reaches Recur with the updated
        locals in scope. Running out of trips faults.
        """
        body, guard = (row(self.nodes, loop[k]) for k in ("right", "left"))
        require(self.record(loop)["text"] == "while" and self.record(body)["text"] == "{" and body["kind"] == 11
                and loop["type_id"] == body["type_id"] == 0 and guard["type_id"] == 1 and body["next"] == -1
                and all(n["coerced_type"] == n["captures"] == -1 for n in (loop, body))
                and loop["first"] == loop["third"] == loop["symbol"] == -1 and loop["next"] == after[0]["id"],
                "expected a while loop over the shared cursor")
        source = self.cursor_bound(fn, guard, scope)
        test = self.term(guard["id"], scope)
        inner = scope.copy()
        steps = []
        for n in chain(self.nodes, body["first"]):
            self.record(n)
            if n["kind"] == 10:
                require(not n["flags"] & (1 | 1 << 23) and row(self.nodes, n["right"])["type_id"] == n["type_id"],
                        "expected an immutable loop local")
                value = self.term(n["right"], inner)
                steps.append(f"G.Let{{{self.bind(fn, n, 10, inner)}n, {value},")
            elif n["kind"] == 27:
                block = row(self.nodes, n["right"])
                self.record(block)
                require(n["third"] == -1 and n["type_id"] == 0 and block["kind"] == 11
                        and row(self.nodes, n["left"])["type_id"] == 1, "expected an early return in a cursor loop")
                early = self.nested_return(fn, list(chain(self.nodes, block["first"])), results, inner)
                steps.append(f"G.If{{{self.term(n['left'], inner)}, G.Block{{{early}}},")
            else:
                require(n["kind"] == 36, "unsupported statement in a cursor loop")
                slot, _, value = self.update(n, inner)
                steps.append(f"G.Let{{{slot}n, {value},")
        again = "G.Recur{}"
        for step in reversed(steps):
            again = f"{step}\n    {again}}}"
        finish = self.nested_return(fn, after, results, scope)
        self.functions[fn["id"]]["traversal"] = next(iter(self.functions.values()))["traversal"] = True
        self.memory = self.arithmetic = True
        return f"G.Across{{{source}n, G.If{{{test},\n    {again},\n    {finish}}}}}"

    def nested_return(self, fn, statements, results, scope):
        require(statements and statements[-1]["kind"] == 33, "expected a return")
        prefixes = []
        tree = self.statements(fn, statements, results, scope.copy(), prefixes, nested=True)
        for step in reversed(prefixes):
            tree = f"{step}\n    {tree}}}"
        return tree

    def update(self, action, scope, context=None):
        if (slot := self.cell_name(action["left"], scope)) is not None:
            return self.cell_update(action, scope, slot)
        if row(self.nodes, action["left"])["kind"] == 17:
            slot, new = self.local_assign(action, scope)
            return slot, f"G.Name{{{slot}n}}", new
        token = self.record(action)
        if context and token["text"] == "=" and "append_field" in self.functions[context[0]["id"]]:
            fn, prefixes = context
            entry = self.functions[fn["id"]]
            field = entry["append_field"]
            access = row(self.nodes, action["left"])
            rhs = row(self.nodes, action["right"])
            require(action["integer"] == token["kind"] == 36
                    and action["type_id"] == 0 and action["symbol"] == -1
                    and action["coerced_type"] == action["captures"] == -1
                    and access["kind"] == 21 and access["type_id"] == rhs["type_id"] in (4, 5)
                    and access["coerced_type"] == access["captures"] == -1,
                    "unsupported appended row assignment")
            index = row(self.nodes, access["left"])
            tab, table = self.row_index(index, scope)
            slot = entry["slots"][0]
            # A propagated mutation has exactly one borrowed record. Check
            # the observed layout by identity, not by its shape or name.
            observed = entry["projected"]["observed"]
            require(index["third"] == -1 and table.get("append") and
                    any(f["ordinal"] == field and f.get("table") is table for f in observed),
                    "write outside appended table")
            column = self.observe_column(access, table)
            key = self.row_key(index, scope)
            # Only a stable local index may cross a mutating RHS. In
            # particular, do not move a length read past a second push.
            stable = row(self.nodes, index["right"])["kind"] == 17
            value = self.term(rhs["id"], scope, forward=context if stable and prefixes is not None else None)
            change = f"G.Pair{{{key}, G.Pair{{G.Integer{{{column}n}}, {value}}}}}"
            updated = f"G.Update{{{slot}n, {field}n, G.Revise{{{tab}, {change}}}}}"
            return slot, f"G.Name{{{slot}n}}", updated
        require(token["text"] == "+=" and action["integer"] == token["kind"]
                and action["type_id"] == 0 and action["symbol"] == -1
                and row(self.nodes, action["right"])["type_id"] == 5,
                "unsupported field update")
        slot, field, projected = self.member(row(self.nodes, action["left"]), scope)
        require(not projected and field == 1, "expected cursor increment")
        amount = self.term(action["right"], scope)
        previous = f"G.Name{{{slot}n}}"
        return slot, previous, f"G.Advance{{{previous}, {amount}}}"

    def counting_loop(self, fn, decl, state, loop, ret, results, scope):
        """A terminal while loop with a counter and a shifting word."""
        get = lambda i: row(self.nodes, i)
        entry = self.functions[fn["id"]]
        require(results == [5] and not entry["reference"] and loop is not None
                and loop["next"] == ret["id"], "expected a final counting loop")
        start = get(decl["right"])
        # The loop budget limits even a nonterminating source to at most
        # ten increments in the interpreter. No accepted sum can overflow.
        require(start["kind"] == 12 and start["type_id"] == decl["type_id"] == 5
                and 0 <= start["integer"] <= 255 and state["type_id"] in (5, 9)
                and get(state["right"])["type_id"] == state["type_id"]
                and not (state["flags"] | decl["flags"]) & (1 << 23), "invalid counter or shifted word")
        init = self.term(start["id"], scope)
        a = self.bind(fn, decl, 10, scope, mutable=True)
        seed = self.term(state["right"], scope)
        b = self.bind(fn, state, 10, scope, mutable=True)
        body, guard = get(loop["right"]), get(loop["left"])
        self.record(body)
        require(self.record(loop)["text"] == "while" and loop["kind"] == 28 and body["kind"] == 11
                and loop["type_id"] == body["type_id"] == 0 and guard["type_id"] == 1
                and loop["third"] == -1 and loop["captures"] == loop["coerced_type"] == -1,
                "invalid counting loop")
        condition = self.term(guard["id"], scope)
        updates = list(chain(self.nodes, body["first"]))
        require(len(updates) == 2, "expected increment and shift")
        inc, shift = updates
        for op, action, local in (("++", inc, decl), (">>=", shift, state)):
            token = self.record(action)
            lhs = get(action["left"])
            self.record(lhs)
            require(action["kind"] == 36 and action["type_id"] == 0 and action["symbol"] == -1
                    and action["coerced_type"] == action["captures"] == -1
                    and token["text"] == op and action["integer"] == token["kind"]
                    and lhs["kind"] == 17 and lhs["symbol"] == local["symbol"]
                    and lhs["type_id"] == local["type_id"] and lhs["coerced_type"] == lhs["captures"] == -1,
                    "invalid counter update")
        count = get(shift["right"])
        require(inc["right"] == -1 and count["kind"] == 12 and count["type_id"] == 5
                and 0 <= count["integer"] < 64, "invalid count or shift amount")
        amount = self.term(count["id"], scope)
        answer = self.returned(fn, ret, results, scope)
        require(get(ret["first"])["kind"] == 17 and get(ret["first"])["symbol"] == decl["symbol"],
                "expected return of the counter")
        op = "SignedShr" if state["type_id"] == 5 else "Shr"
        new = f"G.Endpoint{{G.Integer{{1n}}, G.Name{{{a}n}}}}"
        remaining = f"G.{op}{{G.Name{{{b}n}}, {amount}}}"
        iteration = f"G.If{{{condition}, G.Pair{{{new}, {remaining}}}, {answer}}}"
        entry["counter_loop"] = 10
        rounds = f"G.Loop{{10n, {a}n, {b}n, {iteration}}}"
        return f"G.Let{{{a}n, {init}, G.Let{{{b}n, {seed}, {rounds}}}}}"

    def scan(self, fn, decl, loop, scope):
        """One counter with no other assignments, calls or body statements."""
        require(loop is not None, "missing loop after mutable counter")

        def part(n, kind, ty, spelling=None):
            token = self.record(n)
            require(n["kind"] == kind and n["type_id"] == ty
                    and n["coerced_type"] == n["captures"] == -1
                    and (spelling is None or token["text"] == spelling),
                    f"invalid scan at node {n['id']}")
            if kind in (19, 36):
                require(n["integer"] == token["kind"] and n["symbol"] == -1,
                        "expected primitive comparison or increment")
            return token["text"]

        get = lambda i: row(self.nodes, i)
        start = get(decl["right"])
        part(start, 12, 5)
        require(decl["type_id"] == 5 and start["integer"] == 0, "counter must start at zero")
        slot = self.bind(fn, decl, 10, scope, mutable=True)
        part(loop, 28, 0, "while")
        require(loop["third"] == -1, "unsupported loop clause")
        cond, body = get(loop["left"]), get(loop["right"])
        part(cond, 19, 1, "&&")
        part(body, 11, 0)
        inc = get(body["first"])
        part(inc, 36, 0, "++")
        require(inc["right"] == inc["next"] == -1, "expected just a counter increment")
        bound, test = get(cond["left"]), get(cond["right"])
        part(bound, 19, 1, "<")
        op = part(test, 19, 1)
        require(op in ("==", "!=", "<", ">", "<=", ">="), "unsupported byte test")
        length, read, byte = get(bound["right"]), get(test["left"]), get(test["right"])
        part(length, 20, 5)
        require(row(self.symbols, length["symbol"])["flags"] & 64, "expected builtin length")
        part(get(length["first"]), 17, 12)
        part(read, 22, 6, "[")
        require(read["third"] == read["symbol"] == -1, "unexpected scan access")
        part(get(read["left"]), 17, 12)
        part(byte, 12, 6)
        require(0 <= byte["integer"] <= 255, "invalid byte literal")
        for position in (bound["left"], read["right"], inc["left"]):
            use = get(position)
            part(use, 17, 5)
            require(use["symbol"] == decl["symbol"], "wrong counter in scan")
        limit = self.term(length["id"], scope)
        data = self.term(read["left"], scope)
        value = f"G.While{{{limit}, {data}, S.{OPS[op]}{{}}, {byte['integer']}n}}"
        self.memory = True
        return f"G.Let{{{slot}n, {value},"

    def unpack(self, fn, decl, scope):
        source = row(self.nodes, decl["right"])
        self.record(source)
        pair = row(self.types, source["type_id"])
        parts = list(chain(self.nodes, decl["first"]))
        require(source["kind"] == 20 and source["coerced_type"] == -1 and source["captures"] == -1
                and pair["kind"] == 13 and pair["count"] == 2 and len(parts) == 2
                and not decl["flags"] & 1 and parts[0]["symbol"] == decl["symbol"],
                "expected an immutable two-result call")
        types = [p["type_id"] for p in parts]
        require(types == [n["type_id"] for n in chain(self.nodes, pair["first"])],
                "tuple type mismatch")
        caller = self.functions[fn["id"]]
        effect = (caller["reference"] is not None and source["first"] != -1 and
                  row(self.nodes, source["first"])["type_id"] == caller["reference"]["id"]
                  or self.cell_call(caller, source))
        lent = None if effect else self.lent_local(fn, source, scope)
        value = self.call(source, scope, types, effect=effect or lent is not None, lent=lent)
        # A synthetic slot retains the call result, so projections never
        # duplicate the evaluation of either argument or callee.
        temp = self.next_slot()
        self.bindings[-1-decl["id"]] = {"slot": temp, "name": None, "owner": fn["id"],
                                       "type": "pair", "node": decl["id"]}
        a, b = [self.bind(fn, n, 48, scope) for n in parts]
        prefix = [f"G.Let{{{temp}n, {value},"]
        if effect or lent is not None:
            cell = lent if lent is not None else cell_slot(caller) if "word_cell" in caller else caller["slots"][0]
            prefix.extend([f"G.Let{{{cell}n, G.Second{{G.Name{{{temp}n}}}},",
                           f"G.Let{{{temp}n, G.First{{G.Name{{{temp}n}}}},"])
        return prefix + [f"G.Let{{{a}n, G.First{{G.Name{{{temp}n}}}},",
                         f"G.Let{{{b}n, G.Second{{G.Name{{{temp}n}}}},"]

    def const_row(self, ty):
        """The type of a read-only reference to a row."""
        typ = row(self.types, ty)
        require(typ["kind"] == 7 and typ["flags"] == 4 and typ["size"] == 4 and typ["storage"] == 0
                and typ["tail"] == typ["length_storage"] == -1
                and row(self.types, typ["element"])["kind"] == 8, "expected a read-only reference to a row")
        self.components[ty] = typ
        return ty

    def returned_row(self, fn, value, scope):
        """A query that returns a reference to one row. Nothing changes the table, so it is the row's value."""
        entry = self.row_results[fn["id"]]
        require(value["type_id"] == entry["type"] and value["coerced_type"] == value["captures"] == -1,
                "wrong return types")
        self.record(value)
        if value["kind"] == 20:
            tree = self.call(value, scope)
            table = self.row_results[row(self.symbols, value["symbol"])["node"]]["table"]
        else:
            index = row(self.nodes, value["left"])
            require(value["kind"] == 18 and value["integer"] == 49 and value["symbol"] == -1
                    and index["kind"] == 22 and index["token"] == value["token"]
                    and index["type_id"] == row(self.types, entry["type"])["element"],
                    "expected an implicit borrow of the indexed row")
            tab, table = self.row_index(index, scope)
            tree = f"G.Index{{{tab}, {self.row_key(index, scope)}}}"
        require(entry["table"] in (None, table) and (entry["table"] is None or entry["table"] is table),
                "expected rows of one table")
        entry["table"] = table
        return f"G.Return{{{tree}}}"

    def called_column(self, access, scope):
        """A field of the row that a call returns, or None."""
        deref = row(self.nodes, access["left"])
        call = row(self.nodes, deref["left"]) if deref["kind"] == 18 and deref["integer"] == 23 else deref
        if call is deref or call["kind"] != 20 or row(self.types, call["type_id"])["kind"] != 7:
            return None
        self.record(deref)
        self.record(call)
        require(call["coerced_type"] == call["captures"] == deref["coerced_type"] == deref["captures"] == access["coerced_type"] == access["captures"] == -1
                and deref["type_id"] == row(self.types, call["type_id"])["element"], "expected implicit dereference")
        tree = self.call(call, scope)
        table = self.row_results.get(row(self.symbols, call["symbol"])["node"], {}).get("table")
        require(table is not None, "expected a call that returns a row")
        slot = self.next_slot()
        self.bindings[-1 - call["id"]] = {"slot": slot, "type": "row", "owner": self.active[-1], "name": None, "node": call["id"]}
        ordinal = self.observe_column(access, table)
        return f"G.Let{{{slot}n, {tree}, {self.column_value(access['type_id'], f'G.Member{{{slot}n, {ordinal}n}}')}}}"

    def returned(self, fn, ret, results, scope):
        self.record(ret)
        require(ret["kind"] == 33 and ret["symbol"] == fn["symbol"] and ret["next"] == -1,
                "expected final local return")
        values = list(chain(self.nodes, ret["first"]))
        if fn["id"] in self.row_results:
            require(len(values) == 1, "wrong return types")
            return self.returned_row(fn, values[0], scope)
        actual = [v["type_id"] for v in values]
        # A u8 magnitude is unchanged when widened to i64. A tail call that
        # shares a cell returns its pair whole, so it cannot sign-extend.
        entry = self.functions[fn["id"]]
        if "report" in entry:
            return self.report_result(NO_REPORT, values, results, scope)
        widen = actual in ([3], [4]) and results == [5] and not entry["reference"] and "word_cell" not in entry
        view = (len(values) == 1 and (results == [12] or "slice_result" in entry)
                and (values[0]["kind"] == 14 or
                     (results == [12] and mutable_bytes(row(self.types, actual[0])))))
        # An i32 result can return a negated literal still typed i64.
        low = actual == [5] and results == [4] and values[0]["kind"] == 18
        require(actual == results or widen or low or view or (actual == [6] and results == [5]), "wrong return types")
        last = values[-1]
        if self.general and "built" in entry and last["kind"] == 22:
            tab, table = self.row_index(last, scope)
            slot = self.hidden_slot(fn, -1 - last["id"], last)
            fields = self.row_fields(entry["built"], table, slot)
            value = f"G.Index{{{tab}, {self.row_key(last, scope)}}}"
            return f"G.Let{{{slot}n, {value}, G.Return{{{fields}}}}}"
        if (entry["reference"] and last["kind"] == 20 and last["first"] >= 0
                and row(self.nodes, last["first"])["type_id"] == entry["reference"]["id"]
                or self.cell_call(entry, last)):
            self.record(last)
            require(last["coerced_type"] == -1 and last["captures"] == -1, "invalid effectful call")
            outcome = self.call(last, scope, effect=True)
            if len(values) == 1:
                return "G.Return{" + outcome + "}"
            first = self.term(values[0]["id"], scope)
            slot = self.next_slot()
            self.bindings[-1-ret["id"]] = {"slot": slot, "type": "effect", "owner": fn["id"],
                                            "name": None, "node": ret["id"]}
            name = f"G.Name{{{slot}n}}"
            pair = f"G.Pair{{{first}, G.First{{{name}}}}}"
            return f"G.Let{{{slot}n, {outcome}, G.Return{{G.Pair{{{pair}, G.Second{{{name}}}}}}}}}"
        if (results == actual and self.changes_receiver(fn, last)
                and (last["kind"] != 20 or self.framed(last) is not None
                     or self.query_argument(fn, last) is not None)):
            self.scalar_exits.add(fn["id"])
            return "G.Return{" + self.query(fn, last, scope) + "}"
        if (entry.get("projected") and results == actual and last["kind"] == 20
                and (results == [5] or (results == [1] and fn["id"] in self.revising))):
            result = self.term(last["id"], scope, forward=(fn, None), tail=True)
            target = self.functions.get(row(self.symbols, last["symbol"])["node"], {})
            if any(k in target for k in ("append_field", "revision", "rebuild")):
                return f"G.Return{{{result}}}"
            parts = [result]
        else:
            parts = [self.low_literal(v["id"]) if low else self.term(v["id"], scope) for v in values]
        result = parts[0] if len(parts) == 1 else f"G.Pair{{{parts[0]}, {parts[1]}}}"
        if widen:
            if actual == [3]:
                result = f"G.Widen16{{{result}}}"
            result = f"G.Widen32{{{result}}}"
        if "append_field" in entry:
            result = f"G.Pair{{{result}, G.Member{{{entry['slots'][0]}n, {entry['append_field']}n}}}}"
        else:
            self.scalar_exits.add(fn["id"])
        if "word_cell" in entry:
            result = f"G.Pair{{{result}, G.Name{{{cell_slot(entry)}n}}}}"
        elif entry["reference"] or fn["id"] in self.revising:
            result = f"G.Pair{{{result}, G.Name{{{entry['slots'][0]}n}}}}"
        return "G.Return{" + result + "}"

    def argument(self, a, pos, args, target, fn, scope, cell, answer, lent):
        """Translate a call argument that is not a borrowed record."""
        if pos == cell:
            slot = self.cell_name(a["id"], scope) if lent is None else lent
            require(slot is not None and (lent is None or a["kind"] == 18), "expected a reborrow of the i64 cursor")
            return f"G.Name{{{slot}n}}"
        if answer is not None and pos == len(args) - 1:
            return answer
        if a["kind"] == 23 and integer_slice(row(self.types, a["type_id"])):
            params = list(chain(self.nodes, fn["first"]))
            require(pos < len(params), "unexpected integer slice argument")
            return self.integer_view(a, scope, params[pos])
        writer = target.get("writer")
        compact = (a["kind"] == 12 and a["type_id"] == 5 and writer
                   and not writer.get("loop_bound") and self.wrapped_input(fn, pos))
        return self.term(a["id"], scope, compact=compact)

    def call(self, n, scope, results=None, effect=False, forward=None, emission=None, tail=False, recursive=None,
             paired=False, output=False, prior=None, answer=None, owner=None, lent=None, counting=False, caller=None):
        symbol = row(self.symbols, n["symbol"])
        args = list(chain(self.nodes, n["first"]))
        if symbol["flags"] & 64:
            require(n["type_id"] == 5 and symbol["node"] == -1
                    and row(self.tokens, symbol["name_token"])["text"] == "len"
                    and len(args) == 1, "unsupported builtin call")
            arg = args[0]
            writer = self.functions[next(iter(self.functions))].get("writer")
            if writer and arg["kind"] == 18 and arg["type_id"] == writer["element"]:
                slot = self.buffer_slot(arg, scope)
                return f"G.Length{{G.Name{{{slot}n}}}}"
            is_bytes = byte_view(row(self.types, arg["type_id"]))
            data = self.term(arg["id"], scope) if is_bytes else self.table(arg, scope)[0]
            return "G.Length{" + data + "}"
        ref = row(self.nodes, n["left"])
        self.record(ref)
        require(symbol["flags"] & 1 and ref["kind"] == 17 and ref["symbol"] == symbol["id"],
                "expected direct function symbol")
        fn = row(self.nodes, symbol["node"])
        require(fn["symbol"] == symbol["id"], "wrong call target")
        if fn["flags"] & 8:
            require(not (results or effect), "external call with multiple results or effects")
            return self.intrinsic(n, fn, args, scope)
        search = self.functions.get(fn["id"], {}).get("descent")
        if fn["id"] in self.active and search is not None:
            require(recursive is None and len(args) == 2 and args[1]["kind"] == 21
                    and args[1]["type_id"] in (4, 5), "expected a recursive row key")
            member = row(self.nodes, args[1]["left"])
            if member["kind"] == 18:
                member = row(self.nodes, member["left"])
            require(member["kind"] == 17 and member["symbol"] == search.get("row")
                    and member["symbol"] in self.local_rows and member["symbol"] in scope and self.bindings[member["symbol"]]["owner"] == fn["id"],
                    "expected a child key from the current row")
            recursive = fn
            search["targets"].append(n["id"])
        nest = self.functions.get(fn["id"], {}).get("nest")
        if fn["id"] in self.active and nest is not None:
            require(recursive is None and all(a["type_id"] in (4, 5) for a in args[1:]),
                    "expected a nested call with integer arguments")
            recursive = fn
            nest["calls"].append(n["id"])
        elif fn["id"] in self.active and paired and forward and forward[0]["id"] == fn["id"]:
            # The array query comes first, on the borrowed type. The field
            # query belongs to the row borrowed in the current iteration.
            entry = self.functions[fn["id"]]
            require(recursive is None and fn["id"] in self.revising and entry["results"] == [1]
                    and entry["params"][:2] == [entry["projected"]["id"], 5] and entry["params"][2:] in ([], [1])
                    and len(args) == len(entry["params"]) and args[1]["kind"] == 21,
                    "expected a cached recursive search")
            # A Boolean mode selects the cache bits. Each child keeps it.
            for arg, param in zip(args[2:], list(chain(self.nodes, fn["first"]))[2:]):
                require(arg["kind"] == 17 and arg["symbol"] == param["symbol"], "changed recursive search mode")
            plan = entry.setdefault("fold", {})
            base = row(self.nodes, args[1]["left"])
            name = row(self.nodes, base["left"]) if base["kind"] == 18 else base
            label = "target" if "row" in plan else "direct"
            require(label not in plan and base["kind"] == 18 and name["kind"] == 17
                    and name["symbol"] in self.live_rows and name["symbol"] in scope
                    and ("row" not in plan or name["symbol"] == plan["row"]),
                    "expected a child key from the borrowed row")
            plan[label] = n["id"]
            recursive = fn
        deep = self.functions.get(fn["id"], {}).get("deep")
        if fn["id"] in self.active and deep is not None:
            # The frame binds the arguments in order over the caller's own
            # slots. A new depth may only read the old one, never the row.
            params = list(chain(self.nodes, fn["first"]))
            if "last" in deep:
                require(recursive is None and len(args) == 3 and args[2]["kind"] == 19,
                        "expected a direct recursive call one level deeper")
                old, one = row(self.nodes, args[2]["left"]), row(self.nodes, args[2]["right"])
                require(row(self.tokens, args[2]["token"])["text"] == "+" and old["kind"] == 17
                        and old["symbol"] == params[2]["symbol"] and one["kind"] == 12 and one["integer"] == 1,
                        "expected a direct recursive call one level deeper")
            require(recursive is None, "ambiguous recursive call")
            recursive = fn
            if n["id"] not in deep["targets"]:
                deep["targets"].append(n["id"])
        if recursive is not None:
            depth = "depth" in self.functions[recursive["id"]].get("fold", {})
            count = len(self.functions[fn["id"]]["params"]) if paired or nest or deep is not None else 3 if depth else 2
            require(fn["id"] == recursive["id"] and fn["id"] in self.active and len(args) == count
                    and args[0]["kind"] == 17
                    and args[0]["symbol"] == row(self.nodes, (caller or fn)["first"])["symbol"],
                    "expected direct recursion on the original receiver")
            target = self.functions[fn["id"]]
        else:
            if self.steps and emission == "whole":
                given = self.given_field(fn, args)
                require(self.given.setdefault(fn["id"], given) == given, "calls that pass different tables of a record")
            target = (self.entered_helper(fn) if fn["id"] in self.active and "frame" in self.functions[self.active[-1]]
                      else self.function(fn, stream=output))
        require(bool(target.get("output") or "report" in target) == output, "unobserved or missing output trace")
        nested = target.get("emission") or {}
        require("counted" in nested if counting else bool(nested) == (emission in ("record", "whole", "text")),
                "nested record emission")
        require(bool(target["reference"] or "word_cell" in target or not target["results"] or publishes(target)) == effect,
                "call effect mismatch")
        revision = target.get("revision") if recursive is None else None
        if paired and recursive is None:
            require(revision is not None and target["results"] in ([1], [5]), "missing query effect")
        if revision is not None and (target["results"] or forward is not None):
            require(forward is not None and (forward[1] is not None or tail or paired), "receiver update outside a binding")
            caller, prefixes = forward
            owner = self.functions[caller["id"]]
            several = "stores" in owner
            queried = "record" in owner.get("emission", {})
            if several:
                self.edits.setdefault(owner["slots"][0], set()).add(revision)
            require(caller["id"] in self.revising and len(borrows(target)) == 1
                    and (several or queried or len(borrows(owner)) == 1)
                    and args and args[0]["kind"] == 17
                    and args[0]["symbol"] == row(self.nodes, caller["first"])["symbol"]
                    and (not tail or target["results"] == owner["results"])
                    and (several or owner.setdefault("revision", revision) == revision),
                    "expected an update to the same receiver")
        elif "rebuild" in target:
            # The caller hands on the record as the callee left it.
            require(forward is not None and (effect or forward[1] is not None or tail or paired),
                    "receiver update outside a binding")
            caller, prefixes = forward
            owner = self.functions[caller["id"]]
            require(caller["id"] in self.revising and len(borrows(target)) == len(borrows(owner)) == 1
                    and args and args[0]["kind"] == 17
                    and args[0]["symbol"] == row(self.nodes, caller["first"])["symbol"]
                    and owner.setdefault("rebuild", target["rebuild"]) == target["rebuild"],
                    "expected an update to the same receiver")
            revision = target["rebuild"]
        elif forward is not None and effect:
            raise ValueError("IR capture: expected a table update")
        if emission:
            root = owner
            require(args and root.get("emission") and (len(borrows(target)) == 1 or emission == "whole"),
                    "missing emission receiver")
            if emission == "code":
                require("writer" in target and not target["writer"].get("growth")
                        and (root["emission"].get("procedure") or not target["writer"].get("loop_bound")),
                        "expected a byte writer")
            elif emission == "text":
                # The callee gets the record with every byte written so far.
                receiver = list(chain(self.nodes, row(self.nodes, root["root"])["first"]))[root["emission"].get("record", 0)]
                require(prior is not None and args[0]["symbol"] == receiver["symbol"]
                        and set(nested) == {"allocates", "code", "sequence"}
                        and nested["code"] == root["emission"].get("code"), "expected a field writer of the same record")
            elif emission == "record":
                require(self.record_argument(n)["symbol"] == self.receives(root)
                        and {"code", "events", "writer"} <= nested.keys()
                        and (not nested["allocates"] or root["emission"].get("procedure")),
                        "expected an event and its instruction")
            elif emission == "whole":
                require((joined_records(root) or self.record_argument(n)["symbol"] == self.receives(root))
                        and ("code" in nested or "steps" in nested) and "writer" not in nested
                        and root["emission"].get("procedure"),
                        "expected a nested emission procedure")
            else:
                require(self.record_argument(n)["symbol"] == self.receives(root)
                        and "append_field" in target and target.get("append_count", 1) == 1
                        and bool(target.get("guarded_push")) == (emission == "events"),
                        "wrong append receiver or effect")
        elif "append_field" in target:
            require(forward is not None, "table mutation in a scalar expression")
            caller, prefixes = forward
            owner = self.functions[caller["id"]]
            field = target["append_field"]
            require(caller["id"] not in self.scalar_exits, "conditional table effect")
            require(owner.get("projected") and owner["results"] == [5] and args
                    and args[0]["symbol"] == row(self.nodes, caller["first"])["symbol"]
                    and len(borrows(owner)) == len(borrows(target)) == 1
                    and owner.setdefault("append_field", field) == field,
                    "append must reborrow the same table owner")
            root = caller["id"]
            self.append_counts[root] = self.append_counts.get(root, 0) + target.get("append_count", 1)
        require(lent is None or "word_cell" in target, "expected a callee that updates the local")
        self.forward_span(target, args, scope)
        self.list_callee(n, target, self.functions[self.active[-1]])
        # A text that a callee returns is known only after that callee was read.
        unread = any(self.returns_unread(a) for a in args)
        if not unread:
            self.bound_from_call(target, args, self.functions[self.active[-1]], scope)
        values = []
        cell = target["word_cell"][0] if "word_cell" in target else None
        borrowed = {} if cell is not None else borrowed_parameters(target)
        require(len(args) > max([*borrowed, -1 if cell is None else cell]), "missing reference argument")
        same = target.get("same", [None])[0]
        for pos, a in enumerate(args):
            if pos == same:
                # The callee reads and writes this table through its record.
                self.member(a, scope, indexed=True)
                values.append(None)
                continue
            if pos not in borrowed:
                values.append(self.argument(a, pos, args, target, fn, scope, cell, answer, lent))
                continue
            expected = borrowed[pos]
            if emission == "code":
                term, table = self.member(a, scope, indexed=True)
                require(table["row"] == 6 and a["type_id"] == expected["id"]
                        and not row(self.types, a["type_id"])["flags"], "expected exclusive byte field")
                record, _, shift = self.written_place(root, a)
                ordinal = shift + record["fields"].index(a["symbol"])
                require(root["emission"].setdefault("code", ordinal) == ordinal,
                        "different output fields in writer branches")
                values.append(term if prior is None else f"G.Name{{{prior}n}}")
                continue
            if a["kind"] == 18:
                # Only the callee's written record can come from inside a parent.
                require(effect and not results and target.get("projected") and pos == record_positions(target)[record_output(target)],
                        "expected an exclusive embedded record update")
                slot, ordinal, actual = self.embedded_record(a, scope)
                require(actual["id"] == expected["id"], "reference type mismatch")
                values.append(f"G.Member{{{slot}n, {ordinal}n}}")
                continue
            slot, actual = self.ref_name(a, scope)
            # The compiler copies the value into its frame first.
            require(not self.steps or not by_value(actual), "expected no record value handed on")
            if actual["id"] != expected["id"]:
                given, formal = (row(self.types, ref["id"]) for ref in (actual, expected))
                require("observed" in actual and "observed" in expected
                        and given["element"] == formal["element"] and given["flags"] == 0
                        and formal["flags"] == 4 and expected["observed"] is actual["observed"],
                        "reference type mismatch")
            # Move the bound across the checked reborrow. The caller can
            # bind this parameter at a different slot from the callee.
            for formal, column in target.get("walks", [target["walk"]] if "walk" in target else []):
                if formal == target["slots"][pos]:
                    owner = self.functions[self.bindings[a["symbol"]]["owner"]]
                    self.bound_walk(owner, [slot, column])
                    owner["traversal"] = True
            values.append(f"G.Name{{{slot}n}}" if emission != "text" else
                          f"G.Update{{{slot}n, {nested['code']}n, G.Name{{{prior}n}}}}")
        if unread:
            self.bound_from_call(target, args, self.functions[self.active[-1]], scope)
        require(len(args) == len(target["params"]) and
                all(a["type_id"] == ty or (a["type_id"] in (4, 6, 7, 8) and ty == 5) or
                    (ty == target.get("frozen_slice_id") and byte_view(row(self.types, a["type_id"])))
                    for pos, (a, ty) in enumerate(zip(args, target["params"])) if pos not in borrowed)
                and ([n["type_id"]] if results is None else results) == target["results"], "call signature mismatch")
        for i, t in enumerate(target["params"]):
            if t == 5 and args[i]["type_id"] == 4:
                values[i] = f"G.Widen32{{{values[i]}}}"
            elif t == 5 and args[i]["type_id"] in (6, 7, 8):
                values[i] = f"G.WidenUnsigned{{{TYPES[args[i]['type_id']][3]}n, 64n, {values[i]}}}"
        # The bounded loop profile binds a word to its 64-bit machine
        # pattern at every entry, including calls from another writer.
        if target.get("counter_loop") or target.get("writer", {}).get("loop_bound"):
            for i, t in enumerate(target["params"]):
                if t in (5, 9):
                    values[i] = f"G.Narrow{{64n, {values[i]}}}"
        # Float the range check on a pure offset argument outside the
        # corresponding call. The operands here can only be immutable
        # names and a literal, and all are checked by term() above.
        check = None
        if (target["params"] == [12, 5] and args[0]["kind"] == 17
                and args[1]["kind"] == 19 and args[1]["type_id"] == 5):
            at = args[1]
            if (row(self.tokens, at["token"])["text"] == "+"
                    and row(self.nodes, at["left"])["kind"] == 17
                    and row(self.nodes, at["right"])["kind"] == 12):
                binding = self.bindings[args[0]["symbol"]]
                owner = self.functions[binding["owner"]]
                if owner["params"][:1] == [12] and binding["slot"] == owner["slots"][0]:
                    values[1] = (f"G.Endpoint{{{self.term(at['left'], scope)}, "
                                 f"{self.term(at['right'], scope)}}}")
                    check = f"G.Binary{{S.Le{{}}, {values[1]}, G.Length{{{values[0]}}}}}"
        # A function that a rebuild called first has low slots as well, and a
        # recursive call binds its own. The parameters are bound in order, so no
        # later argument may read one. A recursive call keeps its record.
        for i, slot in enumerate(target["slots"]):
            read = {int(k) for v in values[i + 1:] if v is not None for k in re.findall(r"G\.(?:Name|Member)\{(\d+)n", v)}
            require(slot not in read or recursive is not None and i == 0, "an argument reads a slot that the call binds")
        frame = f"body{target['index']}()" if recursive is None else "G.Recur{}"
        frame = self.start_frame(self.active[-1], target, values, frame)
        for slot, value in reversed(list(zip(target["slots"], values))):
            if value is None:
                continue
            frame = f"G.Let{{{slot}n, {value}, {frame}}}"
        call = f"G.Call{{{target['index']}n, {frame}}}"
        if revision is not None and target["results"]:
            if tail or paired:
                return call
            # Save the pair once, then expose its new receiver before any
            # later column access. A fault cannot fall back to the old one.
            slot = self.next_slot()
            self.bindings[-1-n["id"]] = {"slot": slot, "type": "effect", "owner": caller["id"],
                                          "name": None, "node": n["id"]}
            prefixes.append(f"G.Let{{{slot}n, {call},")
            prefixes.append(f"G.Let{{{owner['slots'][0]}n, G.Second{{G.Name{{{slot}n}}}},")
            return f"G.First{{G.Name{{{slot}n}}}}"
        if "append_field" in target and not emission and prefixes is not None:
            # Evaluate the call once. Rebind the owner before evaluating any
            # following expression, including a write using the saved index.
            slot = self.next_slot()
            self.bindings[-1-n["id"]] = {"slot": slot, "type": "effect", "owner": caller["id"],
                                          "name": None, "node": n["id"]}
            key = owner["slots"][0]
            prefixes.append(f"G.Let{{{slot}n, {call},")
            prefixes.append(f"G.Let{{{key}n, G.Update{{{key}n, {field}n, G.Second{{G.Name{{{slot}n}}}}}},")
            return f"G.First{{G.Name{{{slot}n}}}}"
        return f"G.If{{{check}, {call}, G.Abort{{}}}}" if check else call

    def intrinsic(self, n, fn, args, scope):
        self.record(fn)
        symbol = row(self.symbols, fn["symbol"])
        signature = row(self.types, fn["type_id"])
        require(fn["kind"] == 3 and fn["flags"] & (8 | 128 | 256 | 65536 | (1 << 54)) == 264
                and fn["right"] == fn["third"] == fn["captures"] == -1 and symbol["owner"] == -1
                and symbol["type_id"] == fn["type_id"] and signature["kind"] == 10
                and signature["declaration"] == fn["id"] and signature["first"] == fn["first"]
                and len(args) == 1, "unsupported external call")
        link = row(self.tokens, fn["integer"])
        operations = {'"gs_f32_from_bits"': (8, 10, "From32"), '"gs_f64_from_bits"': (9, 11, "From64"),
                      '"gs_f32_to_bits"': (10, 8, "To32"), '"gs_f64_to_bits"': (11, 9, "To64"),
                      '"gs_ctz"': (9, 5, "Ctz64")}
        require(link["kind"] == 4 and link["text"] in operations, "unsupported external call")
        source, result, op = operations[link["text"]]
        self.check_type(source)
        self.check_type(result)
        param = row(self.nodes, fn["first"])
        ret = row(self.nodes, fn["left"])
        self.record(param)
        self.record(ret)
        require(param["kind"] == 4 and param["next"] == ret["next"] == -1
                and param["type_id"] == args[0]["type_id"] == source
                and signature["element"] == ret["type_id"] == n["type_id"] == result,
                "wrong intrinsic signature")
        self.intrinsics[fn["id"]] = link
        return f"G.{op}{{{self.term(args[0]['id'], scope)}}}"

    def gathered(self, n):
        """Count the low bits an unsigned value can use, or 0 if it is not
        a widened word with further words shifted directly above it."""
        ty = n["type_id"]
        if ty not in (8, 9) or not n["symbol"] == n["coerced_type"] == n["captures"] == -1:
            return 0
        if n["kind"] == 45:
            source = row(self.nodes, n["left"])["type_id"]
            return TYPES[source][3] if 6 <= source < ty and not n["flags"] & 512 else 0
        if n["kind"] != 19 or n["integer"] != 50 or n["aux"] != ty:
            return 0
        shifted = row(self.nodes, n["right"])
        if not (shifted["kind"] == 19 and shifted["integer"] == 43
                and shifted["type_id"] == shifted["aux"] == ty
                and shifted["symbol"] == shifted["coerced_type"] == shifted["captures"] == -1):
            return 0
        value, count = (row(self.nodes, shifted[k]) for k in ("left", "right"))
        low, high = self.gathered(row(self.nodes, n["left"])), self.gathered(value)
        if not (low and high and value["kind"] == 45 and count["kind"] == 12 and count["type_id"] == 5
                and count["coerced_type"] == -1 and count["integer"] == low
                and low + high <= TYPES[ty][3]):
            return 0
        for item, text in ((n, "|"), (shifted, "<<"), (value, "as")):
            require(self.record(item)["text"] == text, "expected bytes gathered with a shift and OR")
        self.record(count)
        return low + high

    def upper_first(self, n):
        """Tell whether an OR puts one widened u32 above another, with the
        upper one written first."""
        if not (n["kind"] == 19 and n["integer"] == 50 and n["type_id"] == n["aux"] == 9
                and n["symbol"] == n["coerced_type"] == n["captures"] == -1):
            return False
        shifted, low = (row(self.nodes, n[k]) for k in ("left", "right"))
        if not (shifted["kind"] == 19 and shifted["integer"] == 43 and shifted["type_id"] == shifted["aux"] == 9
                and shifted["symbol"] == shifted["coerced_type"] == shifted["captures"] == -1):
            return False
        high, count = (row(self.nodes, shifted[k]) for k in ("left", "right"))
        if not (all(cast["kind"] == 45 and self.gathered(cast) == 32 for cast in (high, low))
                and count["kind"] == 12 and count["type_id"] == 5
                and count["coerced_type"] == -1 and count["integer"] == 32):
            return False
        for item, text in ((n, "|"), (shifted, "<<"), (high, "as"), (low, "as")):
            require(self.record(item)["text"] == text, "expected two halves joined with a shift and OR")
        self.record(count)
        return True

    def join(self, n, scope):
        """Check the precise widening, shift and disjoint OR on two limbs."""
        ty = n["type_id"]
        require(ty in (7, 8, 9), "expected equal-width operands for i64 or u8 OR")
        width = TYPES[ty][3] // 2
        self.check_type(ty)
        half = {7: 6, 8: 7, 9: 8}[ty]
        self.check_type(half)
        a, b = (row(self.nodes, n[k]) for k in ("left", "right"))
        low_first = a["type_id"] == half
        low, shifted = (a, b) if low_first else (b, a)
        # The terms below read under the shift, so it cannot be a saved value.
        require(shifted["id"] not in self.lifted, "effect in a joined number")
        op = self.record(shifted)
        require(n["aux"] == ty and low["type_id"] == half
                and shifted["kind"] == 19 and op["text"] == "<<" and op["kind"] == shifted["integer"]
                and shifted["aux"] == ty and shifted["type_id"] == ty and shifted["symbol"] == -1,
                "expected a disjoint unsigned shift and OR")
        widened, count = (row(self.nodes, shifted[k]) for k in ("left", "right"))
        conversion = self.record(widened)
        self.record(count)
        require(widened["kind"] == 45 and conversion["text"] == "as" and not widened["flags"] & 512
                and widened["type_id"] == ty and row(self.nodes, widened["left"])["type_id"] == half
                and count["kind"] == 12 and count["type_id"] == 5 and count["integer"] == width
                and all(part["coerced_type"] == part["captures"] == -1 for part in (shifted, widened, count)),
                "expected a widening cast and half-width shift")
        operands = [low["id"], widened["left"]]
        first, second = [self.term(i, scope) for i in (operands if low_first else reversed(operands))]
        return f"G.Binary{{S.Join{{{width}n, {low_first}{{}}}}, {first}, {second}}}"

    def flag_mask(self, n):
        """Check the exact signed literal expression before its implicit u32 conversion."""
        shift = self.record(n)
        require(n["kind"] == 19 and n["type_id"] == n["aux"] == 5
                and shift["text"] == "<<" and shift["kind"] == n["integer"] == 43,
                "expected a built-in i64 flag shift")
        one, bit = (row(self.nodes, n[side]) for side in ("left", "right"))
        for item in (one, bit):
            token = self.record(item)
            require(item["kind"] == 12 and item["type_id"] == 5 and token["kind"] == 2
                    and all(item[k] == -1 for k in ("left", "right", "aux")),
                    "expected an i64 literal in the flag shift")
        require(all(item[k] == -1 for item in (n, one, bit)
                    for k in ("symbol", "coerced_type", "first", "third", "next", "captures"))
                and one["integer"] == 1 and 0 <= bit["integer"] < 32,
                "expected a shifted one representable as u32")
        return f"G.Power{{{bit['integer']}n}}"

    def integer_view(self, n, scope, param):
        ty = n["type_id"]
        require(self.record(n)["text"] == "[" and n["integer"] == 0 and n["aux"] == -1
                and all(n[key] == -1 for key in ("first", "right", "third", "symbol",
                                                 "coerced_type", "captures")),
                "expected an unbounded const integer slice")
        base = row(self.nodes, n["left"])
        require(base["kind"] == 21 and base["captures"] == -1, "expected an integer array field")
        value, table = self.table(base, scope)
        view = row(self.types, ty)
        require(table["mode"] == "inline" and table["row"] == view["element"]
                and param["kind"] == 4 and param["type_id"] == ty,
                "integer view does not match the embedded array or parameter")
        self.components[ty] = view
        # A callee which only tests .len never observes the contents.
        for index in self.projection.values():
            if index["kind"] == 22:
                src = row(self.nodes, index["left"])
                if src["kind"] == 17 and src["symbol"] == param["symbol"]:
                    table["columns"] = [{"name": "value", "type": table["row"], "offset": 0, "ordinal": 0}]
                    break
        return value

    def low_magnitude(self, i):
        """Validate a negated i32 literal that the checker leaves at i64."""
        neg = row(self.nodes, i)
        magnitude = row(self.nodes, neg["left"])
        token = self.record(neg)
        self.record(magnitude)
        require(neg["kind"] == 18 and neg["integer"] == token["kind"] == 22 and token["text"] == "-" and neg["type_id"] == 5
                and all(neg[key] == -1 for key in ("first", "right", "third", "aux"))
                and magnitude["kind"] == 12 and magnitude["type_id"] == 5
                and all(n["symbol"] == n["coerced_type"] == n["captures"] == -1 for n in (neg, magnitude))
                and 0 < magnitude["integer"] <= 1 << 31, "expected a negated i32 literal")
        return magnitude["integer"]

    def low_literal(self, i):
        return f"G.Literal32{{{payloads((1 << 32) - self.low_magnitude(i))}}}"

    def argument_uses(self, fn, symbol):
        """Calls reading a name directly, or None when anything else reads it."""
        uses, pending, seen = [], [fn["right"]], set()
        while pending:
            i = pending.pop()
            if i < 0 or i in seen:
                continue
            seen.add(i)
            n = row(self.nodes, i)
            pending.append(n["next"])
            links = [n["left"], n["right"], n["third"], n["first"]]
            if n["kind"] == 17 and n["symbol"] == symbol:
                return None
            if n["kind"] == 36 and n["integer"] == 36:
                target = row(self.nodes, n["left"])
                if target["kind"] == 17 and target["symbol"] == symbol:
                    links[0] = -1
            elif n["kind"] == 20:
                args = list(chain(self.nodes, n["first"]))
                direct = [pos for pos, a in enumerate(args) if a["kind"] == 17 and a["symbol"] == symbol]
                uses.extend((n, pos) for pos in direct)
                seen.update(args[pos]["id"] for pos in direct)
                links = [n["left"], *(a["id"] for a in args)]
            pending.extend(links)
        return uses

    def encoded_local(self, fn, decl):
        """A local passed only to integer encoders keeps its literal in bits.

        Each callee wraps the value itself or hands it on to one that does.
        Other operators have no meaning for the compact form.
        """
        uses = self.argument_uses(fn, decl["symbol"])
        if not uses:
            return False

        def callee(call):
            sym = row(self.symbols, call["symbol"])
            return None if sym["flags"] & 64 or sym["node"] < 0 else row(self.nodes, sym["node"])

        for call, pos in uses:
            target = callee(call)
            if target is None or target["kind"] != 3:
                return False
            if self.wrapped_input(target, pos):
                continue
            params = list(chain(self.nodes, target["first"]))
            inner = self.argument_uses(target, params[pos]["symbol"]) if pos < len(params) else None
            if not inner or not any((last := callee(step)) and last["kind"] == 3 and self.wrapped_input(last, at)
                                    for step, at in inner):
                return False
        return True

    def wrapped_input(self, fn, pos):
        """Keep a literal in bits when the leading binding wraps and reinterprets it."""
        head = row(self.nodes, fn["right"])["first"]
        if head < 0:
            return False
        binding = row(self.nodes, head)
        if binding["kind"] != 10 or binding["right"] < 0:
            return False
        value = row(self.nodes, binding["right"])
        for ty in (4, 8):
            if value["kind"] != 45 or value["type_id"] != ty or not value["flags"] & 512:
                return False
            value = row(self.nodes, value["left"])
        params = list(chain(self.nodes, fn["first"]))
        return value["kind"] == 17 and pos < len(params) and value["symbol"] == params[pos]["symbol"]

    def entry_parameter(self, value):
        binding = self.bindings.get(value["symbol"])
        return (value["kind"] == 17 and binding is not None and binding["owner"] == next(iter(self.functions))
                and row(self.nodes, binding["node"])["kind"] == 4)

    def promoted(self, i, target, scope):
        """Convert an operand to the wider type at which the checker compares or adds it."""
        n = row(self.nodes, i)
        ty = n["type_id"]
        if n["kind"] == 12 and ty in (2, 3):
            self.record(n)
            require(n["coerced_type"] == n["captures"] == -1 and 0 <= n["integer"] < 1 << (TYPES[ty][3] - 1),
                    "expected a nonnegative literal of the narrow type")
            return f"G.Integer{{{n['integer']}n}}"
        value = self.term(i, scope)
        if ty == target and ty not in (2, 3):
            return value
        if ty in (6, 7, 8):
            return f"G.WidenUnsigned{{{TYPES[ty][3]}n, {TYPES[target][3]}n, {value}}}"
        if ty in (2, 3):
            value = f"G.Widen{TYPES[ty][3]}{{{value}}}"
        return f"G.Widen32{{{value}}}" if target == 5 else value

    def word_destination(self, n, t, wraps):
        ty = n["type_id"]
        label = row(self.nodes, n["right"])
        token = self.record(label)
        require(n["symbol"] == n["first"] == n["third"] == n["aux"] == -1
                and t["kind"] == 84 and t["text"] == "as" and label["token"] == n["token"] + (2 if wraps else 1)
                and label["kind"] == 38 and label["type_id"] == ty
                and token["kind"] == {2: 91, 3: 92, 4: 93, 6: 95, 7: 96}[ty]
                and token["text"] == TYPES[ty][0]
                and all(label[key] == -1 for key in ("coerced_type", "captures", "symbol", "first", "left", "right", "third", "aux")),
                "expected an explicit i32 cast with a matching destination")
        if wraps:
            bang = row(self.tokens, n["token"] + 1)
            require(bang["kind"] == 47 and bang["text"] == "!", "expected ! in wrapping i32 cast")

    def integer_term(self, n, t, scope):
        """Integer operations at narrow widths, mixed operands and the casts between them.

        Checked operations fault on overflow. Wrapping casts explicitly
        take the low bits. Returns None for the forms handled elsewhere.
        """
        nodes, k, ty = self.nodes, n["kind"], n["type_id"]
        if k not in (18, 19, 45) or n["left"] < 0:
            return None
        a = row(nodes, n["left"])["type_id"]

        def term(i):
            return self.term(i, scope)

        if k == 18:
            if a != ty or (n["integer"], ty) not in ((22, 4), (48, 4), (48, 6), (48, 7)):
                return None
            require(n["integer"] == t["kind"] and t["text"] == ("-" if n["integer"] == 22 else "~")
                    and all(n[key] == -1 for key in ("symbol", "first", "right", "third", "aux")),
                    "expected a built-in integer negation or complement")
            if n["integer"] == 22:
                return f"G.Compute32{{S.Minus{{}}, G.Integer{{0n}}, {term(n['left'])}}}"
            width = TYPES[ty][3]
            return f"G.Binary{{S.BitXor{{{width}n}}, {term(n['left'])}, G.Literal32{{{payloads((1 << width) - 1)}}}}}"
        if k == 45:
            wraps = bool(n["flags"] & 512)
            if (a, ty) in ((4, 6), (4, 7), (4, 8), (8, 4)):
                # Source comparison checks the destination spelling and
                # the presence of ! against this cast's type and flag.
                require(n["captures"] == n["symbol"] == n["first"] == n["third"] == n["aux"] == -1
                        and n["right"] >= 0 and t["kind"] == 84 and t["text"] == "as",
                        "expected a built-in cast between i32 and an unsigned integer")
                if (a == 4 and ty in (6, 7)) or (a == 8 and not wraps):
                    # Check the destination node even when the source
                    # spelling and the cast's result type still agree.
                    self.word_destination(n, t, wraps)
                if ty in (4, 8):
                    prefix = "G.Reinterpret{32n, " if wraps else "G.CheckedSigned{31n, "
                    return prefix + term(n["left"]) + "}"
            if a == 5 and ty == 4 and wraps:
                # The requested destination determines which bits survive
                # before the result is converted to the expression type.
                self.word_destination(n, t, wraps)
                return f"G.Narrow{{32n, {term(n['left'])}}}"
            if a == 4 and ty in (2, 3):
                # Narrow casts consume words. A callee argument, local or
                # expression may carry a compact bit pattern instead.
                require(self.entry_parameter(row(nodes, n["left"])), "signed narrowing requires an i32 entry parameter")
                self.word_destination(n, t, wraps)
                width = TYPES[ty][3]
                if wraps:
                    return f"G.WrapI{width}{{G.Narrow{{{width}n, {term(n['left'])}}}}}"
                return f"G.CastInt{{{width - 1}n, {self.promoted(n['left'], 5, scope)}}}"
            form = {(4, 4, False): "{0}", (5, 5, False): "{0}",
                    (4, 9, True): "G.Widen32{{{0}}}",
                    (4, 9, False): "G.Widen32{{G.CheckedSigned{{31n, {0}}}}}",
                    (9, 4, False): "G.Narrow{{32n, G.CheckedSigned{{31n, {0}}}}}",
                    (6, 4, False): "G.WidenUnsigned{{8n, 32n, {0}}}",
                    (7, 4, False): "G.WidenUnsigned{{16n, 32n, {0}}}",
                    (2, 5, False): "G.Widen32{{G.Widen8{{{0}}}}}",
                    (3, 5, False): "G.Widen32{{G.Widen16{{{0}}}}}",
                    (5, 2, False): "G.CastInt{{7n, {0}}}",
                    (5, 3, False): "G.CastInt{{15n, {0}}}"}.get((a, ty, wraps))
            if form is None:
                return None
            require(n["symbol"] == -1, "expected a built-in integer cast")
            return form.format(term(n["left"]))
        b, aux, op = row(nodes, n["right"])["type_id"], n["aux"], t["text"]
        built_in = n["symbol"] == n["first"] == n["third"] == -1 and n["integer"] == t["kind"]
        if op == "+" and (a, b, ty) == (6, 6, 6):
            require(built_in and n["integer"] == 21 and aux == 6, "expected a u8 sum")
            return f"G.Binary{{S.WrapAdd{{8n}}, {term(n['left'])}, {term(n['right'])}}}"
        if op in ("+", "-") and (a, b, ty) == (5, 6, 5):
            require(built_in and n["integer"] == (21 if op == "+" else 22) and aux == 5, "expected an i64 sum with a u8")
            self.arithmetic = True
            return (f"G.Compute{{S.{'Plus' if op == '+' else 'Minus'}{{}}, False{{}}, {term(n['left'])}, "
                    f"{self.promoted(n['right'], 5, scope)}}}")
        if a == b == ty and (op, ty) in (("&", 7), ("|", 4), ("^", 4), ("^", 5)):
            name, code = {"&": ("BitAnd", 49), "|": ("BitOr", 50), "^": ("BitXor", 51)}[op]
            require(built_in and n["integer"] == code and aux == ty, "expected equal-width integer operands")
            return f"G.Binary{{S.{name}{{{TYPES[ty][3]}n}}, {term(n['left'])}, {term(n['right'])}}}"
        if op in ("<<", ">>") and ty == a == 4:
            count = row(nodes, n["right"])
            if op == "<<" and b == 4:
                require(built_in and n["integer"] == 43 and aux == 4, "expected an i32 left shift")
                require(self.entry_parameter(row(nodes, n["left"])) and self.entry_parameter(count),
                        "variable i32 shift requires entry parameters")
                return f"G.Binary{{S.ShiftLeft{{32n}}, {term(n['left'])}, G.Narrow{{5n, {term(n['right'])}}}}}"
            self.record(count)
            require(built_in and n["integer"] == (43 if op == "<<" else 44) and aux == 4 and count["kind"] == 12
                    and count["type_id"] == 5 and count["coerced_type"] == count["captures"] == -1
                    and 0 <= count["integer"] < 32, "expected a constant i32 shift")
            count = f"G.Integer{{{count['integer']}n}}"
            if op == "<<":
                return f"G.Binary{{S.ShiftLeft{{32n}}, {term(n['left'])}, {count}}}"
            # Shift the sign-extended word and keep its low half.
            return f"G.Narrow{{32n, G.SignedShr{{G.Widen32{{{term(n['left'])}}}, {count}}}}}"
        if op not in OPS or op in ("&&", "||") or ty != 1:
            return None
        bound = aux == a == 4 and b == 5
        mixed = aux == 5 and {a, b} <= {3, 4, 5, 7} and (a, b) != (5, 5) and (4 not in (a, b) or 5 in (a, b))
        if not (bound or mixed or a == b == aux and aux in (2, 3, 7)):
            return None
        require(built_in and n["integer"] == 37 + ("==", "!=", "<", ">", "<=", ">=").index(op),
                "expected a built-in integer comparison")
        target = 4 if aux in (2, 3, 4) else aux
        signed = op not in ("==", "!=") and target != 7
        name = ("Signed" if signed else "") + OPS[op] + ("32" if signed and target == 4 else "")
        left = self.promoted(n["left"], target, scope)
        # A callee parameter or other expression can hold compact bits.
        # Sign extension preserves comparison with -2^k in either form.
        if bound and op == ">=" and not self.entry_parameter(row(nodes, n["left"])):
            m = self.low_magnitude(n["right"])
            if m & (m - 1) == 0:
                return f"G.Binary{{S.SignedGe{{}}, G.Widen32{{{left}}}, G.Boundary{{True{{}}, {m.bit_length() - 1}n}}}}"
        right = self.low_literal(n["right"]) if bound else self.promoted(n["right"], target, scope)
        return f"G.Binary{{S.{name}{{}}, {left}, {right}}}"

    def term(self, i, scope, *, shift_count=False, forward=None, tail=False, updating=None, compact=False):
        nodes, bindings = self.nodes, self.bindings

        def term(j):
            return self.term(j, scope)

        n = row(nodes, i)
        t = self.record(n)
        if i in self.lifted:
            return f"G.Name{{{self.lifted[i]}n}}"
        k, ty, sym = n["kind"], n["type_id"], n["symbol"]
        if k == 20 and self.text_guard is not None and scope is self.text_guard[0] and n["first"] != -1:
            local = self.text_guard[1]
            if row(self.nodes, n["first"])["symbol"] == local["symbol"]:
                self.text_builtin(n, local, "len")
                return f"G.Length{{G.AsSlice{{G.Name{{{bindings[local['symbol']]['slot']}n}}}}}}"
        if k == 18 and n["integer"] == 23 and (cell := self.scalar_name(row(self.nodes, n["left"]), scope)) is not None:
            require(ty == row(self.types, row(self.nodes, n["left"])["type_id"])["element"] and n["coerced_type"] == n["captures"] == -1,
                    "wrong type behind a reference")
            return f"G.Member{{{cell}n, 0n}}"
        if k == 18 and n["integer"] == 23 and ty == 5 and (
                self.functions[next(iter(self.functions))].get("link") == "cells" or self.cell_name(n["left"], scope) is not None):
            base = row(nodes, n["left"])
            self.record(base)
            require(base["kind"] == 17 and base["symbol"] in scope and bindings[base["symbol"]]["type"] == "i64&"
                    and base["type_id"] == row(nodes, bindings[base["symbol"]]["node"])["type_id"]
                    and n["coerced_type"] == base["coerced_type"] == base["captures"] == n["captures"] == -1,
                    "invalid i64 reference read")
            return f"G.Name{{{bindings[base['symbol']]['slot']}n}}"
        if k == 17 and sym in scope and (bindings[sym]["type"] == "u8[:]" or integer_slice(row(self.types, ty))
                                         or slice_loan(row(self.types, ty)) or ty in self.row_slices
                                         or ty in self.text_slices):
            require(n["coerced_type"] == n["captures"] == -1
                    and row(nodes, bindings[sym]["node"])["type_id"] == ty, "slice name type changed")
            return f"G.Name{{{bindings[sym]['slot']}n}}"
        if k in (22, 23) and ty in self.text_slices.values():
            base = row(nodes, n["left"])
            index = row(nodes, n["right"])
            require(t["text"] == "[" and sym == n["third"] == n["first"] == n["captures"] == n["coerced_type"] == -1
                    and base["kind"] == 17 and index["type_id"] == 5 and n["integer"] == 0,
                    "expected an index or suffix of a borrowed byte view")
            xs, i = term(base["id"]), term(index["id"])
            if k == 22:
                require(self.text_slices.get(base["type_id"]) == ty, "expected a table of byte slices")
                return f"G.AsSlice{{G.Index{{{xs}, {i}}}}}"
            require(base["type_id"] == ty, "wrong inner slice type")
            return f"G.Slice{{{xs}, G.Pair{{{i}, G.Length{{{xs}}}}}}}"
        if k == 14:
            spelling = t["text"]
            # Every text is bound to the module data like a stream payload.
            contents = output_bytes(spelling)
            require(len(contents) <= TEXT_LIMIT
                    and byte_view(row(self.types, ty)) and n["integer"] == 0
                    and all(n[key] == -1 for key in ("first", "left", "right", "third", "symbol",
                                                    "coerced_type", "captures")), "invalid byte literal")
            self.memory = True
            if not contents:
                return "G.EmptyView{}"
            values = "Nil{}"
            for b in reversed(contents):
                values = f"Con{{{b}n, {values}}}"
            return f"G.Literal{{{values}}}"
        require(n["coerced_type"] == -1 and n["captures"] == -1
                and (ty in TYPES or (k in (20, 26) and ty in self.products) or k in (17, 18, 26) and ty in self.built
                     or (k == 23 and mutable_bytes(row(self.types, ty)) and byte_view(row(self.types, ty)))),
                f"unsupported type or coercion at node {i}")
        if (value := self.integer_term(n, t, scope)) is not None:
            return value
        if ty in self.built:
            return self.record_literal(n, scope) if k == 26 else self.whole_record(n, scope)
        if k == 26 and ty in self.products:
            label = row(nodes, n["left"])
            self.record(label)
            parts = list(chain(nodes, n["first"]))
            require(label["kind"] == 38 and label["type_id"] == ty
                    and [field["symbol"] for field in parts] == self.products[ty]["fields"],
                    "expected cursor fields in declaration order")
            values = []
            for part, kind in zip(parts, [12, 5], strict=True):
                # Positional initializers have a synthetic binding and
                # no token of their own. Its symbol is the field node.
                if part["token"] == -1:
                    self.projection[part["id"]] = part
                else:
                    self.record(part)
                require(part["kind"] == 48 and part["coerced_type"] == part["captures"] == -1
                        and part["type_id"] == row(nodes, part["right"])["type_id"] == kind,
                        "unsupported cursor initializer")
                values.append(term(part["right"]))
            return f"G.Pair{{{values[0]}, {values[1]}}}"
        if k == 21:
            base = row(self.nodes, n["left"])
            if base["kind"] == 22:
                return self.column(n, base, scope)
            if local := self.local_column(n, base, scope):
                return local
            if (called := self.called_column(n, scope)) is not None:
                return called
            slot, field, projected = self.member(n, scope)
            if projected:
                return f"G.Member{{{slot}n, {field}n}}"
            return ("G.First{" if field == 0 else "G.Second{") + f"G.Name{{{slot}n}}}}"
        if k == 17 and sym in scope:
            require(bindings[sym]["type"] == TYPES[ty][0], "name type changed")
            return f"G.Name{{{bindings[sym]['slot']}n}}"
        if k == 17 and ty == 1:
            return self.flag(sym, t)
        if k == 17 and (ty in (4, 5, 6, 8, 9) or ty == 2 and self.steps):
            symbol = row(self.symbols, sym)
            require(symbol["owner"] == -1 and symbol["flags"] == 2, "expected a module constant")
            decl = row(nodes, symbol["node"])
            name = self.record(decl)
            require(decl["kind"] == 10 and decl["flags"] == 256 and decl["symbol"] == sym
                    and decl["token"] == symbol["name_token"] and name["text"] == t["text"]
                    and decl["coerced_type"] == decl["captures"] == -1
                    and symbol["type_id"] == decl["type_id"] == ty, "expected immutable global")
            value = row(nodes, decl["right"])
            sign = self.record(value)
            self.check_type(ty)
            if ty == 4:
                # The checker types the literal as i64 and converts the initializer.
                magnitude = row(nodes, value["left"])
                self.record(magnitude)
                require(value["kind"] == 18 and sign["text"] == "-" and value["integer"] == sign["kind"] == 22
                        and magnitude["kind"] == 12 and 0 < magnitude["integer"] <= 1 << 31
                        and all(e["type_id"] == 5 and e["coerced_type"] == e["captures"] == e["symbol"]
                                == e["first"] == e["right"] == e["third"] == e["aux"] == -1 for e in (value, magnitude)),
                        "expected a negative i32 literal for a global")
                self.constants.setdefault(sym, {"slot": len(self.constants), "name": name["text"],
                                                "declaration": decl["id"], "literal": value["id"]})
                return f"G.Literal32{{{payloads((1 << 32) - magnitude['integer'])}}}"
            if ty == 5 and value["kind"] == 18:
                # Minus a power of two has a form of its own.
                magnitude = row(nodes, value["left"])
                self.record(magnitude)
                power = magnitude["integer"].bit_length() - 1
                require(sign["text"] == "-" and value["integer"] == sign["kind"] == 22
                        and magnitude["kind"] == 12 and 0 <= power < 63 and magnitude["integer"] == 1 << power
                        and all(e["type_id"] == 5 and e["coerced_type"] == e["captures"] == e["symbol"]
                                == e["first"] == e["right"] == e["third"] == e["aux"] == -1 for e in (value, magnitude)),
                        "expected minus a power of two or a nonnegative literal for a global")
                self.constants.setdefault(sym, {"slot": len(self.constants), "name": name["text"],
                                                "declaration": decl["id"], "literal": value["id"]})
                return f"G.Boundary{{True{{}}, {power}n}}"
            require(value["kind"] == 12 and value["type_id"] == ty
                    and value["coerced_type"] == value["captures"] == -1
                    and 0 <= value["integer"] < 1 << {5: 63, 2: 7}.get(ty, TYPES[ty][3]),
                    "expected an in-range integer literal for a global")
            slot = self.constants.setdefault(sym, {"slot": len(self.constants), "name": name["text"],
                                                   "declaration": decl["id"], "literal": value["id"]})
            x = value["integer"]
            if ty in (5, 9) and 8191 < x < 1 << 63 and x & (x + 1) == 0:
                return f"G.NamedLimit{{{slot['slot']}n, {x.bit_length()}n}}"
            if ty in (5, 9) and 8191 < x < 1 << 63 and x & (x - 1) == 0:
                return f"G.NamedPower{{{slot['slot']}n, {x.bit_length() - 1}n}}"
            if ty in (5, 9) and 8191 < x < 1 << 63:
                return f"G.NamedMagnitude{{{slot['slot']}n, {payloads(x)}}}"
            constant = f"G.Constant{{{slot['slot']}n, {x}n}}"
            return f"G.WrapI8{{{constant}}}" if ty == 2 else constant
        if k == 15 and ty == 1 and t["text"] in ("true", "false"):
            return "G.Boolean{" + t["text"].title() + "{}}"
        if k == 18 and t["text"] == "-" and ty == 5:
            magnitude = row(nodes, n["left"])
            require(n["integer"] == t["kind"] == 22 and sym == -1 and magnitude["type_id"] == 5
                    and magnitude["coerced_type"] == magnitude["captures"] == -1
                    and all(n[key] == -1 for key in ("first", "right", "third", "aux")),
                    "expected built-in i64 negation")
            x = magnitude["integer"]
            if magnitude["kind"] == 12 and 0 < x < 1 << 63 and x & (x - 1) == 0:
                self.record(magnitude)
                return f"G.Boundary{{True{{}}, {x.bit_length() - 1}n}}"
            # Preserve the intermediate overflow check in -x - 1.
            self.arithmetic = True
            return f"G.Compute{{S.Minus{{}}, False{{}}, G.Integer{{0n}}, {term(n['left'])}}}"
        if k == 12 and ty == 8 and 8191 < n["integer"] < 1 << 32:
            return f"G.Literal32{{{payloads(n['integer'])}}}"
        if k == 12 and ty in (5, 9):
            x = n["integer"]
            if ty == 5 and x == -(1 << 63):
                return "G.Boundary{True{}, 63n}"
            if ty == 9 and -(1 << 63) <= x < 0:
                return f"G.Magnitude{{{payloads(x + (1 << 64))}}}"
            limit = 63 if compact else 8191
            if limit < x < (1 << 63) and x & (x + 1) == 0:
                return f"G.Boundary{{False{{}}, {x.bit_length()}n}}"
            if limit < x < (1 << 63) and x & (x - 1) == 0:
                return f"G.Power{{{x.bit_length() - 1}n}}"
            if limit < x < (1 << 63):
                return f"G.Magnitude{{{payloads(x)}}}"
        if k == 12 and ty in (4, 5, 6, 7, 8, 9) and 0 <= n["integer"] < 1 << (TYPES[ty][3] - int(ty in (4, 5))):
            return f"G.Integer{{{n['integer']}n}}"
        if k == 12 and ty == 2 and self.steps and 0 <= n["integer"] < 128:
            return f"G.WrapI8{{G.Integer{{{n['integer']}n}}}}"
        if k == 18 and t["text"] == "!" and ty == 1:
            return "G.Not{" + term(n["left"]) + "}"
        if k == 19 and t["text"] in ("+", "-") and ty in (4, 5):
            plus = t["text"] == "+"
            require(n["aux"] == ty and sym == -1 and n["integer"] == t["kind"] == (21 if plus else 22),
                    "expected built-in signed addition or subtraction")
            op = "Plus" if plus else "Minus"
            types = [row(nodes, n[side])["type_id"] for side in ("left", "right")]
            if ty == 4:
                if not plus and types == [5, 4]:
                    require(n["first"] == n["third"] == -1, "expected built-in i32 subtraction")
                    left = self.low_literal(n["left"])
                else:
                    require(types == [4, 4], "expected two i32 operands")
                    left = term(n["left"])
                return f"G.Compute32{{S.{op}{{}}, {left}, {term(n['right'])}}}"
            # An i64 return type can widen the result, never both operands.
            require(5 in types, "expected an i64 operand for i64 addition or subtraction")
            require(all(tid in (4, 5, 6) for tid in types), "expected i32, i64 or u8 operands")
            owners = {self.bindings[s]["owner"] for s in scope}
            if plus and types == [5, 5] and len(owners) == 1:
                # An inlined array helper is not a separate function.
                fn = self.functions.get(owners.pop())
                if fn and fn["params"][:1] == [12] and fn["root"] not in self.signed_ranges:
                    self.memory = True
                    total = f"G.Endpoint{{{term(n['left'])}, {term(n['right'])}}}"
                    return f"G.Limit{{G.Name{{{fn['slots'][0]}n}}, {total}}}"
            self.arithmetic = True
            values = [term(n[side]) for side in ("left", "right")]
            a, b = [f"G.Widen32{{{v}}}" if t == 4 else f"G.WidenUnsigned{{8n, 64n, {v}}}" if t == 6 else v
                    for t, v in zip(types, values)]
            return f"G.Compute{{S.{op}{{}}, False{{}}, {a}, {b}}}"
        if k == 19 and t["text"] in ("/", "%") and ty in (5, 9):
            quotient = t["text"] == "/"
            a, b = row(nodes, n["left"]), row(nodes, n["right"])
            require(n["aux"] == ty and sym == -1 and n["integer"] == t["kind"] == (24 if quotient else 25)
                    and a["type_id"] == b["type_id"] == ty and a["coerced_type"] == b["coerced_type"] == -1,
                    "expected an unconverted i64 or u64 division or remainder")
            self.arithmetic = True
            if ty == 9:
                op = "S.UnsignedDiv{False{}}" if quotient else "S.UnsignedDiv{True{}}"
            else:
                op = "S.SignedDiv{False{}}" if quotient else "S.SignedRem{}"
            return f"G.Binary{{{op}, {term(n['left'])}, {term(n['right'])}}}"
        if k == 19 and t["text"] == "*" and ty in (4, 5):
            factor, value = row(nodes, n["left"]), row(nodes, n["right"])
            require(n["aux"] == ty and sym == -1 and n["integer"] == t["kind"] == 23
                    and factor["type_id"] == value["type_id"] == ty
                    and factor["coerced_type"] == value["coerced_type"] == -1,
                    "expected an unconverted signed product")
            if ty == 4:
                self.arithmetic = True
                return f"G.Binary{{S.SignedMul32{{}}, {term(n['left'])}, {term(n['right'])}}}"
            owner = bindings.get(factor["symbol"], {}).get("owner")
            if (factor["kind"] == 17 and value["kind"] == 12 and value["integer"] in (4, 8)
                    and self.functions.get(owner, {}).get("writer")):
                stride = value["integer"]
                require(term(n["right"]) == f"G.Integer{{{stride}n}}", "expected an i64 word stride")
                self.arithmetic = True
                bits = 64 - stride.bit_length()
                index = f"G.CheckedSigned{{{bits}n, {term(n['left'])}}}"
                return f"G.Binary{{S.Multiply{{64n}}, {index}, G.Integer{{{stride}n}}}}"
            self.arithmetic = True
            if factor["kind"] == 12 and factor["integer"] == 2 and value["kind"] == 17:
                require(term(n["left"]) == "G.Integer{2n}", "expected an unconverted factor of two")
                arg = term(n["right"])
                return f"G.Compute{{S.Plus{{}}, False{{}}, {arg}, {arg}}}"
            return f"G.Binary{{S.SignedMul{{False{{}}}}, {term(n['left'])}, {term(n['right'])}}}"
        if k == 19 and t["text"] in ("^", "*") and (ty in (6, 7, 8, 9) or ty == 5 and t["text"] == "^"):
            op, kind = ("BitXor", 51) if t["text"] == "^" else ("Multiply", 23)
            require(sym == -1 and t["kind"] == n["integer"] == kind
                    and ty == n["aux"] == row(nodes, n["left"])["type_id"] == row(nodes, n["right"])["type_id"],
                    "expected equal-width unsigned operands")
            return f"G.Binary{{S.{op}{{{TYPES[ty][3]}n}}, {term(n['left'])}, {term(n['right'])}}}"
        if (k == 19 and ty == 8 and t["text"] in ("&", "|")
                and row(nodes, n["right"])["type_id"] == 5):
            op, code = ("BitAnd", 49) if t["text"] == "&" else ("BitOr", 50)
            require(sym == -1 and n["aux"] == row(nodes, n["left"])["type_id"] == ty
                    and n["integer"] == t["kind"] == code, "expected a u32 flag operation")
            return f"G.Binary{{S.{op}{{32n}}, {term(n['left'])}, {self.flag_mask(row(nodes, n['right']))}}}"
        if k == 19 and t["text"] == "|" and ty in (5, 6, 7, 8, 9):
            require(sym == -1 and n["integer"] == t["kind"] == 50, "expected built-in bitwise OR")
            if not self.separate and self.gathered(n):
                shifted = row(nodes, n["right"])
                bits = row(nodes, shifted["right"])["integer"]
                return f"G.Binary{{S.Join{{{bits}n, True{{}}}}, {term(n['left'])}, {term(shifted['left'])}}}"
            if self.upper_first(n):
                high = row(nodes, n["left"])["left"]
                return f"G.Binary{{S.Join{{32n, False{{}}}}, {term(high)}, {term(n['right'])}}}"
            if n["aux"] == ty == row(nodes, n["left"])["type_id"] == row(nodes, n["right"])["type_id"]:
                return f"G.Binary{{S.BitOr{{{TYPES[ty][3]}n}}, {term(n['left'])}, {term(n['right'])}}}"
            return self.join(n, scope)
        if k == 19 and t["text"] == "-" and ty == 6:
            # Compiled code masks the i32 difference back to one byte.
            require(sym == -1 and t["kind"] == n["integer"] == 22 and n["aux"] == 6
                    and all(row(nodes, n[side])["type_id"] == 6 for side in ("left", "right")),
                    "expected a u8 difference")
            return f"G.Binary{{S.WrapSub{{8n}}, {term(n['left'])}, {term(n['right'])}}}"
        if k == 19 and t["text"] in ("+", "-") and ty in (8, 9):
            add = t["text"] == "+"
            other = row(nodes, n["right"])["type_id"]
            extend = add and ty == 9 and other == 6
            require(sym == -1 and t["kind"] == n["integer"] == (21 if add else 22)
                    and ty == n["aux"] == row(nodes, n["left"])["type_id"] and (other == ty or extend),
                    "expected unsigned arithmetic with equal widths or u64 + u8")
            if add:
                left, right = term(n["left"]), term(n["right"])
                if extend:
                    right = f"G.WidenUnsigned{{8n, 64n, {right}}}"
                return f"G.Binary{{S.WrapAdd{{{TYPES[ty][3]}n}}, {left}, {right}}}"
            # A count is reduced modulo the word width immediately below.
            # Keep the no-borrow obligation for ordinary u64 differences.
            # `0 - x` is the negated word. It borrows for every other x.
            zero = row(nodes, n["left"])
            wraps = ty == 8 or shift_count or zero["kind"] == 12 and zero["integer"] == 0
            op = f"S.WrapSub{{{TYPES[ty][3]}n}}" if wraps else "S.Sub{}"
            return f"G.Binary{{{op}, {term(n['left'])}, {term(n['right'])}}}"
        if k == 18 and t["text"] == "~":
            require(t["kind"] == n["integer"] == 48 and sym == -1 and ty in (5, 8, 9)
                    and row(nodes, n["left"])["type_id"] == ty
                    and n["first"] == n["aux"] == n["right"] == n["third"] == -1,
                    "expected bitwise complement of i64, u32 or u64")
            operand = row(nodes, n["left"])
            if ty == 9 and operand["kind"] == 17 and operand["symbol"] == updating:
                return f"G.Binary{{S.BitXor{{64n}}, G.Boundary{{True{{}}, 0n}}, {term(n['left'])}}}"
            if ty in (5, 9):
                return f"G.Binary{{S.BitXor{{64n}}, {term(n['left'])}, G.Boundary{{True{{}}, 0n}}}}"
            return f"G.Binary{{S.BitXor{{32n}}, {term(n['left'])}, G.Literal32{{{payloads((1 << 32) - 1)}}}}}"
        if k == 19 and t["text"] in ("<<", ">>"):
            amount = row(nodes, n["right"])
            shl = t["text"] == "<<"
            require(ty in ((5, 6, 8, 9) if shl else (5, 6, 7, 8, 9))
                    and ty == n["aux"] == row(nodes, n["left"])["type_id"]
                    and n["first"] == n["third"] == -1
                    and sym == -1 and n["integer"] == t["kind"] == (43 if shl else 44),
                    "expected built-in word shift")
            width = TYPES[ty][3]
            left = term(n["left"])
            count_ty = amount["type_id"]
            count = self.term(n["right"], scope, shift_count=count_ty == 9)
            if amount["kind"] == 12:
                require(amount["type_id"] == 5 and 0 <= amount["integer"] < width,
                        "expected an in-range constant shift")
            else:
                require((ty in (5, 8, 9) and (count_ty == ty or (ty, count_ty) == (9, 5)))
                        or (shl and (ty, count_ty) in ((6, 6), (6, 4), (5, 4))),
                        "unsupported shift count type")
                # A byte shift selects three bits of the original count.
                # Only an i64 shift needs the sign-extended i32 operand.
                if (ty, count_ty) == (5, 4):
                    count = f"G.Widen32{{{count}}}"
                if count_ty == 5:
                    count = f"G.CheckedSigned{{6n, {count}}}"
                count = f"G.Narrow{{{width.bit_length() - 1}n, {count}}}"
            if shl:
                return f"G.Binary{{S.ShiftLeft{{{width}n}}, {left}, {count}}}"
            tag = "SignedShr" if ty == 5 else "Shr"
            return f"G.{tag}{{{left}, {count}}}"
        if k == 19 and t["text"] == "&":
            require(sym == -1 and t["kind"] == n["integer"] == 49 and ty in (4, 5, 6, 8, 9)
                    and ty == n["aux"] == row(nodes, n["left"])["type_id"] == row(nodes, n["right"])["type_id"],
                    "expected bitwise AND on equal-width integers")
            mask = row(nodes, n["right"])
            if (not self.separate_masks and ty in (5, 9) and mask["kind"] == 18 and
                    mask["integer"] == 48):
                left = term(n["left"])
                token = self.record(mask)
                require(token["kind"] == 48 and token["text"] == "~"
                        and row(nodes, mask["left"])["type_id"] == ty
                        and all(mask[key] == -1 for key in ("symbol", "coerced_type", "first", "aux",
                                                          "right", "third", "captures")),
                        "expected a complemented word mask")
                return f"G.Binary{{S.AndNot64{{}}, {left}, {term(mask['left'])}}}"
            return f"G.Binary{{S.BitAnd{{{TYPES[ty][3]}n}}, {term(n['left'])}, {term(n['right'])}}}"
        if k == 19 and t["text"] in ("==", "!=") and n["aux"] == 5 and {
                row(nodes, n["left"])["type_id"], row(nodes, n["right"])["type_id"]} == {5, 6}:
            require(sym == -1 and ty == 1 and t["kind"] == n["integer"], "expected byte comparison in i64")
            return f"G.Binary{{S.{OPS[t['text']]}{{}}, {term(n['left'])}, {term(n['right'])}}}"
        if k == 19 and t["text"] in OPS:
            op = t["text"]
            left = row(nodes, n["left"])["type_id"]
            right = row(nodes, n["right"])["type_id"]
            if left in (10, 11) or right in (10, 11):
                comparisons = ("==", "!=", "<", ">", "<=", ">=")
                require(ty == 1 and left == right == n["aux"]
                        and sym == n["first"] == n["third"] == -1 and op in comparisons
                        and n["integer"] == t["kind"] == 37 + comparisons.index(op),
                        "expected equal-width floating-point comparison")
                return f"G.Binary{{S.{OPS[op]}{{}}, {term(n['left'])}, {term(n['right'])}}}"
            bits = op in ("==", "!=") and left == right == 1
            if bits:
                require(n["aux"] == -1 and t["kind"] == (37 if op == "==" else 38),
                        "expected Boolean comparison")
            allowed = (1,) if bits or op in ("&&", "||") else (4, 5, 6, 8, 9)
            promoted = ({left, right}, n["aux"]) in (({3, 4}, 4), ({4, 5}, 5))
            operand = n["aux"] if promoted else left
            require(sym == -1 and n["integer"] == t["kind"] and ty == 1
                    and operand in allowed and (left == right or promoted)
                    and (operand == 1 or n["aux"] == operand),
                    f"unsupported operator types at node {i}")
            prefix = "Signed" if operand in (4, 5) and op in ("<", ">", "<=", ">=") else ""
            suffix = "32" if prefix and operand == 4 else ""
            x, y = term(n["left"]), term(n["right"])
            if left == 3:
                x = f"G.Widen16{{{x}}}"
            elif left == 4 and operand == 5:
                x = f"G.Widen32{{{x}}}"
            if right == 3:
                y = f"G.Widen16{{{y}}}"
            elif right == 4 and operand == 5:
                y = f"G.Widen32{{{y}}}"
            return f"G.Binary{{S.{prefix}{OPS[op]}{suffix}{{}}, {x}, {y}}}"
        if k == 27 and ty in (1, 4, 5, 6, 7, 8, 9):
            require(row(nodes, n["left"])["type_id"] == 1 and
                    row(nodes, n["right"])["type_id"] == row(nodes, n["third"])["type_id"] == ty,
                    "expected same-type conditional branches")
            return f"G.If{{{term(n['left'])}, {term(n['right'])}, {term(n['third'])}}}"
        if k == 11 and row(nodes, n["first"])["next"] == -1:
            inner = row(nodes, n["first"])["type_id"]
            require(inner == ty or (inner, ty) == (4, 5), "unexpected block conversion")
            return f"G.Block{{{term(n['first'])}}}" if inner == ty else f"G.Block{{G.Widen32{{{term(n['first'])}}}}}"
        if k == 45 and ty in (10, 11):
            source = row(nodes, n["left"])
            # Both casts to f32 round to the nearest value.
            require(source["type_id"] == 21 - ty and sym == -1 and (ty == 10 or not n["flags"] & 512),
                    "expected f64 as f32, f64 as! f32 or f32 as f64")
            return ("G.Demote{" if ty == 10 else "G.Promote{") + term(n["left"]) + "}"
        if k == 45 and ty == 4 and row(nodes, n["left"])["type_id"] == 5 and not n["flags"] & 512:
            return f"G.Cast32{{{self.term(n['left'], scope, forward=forward)}}}"
        if k == 45 and ty in (5, 7, 8, 9) and not n["flags"] & 512:
            src = row(nodes, n["left"])["type_id"]
            if ty == 5 and src == 4:
                return "G.Widen32{" + term(n["left"]) + "}"
            if ty == 5 and src == 9:
                return "G.CheckedSigned{63n, " + term(n["left"]) + "}"
            if src in (6, 7, 8) and TYPES[src][3] < TYPES[ty][3]:
                return f"G.WidenUnsigned{{{TYPES[src][3]}n, {TYPES[ty][3]}n, {term(n['left'])}}}"
        if k == 45 and ty in (6, 7, 8):
            src = row(nodes, n["left"])["type_id"]
            if not n["flags"] & 512:
                require(src == 5 or src == 4 and ty < 8 or ty < src <= 9,
                        "checked narrowing requires a wider integer")
                return f"G.CheckedNarrow{{{TYPES[ty][3]}n, {term(n['left'])}}}"
            if src == 5 or ty < src <= 9:
                return f"G.Narrow{{{TYPES[ty][3]}n, {term(n['left'])}}}"
            require(src == ty - 4, "expected a same-width signed source")
            tag = "G.Unsigned{" if ty != 8 else "G.Reinterpret{32n, "
            return tag + term(n["left"]) + "}"
        if k == 45 and ty == 2 and n["flags"] & 512:
            require(row(nodes, n["left"])["type_id"] == 6, "expected u8 as! i8")
            return "G.WrapI8{" + term(n["left"]) + "}"
        if k == 45 and ty == 5 and n["flags"] & 512 and row(nodes, n["left"])["type_id"] == 5:
            return term(n["left"])  # An i64 cast to itself keeps every bit.
        if k == 45 and ty in (3, 4, 5) and n["flags"] & 512:
            require(row(nodes, n["left"])["type_id"] == ty + 4, "expected same-width unsigned source")
            tag = "G.WrapI16{" if ty == 3 else f"G.Reinterpret{{{TYPES[ty][3]}n, "
            return tag + term(n["left"]) + "}"
        if k == 45 and ty == 9:
            source = row(nodes, n["left"])
            wrapping = n["flags"] & 512
            if not wrapping and source["kind"] == 12 and source["type_id"] == 5 and source["integer"] >= 0:
                return term(n["left"])  # A nonnegative literal has the same bits.
            if source["type_id"] == 5 and not wrapping and source["kind"] != 20:
                # A checked i64 to u64 conversion fails exactly on the sign bit.
                return f"G.CheckedSigned{{63n, {term(n['left'])}}}"
            require(source["type_id"] == 5 and (wrapping or (source["kind"] == 20
                    and row(self.symbols, source["symbol"])["flags"] & 64)),
                    "unsupported cast")
            return ("G.WrapU64{" if wrapping else "G.CastU64{") + term(n["left"]) + "}"
        if k == 20 and t["text"] == "bytes_of" and row(self.symbols, sym)["node"] == -1:
            builtin, name = row(self.symbols, sym), row(nodes, n["left"])
            values, = chain(nodes, n["first"])
            self.record(name)
            self.record(values)
            require(builtin["flags"] & 64 and builtin["node"] == -1
                    and row(self.tokens, builtin["name_token"])["text"] == "bytes_of" and name["kind"] == values["kind"] == 17
                    and name["symbol"] == sym and byte_view(row(self.types, ty)) and values["symbol"] in scope
                    and values["coerced_type"] == values["captures"] == -1 and self.float_array(values["type_id"])
                    and row(nodes, bindings[values["symbol"]]["node"])["type_id"] == values["type_id"],
                    "expected the bytes of a local floating-point array")
            self.memory = True
            return f"G.FloatBytes{{G.Name{{{bindings[values['symbol']]['slot']}n}}}}"
        if k == 20:
            return self.call(n, scope, forward=forward, tail=tail)
        if k == 22 and ty in SCALAR_ROWS:
            tab, table = self.row_index(n, scope, scalar=True)
            require(n["third"] == -1, "unexpected integer index bound")
            # A scalar element is the entire row, at offset and ordinal zero.
            table["columns"] = [{"name": "value", "type": ty, "offset": 0, "ordinal": 0}]
            return self.column_value(ty, f"G.Column{{{tab}, G.Pair{{{self.row_key(n, scope)}, G.Integer{{0n}}}}}}")
        if k == 22 and ty == 6 and t["text"] == "[":
            data_type = row(nodes, n["left"])["type_id"]
            require(row(nodes, n["right"])["type_id"] == 5 and n["third"] == sym == -1,
                    "unsupported indexing")
            self.memory = True
            if byte_view(row(self.types, data_type)):
                data = term(n["left"])
            else:
                data, layout = self.table(row(nodes, n["left"]), scope)
                require(layout["row"] == 6, "expected byte storage")
                self.byte_reads.append(layout)
            at = row(nodes, n["right"])
            token = self.record(at)
            if (byte_view(row(self.types, data_type)) and at["kind"] == 19 and token["text"] == "+"
                    and not any(self.bindings[s]["owner"] in self.signed_ranges for s in scope)):
                require(at["integer"] == token["kind"] and at["aux"] == 5
                        and at["symbol"] == at["coerced_type"] == at["captures"] == -1
                        and row(nodes, at["left"])["type_id"] == row(nodes, at["right"])["type_id"] == 5,
                        "expected i64 index sum")
                index = f"G.Endpoint{{{term(at['left'])}, {term(at['right'])}}}"
            else:
                index = term(at["id"])
            return f"G.Index{{{data}, {index}}}"
        if k == 23 and byte_view(row(self.types, ty)) and t["text"] == "[":
            require(sym == -1 and n["third"] != -1, "expected a byte slice with an upper bound")
            self.memory = True
            base = row(nodes, n["left"])
            require(base["type_id"] != 12 or ty == 12, "cannot make a mutable slice from a const slice")
            if base["type_id"] == 12 and base["kind"] != 21:
                data = term(n["left"])
            else:
                data, table = self.table(base, scope)
                require(table["row"] == 6, "expected a byte buffer")
                self.byte_reads.append(table)

            def endpoint(bound):
                require(bound["type_id"] in (4, 5), "invalid slice bound")
                value = term(bound["id"])
                return f"G.Widen32{{{value}}}" if bound["type_id"] == 4 else value

            low = "G.Integer{0n}" if n["right"] == -1 else endpoint(row(nodes, n["right"]))
            hi = row(nodes, n["third"])
            token = self.record(hi)
            # When a record query returns a byte slice, the compiled result
            # carries an offset and a length. It tests the wrapped endpoint.
            fn = self.functions[self.active[-1]]
            returns_view = fn["results"] == [12] and 0 in record_positions(fn)
            if (hi["type_id"] == 5 and hi["kind"] == 19 and token["text"] == "+" and not returns_view
                    and not any(self.bindings[s]["owner"] in self.signed_ranges for s in scope)):
                require(hi["integer"] == token["kind"] and hi["symbol"] == -1
                        and hi["coerced_type"] == hi["captures"] == -1
                        and all(row(nodes, hi[side])["type_id"] == 5 for side in ("left", "right")),
                        "expected a signed endpoint sum")
                high = f"G.Endpoint{{{term(hi['left'])}, {term(hi['right'])}}}"
            else:
                high = endpoint(hi)
            return f"G.Slice{{{data}, G.Pair{{{low}, {high}}}}}"
        raise ValueError(f"IR capture: unsupported node {i} on line {t['line']}")


TABLES = ("nodes", "tokens", "types", "symbols")


class ReadTable:
    """Track actual IR dependencies, including type and symbol checks."""

    def __init__(self, source):
        self.source = source
        self.limit = max(source, default=-1) + 1 if isinstance(source, dict) else len(source)
        self.used = {}

    def __len__(self):
        return self.limit

    def __getitem__(self, index):
        try:
            item = self.source[index]
        except (IndexError, KeyError) as error:
            raise ValueError(f"IR capture: missing checked row {index}") from error
        self.used[index] = item
        return item


def capture(ir, name, params=None, module=0, general=False):
    return Selector(ir).capture(name, params, module, general)


def capture_root(ir, root, *, specialization=False, separate_masks=False, general=False, storing=True, known=()):
    """Read a function by the rules for known shapes, or else one statement at a time.

    Both readings follow the same IR, so it does not matter for the proof
    which one is used. The evidence says when it is the second.
    """
    options = {"specialization": specialization, "separate_masks": separate_masks, "known": known}
    if general:
        return project_root(ir, root, general=True, **options)
    try:
        return project_root(ir, root, **options)
    except ValueError as first:
        try:
            return project_root(ir, root, steps=True, storing=storing, **options)
        except ValueError as second:
            if str(second) == "IR capture: expected one written record":
                raise first
            raise ValueError(f"{first} (one statement at a time: {str(second).removeprefix('IR capture: ')})") from first


def capture_callee(ir, root, general, known):
    """Read a callee with its own proof, which can use the proofs of the functions in `known`.

    Where that has no reading, the proof reads all bodies.
    """
    try:
        return capture_root(ir, root, general=general, known=known)
    except ValueError:
        if not known:
            raise
        return capture_root(ir, root, general=general)


def project_root(ir, root, *, specialization=False, separate_masks=False, general=False, steps=False, storing=True, known=(), called=None):
    tables = {name: ReadTable(ir[name]) for name in TABLES}
    project = Projection(dict(tables, pointer_bytes=ir.get("pointer_bytes"), module_record=ir.get("module_record"),
                              names=ir.get("names", ())), specialization=specialization,
                         separate_masks=separate_masks, general=general, steps=steps, storing=storing, known=known)
    project.called = called
    fn = project.function(row(project.nodes, root))
    if project.kept and called is None and (calls := {f["root"] for f in project.functions.values() if "known" in f}) != project.known.keys():
        # A loop kept the names of answers that nobody gives.
        return project_root(ir, root, specialization=specialization, separate_masks=separate_masks, general=general, steps=steps,
                            storing=storing, known=known, called=calls)
    if known:
        project.check_slots()
    name = fn["function"]
    if any("frame" in f for f in project.functions.values()):
        frame_queries(list(project.functions.values()))
    # A helper is captured before its caller's written records are known.
    looping = any(own_loops(project.functions[i]) for i in project.loop_writers)
    require(looping or not project.copied_row, "expected a loop beside a copied row")
    require("stores" in fn or looping or not project.element_store or slice_and_vector(fn)
            or vector_caller(list(project.functions.values()), project.projection),
            "expected an element store beside another written record")
    require(not any(table.get("revise") or table.get("clear") for table in project.byte_reads), "expected a byte table that is only stored")
    flags = project.global_layout() if project.globals else []
    if project.output_globals:
        require(fn.get("output") and not flags, "unexpected output global")
        fn["output_globals"] = project.global_layout(project.output_globals)
    if any("G.FloatBytes{" in body for body in project.definitions):
        # The compiled code stores the value in a stack frame of its own.
        fn["float_frame"] = True
    nodes = list(project.projection.values())
    evidence = {"function": name, "root": fn["root"], "symbols": project.bindings,
                "uses_memory": project.memory, "functions": list(project.functions.values()),
                "nodes": nodes, "tokens": [project.tokens[i] for i in sorted({n["token"] for n in nodes if n["token"] >= 0})]}
    if project.inlined:
        evidence["inlined"] = project.inlined
    if project.arithmetic:
        evidence["signed_arithmetic"] = True
    for record in projected_records(fn):
        if record.get("variables"):
            # The size of each variable is checked with its type.
            for field in record["observed"]:
                project.components.setdefault(field["type"], row(project.types, field["type"]))
    if project.components:
        evidence["components"] = list(project.components.values())
    if project.intrinsics:
        evidence["intrinsics"] = project.intrinsics
    if project.constants:
        evidence["constants"] = project.constants
    if general:
        require(any("loops" in f for f in project.functions.values()), "expected a loop")
        evidence["general"] = True
    if project.stopped:
        require(not project.stops(row(project.nodes, root)), "a function that always ends in an error report")
        evidence["stops"] = sorted(project.stopped)
    parameters = [12, 5, *fn["params"][1:]] if fn["reference"] else fn["params"]
    if records := projected_records(fn):
        fields = [f["type"] for record in records for f in leaves(record)]
        parameters = fields + [fn["params"][i] for i in value_positions(fn)]
        if fn.get("link") == "cells":
            parameters = fields + [5, 5, 5]
        if writer := fn.get("writer"):
            # A byte array of the record can have the type of the output.
            kinds = (writer["id"], writer.get("slice_id"))
            parameters = fields + [12 if t in kinds else t for t in parameters[len(fields):]]
    elif writer := fn.get("writer"):
        parameters = [12, *(12 if t == writer.get("slice_id") else t for t in fn["params"][1:])]
    count = len(fields) if records else 0
    for key in ("slice_id", "frozen_slice_id"):
        if key in fn:
            parameters = parameters[:count] + [12 if t == fn[key] else t for t in parameters[count:]]
    require(not project.inner_reads or read_through(project.functions.values()),
            "expected no writes beside a table of an embedded record")
    require(slices_unchanged(fn, "\n".join(project.definitions)), "unsupported slice or stored reference beside a write")
    if "word_cell" in fn:
        parameters = [5 if i == fn["word_cell"][0] else t for i, t in enumerate(parameters)]
    if "offset_ref" in fn:
        parameters = [12, 5, 5]
    if called := sorted((f for f in project.functions.values() if "known" in f), key=lambda f: f["root"]):
        evidence["known"] = [[f["root"], project.known[f["root"]], f["known"]["answers"]] for f in called]
        inner = {root for own in project.own_readings.values() for root, _ in own.order}
        if inner:
            # Their own proofs use further proofs. The order says which reading comes first.
            evidence["order"] = [[k, general] for k, general in project.known.items() if k in inner or k in project.own_readings]
        parameters = [*parameters, *([ANSWERS] * len(called))]
    if flags:
        evidence["globals"] = flags
        parameters = [*parameters, *([1] * len(flags))]
    checked = {"root": root, "pointer_bytes": project.pointer_bytes}
    if holds_variables(evidence["functions"][0]):
        checked["module_record"] = project.module_record
    if "inner" in ir:
        evidence["inner"] = checked["inner"] = ir["inner"]
    if project.named:
        checked["names"] = [[f, texts] for f, texts in ir["names"] if f in project.functions]
    for key, table in tables.items():
        checked[key] = [table.used[i] for i in sorted(table.used)]
    walk_parameters(evidence["functions"][0])
    require("walks" not in fn or "deep" in fn or not limited_queries(evidence["functions"]),
            "a recursive query over another table than its caller needs a limit for each loop")
    return Capture(parameters, fn["results"], project.definitions, evidence, checked)


def replay_rows(folder):
    """Repeat the projection from exactly the rows used during capture.

    Function selection in the full module still requires Checked.json or
    recompilation. This checks every dependency starting at the saved root.
    """
    raw = (folder / "CheckedRows.json").read_text()
    checked = json.loads(raw)
    ir = {"pointer_bytes": checked["pointer_bytes"], "module_record": checked.get("module_record"),
          "names": checked.get("names", ())}
    if "inner" in checked:
        ir["inner"] = checked["inner"]
    for key in TABLES:
        table = {}
        for item in checked[key]:
            i = item["id"]
            require(type(i) is int and i >= 0 and i not in table, f"invalid {key} row")
            table[i] = item
        ir[key] = table
    # Older proofs quote x & ~y with two operations. Reproduce the
    # complete old projection, including the complement and its token.
    separate_masks = "S.AndNot64{}" not in (folder / "Capture.bend").read_text()
    evidence = json.loads((folder / "capture.json").read_text())
    known = evidence.get("order", [[root, general] for root, general, _ in evidence.get("known", [])])
    captured = capture_root(ir, checked["root"], separate_masks=separate_masks, general=evidence.get("general", False), known=known)
    require(captured.rows_json() == raw, "checked row inventory differs")
    regenerated = captured.modules()
    for name in ("Capture.bend", "capture.json"):
        saved = (folder / name).read_text()
        if (saved != regenerated[name] and name == "Capture.bend" and captured.writer
                and captured.writer.get("growth") == 4):
            # The original i32 profile used this constructor for the
            # same two slots. Keep every other byte of the projection.
            legacy = regenerated[name].replace("G.GrowScalar{", "G.Grow32{")
            require(saved == legacy, f"{name} differs from checked rows")
            continue
        if saved != regenerated[name] and name == "capture.json":
            # M1 receipts for a standalone push predate the redundant
            # field ordinal. Replay the exact old serialization only for
            # a single body. Never omit any call or table evidence.
            functions = captured.evidence["functions"]
            if len(functions) == 1 and "append_field" in functions[0]:
                original = dict(functions[0])
                del original["append_field"]
                legacy = {**captured.evidence, "functions": [original]}
                require(saved == json.dumps(legacy, indent=2) + "\n", f"{name} differs from checked rows")
                continue
        require(saved == regenerated[name], f"{name} differs from checked rows")
    return captured
