"""Read the integer function ABI and code extents from a Wasm v1 module.

This reader is shared by compilation and saved-proof replay. It only
interprets sections needed for the bindings. binary.py reads each module
a second time, and both must agree.
"""

from dataclasses import dataclass, field
from functools import lru_cache

from . import binary
from .capture import (TEXT_LIMIT, TYPES, borrows, holds_variables, joined_records, parameter_name, projected_records,
                      record_positions, row)
from .reach import stays_inside


def expect(ok, why):
    if not ok:
        raise ValueError(f"Wasm capture: {why}")


class Reader:
    def __init__(self, data, base=0):
        self.data = data
        self.base = base
        self.i = 0

    def take(self, n):
        i = self.i
        self.i += n
        expect(self.i <= len(self.data), "incomplete binary")
        return self.data[i:self.i]

    def byte(self):
        return self.take(1)[0]

    def u32(self):
        n = 0
        for bit in range(0, 35, 7):
            x = self.byte()
            n |= (x & 127) << bit
            if x < 128:
                expect(n < 2**32, "invalid u32")
                return n
        raise ValueError("Wasm capture: unterminated u32")

    def vector(self):
        return self.take(self.u32())

    def part(self):
        n = self.u32()
        return Reader(self.take(n), self.base + self.i - n)

    def done(self):
        expect(self.i == len(self.data), "trailing bytes in section")


def skip_body(r, other=False):
    """Take the instructions up to the end of the enclosing loop.

    The bytes stay in the encoding theorem and trap when executed. This
    only has to find the matching end, so any unknown opcode is an error.
    With other, the body is a branch that ends at its else.
    """
    first = r.i
    depth = 0
    while r.i < len(r.data) and (depth or r.data[r.i] != (0x05 if other else 0x0b)):
        op = r.byte()
        if op in (0x02, 0x03, 0x04):
            expect(r.byte() in (0x40, 0x7f, 0x7e), "unsupported block in an unentered loop")
            depth += 1
        elif op == 0x0b:
            expect(depth > 0, "unterminated branch")
            depth -= 1
        elif op == 0x05:
            expect(depth > 0, "misplaced else in an unentered loop")
        elif op in (0x0c, 0x0d, 0x10, 0x20, 0x21, 0x22, 0x23, 0x24):
            r.u32()
        elif 0x28 <= op <= 0x3e:
            r.u32(), r.u32()
        elif op in (0x41, 0x42):
            size = 5 if op == 0x41 else 10
            while r.byte() >= 128:
                size -= 1
                expect(size > 0, "overlong constant in an unentered loop")
        elif op in (0x3f, 0x40):
            expect(r.byte() == 0, "unsupported memory in an unentered loop")
        elif op == 0xfc:
            expect(r.u32() == 10 and r.byte() == r.byte() == 0, "unsupported bulk operation in an unentered loop")
        else:
            expect(op in (0x00, 0x1a, 0x1b) or 0x45 <= op <= 0xc4, "unsupported opcode in an unentered loop")
    expect(r.i < len(r.data), "unterminated loop")
    return r.data[first:r.i]


@lru_cache(maxsize=4)
def active_segments(data):
    """The address and contents of each segment that initializes memory, in order."""
    segments = []
    r = Reader(data)
    for _ in range(r.u32()):
        mode = r.u32()
        if mode == 1:  # Passive contents do not initialize memory.
            r.vector()
            continue
        expect(mode == 0 or mode == 2 and r.u32() == 0, "expected active data in memory zero")
        expect(r.byte() == 0x41, "expected constant data offset")
        base = r.u32()
        expect(not r.data[r.i - 1] & 64 and base < 1 << 31 and r.byte() == 11,
               "unsupported data offset")
        segments.append((base, r.vector()))
    r.done()
    return tuple(segments)


@dataclass
class Layout:
    imported: int
    signatures: list
    exports: dict
    code: bytes
    bodies: list
    data: bytes = b""
    globals: bytes = b""
    function_imports: tuple = ()
    memories: bytes = b""
    has_start: bool = False
    checked: binary.Module | None = None
    valid: set = field(default_factory=set)

    def page_limits(self):
        r = Reader(self.memories)
        expect(r.u32() == 1 and r.u32() == 1, "expected one bounded, private Wasm32 memory")
        initial, maximum = r.u32(), r.u32()
        r.done()
        expect(initial <= maximum < 65536, "memory size must fit an i32 byte count")
        return {"initial": initial, "maximum": maximum}

    def check_pages(self):
        self.check_globals(9, (6, 8))

    def check_globals(self, count, zeros):
        # Imports are functions only. Count globals from zero in the
        # definition section. Validate the runtime's initial image, too.
        expect(not self.has_start, "implicit start could change runtime globals")
        r = Reader(self.globals)
        expect(r.u32() >= count, "missing runtime globals")
        for i in range(count):
            expect(r.take(3) == bytes([0x7f, 1, 0x41]), "expected mutable i32 runtime globals")
            # An i32.const can use five signed LEB groups, even for
            # negative values. Only the exact zero case matters here.
            zero = True
            for _ in range(5):
                group = r.byte()
                zero &= (group & 127) == 0
                if group < 128:
                    break
            expect(group < 128 and r.byte() == 11, "invalid runtime global initializer")
            if i in zeros:
                kind = "page resolver" if i < 9 else "forwarding list"
                expect(zero, f"{kind} global {i} must start at zero")

    def active_segments(self):
        return active_segments(self.data)

    def image(self, address, width):
        """Read an initialized range after all active segments, in order."""
        expect(type(width) is int and 0 < width <= TEXT_LIMIT and type(address) is int
               and 0 <= address < 1 << 20, "invalid static byte range")
        initialized = [None] * width
        for base, contents in self.active_segments():
            start = max(base, address)
            end = min(base + len(contents), address + width)
            if start < end:
                initialized[start-address:end-address] = contents[start-base:end-base]
        expect(None not in initialized, "static bytes absent from active segments")
        return {"address": address, "bytes": initialized}

    def body(self, index):
        expect(type(index) is int, "invalid function index")
        rank = index - self.imported
        expect(0 <= rank < len(self.bodies), "missing defined function")
        if index not in self.valid:
            binary.validate(self.checked, index)
            self.valid.add(index)
        base, offset, length = self.bodies[rank]
        body = Reader(self.code[offset:offset + length], base)
        groups = []
        for _ in range(body.u32()):
            num, ty = body.u32(), body.byte()
            types = {0x7f: "i32", 0x7e: "i64", 0x7d: "f32", 0x7c: "f64"}
            expect(ty in types, "non-numeric local")
            groups.append([num, types[ty]])
        return body, self.signatures[rank], {
            "function_index": index, "exports": self.exports.get(index, []), "local_groups": groups,
            "body_offset": base, "instruction_offset": base + body.i, "end_offset": base + length,
        }

    def variable_step(self, entries):
        """A distance that no pointer in these bodies can cross with the offset of a load or store.

        The machine lists the variables that a function uses at multiples of
        this step. It adds no number to a pointer that is not at offset zero.
        """
        from .linkage import MEMORY, OPERANDS, direct_calls
        largest = 0
        for entry in entries:
            _, offset, length = self.bodies[entry["function_index"] - self.imported]
            start = offset + entry["instruction_offset"] - entry["body_offset"]
            found = []
            direct_calls(self.code, start, offset + length, found)
            for i in found:
                if OPERANDS[self.code[i]] == MEMORY:
                    largest = max(largest, Reader(self.code[i + 2:i + 7]).u32())
        # A load can also name the last word of an array header, or a second word.
        return largest // 32 * 32 + 64


# Every proof of a batch is bound to the same module of some megabytes.
@lru_cache(maxsize=2)
def layout(module):
    r = Reader(module)
    expect(r.take(8) == b"\0asm\1\0\0\0", "expected Wasm v1")
    sections = {}
    while r.i < len(module):
        kind = r.byte()
        section = r.part()
        if kind != 0:
            expect(kind not in sections, "duplicate section")
            sections[kind] = section
    types = sections[1]
    signatures = []
    for _ in range(types.u32()):
        expect(types.byte() == 0x60, "expected function type")
        signatures.append((types.vector(), types.vector()))
    types.done()
    imports = sections[2]
    count = imports.u32()
    function_imports = []
    for _ in range(count):
        module_name, field = imports.vector(), imports.vector()
        expect(imports.byte() == 0, "only function imports are supported")
        index = imports.u32()
        expect(index < len(signatures), "missing import signature")
        function_imports.append((module_name, field, signatures[index]))
    imports.done()
    funcs = sections[3]
    indices = [funcs.u32() for _ in range(funcs.u32())]
    funcs.done()
    expect(all(i < len(signatures) for i in indices), "missing signature")
    exported = {}
    exports = sections[7]
    for _ in range(exports.u32()):
        label, kind, i = exports.vector(), exports.byte(), exports.u32()
        if kind == 0:
            exported.setdefault(i, []).append(label.decode())
    exports.done()
    code = sections[10]
    expect(code.u32() == len(indices), "inconsistent function count")
    bodies = []
    for _ in indices:
        length = code.u32()
        bodies.append((code.base + code.i, code.i, length))
        code.i += length
        expect(code.i <= len(code.data), "incomplete code body")
    code.done()
    result = Layout(count, [signatures[i] for i in indices], exported, code.data, bodies,
                    sections[11].data if 11 in sections else b"",
                    sections[6].data if 6 in sections else b"", tuple(function_imports),
                    sections[5].data if 5 in sections else b"", 8 in sections)
    result.checked = binary.read(module)
    binary.compare(result.checked, result)
    return result


def ordinary_indices(nodes, symbols, binary):
    """Derive the defined function order before consulting compiler statistics."""
    checked, reachable, external, generic = 256, 8192, 8, 128
    required = checked | reachable
    indices = {}
    for i, decl in enumerate(nodes):
        if decl["kind"] not in (3, 43) or decl["flags"] & (required | external | generic) != required:
            continue
        symbol = row(symbols, decl["symbol"])
        expect(decl["id"] == symbol["node"] == i and symbol["flags"] & 1, "wrong function symbol")
        indices[i] = binary.imported + len(indices)
    expect(len(indices) <= len(binary.bodies), "missing Wasm functions")
    return indices


def checked_indices(ir, binary, stats):
    indices = ordinary_indices(ir["nodes"], ir["symbols"], binary)
    seen = set()
    for entry in stats["function_names"]:
        root = entry["id"]
        decl = row(ir["nodes"], root)
        expect(root not in seen, "duplicate function in build statistics")
        seen.add(root)
        if root not in indices:
            expect(decl["kind"] in (3, 43) and decl["flags"] & (8 | 128),
                   "unexpected function in build statistics")
            continue
        token = row(ir["tokens"], decl["token"])
        expect((entry["name"], entry["source"], entry["line"]) ==
               (token["text"], ir["sources"][token["source"]], token["line"]),
               "function identity differs from checked IR")
    expect(indices.keys() <= seen, "missing function in build statistics")
    return indices


def checked_signature(function, actual):
    references = {r["id"]: r["name"] for r in borrows(function)}
    if "row_result" in function:
        references.setdefault(*function["row_result"])
    if "same" in function:
        references[function["params"][function["same"][0]]] = function["same"][2]
    if arg := function.get("row_argument"):
        expect(function["params"][1:] == [arg["id"]] and function["results"] == [5],
               "invalid by-value row ABI")
        references[arg["id"]] = arg["name"]

    def abi(types):
        codes = {10: 0x7d, 11: 0x7c}
        return bytes(0x7f if t in (1, 2, 3, 4, 6, 7, 8) or t in references else codes.get(t, 0x7e)
                     for t in types)

    params = abi(function["params"][holds_variables(function):])
    results = function["results"]
    if product := function.get("product"):
        expect(results in ([product["id"]], [product["id"], 1]), "unexpected product result")
        if len(results) == 1 and actual == (params, b"\x7e\x7e"):
            return {**describe(function), "result_abi": "direct"}
        expect(actual == (params + b"\x7f", b"\x7f" + abi(results[1:])),
               "missing or invalid Wasm return pointer")
        return {**describe(function), "result_abi": "indirect"}
    if built := function.get("built"):
        expect(results == [built["id"]] and actual == (params + b"\x7f", b"\x7f"),
               "missing or invalid Wasm return pointer")
        return {**describe(function), "result_abi": "indirect"}
    expect(actual == (params, abi(results)), "Wasm signature differs from Goose ABI")
    return describe(function)


def describe(function):
    product = function.get("product") or function.get("built")
    rows = dict([function["row_result"]]) if "row_result" in function else {}
    results = ["u8[:]" if function.get("slice_result") == i else rows[i] if i in rows else
               product["name"] if product and i == product["id"] else TYPES[i][0]
               for i in function["results"]]
    return {"name": function["function"], "results": results,
            "parameters": [parameter_name(function, i) for i in function["params"]]}


# First two unsigned comparisons of the single-argument resolver.
# This locates a candidate. The complete body is encoded and executed.
PAGE_PREFIX = bytes.fromhex("20 00 23 07 49 20 00 23 06 4f 72 04 40")
PAGE_RETURN = bytes.fromhex("20 00 0f 0b")


def saves_page_mark(reader):
    """A library with paged arrays can save both globals on a scalar entry."""
    # global.get 1, local.set sp, global.get 8, local.set mark.
    # Recognize instructions at the body boundary, never within immediates.
    head = reader.data[reader.i:reader.i + 8]
    return (len(head) == 8 and head[:3] == b"\x23\x01\x21" and head[3] < 128
            and head[4:7] == b"\x23\x08\x21" and head[7] < 128 and head[3] != head[7])


# Buffer, first byte, byte count and source location.
APPEND_SIGNATURE = b"\x7f\x7f\x7f\x7f", b""


def helper_signature(actual):
    if actual == (b"\x7f", b"\x7f"):
        return {"name": "$resolve_pages", "runtime": True, "parameters": ["i32"], "results": ["i32"]}
    if actual == (b"\x7f\x7f", b"\x7f"):
        return {"name": "$resolve", "runtime": True, "parameters": ["i32", "i32"], "results": ["i32"]}
    if actual == APPEND_SIGNATURE:
        return {"name": "$append", "runtime": True, "parameters": ["i32"] * 4, "results": []}
    expect(actual == (b"\x7f\x7f", b""), "unexpected forwarding helper signature")
    return {"name": "$forward", "runtime": True, "parameters": ["i32", "i32"], "results": []}


def output_imports(parsed):
    """Use one-based indices. Zero denotes a stream not imported here."""
    indices = []
    for field in (b"gs_os_write_stdout", b"gs_os_write_stderr"):
        found = [i for i, (module, key, _) in enumerate(parsed.function_imports)
                 if module == b"env" and key == field]
        expect(len(found) <= 1, "ambiguous output import")
        if found:
            i, = found
            expect(i < 128 and parsed.function_imports[i][2] == (b"\x7e", b""),
                   "expected a single-group stream import taking one packed byte view")
        indices.append(1 + found[0] if found else 0)
    return indices


def initialized_output(parsed, function):
    """The compiler calls its first defined function after initializing module data."""
    from .startup import simulate
    addresses = [item["address"] for item in function["output_globals"]]
    return simulate(parsed, parsed.imported, views=addresses)["views"]


def aggregate_loops(data, index, *, require_array, loops=3):
    """Check every loop site and, for depth queries alone, one direct array site.

    This extra restriction applies only to a recursive caller of recursive
    queries. Walk instruction boundaries in the validated integer body.
    A loop has one child site and one final backedge, as in W.single_edge.
    """
    reader = Reader(data)
    depth = 0
    loop = None
    backedge = False
    sites = []
    array = False
    while True:
        op = reader.byte()
        if op in (2, 3, 4):  # block, loop, if
            kind = reader.byte()
            expect(kind == 0x40 or op == 4 and kind in (0x7e, 0x7f), "unexpected aggregate block type")
            depth += 1
            if op == 3:
                expect(loop is None, "nested aggregate loop")
                loop = depth
                backedge = False
                sites.append(0)
        elif op == 11:
            if not depth:
                break
            if loop == depth:
                expect(backedge, "missing aggregate backedge")
                loop = None
            depth -= 1
        elif op in (12, 13):  # br, br_if
            label = reader.u32()
            if loop == depth - label:
                expect(op == 12 and label == 0 and reader.data[reader.i:reader.i+1] == b"\x0b",
                       "unexpected aggregate backedge")
                backedge = True
        elif op == 16:
            if reader.u32() == index:
                if loop is None:
                    expect(require_array and not sites and not array, "unexpected recursive array call")
                    array = True
                else:
                    sites[-1] += 1
        elif 0x20 <= op <= 0x24:
            reader.u32()
        elif 0x28 <= op <= 0x3e:
            reader.u32()
            reader.u32()
        elif op in (0x41, 0x42):
            while reader.byte() & 128:
                pass
        else:
            expect(op in (0, 5, 0x1a, 0x1b) or 0x45 <= op <= 0xc4, "unsupported aggregate instruction")
    reader.done()
    expect(array == require_array, "missing recursive array call")
    expect(sites == [1] * loops, "expected one recursive child in each aggregate loop")


def updating_scan(data, frame):
    """Check the caller loop before W.enter_scan budgets its visits.

    Count jumps by target label. A jump to a block inside the loop is
    neither a continue nor an exit. Only the frame call in this loop can
    be replaced by the two-argument linked query.
    """
    from .linkage import direct_calls
    starts = []
    direct_calls(data, 0, len(data), starts)
    depth, loop = 0, None
    sites = []
    for k, i in enumerate(starts):
        op = data[i]
        if op in (2, 3, 4):  # block, loop, if
            depth += 1
            if op == 3:
                # Pin the signed cursor test and its exit label.
                expect(loop is None and not sites and data[i + 1] == 0x40
                       and k + 5 < len(starts) and data[starts[k + 1]] == 0x20
                       and data[starts[k + 2]:starts[k + 5]] == b"\x41\x00\x48\x0d\x01",
                       "expected one signed field loop in an updating scan")
                cursor = Reader(data[starts[k + 1] + 1:]).u32()
                loop = depth
        elif op == 11:
            if not depth:
                break
            if loop == depth:
                expect(data[starts[k - 1]:i] == b"\x0c\x00", "missing final scan backedge")
                loop = None
            depth -= 1
        elif op == 16 and Reader(data[i + 1:]).u32() == frame:
            expect(loop is not None, "frame call outside the updating scan")
            sites.append("frame")
        elif loop is not None:
            expect(op not in (14, 15), "unexpected control transfer in an updating scan")
            if op in (33, 34) and Reader(data[i + 1:]).u32() == cursor:  # local.set, local.tee
                sites.append(("cursor", op, depth - loop))
            if op in (12, 13):  # br, br_if
                label = Reader(data[i + 1:]).u32()
                if label >= depth - loop:
                    sites.append((op, depth - loop, label))
    # A single unconditional cursor assignment must precede the padding
    # continue, the query, both breaks and the final backedge.
    expect(sites == [(13, 0, 1), ("cursor", 33, 0), (12, 1, 1), "frame",
                     (12, 3, 4), (12, 2, 3), (12, 0, 0)],
           "unexpected updating scan branches, cursor or frame call")


def scan_bindings(functions):
    """A guarded scan and its callers must agree on both table roles."""
    scans = [fn for fn in functions if "guarded_scan" in fn]
    if not scans:
        return {}
    root = functions[0]
    result = {}
    if root.get("guarded_scan", {}).get("updating") is True:
        # The outer Boolean caller and the scan below its frame query
        # each need their own loop theorem on different code.
        expect(len(scans) == 2 and any("frame" in fn for fn in functions[1:])
               and scans[1]["root"] != root["root"], "expected two distinct guarded scans")
        result["entry_scan"] = scans.pop(0)
    expect(len(scans) == 1 and "updating" not in scans[0]["guarded_scan"],
           "expected a single guarded scan declaration")
    result["scan"] = scans[0]
    for scan in result.values():
        check_scan(root, scan)
    return result


def check_scan(root, scan):
    # A scan can call a recursive size query, but its enclosing walk
    # cannot also use the aggregate recursion schedule.
    expect("fold" not in root and "descent" not in root, "recursive caller of a guarded scan")
    plan = scan["guarded_scan"]
    slots = [*scan["slots"], *plan["slots"], plan["state"], plan["owner"], plan["result"]]
    expect(len(plan["slots"]) >= 2 and len(slots) == len(set(slots))
           and all(type(i) is int and i >= 0 for i in slots), "invalid guarded scan locals")
    expect(scan.get("projected") and scan["params"] == root["params"] == [scan["projected"]["id"], 5]
           and len(scan["slots"]) == 2 and scan["results"] == [1]
           and root.get("walk") and scan.get("walk") == [scan["slots"][0], root["walk"][1]]
           and scan.get("revision") is not None and scan["revision"] == root.get("revision")
           and scan["revision"] != root["walk"][1] and not scan.get("fold") and not scan.get("descent"),
           "guarded scan receiver, key or traversal differs from caller")


def audit_layout(module, target, functions):
    """Recompute all named extents and ABI shapes from the saved module."""
    parsed = layout(module)
    scans = scan_bindings(functions) if target.get("nested") else {}
    expect(scans.keys() == target.keys() & {"entry_scan", "scan"}, "unexpected guarded scan binding")
    for key, scan in scans.items():
        matches = [entry for entry in [target, *target["callees"]]
                   if entry["function_index"] == target[key]]
        expect(len(matches) == 1 and not matches[0].get("runtime")
               and all(matches[0][k] == v for k, v in describe(scan).items())
               and (matches[0] is target) == (scan is functions[0]),
               "saved scan differs from captured declaration")
    expect(("cursor" in target) == (bool(target.get("nested")) and "receiver_walk" in functions[0]),
           "receiver walk differs from captured declaration")
    expect(("descent" in target) == ("descent_query" in functions[0]),
           "recursive receiver query differs from captured declaration")
    output = functions[0].get("output", False)
    if functions[0].get("output_globals"):
        expect(output and target.get("output_globals") == initialized_output(parsed, functions[0]),
               "output global differs from initialized module")
        helpers = target.get("callees", [])
        expect(len(helpers) == 1 and helpers[0].get("runtime") and helpers[0]["name"] == "$resolve"
               and target.get("empty_channels") and target.get("calls")
               and all(call == [helpers[0]["function_index"], 2] for call in target["calls"]),
               "invalid global output resolver")
    else:
        expect("output_globals" not in target, "unexpected output globals")
        if output:
            expect(not target.get("calls") and not target.get("callees"), "unexpected output helper")
    traced = "trace" in functions[0]
    reported = "report" in functions[0]
    if reported:
        # The name of the reporter is only known to the checked IR. Bind the
        # index to a defined function with its signature that is not quoted.
        index = target.get("report")
        reader, actual, _ = parsed.body(index)
        expect(actual == (b"\x7f\x7e\x7e", b"") and index not in
               [e["function_index"] for e in [target, *target.get("callees", [])]],
               "error reporter differs from the module")
    else:
        expect("report" not in target, "unexpected error reporter")
    if output or traced:
        expect(target.get("streams") == output_imports(parsed), "output import mapping differs from the module")
    else:
        expect("streams" not in target, "unexpected output import mapping")
    for image in target.get("static_views", []):
        fn = functions[0]
        tag = (fn["results"] == [5] and fn.get("projected") and not fn.get("emission")
               and not fn.get("link") and not fn.get("product"))
        beside = bool(fn.get("projected")) and "position" in (fn.get("writer") or {})
        deferred = bool((fn.get("writer") or {}).get("deferred"))
        plain = set(fn.get("writer") or {}) == {"name", "id", "element"}
        fragment = bool(fn.get("emission", {}).keys() & {"sequence", "steps"}) or deferred or plain
        expect((output or traced or reported or tag or beside or fragment
                or fn["results"] in ([1], [12], [fn.get("slice_result", -1)]))
               and (not fn.get("writer") or beside or deferred or plain)
               and not fn.get("reference") and (fn.get("revision") is None or "record" in fn.get("emission", {}))
               and image == parsed.image(image["address"], len(image["bytes"])),
               "saved byte view differs from the module data section")
    for image in target.get("growth_images", []):
        expect(functions[0].get("writer", {}).get("record") and
               image == parsed.image(image["address"], len(image["bytes"])),
               "saved growth literal differs from the module data section")
    if "static_data" in target:
        image = target["static_data"]
        expect(functions[0].get("writer") and image == parsed.image(image["address"], len(image["bytes"])),
               "saved literal differs from the module data section")
    step = parsed.variable_step([target, *target.get("callees", [])]) if holds_variables(functions[0]) else None
    expect(target.get("variable_step") == step, "offsets of the module variables do not fit the code")
    if joined := joined_records(functions[0]):
        # The machine lists the fields of these records one after the other.
        expect(not holds_variables(functions[0]) and "result_abi" not in target,
               "unsupported code beside several written records")
        records, positions = projected_records(functions[0]), record_positions(functions[0])
        entered = {entry["function_index"] for entry in [target, *target.get("callees", [])]}
        resolvers = set()
        for i in entered:
            reader, _, _ = parsed.body(i)
            # Without a mapped page, this start returns the argument.
            if target.get("empty_pages") and reader.data[reader.i:].startswith(PAGE_PREFIX + PAGE_RETURN):
                resolvers.add(i)
        stays_inside(parsed.checked, target["function_index"], {positions[i]: records[i]["bytes"] for i in joined}, entered,
                     target.get("empty_channels") is True, resolvers)
    pages = False
    for position, entry in enumerate([target, *target.get("callees", [])]):
        reader, actual, fields = parsed.body(entry["function_index"])
        for key, value in fields.items():
            expect(entry[key] == value, f"saved function boundary or ABI mismatch at {key}")
        if position and entry.get("runtime"):
            if entry["name"] == "$resolve_pages":
                expect(reader.data[reader.i:].startswith(PAGE_PREFIX), "unexpected page resolver prefix")
                pages = True
            else:
                expect(functions[0].get("writer") or target.get("empty_channels"),
                       "missing runtime forwarding assumption")
            expect(all(entry[key] == value for key, value in helper_signature(actual).items()),
                   "invalid runtime helper binding")
            continue
        pages |= saves_page_mark(reader)
        # An overloaded call may share a name with the root or other
        # callees. Match the parameter types before comparing ABI slots.
        candidates = functions[:1] if position == 0 else functions[1:]
        names = {key: entry[key] for key in ("name", "parameters", "results")}
        candidates = [fn for fn in candidates if describe(fn) == names]
        expect(candidates, "function name or signature differs from captured declaration")
        verified = checked_signature(candidates[0], actual)
        expect(verified.get("result_abi") == entry.get("result_abi"), "wrong record result ABI")
    cursor = {"bytes": 16, "slice_offset": 0, "position_offset": 8}
    expect(target.get("record") == (cursor if functions[0].get("reference") else None),
           "saved record does not match the cursor ABI")
    expect(target.get("empty_pages", False) is pages, "page resolver assumption mismatch")
    if pages:
        parsed.check_pages()
