"""Locate and quote a checked Wasm32 function from a goosew library build.

The Bend encoder checks the quoted instruction tree against the raw bytes.
The section boundaries, symbol association, function type and ABI are trusted.
"""

from dataclasses import dataclass
from itertools import accumulate, product
from pathlib import Path
import re

from . import procedure
from .capture import (TEXT_LIMIT, array_pair, by_value, called_queries, capture_root, chain, holds_variables, joined_records, leaves, limited_queries, nested_entry, nested_queries,
                      new_columns, offset_base, ordinal_shift, output_bytes, packed_bytes, places, projected_records, read_only, record_positions, row,
                      self_calls, value_positions, vector_probe)
from .known import ANSWERS, before, known_needs, taken_as
from .layout import (APPEND_SIGNATURE, PAGE_PREFIX, aggregate_loops, checked_signature, expect, helper_signature,
                     initialized_output, output_imports, saves_page_mark, scan_bindings, skip_body, updating_scan)
from .loops import compiled_shape, local_width, source_shape, stores_words
from .obligations import offset_cases


def locate(ir, function, source, indices, module):
    """Select the binding derived from the checked IR and actual import count."""
    root = function["root"]
    name = function["function"]
    decl = row(ir["nodes"], root)
    token = row(ir["tokens"], decl["token"])
    # Bind the original spelling, including imports through links. Offline
    # replay must be independent of the current filesystem.
    expect(root in indices and token["text"] == name and token["source"] == function["source"]
           and Path(ir["sources"][token["source"]]) == source, "function not found in build")
    body, signature, meta = module.body(indices[root])
    reference = function["reference"]
    ref_id = reference["id"] if reference else None
    if reference:
        layout = ir["types"][reference["element"]]
        fields = [ir["nodes"][i] for i in reference["fields"]]
        expect(ir["pointer_bytes"] == 4 and ir["types"][ref_id]["size"] == 4
               and layout["size"] == 16 and [f["integer"] for f in fields] == [0, 8]
               and all(ir["types"][f["type_id"]]["size"] == 8 for f in fields),
               "unsupported Wasm32 cursor layout")

    for record in projected_records(function):
        if record.get("variables"):
            continue  # The machine doesn't pass this record.
        expect(ir["pointer_bytes"] == 4
               and ir["types"][record["id"]]["size"] == (record["bytes"] if by_value(record) else 4),
               "expected a Wasm32 record reference")
    if writer := function.get("writer"):
        expect(ir["pointer_bytes"] == 4 and ir["types"][writer["id"]]["size"] == 4
               and ir["types"][writer["element"]]["size"] == 24,
               "unsupported Wasm32 dynamic buffer layout")
    if product := function.get("product"):
        record = ir["types"][product["id"]]
        fields = [ir["nodes"][i] for i in product["fields"]]
        expect(ir["pointer_bytes"] == 4 and record["size"] == 16
               and [f["integer"] for f in fields] == [0, 8]
               and [f["type_id"] for f in fields] == [12, 5]
               and all(ir["types"][f["type_id"]]["size"] == 8 for f in fields),
               "unsupported result record layout")

    if ir["nodes"][root]["flags"] & 4:
        expect(meta["exports"] == [name], "expected default export name")
    return body, {**meta, **checked_signature(function, signature)}


PLAIN = {
    0x00: "Unreachable", 0x0f: "ReturnOne", 0x87: "ShrS64", 0x75: "ShrS32",
    0x1b: "Select", 0x80: "DivU64", 0x81: "RemS64", 0x82: "RemU64",
    0x1a: "Drop", 0x7a: "Ctz64", 0x7c: "Add64", 0x7e: "Mul64", 0x7f: "DivS64",
    0xbe: "From32", 0xbf: "From64", 0xbc: "To32", 0xbd: "To64", 0xb6: "Demote", 0xbb: "Promote",
    0x6b: "Sub32", 0x76: "Shr32", 0x74: "Shl32", 0xc1: "Extend16",
    0xac: "ExtendS32", 0xad: "Extend32", 0x86: "Shl64", 0x83: "And64", 0x84: "Or64", 0x85: "Xor64", 0x72: "Or32",
    0x6a: "Add32", 0x6c: "Mul32", 0x73: "Xor32", 0xa7: "Wrap64", 0xc0: "Extend8",
    0x5b: "FEq32", 0x5c: "FNe32", 0x5d: "FLt32", 0x5e: "FGt32", 0x5f: "FLe32", 0x60: "FGe32",
    0x61: "FEq64", 0x62: "FNe64", 0x63: "FLt64", 0x64: "FGt64", 0x65: "FLe64", 0x66: "FGe64",
    0x46: "Eq32", 0x47: "Ne32", 0x49: "Lt32", 0x4b: "Gt32", 0x4d: "Le32", 0x4f: "Ge32",
    0x45: "Eqz32", 0x50: "Eqz64", 0x51: "Eq64", 0x52: "Ne64", 0x54: "Lt64", 0x56: "Gt64",
    0x48: "LtS32", 0x4a: "GtS32", 0x4c: "LeS32", 0x4e: "GeS32",
    0x53: "LtS64", 0x55: "GtS64", 0x57: "LeS64",
    0x58: "Le64", 0x59: "GeS64", 0x5a: "Ge64", 0x71: "And32", 0x7d: "Sub64", 0x88: "Shr64",
}
INDEXED = {0x20: "Get", 0x21: "Set", 0x22: "Tee", 0x0c: "Br", 0x0d: "BrIf"}


def groups(index):
    expect(0 <= index < 16384, "unsupported two-group immediate")
    return f"W.Groups{{{index % 128}n, {index // 128}n}}"


@dataclass
class Static:
    flags: set
    ranges: set
    empty_views: bool = False
    views: set | None = None
    streams: list | None = None
    # The addresses of the module variables that the function observes.
    variables: frozenset = frozenset()
    # Quote a load and a store of the same eight bytes as one copy.
    copies: bool = False
    # The longest text that a constant may name.
    longest: int = 48
    # A local append executes memory.copy even on an empty slice.
    empty_limit: int | None = None
    # Direct static copies in a procedure need the same data check as packed views.
    frame_copies: set | None = None


def longest_text(evidence, messages):
    """The most bytes that a packed view may name in this code.

    An integer such as 2^38 + 3 has the shape of a long view, so only a
    source that spells a long text allows one. Stream payloads and error
    messages can come from a global.
    """
    if messages:
        return TEXT_LIMIT
    strings = {n["token"] for n in evidence["nodes"] if n["kind"] == 14}
    return max([48, *(len(output_bytes(t["text"])) for t in evidence["tokens"] if t["id"] in strings)])


def short_negative(*groups):
    """Keep the original group count and make the last sign bit explicit."""
    low = ", ".join(f"{p & 127}n" for p in groups[:-1])
    return f"Negative32{{[{low}], {groups[-1] - 64}n}}"


def instruction(r, op, images=None, byte_result=False, runtime=False):
    if op in PLAIN:
        return PLAIN[op] + "{}"
    if op in INDEXED:
        index = r.byte()
        expect(index < 128, "multi-byte local or label index")
        return f"{INDEXED[op]}{{{index}n}}"
    if op in (0x23, 0x24):
        tag = {(0x23, 1): "ReadSP", (0x24, 1): "WriteSP", (0x23, 0): "ReadFrame",
               (0x24, 0): "WriteFrame", (0x23, 3): "ReadChannels", (0x24, 3): "WriteChannels", (0x23, 10): "ReadLimit", (0x23, 11): "ReadAliases",
               (0x23, 5): "ReadBuckets", (0x24, 5): "ResetBuckets",
               (0x23, 6): "ReadPageEnd", (0x24, 6): "ResetPageEnd",
               (0x23, 7): "ReadPageStart", (0x24, 7): "ResetPageStart",
               (0x23, 8): "ReadMark", (0x24, 8): "RestoreMark",
               (0x24, 11): "RestoreAliases"}.get((op, r.byte()))
        expect(tag, "unsupported global")
        return tag + "{}"
    if op in (0x3f, 0x40):
        expect(r.byte() == 0, "expected default memory")
        return "Pages{}" if op == 0x3f else "Grow{}"
    if op == 0xfc:
        operation = r.u32()
        if operation == 11:
            expect(r.byte() == 0, "expected local memory.fill")
            return "Fill{}"
        expect(operation == 10 and r.take(2) == bytes([0, 0]), "expected local memory.copy")
        return "Copy{}"
    if op == 0x41:
        n = r.byte()
        # Both views encode exactly the same i32.const. Unsigned byte and u32
        # expressions use the integer view for 0 and 1 as well.
        if n in (0, 1) and not byte_result:
            return "True32{}" if n else "False32{}"
        if n < 64 or (192 <= n <= 255 and r.data[r.i:r.i+1] == b"\0"):
            if n >= 192:
                r.byte()
            return f"Small32{{{n & 127}n}}"
        if n == 127:
            return "MinusOne{}"
        if n < 128:
            return short_negative(n)
        second = r.byte()
        if second == 1:
            return "Mask32{}" if n == 255 else f"Small32{{{n}n}}"
        # Small modules place their first global at 1024. Static32
        # records a zero high group there, including sign-padded LEBs.
        if images and ((n & 127) + ((second & 127) << 7)) in images.flags:
            if second < 64 or second >= 192 and r.data[r.i:r.i+1] == b"\0":
                if second >= 192:
                    r.byte()
                return f"Static32{{{n & 127}n, {second & 127}n, 0n}}"
        if images and ((n & 127) + ((second & 127) << 7)) in images.variables:
            if second < 64 or second >= 192 and r.data[r.i:r.i+1] == b"\0":
                if second >= 192:
                    r.byte()
                return f"Variable32{{{n & 127}n, {second & 127}n, 0n}}"
        if 2 <= second < 64:
            return f"Large32{{{groups((n & 127) + (second << 7))}}}"
        if second >= 192 and r.data[r.i:r.i+1] == b"\0":
            r.byte()
            if byte_result:
                # The third group pads the sign. Use the same compact
                # representation as the source for a u32 result.
                return f"Literal32{{[{n & 127}n, {second & 127}n]}}"
            return f"Large32{{{groups((n & 127) + ((second & 127) << 7))}}}"
        if 64 <= second < 128:
            return short_negative(n, second)
        expect(second >= 128, "unsupported i32.const")
        third = r.byte()
        if 64 <= third < 128:
            return short_negative(n, second, third)
        if third >= 128:
            parts = [n & 127, second & 127, third & 127]
            fourth = r.byte()
            parts.append(fourth & 127)
            if fourth >= 128:
                top = r.byte()
                expect(top < 8 or 120 <= top < 128, "invalid signed i32 high group")
                if top:
                    parts.append(top & 15)
            else:
                if fourth >= 64:
                    return short_negative(n, second, third, fourth)
                if fourth == 0:
                    parts.pop()
            return "Literal32{[" + ", ".join(f"{p}n" for p in parts) + "]}"
        address = (n & 127) + ((second & 127) << 7) + (third << 14)
        if images and 0 < third < 64 and address in images.flags:
            return f"Static32{{{n & 127}n, {second & 127}n, {third}n}}"
        if images and 0 < third < 64 and address in images.variables:
            return f"Variable32{{{n & 127}n, {second & 127}n, {third}n}}"
        if (n, second, third) == (255, 255, 3):
            return "Mask16{}"
        # A scalar in this range requires no data segment. Only the
        # static view is allowed to supply an address to a memory copy.
        expect(0 < third < 64, "unsupported i32.const")
        if images is not None and r.data[r.i:r.i+1] == b"\x41" and r.i + 2 <= len(r.data):
            # One byte holds the length of a copied text. The next group of a
            # longer number would be missed.
            width = r.data[r.i+1]
            images.ranges.add((address, width))
            if (images.frame_copies is not None and 0 < width <= 48
                    and r.data[r.i+2:r.i+6] == b"\xfc\x0a\x00\x00"):
                images.frame_copies.add((address, width))
            return f"Static32{{{n & 127}n, {second & 127}n, {third}n}}"
        return f"Literal32{{[{n & 127}n, {second & 127}n, {third}n]}}"
    if op == 0x42:
        n = 0
        for shift in range(0, 64, 7):
            byte = r.byte()
            n |= (byte & 127) << shift
            if byte < 128:
                if byte & 64:
                    n -= 1 << (shift + 7)
                break
        else:
            raise ValueError("invalid i64 immediate")
        expect(-(1 << 63) <= n < 1 << 63, "out-of-range i64.const")
        if 0 <= n < 128:
            return "Count64{}" if n == 32 else f"Const64{{{n}n}}"
        if 128 <= n < 8192:
            return f"Extended64{{{groups(n)}}}"
        # A power of two used directly by i64.and is a mask, and one that is
        # compared is a number. Neither is an address.
        mask = n & (n - 1) == 0 and r.data[r.i:r.i+1] in (b"\x83", *(bytes([op]) for op in range(0x51, 0x5b)))
        if images and images.empty_views and 8192 <= n < 1 << 20 and not mask:
            expect(images.empty_limit is None or n <= images.empty_limit, "empty text source outside initial memory")
            return f"EmptyView{{{n & 127}n, {n >> 7 & 127}n, {n >> 14}n}}"
        if images and images.views is not None and 1 <= n >> 32 <= images.longest:
            address, width = n & 0xFFFFFFFF, n >> 32
            if address < 1 << 20:
                images.views.add((address, width))
                return f"StaticView{{{address & 127}n, {address >> 7 & 127}n, {address >> 14}n, {width}n}}"
        if n > 0 and n & (n - 1) == 0:
            return f"Power64{{{n.bit_length() - 1}n}}"
        power = -n if n < 0 else n + 1
        if power & (power - 1):
            # Quote the low 64 bits. Encode.bend restores sign extension
            # and checks the length and payloads against the module.
            bits = n % (1 << 64)
            payloads = [f"{bits >> i & 127}n" for i in range(0, bits.bit_length(), 7)]
            return "Magnitude64{[" + ", ".join(payloads) + "]}"
        expect(power & (power - 1) == 0, "unsupported i64.const")
        return f"Boundary64{{{n < 0}{{}}, {power.bit_length() - 1}n}}"
    if op in (0x2f, 0x3b):
        hint = r.u32(), r.u32()
        if op == 0x3b and hint == (1, 0):
            return "StoreHalf{}"
        if op == 0x2f and hint == (1, 0):
            return "LoadU16{}"
        expect(hint == (0, 0), "expected unaligned halfword access")
        return "LoadPair{}" if op == 0x2f else "StorePair{}"
    if op == 0x2c:
        expect((r.u32(), r.u32()) == (0, 0), "unsupported signed i8 load")
        return "LoadS8{}"
    if op == 0x2e:
        expect((r.u32(), r.u32()) == (1, 0), "unsupported signed i16 load")
        return "LoadS16{}"
    if op in (0x38, 0x39):
        expect((r.u32(), r.u32()) == (op - 0x36, 0), "unsupported floating-point store")
        return "StoreF32{}" if op == 0x38 else "StoreF64{}"
    if op in (0x28, 0x36):
        align, offset = r.u32(), r.u32()
        if runtime and op == 0x28 and align == 0 and offset < 128:
            # The length of an inline field of a packed record. The
            # model has no such buffer, so running this load is a fault.
            return f"Unread{{{offset}n}}"
        if (align, offset) == (0, 0):
            return "LoadBytes32{}" if op == 0x28 else "StoreBytes32{}"
        expect(align == 2 and offset in (0, 4, 8, 12, 16, 20), "unsupported i32 field access")
        tag = "Load32" if op == 0x28 else "Store32"
        return f"{tag}{{{offset}n}}"
    if op in (0x29, 0x37, 0x2d, 0x3a):
        align, offset = r.u32(), r.u32()
        wide = op in (0x29, 0x37)
        if wide and (align, offset) == (0, 0):
            return "LoadBytes64{}" if op == 0x29 else "StoreBytes64{}"
        expect(align == (3 if wide else 0), "expected natural alignment hint")
        if not offset:
            return {0x29: "Load64{}", 0x37: "Store64{}", 0x2d: "Load8{}", 0x3a: "StoreByte{}"}[op]
        if op == 0x37 and offset == 8:
            return "StoreNext64{}"
        tag = "LoadField" if op in (0x29, 0x2d) else "StoreField"
        return f"{tag}{{{wide}{{}}, {groups(offset)}}}"
    raise ValueError(f"Wasm capture: unsupported opcode 0x{op:02x} at byte {r.base+r.i-1}")


def quote_sequence(ops, tail="W.End{}"):
    return "".join(op + ",\n    " for op in ops) + tail + "}" * len(ops)


def frame_amount(lo, hi):
    expect(0 <= lo < 128 and lo % 8 == 0 and 2 <= hi < 128, "unsupported frame allocation")
    return lo + hi * 128


def list_patterns():
    """The fixed code that opens a local array, as written by Encode.open_list and Encode.instr."""
    names = {"copy", "header", "block", "low", "size", "none"}
    seen = set()

    def part(text):
        out = b""
        for word in text.split():
            if word in names or word in ("count", "line", "channels", "memory", "full", "source", "segment"):
                shape = {"source": rb"[\x20\x22]", "line": rb"[\x80-\xff]{0,3}[\x00-\x7f]", "count": rb"[\x00-\x01]"}.get(
                    word, rb"[\x00-\x7f]" if word in names else rb"[\x80-\xff]?[\x00-\x7f]")
                out += b"(?P=" + word.encode() + b")" if word in seen else b"(?P<" + word.encode() + b">" + shape + b")"
                seen.add(word)
            else:
                out += re.escape(bytes.fromhex(word))
        return out

    enlarge = ("3f00411074 4b0440 20 block 411076 20 block 41ffff03714545 6a3f006b4000417f460440"
               " 41 line 10 memory 000b0b ")
    opened = part("2303 22 block 23084f0440 41 line 10 channels 000b 20 block 41016a24032309 20 block 41046c6a 22 block"
                  " 280200 21 low 20 block 280204 22 block " + enlarge +
                  "20 block 41106b21 block 20 copy 41004118fc0b00 20 copy 20 low 360200 20 copy 20 block 360208"
                  " 20 block 4100360204 20 block 20 low 360208 20 copy 280208 20 low 360200 20 copy 2802082802001a"
                  " 41 count 21 size 20 header 2802082802001a 4100ad 21 none 20 header 280208 22 block 280200 22 low"
                  " 20 block 28020849 20 low 20 block 4b72 20 none 20 block 20 low 6bad56720440 41 line 10 full 000b"
                  " 20 low 20 none a76a 22 block " + enlarge +
                  "20 header 4100360210 20 header 20 block 360200 20 header 20 size 360204")
    seen.clear()
    ready = part("20 header 20 size 36020c 20 header 4100360214 20 header 280208 20 block 360200")
    # The contiguous append reads the same source twice. It can start
    # either by saving the operand in a local or by reading that local.
    seen.clear()
    names.update({"view", "word", "length", "after"})
    append = part("source view 422088a721 length 20 header 28021445047f 20 header 28020405"
                  " 20 header 41 line 10 segment 422088a70bad 20 length ad7c22 word"
                  " 42ffffffff0f560440 41 line 10 full 000b 20 word a721 size 20 length ad42017e21 word"
                  " 20 header 28020822 block 28020022 low 20 block 28020849 20 low 20 block 4b72"
                  " 20 word 20 block 20 low 6bad56720440 41 line 10 full 000b"
                  " 20 low 20 word a76a22 after " + enlarge.replace("block", "after") +
                  "20 low 20 view a720 length fc0a0000 20 block 20 after 360200 20 header 20 size 360204")
    return tuple(re.compile(code, re.DOTALL) for code in (opened, ready, append))


OPEN_LIST, LIST_READY, APPEND_TEXT = list_patterns()


def open_list(r, local_text=False):
    """Quote a local array operation, starting one byte before the reader."""
    found = OPEN_LIST.match(r.data, r.i - 1)
    if found:
        tag = "OpenList"
        names = ("copy", "header", "block", "low", "size", "none", "count")
        calls = ("channels", "memory", "full")
    elif local_text and (found := APPEND_TEXT.match(r.data, r.i - 1)):
        tag = "AppendText"
        names = ("source", "view", "header", "length", "word", "size", "block", "low", "after")
        calls = ("segment", "memory", "full")
    elif found := LIST_READY.match(r.data, r.i - 1):
        r.i = found.end()
        return "W.Step{W.ListReady{" + ", ".join(f"{found[k][0]}n" for k in ("header", "size", "block")) + "}"
    else:
        return None
    line = [b & 127 for b in found["line"]]
    # Encode.magnitude adds a last empty group exactly where the sign bit needs one.
    if len(line) > 1 and line[-1] == 0:
        line.pop()
    expect(line[-1] < 64 or len(line) < len(found["line"]), "unsupported source line")
    indices = [found[k][0] if len(found[k]) == 1 else found[k][0] & 127 | found[k][1] << 7 for k in calls]
    locals_ = ", ".join(f"{found[k][0]}n" for k in names)
    quote = (f"{tag}{{{locals_}, [{', '.join(f'{x}n' for x in line)}], "
             f"{', '.join(groups(index) for index in indices)}}}")
    r.i = found.end()
    return f"W.Step{{W.{quote}"


def sequence(r, call, stop=0x0b, local_depth=None, images=None, byte_result=False, cuts=None, *, entry=True,
             idle=None, loop=False, pushes=None,
             runtime=False, word_last=(), local_text=False):
    # idle collects the loops whose guard must fail on entry. Everything
    # after the exit branch of such a loop is quoted without a meaning.
    # pushes collects the branches of a push that a free row rules out: the
    # capacity of a segmented array and the move to a larger allocation.
    # In a value conditional, branches may target nested void blocks
    # without crossing the value-producing label.
    inner = None if local_depth is None else local_depth + 1

    def nested(stop, depth=inner, loop=False):
        return sequence(r, call, stop, depth, images, byte_result, cuts, entry=False, idle=idle, loop=loop, pushes=pushes,
                        runtime=runtime, word_last=word_last, local_text=local_text)

    ops = []
    starts = []
    stops = stop if isinstance(stop, tuple) else (stop,)
    while (op := r.byte()) not in stops:
        if cuts is not None:
            starts.append(r.i - 1)
        if op in (0x20, 0x22, 0x23) and (setup := open_list(r, local_text)):
            ops.append(setup)
        elif op in (2, 3):
            expect(r.byte() == 0x40, "expected empty block type")
            label = "Block" if op == 2 else "Loop"
            ops.append("W." + label + "{" + nested(11, loop=idle is not None and op == 3))
        elif op == 4:
            kind = r.byte()
            if pushes is not None and (
                    kind == 0x7f and ops[-3:] == ["W.Step{W.Load32{20n}", "W.Step{W.Small32{5n}", "W.Step{W.Eq32{}"]
                    or kind == 0x40 and len(ops) > 2 and ops[-1] == "W.Step{W.Gt32{}"
                    and all(o.startswith("W.Step{W.Get{") for o in ops[-3:-1])):
                body = skip_body(r, other=kind == 0x7f)
                expect(body, "empty growth branch")
                pushes.append(len(body))
                r.byte()
                quote = f"W.Step{{W.Unentered{{{byte_list(body)}}}, W.End{{}}}}"
                ops.append("W.If32{" + quote + ", " + nested(11, 0) if kind == 0x7f else "W.IfVoid{" + quote)
            elif kind == 0x40:
                yes = nested((5, 11))
                if r.data[r.i - 1] == 5:
                    no = nested(11)
                    ops.append("W.IfElse{" + yes + ", " + no)
                else:
                    ops.append("W.IfVoid{" + yes)
            else:
                expect(kind in (0x7f, 0x7e), "expected integer conditional")
                tag = "If32" if kind == 0x7f else "If64"
                yes = nested(5, 0)
                no = nested(11, 0)
                ops.append("W." + tag + "{" + yes + ", " + no)
        elif (op == 0x42 and r.data[r.i:r.i+2] == b"\0\x22" and
              r.data[r.i+3:r.i+6] == b"\x42\x7f\x85"):
            # Preserve the temporary index, which is a one-byte local.
            temp = r.data[r.i+2]
            expect(temp < 128, "multi-byte local in inverted mask")
            r.i += 6
            ops.append(f"W.Step{{W.Ones64{{{temp}n}}")
        elif op == 0x42 and r.data[r.i:r.i+3] == b"\x7f\x85\x83":
            # i64.const -1, i64.xor, i64.and. Both inputs are i64 and
            # Encode checks the original four bytes at this position.
            r.i += 3
            ops.append("W.Step{W.AndNot64{}")
        elif images and images.copies and op == 0x29 and r.data[r.i:r.i+5] == b"\0\0\x37\0\0":
            # An eight-byte row is moved from the frame to its place without
            # memory.copy. Encode checks the six bytes of both instructions.
            r.i += 5
            ops.append("W.Step{W.CopyEight{}")
        elif byte_result and op == 0x72 and r.data[r.i:r.i+4] == b"\x41\xff\x01\x71":
            # Encode checks the three instructions together. Keep ordinary
            # OR separate in helpers that accumulate a full 32-bit mask.
            r.i += 4
            ops.append("W.Step{W.ByteOr{}")
        elif op == 0x10:
            index = r.u32()
            expect(index < 16384, "unsupported function index")
            if images and images.streams and index + 1 in images.streams:
                ops.append(f"W.Step{{W.WriteBytes{{{groups(index)}}}")
            elif r.data[r.i:r.i+1] == b"\0":
                # Emitted failure handler followed by unreachable. Its
                # execution is a fault, so success requires skipping it.
                r.byte()
                ops.append(f"W.Step{{W.Abort{{{groups(index)}}}")
            else:
                arity = call(index)
                if arity is None:
                    # Unspecialized helpers are unconditionally a fault.
                    # A successful execution must bypass this call site.
                    ops.append(f"W.Step{{W.DeadCall{{{groups(index)}}}")
                else:
                    # A zero or one just before this call supplies its last
                    # argument. Keep the integer view for a numeric formal.
                    # Small32 and False32/True32 encode the same immediate.
                    if index in word_last and ops and ops[-1] in ("W.Step{W.False32{}", "W.Step{W.True32{}"):
                        n = int(ops[-1] == "W.Step{W.True32{}")
                        ops[-1] = f"W.Step{{W.Small32{{{n}n}}"
                    ops.append(f"W.Call{{{groups(index)}, {arity}n, callee{index}()")
        else:
            if local_depth is not None and op in (0x0c, 0x0d):
                expect(r.i < len(r.data) and r.data[r.i] < local_depth, "branch exits value conditional")
            # All three views encode i64.mul. Dynamic operands use the
            # full product. The interpreter checks the 2 in a doubling.
            if op == 0x7e and ops and ops[-1].startswith("W.Step{W.Get{"):
                double = len(ops) >= 2 and ops[-2] == "W.Step{W.Const64{2n}"
                view = "Double64{}" if double else "Product64{}"
            elif op == 0x7e and (loop or ops[-2:] == ["W.Step{W.Count64{}", "W.Step{W.Shr64{}"]):
                # A guard multiplies a literal by the length of a table.
                view = "Product64{}"
            elif op == 0x7e and ops and ops[-1] == "W.Step{W.Const64{1n}" and (
                    len(ops) < 2 or ops[-2] != "W.Step{W.Extend32{}"):
                # The identity view belongs to zero-extended byte counts.
                view = "Product64{}"
            else:
                at = r.i
                view = instruction(r, op, images, byte_result, runtime)
                # Keep the original read and tee. Quote just the aligned
                # positive two-byte constant and add as one checked step.
                if (entry and op == 0x41 and len(ops) == 2 and ops[0] == "W.Step{W.ReadFrame{}"
                        and ops[1].startswith("W.Step{W.Tee{") and r.data[r.i:r.i+1] == b"\x6a"
                        and not view.startswith(("Small32{", "False32{", "True32{"))):
                    raw = r.data[at:r.i]
                    # A high group with its sign bit set needs a zero byte behind it.
                    whole = len(raw) == 2 or len(raw) == 3 and raw[1] >= 192 and raw[2] == 0
                    expect(whole and view.startswith("Large32{"), "unsupported frame allocation")
                    size = frame_amount(raw[0] - 128, raw[1] & 127)
                    r.byte()
                    view = f"FrameAdd{{{groups(size)}}}"
            ops.append("W.Step{W." + view)
            if loop and view == "BrIf{1n}" and not any(o.startswith("W.Step{W.Unentered") for o in ops):
                if cuts is not None:
                    starts.append(r.i)
                body = skip_body(r)
                expect(body, "empty loop body")
                idle.append(len(body))
                ops.append(f"W.Step{{W.Unentered{{{byte_list(body)}}}")
    if cuts is not None and starts:
        # A suffix of any block is itself a complete W.Code. The block
        # delimiter belongs to the enclosing encoder's continuation.
        cuts.append((starts, r.i - 1, ops))
    return quote_sequence(ops)


def byte_list(data):
    return "[" + ", ".join(f"{n}n" for n in data) + "]"


def packed_images(entries):
    images = "W.Unknown{}"
    for item in reversed(entries):
        a = item["address"]
        data = byte_list(item["bytes"])
        images = f"W.Literals{{{a & 127}n, {a >> 7 & 127}n, {a >> 14}n, {data}, {images}}}"
    return images


@dataclass
class EncodingSplit:
    start: int
    end: int
    fragment: str

    @classmethod
    def choose(cls, cuts, offset, size, code):
        # Balance the two reductions by encoded length, even when the
        # largest block is nested inside a short prologue and epilogue.
        choices = ((start, end, ops, i) for starts, end, ops in cuts for i, start in enumerate(starts))
        # A repeated fragment would leave its place in the code open.
        for start, end, ops, i in sorted(choices, key=lambda x: abs(2 * (x[1] - x[0]) - size)):
            fragment = quote_sequence(ops[i:])
            if code.count(fragment) == 1:
                return cls(start - offset, end - offset, fragment)
        raise ValueError("Wasm capture: no unique encoding split")

    def proof(self, code, data, label):
        # Keep the fragment opaque to the prefix proof. The final law
        # still relates the entire executable tree to the raw byte span.
        expect(code.count(self.fragment) == 1, "ambiguous Wasm encoding split")
        first = code.replace(self.fragment, "last")
        prefix = "".join(f"{n}n <> " for n in data[:self.start])
        after = byte_list(data[self.end:])
        rest = byte_list(data[self.start:])
        helpers = f"""def {label}_first(last: W.Code) -> W.Code:
  {first}

def {label}_second() -> W.Code:
  {self.fragment}

def {label}_prefix(tail: List<&2,Nat>) -> List<&2,Nat>:
  {prefix}tail

def {label}_suffix_ok() -> {{E.emit({label}_second(),{after}) == {rest} : List<&2,Nat>}}:
  {{==}}

def {label}_prefix_ok(+last: W.Code) ->
  {{E.bytes({label}_first(last)) == {label}_prefix(E.emit(last,{after})) : List<&2,Nat>}}:
  {{==}}

def {label}_together(+whole: W.Code, +last: W.Code, same: {{{label}_first(last) == whole : W.Code}},
                     ok: {{E.emit(last,{after}) == {rest} : List<&2,Nat>}}) ->
  {{E.bytes(whole) == {label}_prefix({rest}) : List<&2,Nat>}}:
  %same : {{E.bytes(_) == {label}_prefix({rest}) : List<&2,Nat>}}
  %ok : {{E.bytes({label}_first(last)) == {label}_prefix(_) : List<&2,Nat>}}
  {label}_prefix_ok(last)

"""
        tree = f"{label}_first({label}_second())"
        proof = f"{label}_together({label}(),{label}_second(),{{==}},{label}_suffix_ok())"
        return helpers, tree, proof


# Keep the budget for the quote helpers separate from the mandatory
# whole-body byte equality. A control expression stays in one fragment.
ENCODING_PART = 1280
# The second half of a two-part proof lists its bytes and those behind it.
ENCODING_HALF = 2304


@dataclass
class EncodingChain:
    # Each part has one open continuation. Keep control expressions
    # (including their delimiters) wholly inside a part.
    start: int
    end: int
    ops: list
    edges: list

    @classmethod
    def choose(cls, cuts, offset, size, code):
        # The longest instruction sequence often sits inside a return block.
        # Minimize the largest reduction, including its enclosing code.
        def cost(info):
            starts, end, _ = info
            biggest = max(b - a for a, b in zip(starts, starts[1:] + [end]))
            return max(size - (end - starts[0]), biggest)

        starts, end, ops = min(cuts, key=cost)
        edges = [(0, starts[0] - offset)]
        for i, limit in enumerate(starts[1:] + [end]):
            if limit - offset - edges[-1][1] > ENCODING_PART and i > edges[-1][0]:
                edges.append((i, starts[i] - offset))
        edges.append((len(starts), end - offset))
        return cls(starts[0] - offset, end - offset, ops, edges)

    def proof(self, code, data, label):
        fragment = quote_sequence(self.ops)
        expect(code.count(fragment) == 1, "ambiguous Wasm encoding chain")
        outer = code.replace(fragment, "last")
        stop = len(self.edges) - 1
        defs = [f"""def {label}_rest{stop}() -> W.Code:
  W.End{{}}

def {label}_wire{stop}() -> List<&2,Nat>:
  {byte_list(data[self.end:])}

def {label}_done{stop}() ->
  {{E.emit({label}_rest{stop}(),{label}_wire{stop}()) == {label}_wire{stop}() : List<&2,Nat>}}:
  {{==}}

"""]
        for i in reversed(range(stop)):
            (j, a), (k, b) = self.edges[i:i+2]
            part = quote_sequence(self.ops[j:k], "last")
            prefix = "".join(f"{n}n <> " for n in data[a:b])
            defs.append(f"""def {label}_part{i}(last: W.Code) -> W.Code:
  {part}

def {label}_bytes{i}(tail: List<&2,Nat>) -> List<&2,Nat>:
  {prefix}tail

def {label}_rest{i}() -> W.Code:
  {label}_part{i}({label}_rest{i+1}())

def {label}_wire{i}() -> List<&2,Nat>:
  {label}_bytes{i}({label}_wire{i+1}())

def {label}_next{i}(+last: W.Code, +tail: List<&2,Nat>,
                      +whole: W.Code, +bytes: List<&2,Nat>,
                      code: {{{label}_part{i}(last) == whole : W.Code}},
                      data: {{{label}_bytes{i}(tail) == bytes : List<&2,Nat>}},
                      ok: {{E.emit(last,{label}_wire{stop}()) == tail : List<&2,Nat>}}) ->
  {{E.emit(whole,{label}_wire{stop}()) == bytes : List<&2,Nat>}}:
  %code : {{E.emit(_,{label}_wire{stop}()) == bytes : List<&2,Nat>}}
  %data : {{E.emit({label}_part{i}(last),{label}_wire{stop}()) == _ : List<&2,Nat>}}
  %ok : {{E.emit({label}_part{i}(last),{label}_wire{stop}()) == {label}_bytes{i}(_) : List<&2,Nat>}}
  {{==}}

def {label}_done{i}() ->
  {{E.emit({label}_rest{i}(),{label}_wire{stop}()) == {label}_wire{i}() : List<&2,Nat>}}:
  {label}_next{i}({label}_rest{i+1}(),{label}_wire{i+1}(),{label}_rest{i}(),{label}_wire{i}(),{{==}},{{==}},{label}_done{i+1}())

""")
        prefix = "".join(f"{n}n <> " for n in data[:self.start])
        defs.append(f"""def {label}_first(last: W.Code) -> W.Code:
  {outer}

def {label}_prefix(tail: List<&2,Nat>) -> List<&2,Nat>:
  {prefix}tail

def {label}_together(+last: W.Code, +tail: List<&2,Nat>,
                       +whole: W.Code, same: {{{label}_first(last) == whole : W.Code}},
                       ok: {{E.emit(last,{label}_wire{stop}()) == tail : List<&2,Nat>}}) ->
  {{E.bytes(whole) == {label}_prefix(tail) : List<&2,Nat>}}:
  %same : {{E.bytes(_) == {label}_prefix(tail) : List<&2,Nat>}}
  %ok : {{E.bytes({label}_first(last)) == {label}_prefix(_) : List<&2,Nat>}}
  {{==}}

""")
        tree = f"{label}_first({label}_rest0())"
        proof = f"{label}_together({label}_rest0(),{label}_wire0(),{label}(),{{==}},{label}_done0())"
        return "".join(defs), tree, proof


@dataclass
class Body:
    instructions: bytes
    code: str
    calls: list
    split: EncodingSplit | EncodingChain | None = None
    # The stack that a function with its own proof needs. Its code is not in this proof.
    stack: int | None = None

    @classmethod
    def read(cls, reader, call, calls, images=None, byte_result=False, loops=0, pushes=False,
             runtime=False, word_last=(), local_text=False):
        offset = reader.i
        instructions = reader.data[offset:]
        # Large inlined bodies can exhaust BendTT's per-definition fuel.
        cuts = [] if len(instructions) > 2048 else None
        idle = [] if loops else None
        code = sequence(reader, call, images=images, byte_result=byte_result, cuts=cuts, idle=idle, pushes=[] if pushes else None,
                        runtime=runtime, word_last=word_last, local_text=local_text)
        expect(len(idle or []) == loops, "a growth loop has another shape in the compiled code")
        reader.done()
        # A two-part proof repeats the trailing byte list in both halves.
        # Large nested blocks can exceed kernel fuel before 4 KiB.
        chain = len(instructions) > 3 * ENCODING_PART
        split = None
        if cuts and not chain:
            split = EncodingSplit.choose(cuts, offset, len(instructions), code)
            chain = len(instructions) - split.start > ENCODING_HALF
        if cuts and chain:
            split = EncodingChain.choose(cuts, offset, len(instructions), code)
        return cls(instructions, code, calls, split)

    def rename(self, old, new):
        """Rename a linked body in the code and in the parts quoted from it."""
        self.code = self.code.replace(old, new)
        if isinstance(self.split, EncodingSplit):
            self.split.fragment = self.split.fragment.replace(old, new)
        elif self.split:
            self.split.ops = [op.replace(old, new) for op in self.split.ops]

    def loop_products(self):
        # A product with a computed or loaded right operand, such as 2 * (i + 1), is
        # dynamic. Both views encode i64.mul, and Encode checks the bytes.
        if self.split is None:
            self.code = re.sub(r"(W\.Step\{W\.(?:Add|Sub|Load)64\{\},\s*W\.Step\{W\.)Mul64\{\}", r"\1Product64{}", self.code)

    def integer_exit(self):
        """Keep zero and one as integers when the loop returns a signed i32."""
        # The exit restores the stack pointer and reads the result local.
        # Only rewrite an immediate stored to that local just before a
        # branch. Comparisons in the same function still use False32.
        # Both views must encode to exactly the original i32.const.
        if self.split is not None:
            return
        exit_slot = re.search(r"W\.Step\{W\.WriteSP\{\},\s*W\.Step\{W\.Get\{(\d+n)\},\s*W\.End\{\}\}+$", self.code)
        if not exit_slot:
            return
        slot = exit_slot[1]
        if self.code.count(f"W.Get{{{slot}}}") != 1:
            return
        store = r"(?=,\s*W\.Step\{W\.Set\{" + slot + r"\},\s*W\.Step\{W\.Br\{)"
        for flag, n in (("False", 0), ("True", 1)):
            self.code = re.sub(flag + r"32\{\}" + store, f"Small32{{{n}n}}", self.code)

    def declaration(self, index):
        suffix = str(index) if index is not None else ""
        label = "callee" + suffix if suffix else "code"
        if self.stack is not None:
            return f"def {label}() -> W.Code:\n  {self.code}"
        helpers, tree, proof = "", self.code, "{==}"
        if self.split:
            helpers, tree, proof = self.split.proof(self.code, self.instructions, label)
        return f"""{helpers}def {label}() -> W.Code:
  {tree}

law encoding{suffix}:
  {{E.bytes({label}()) == {byte_list(self.instructions)} : List<&2, Nat>}}

def encoding{suffix}():
  {proof}"""


def column_slots(columns):
    """Quote the observed columns of a packed row for the machine."""
    slots = "W.Unknown{}"
    for col in reversed(columns):
        width = {1: "Boolean", 2: "Byte", 3: "Halfword", 4: "Dword", 5: "Word",
                 6: "Byte", 7: "Unsigned16", 8: "Dword", 9: "Word"}[col["type"]]
        slots = f"W.Column{{{col['offset']}n, {col['ordinal']}n, W.{width}{{}}, {slots}}}"
    return slots


@dataclass
class Target:
    metadata: dict
    bodies: dict

    def modules(self, capture, manual=False, conditional=False):
        parameters = capture.parameters
        memory_import = "import ./Memory.bend as Memory\n" if capture.memory else ""
        names = [f"p{i}" for i in range(len(parameters))]
        params = [f"{name}: {capture.param_type(i)}" for i, name in enumerate(names)]
        args = ", ".join(names)
        locals_ = "W.EmptyPages{}" if self.metadata.get("empty_pages") else "W.BaseLocals{}"
        for entry in self.metadata.get("output_globals", []):
            a = entry["address"]
            data = byte_list(entry["bytes"])
            locals_ = f"W.GlobalView{{{a & 127}n, {a >> 7 & 127}n, {a >> 14}n, {data}, {locals_}}}"
        ordinary = len(parameters) - len(capture.globals)
        for i, (_, _, slot) in enumerate(capture.known, ordinary - len(capture.known)):
            locals_ = f"W.AnswersAt{{{slot}n, p{i}, {locals_}}}"
        for i, flag in enumerate(capture.globals, ordinary):
            a = flag["address"]
            expect(a < 1 << 20, "global address exceeds three signed LEB groups")
            locals_ = f"W.FlagAt{{{a & 127}n, {a >> 7 & 127}n, {a >> 14}n, p{i}, {locals_}}}"
        for i, entry in enumerate(self.metadata.get("static_views", [])):
            a = entry["address"]
            data = byte_list(entry["bytes"])
            locals_ = f"W.ImageAt{{{a & 127}n, {a >> 7 & 127}n, {a >> 14}n, image{i}, {data}, {locals_}}}"
        slots, shown, twice = {}, {}, set()
        root = capture.evidence["functions"][0]
        joined, starts = joined_records(root), [0, *accumulate(len(leaves(layout)) for layout in capture.records)]
        for index, layout in reversed(list(enumerate(capture.records))) if joined else enumerate(capture.records):
            writable = ((not capture.results or capture.receiver is not None or capture.rebuild or capture.placed) and capture.report is None and not capture.emission and not capture.evidence["functions"][0].get("guarded_push")
                        and not capture.writer and not (capture.link and index == 0) and (capture.revision is None or capture.slice_edit)
                        and capture.receiver in (None, index) and (not capture.stores or index in capture.stores)
                        and not read_only(layout))
            cells = inner = "W.Unknown{}"
            if index in joined and index != joined[-1]:
                cells = listed
            stored = None
            order = list(enumerate(leaves(layout), starts[index]))
            if capture.evidence["functions"][0].get("guarded_push"):
                # The machine starts from the reserved table of the first cell.
                order.sort(key=lambda item: not item[1].get("table", {}).get("append"))
            moved = dict(places(layout, self.metadata["variable_step"])) if layout.get("variables") else {}
            for i, field in reversed(order):
                offset = moved[1024 + field["offset"]] if moved else field["offset"]
                if index in joined:
                    offset += offset_base(root, index)
                if table := field.get("table"):
                    columns = column_slots(table["columns"])
                    if "procedure" in self.metadata and index != capture.written and index not in joined:
                        # These rows lie apart from all that the function writes, so their addresses last.
                        columns = f"W.ReadOnly{{{columns}}}"
                    elif "procedure" in self.metadata:
                        # The plan lists a module variable by its offset in the source record.
                        at = field["offset"] + (offset_base(root, index) if index in joined else 0)
                        count = dict(self.metadata["procedure"]["rows"]).get(at, 0)
                        if count > 1:
                            columns = f"W.Batch{{{count}n, {columns}}}"
                        if count:
                            columns = f"W.Reserved{{{columns}}}"
                        # The packed slice keeps its field offset across stores.
                        # A length-only slice has no columns to load or replace.
                        if table["mode"] == "mutable":
                            columns = f"W.SliceAt{{{offset}n, {columns}}}"
                        elif table["mode"] == "slice" and vector_probe(capture.evidence):
                            columns = f"W.ReadOnly{{{columns}}}"
                        if capture.written_places[i]["ordinal"] in capture.emission.get("fits", ()):
                            columns = f"W.Elastic{{{columns}}}"
                    elif capture.rebuild:
                        if field["ordinal"] != capture.rebuild["extent"]:
                            columns = f"W.Growable{{{offset}n, {columns}}}"
                    elif capture.placed:
                        if table.get("append") or table.get("grow"):
                            columns = f"W.Growable{{{offset}n, {columns}}}"
                    elif table.get("append"):
                        if count := self.metadata.get("reserved_rows"):
                            columns = f"W.Batch{{{count}n, {columns}}}"
                        columns = f"W.Reserved{{{columns}}}"
                    elif table.get("grow"):
                        columns = f"W.Growable{{{offset}n, {columns}}}"
                    elif capture.slice_edit or capture.rewrites or index in capture.stores or writable and field["ordinal"] in (capture.keyed or ()):
                        if table.get("push"):
                            arena = "True" if self.metadata["push_arena"] else "False"
                            columns = columns.replace("W.Unknown{}", f"W.Append{{W.Spare{{{arena}{{}}}}}}")
                        columns = f"W.SliceAt{{{offset}n, {columns}}}"
                    elif (capture.revision is not None and field["ordinal"] != capture.revision
                          and not (index and "record" in (capture.emission or {}))):
                        columns = f"W.ReadOnly{{{columns}}}"
                    if packed_bytes(table):
                        params[i] = "+" + params[i]
                        # Only one byte field of a record is open for writing.
                        written = root.get("emission", {})
                        fixed = "steps" in written and (index == capture.written or index in joined) and ordinal_shift(root, index) + field["ordinal"] != written.get("code")
                        slot = f"W.{'DirectSlice' if fixed else 'Packed'}{{data{i}, S.count(p{i}), p{i}}}"
                    else:
                        slot = f"W.Rows{{data{i}, {table['stride']}n, {columns}, p{i}}}"
                    if table["mode"] == "dynamic":
                        slot = f"W.Header{{header{i}, {slot}}}"
                    elif table["mode"] == "inline":
                        slot = f"W.Inline{{{slot}}}"
                else:
                    tag = {1: "Flag", 4: "Full32", 8: "Full32", 6: "Small", 5: "Long", 9: "Long"}[field["type"]]
                    value = f"S.bits64(p{i})" if capture.masked_field(field) else f"p{i}"
                    slot = f"W.{tag}{{{value}}}"
                shown[i] = slot
                if "reference" in field:
                    stored = field["reference"]["offset"]
                    inner = f"W.Cell{{{field['offset']}n, {slot}, {inner}}}"
                elif not writable:
                    cells = f"W.Cell{{{offset}n, {slot}, {cells}}}"
                else:
                    key = root["resized"][index] if array_pair(root) else field["ordinal"]
                    cells = f"W.Entry{{{offset}n, {key}n, {slot}, {cells}}}"
            if stored is not None:
                expect(not writable, "stored reference in a written record")
                cells = f"W.Cell{{{stored}n, W.Record{{inner{index}, 0n, {inner}}}, {cells}}}"
            at = 0
            if index in joined:
                # The first local holds the fields of all written records. The code opens a part before it uses an address.
                expect(stored is None, "stored reference in a written record")
                at, listed = offset_base(root, index), cells
                if index != joined[0]:
                    cells = "W.Unknown{}"
            elif "procedure" in self.metadata and index != capture.written:
                cells = f"W.ReadOnly{{{cells}}}"
            shape = "Mutable" if writable else "Record"
            base = capture.record_pointers[index]
            address = f"W.{shape}{{{base}, {at}n, {cells}}}"
            if index in capture.stores:
                address = f"W.Owned{{{capture.stores.index(index)}n, {address}}}"
            slots[capture.record_positions[index]] = address
            if index == capture.written and "same" in root:
                # This parameter holds the address in a field of the record.
                table, = [shown[i] for i, f in order if f["ordinal"] == root["same"][1]]
                slots[root["same"][0]] = table
                # Its inputs now occur twice.
                twice = set(re.findall(r"\w+", table))
        first = starts[-1]
        for i, t in enumerate(parameters[:ordinary]):
            if (capture.reference and i == 1) or i < first or t == ANSWERS:
                continue
            if capture.row_argument and t == capture.row_argument["id"]:
                slot = f"W.RowArgument{{{capture.tables[0]['stride']}n, p{i}}}"
            elif table := capture.slice_input(i, t):
                names.append(f"ptr{i}")
                params.append(f"ptr{i}: Nat")
                columns = "W.Listed{W.TextColumn{}}" if table.get("texts") else column_slots(table["columns"])
                slot = f"W.Rows{{ptr{i}, {table['stride']}n, {columns}, p{i}}}"
            elif t == 12:
                names.append(f"ptr{i}")
                params.append(f"ptr{i}: Nat")
                if capture.memory:
                    params[i] = "+" + params[i]
                    slot = f"W.Packed{{ptr{i}, S.count(p{i}), p{i}}}"
                else:
                    slot = f"W.Packed{{ptr{i}, p{i}, Nil{{}}}}"
            else:
                tag = {1: "Flag", 2: "Signed8", 3: "Signed16", 4: "Full32",
                       6: "Small", 7: "Half", 8: "Full32", 10: "Float32", 11: "Float64"}.get(t, "Long")
                if (capture.writer and not capture.projected or capture.counter_loop) and t in (5, 9):
                    tag = "Wide"
                value = f"p{i}"
                if ((capture.arithmetic and t in (5, 9)) or
                        tag == "Wide" and (capture.counter_loop or capture.writer.get("loop_bound")
                                           or capture.writer.get("growth"))):
                    value = f"S.bits64({value})"
                if t in (4, 8) and stores_words(capture.evidence["functions"][0]):
                    value = f"S.bits32({value})"
                slot = f"W.{tag}{{{value}}}"
            if capture.writer and i == 0 and capture.writer.get("record"):
                images = packed_images(self.metadata.get("growth_images", []))
                slot = f"W.Rows{{ptr0, {capture.writer['growth']}n, {images}, p0}}"
                if field := capture.writer.get("growth_field"):
                    slot = f"W.Record{{record, 0n, W.Cell{{{field['offset']}n, {slot}, W.Unknown{{}}}}}}"
            elif i == capture.output_input:
                image = "W.Apart{}" if "turns" in capture.writer else "W.Unknown{}"
                if data := self.metadata.get("static_data"):
                    a = data["address"]
                    values = ", ".join(f"{b}n" for b in data["bytes"])
                    image = f"W.Image{{{a & 127}n, {(a >> 7) & 127}n, {a >> 14}n, [{values}]}}"
                fixed = 0 if capture.writer.get("growth") else self.metadata["spare_bytes"]
                amount = f"{fixed}n" if fixed else ""
                for pos in self.metadata.get("spare_lengths", []):
                    count = f"S.count(p{pos})"
                    amount = f"Nat.add({amount}, {count})" if amount else count
                slot = f"W.Output{{ptr{i}, p{i}, {amount or '0n'}, {image}}}"
            if capture.reference and i == 0:
                slot = "W.Ref{record, ptr0, p0, p1}"
            if capture.offset_ref and i == 1:
                slot = "W.RefWord{record, 0n, p1}"
            if capture.word_cell:
                if i == capture.word_cell[0]:
                    slot = f"W.Mutable{{record, 0n, W.Entry{{0n, 0n, {slot}, W.Position{{}}}}}}"
                elif i == 0 and t == 12:
                    slot = slot.replace("W.Packed{", "W.DirectSlice{")
            if "loops" in root and i == 0 and t == 12:
                slot = slot.replace("W.Packed{", "W.DirectSlice{")
            if capture.link == "cells" and i in (1, 2):
                slot = f"W.RefWord{{record{i}, {8 * (i - 1)}n, p{i}}}"
            slots[capture.value_slot(i)] = slot
        if holds_variables(capture.evidence["functions"][0]):
            # The first parameter is no local. The code names its fields by address.
            listed = "W.NoPlace{}"
            for a, at in reversed(places(capture.records[0], self.metadata["variable_step"])):
                expect(a < 1 << 20, "variable address exceeds three signed LEB groups")
                listed = f"W.Place{{{a & 127}n, {a >> 7 & 127}n, {a >> 14}n, {at}n, {listed}}}"
            locals_ = f"W.VariablesAt{{{listed}, {slots.pop(0)}, {locals_}}}"
            slots = {i - 1: slot for i, slot in slots.items()}
        # The machine looks for its written record from the last parameter down to the first.
        for index, slot in sorted(slots.items()):
            locals_ = f"W.SetAt{{{index}n, {slot}, {locals_}}}"
        for pointer in capture.record_pointers + capture.table_pointers:
            names.append(pointer)
            params.append(f"{pointer}: Nat")
        for i, _ in enumerate(self.metadata.get("static_views", [])):
            names.append(f"image{i}")
            params.append(f"image{i}: Nat")
        if self.metadata.get("result_abi") == "indirect":
            entry = capture.evidence["functions"][0]
            index = len(entry["params"]) - holds_variables(entry)
            names.append("dest")
            params.append("dest: Nat")
            slot = "W.Dest{dest, 0n}"
            if capture.built:
                fields = "W.Unknown{}"
                for col in reversed(new_columns(capture.built)):
                    # Each field holds its own column until its first store.
                    unset = column_slots([{**col, "offset": 0, "ordinal": 0}])
                    fields = f"W.Entry{{{col['offset']}n, {col['ordinal']}n, {unset}, {fields}}}"
                slot = f"W.Mutable{{dest, 0n, {fields}}}"
            locals_ = f"W.SetAt{{{index}n, {slot}, {locals_}}}"
        params = ["+" + p if p.partition(":")[0] in twice else p for p in params]
        binder = "".join(f"  for {param.lstrip('+')}\n" for param in params)
        vals = ", ".join(names)
        wasm = capture.machine("", vals, self.metadata)
        goose = f"G.eval(C.tree(), C.inputs({args}), S.Modulo{{m}})"
        body = "  {==}"
        booleans = [f"p{i}" for i, t in enumerate(parameters) if t == 1]
        if not capture.projected and parameters == [12, 5] and capture.memory and not (capture.reference or capture.writer):
            body = offset_cases(capture, "execution(t, i, ptr0, m)")
        elif not capture.projected and parameters in ([6], [5], [9]):
            # Different short-circuit trees need not reduce to the same
            # symbolic term. Split at small literals, then check one
            # universal case for the entire tail, including negative i64s.
            nodes = capture.evidence["nodes"]
            returned = {n["first"] for n in nodes if n["kind"] == 33}
            count = 256 if parameters == [6] else 1 + max(
                (n["integer"] for n in nodes if n["kind"] == 12 and n["id"] not in returned
                 and 0 <= n["integer"] < 128), default=0)
            body = "  match p0:\n"
            body += "".join(f"    case {n}n:\n      {{==}}\n" for n in range(count))
            body += f"    case {count}n+rest:\n      {{==}}"
        elif 0 < len(booleans) <= 6:
            # Case splitting is only a proof-search convenience. For larger
            # signatures try conversion directly instead of generating 2^n arms.
            body = "  match " + " ".join(booleans) + ":\n"
            body += "\n".join(f"    case {' '.join(pattern)}:\n      {{==}}"
                              for pattern in product(("True{}", "False{}"), repeat=len(booleans)))
        main = self.metadata["function_index"]
        definitions = "\n\n".join(b.declaration(None if i == main else i) for i, b in self.bodies.items())
        if self.metadata.get("recursive"):
            # Bind the back-reference with a leaf, so the linkage theorem
            # describes the finite instruction tree in the original binary.
            # W.descend substitutes the child body only at this index.
            definitions = (f"def recursion() -> W.Immediate:\n  {groups(main)}\n\n"
                           f"def callee{main}() -> W.Code:\n  W.End{{}}\n\n" + definitions)
        if "helper" in self.metadata:
            definitions = f"def helper() -> W.Immediate:\n  {groups(self.metadata['helper'])}\n\n" + definitions
        entered = self.metadata.get("entered", {}).get("index")
        if entered is not None and self.metadata["helper"] == main:
            # The query calls the checked function back. W.enter_pair puts
            # the whole body there.
            definitions = f"def callee{main}() -> W.Code:\n  W.End{{}}\n\n" + definitions
        # Suggest stable aliases for proofs that reason about a repeated
        # writer call. The name only picks a candidate. The call's index,
        # arity, linked instructions and execution are checked separately.
        if capture.writer or capture.emission:
            writer = capture.writer or {}
            if writer.get("growth"):
                definitions += f"\n\ndef growth_stride() -> Nat:\n  {writer['growth']}n"
            if writer.get("record"):
                definitions += f"\n\ndef growth_images() -> W.Slot:\n  {images}"
                if field := writer.get("growth_field"):
                    definitions += f"\n\ndef growth_offset() -> Nat:\n  {field['offset']}n"
            loops = {f["function"] for f in capture.evidence["functions"]
                     if any(f.get("writer", {}).get(k) for k in ("loop_bound", "scratch_loops"))}
            decimal = {f["function"] for f in capture.evidence["functions"]
                       if f.get("writer", {}).get("scratch_loops")}
            candidates = [b for b in (self.metadata, *self.metadata["callees"]) if b["name"] in loops]
            for k, candidate in enumerate(candidates):
                index = candidate["function_index"]
                label = "code" if index == main else f"callee{index}"
                definitions += f"\n\ndef writer{k}() -> W.Code:\n  {label}()"
                # Direct calls use the bound in the audited input. A deferred
                # writer is run in its own 64-byte region by W.called_texts.
                if candidate["name"] in decimal:
                    room = self.metadata["spare_bytes"] if index == main else 64
                    definitions += f"\n\ndef writer_room{k}() -> Nat:\n  {room}n"
        # A query that calls itself up to a depth has its own arity.
        limited = self.metadata.get("limited", [])
        nested = self.metadata.get("nested", []) + limited
        arities = {b["function_index"]: len(b["parameters"]) for b in self.metadata["callees"]}
        # In depth-first order an ordinary call is followed by all its
        # own recursive leaves. Two queries never call each other in turn.
        labelled = nested if entered is None else [*nested, entered]
        counts = {i: self.bodies[i].calls.count([i, arities[i]]) for i in labelled}
        entry = nested_entry(capture.evidence["functions"])
        remaining = dict.fromkeys(labelled, 0)
        bindings = []
        for i, arity in self.metadata["calls"]:
            label = "callee"
            if i in labelled:
                if remaining[i]:
                    remaining[i] -= 1
                    label = "return"
                else:
                    remaining[i] = counts[i]
            bindings.append(f"E.Link{{{groups(i)}, {arity}n, {label}{i}()}}")
        links = ", ".join(bindings)
        deep = "deep" in capture.evidence["functions"][0]
        recursion = """law backedge:
  {E.self_call(code(),recursion(),False{}) == True{} : Bool}

def backedge():
  {==}

""" if self.metadata.get("recursive") and not self.metadata.keys() & {"descent", "layered"} and not deep else ""
        fold = capture.evidence["functions"][0].get("fold", {})
        depth = "depth" in fold
        nest = "nest" in capture.evidence["functions"][0]
        # A cached search has a direct edge and a loop edge like an
        # uncached one, and may carry one more argument.
        # Nested queries can take the place of the direct edge.
        found = "stop" in fold
        wide = depth or found and len(capture.evidence["functions"][0]["params"]) == 3
        if self.metadata.get("recursive") and (capture.predicate or depth or deep or "direct" in fold
                                               or self.metadata.keys() & {"descent", "layered"}):
            recursion += """law direct:
  {E.direct_child(code(),recursion()) == True{} : Bool}

def direct():
  {==}

"""
        if wide:
            recursion = recursion.replace("E.self_call(code(),recursion(),False{})", "E.depth_edge(code(),recursion())")
        if wide:
            recursion = recursion.replace("E.direct_child(", "E.depth_child(")
        if deep:
            recursion = recursion.replace("E.direct_child(code(),recursion())", self_call(
                "code()", "recursion()", capture.evidence["functions"][0]))
        if nest:
            count = len(capture.evidence["functions"][0]["params"])
            for law, inside, loops in (("E.self_call(code(),recursion(),False{})", "False", "True"),
                                       ("E.direct_child(code(),recursion())", "True", "False")):
                recursion = recursion.replace(
                    law, f"E.site_as(code(),recursion(),{count}n,{inside}{{}},{loops}{{}})")
        for key in ("entry_scan", "scan"):
            if key not in self.metadata:
                continue
            index = self.metadata[key]
            label = "code" if index == main else f"callee{index}"
            recursion += f"""law {key}_loop:
  {{W.looping({label}()) == True{{}} : Bool}}

def {key}_loop():
  {{==}}

"""
        for i, query in zip(limited, limited_queries(capture.evidence["functions"])):
            definitions = (f"def target{i}() -> W.Immediate:\n  {groups(i)}\n\n"
                           f"def return{i}() -> W.Code:\n  W.End{{}}\n\n" + definitions)
            recursion += f"""law direct{i}:
  {{{self_call(f"callee{i}()", f"target{i}()", query)} == True{{}} : Bool}}

def direct{i}():
  {{==}}

"""
        nested = nested[:len(nested) - len(limited)]
        if nested:
            indices = ", ".join(groups(i) for i in nested)
            entries = f"def queries() -> List<&2,W.Immediate>:\n  [{indices}]\n\n"
            below = self.metadata.get("leaves")
            # Queries with a field loop need no back-reference. The rest
            # call themselves.
            walks = (below if below is not None else
                     nested if self.metadata.keys() & {"cursor", "descent", "layered"} else [])
            if below is not None:
                entries += f"def leaves() -> List<&2,W.Immediate>:\n  [{', '.join(groups(i) for i in below)}]\n\n"
            loops = [f"callee{i}" for i in (*walks, *self.metadata.get("cursors", []))]
            for i in ("", *nested, *self.metadata["wrappers"]) if below is not None else ():
                recursion += f"""law straight{i}:
  {{W.looping({f"callee{i}" if i else "code"}()) == False{{}} : Bool}}

def straight{i}():
  {{==}}

"""
            if entered is not None:
                loops.insert(0, f"callee{entered}")
                entries += (f"def target{entered}() -> W.Immediate:\n  {groups(entered)}\n\n"
                            f"def return{entered}() -> W.Code:\n  W.End{{}}\n\n")
                recursion += f"""law direct{entered}:
  {{E.direct_child(callee{entered}(),target{entered}()) == True{{}} : Bool}}

def direct{entered}():
  {{==}}

"""
            elif "cursor" in self.metadata or "layered" in self.metadata:
                loops.insert(0, "code")
            if loops:
                for label in loops:
                    law = "cursor_loop" if label == "code" else label.replace("callee", "field_loop")
                    recursion += f"""law {law}:
  {{W.looping({label}()) == True{{}} : Bool}}

def {law}():
  {{==}}

"""
                for i in walks:
                    entries += f"def target{i}() -> W.Immediate:\n  {groups(i)}\n\n"
                    if counts.get(i):
                        entries += f"def return{i}() -> W.Code:\n  W.End{{}}\n\n"
            for i in nested if walks is not nested else ():
                entries += (f"def target{i}() -> W.Immediate:\n  {groups(i)}\n\n"
                            f"def return{i}() -> W.Code:\n  W.End{{}}\n\n")
                if entry:
                    for name, inside, loops in (("backedge", "False", "True"), ("direct", "True", "False")):
                        recursion += f"""law {name}{i}:
  {{E.site_as(callee{i}(),target{i}(),{arities[i]}n,{inside}{{}},{loops}{{}}) == True{{}} : Bool}}

def {name}{i}():
  {{==}}

"""
                    continue
                # The single call of a descent is outside every loop.
                if below is None:
                    recursion += f"""law backedge{i}:
  {{E.self_call(callee{i}(),target{i}(),False{{}}) == True{{}} : Bool}}

def backedge{i}():
  {{==}}

"""
                if counts[i] == 2 or below is not None:
                    child = (f"E.site_as(callee{i}(),target{i}(),{arities[i]}n,False{{}},True{{}})" if arities[i] > 3 else
                             f"E.direct_child(callee{i}(),target{i}())")
                    recursion += f"""law direct{i}:
  {{{child} == True{{}} : Bool}}

def direct{i}():
  {{==}}

"""
            definitions = entries + definitions
        # Give reusable proofs a name for each recursive body. This
        # only selects a candidate. The execution statement below uses
        # the full original program and every decoded call binding.
        roles = {}
        if self.metadata.get("recursive") and not deep:
            root = ("nest" if nest else "clone" if depth else "search" if found else "descent" if "descent" in self.metadata
                    else "tail" if "layered" in self.metadata
                    else "region" if nested else "image" if capture.predicate else "fold")
            roles[root] = ("code", "recursion")
        if capture.placed:
            queries = [i for i, b in ((b["function_index"], b["parameters"]) for b in self.metadata["callees"])
                       if self.bodies[main].calls.count([i, len(b)]) and len(b) == 2 and b[1] == "i64"]
            if len(queries) == 1:
                definitions += f"\n\ndef search_body() -> W.Code:\n  callee{queries[0]}()"
        if entered is not None:
            roles["tail"] = (f"callee{entered}", f"target{entered}")
        if nested:
            classifiers = [b["function_index"] for b in (self.metadata, *self.metadata["callees"])
                           if b["name"] == "cc_image_type"]
            if len(classifiers) == 1:
                label = "code" if classifiers[0] == main else f"callee{classifiers[0]}"
                definitions += f"\n\ndef image_type_body() -> W.Code:\n  {label}()"
        for i in () if "layered" in self.metadata else [*nested, *self.metadata.get("leaves", [])]:
            role = ("nest" if entry and i in nested else
                    "descent" if i in nested and "leaves" in self.metadata else
                    "image" if counts.get(i) == 2 else "fold" if counts.get(i) else "query")
            roles.setdefault(role, (f"callee{i}", f"target{i}"))
        for role, (body, index) in roles.items():
            definitions += (f"\n\ndef {role}_body() -> W.Code:\n  {body}()"
                            f"\n\ndef {role}_index() -> W.Immediate:\n  {index}()")
        # The same proofs also serve callers with several such queries, so
        # give each compiled source function its own name as well.
        named = {b["name"]: b["function_index"] for b in reversed([self.metadata, *self.metadata["callees"]])
                 if not b.get("runtime") and re.fullmatch(r"[a-z][a-z0-9_]*", b["name"])}
        for name, index in sorted(named.items()) if roles else ():
            label = "code" if index == main else f"callee{index}"
            definitions += (f"\n\ndef {name}_body() -> W.Code:\n  {label}()"
                            f"\n\ndef {name}_index() -> W.Immediate:\n  {groups(index)}")
        if "image" in roles or "layered" in self.metadata:
            mutable = "True" if capture.revision is not None else "False"
            definitions += f"\n\ndef image_mutable() -> Bool:\n  {mutable}{{}}"
        # A query that calls itself up to a depth keeps the name of its
        # function, whether it is the root or a callee.
        functions = [f["function"] for f in capture.evidence["functions"]]
        queries = [("code", "recursion", functions[0])] if deep else []
        queries += [(f"callee{i}", f"target{i}", b["name"]) for i in limited for b in self.metadata["callees"]
                    if b["function_index"] == i]
        for body, index, name in queries:
            if functions.count(name) == 1:
                definitions += (f"\n\ndef {name}_body() -> W.Code:\n  {body}()"
                                f"\n\ndef {name}_index() -> W.Immediate:\n  {index}()")
        result = "Maybe<&2, Bool>" if capture.predicate else "S.Value"
        payload = "Bool" if capture.predicate else "S.Atom"
        success = "Some{answer}" if capture.predicate else "S.Good{answer}"
        lemma = "success" if capture.predicate else "returned"
        observed = f"S.predicate({wasm})" if capture.predicate else wasm
        limits = ""
        if "frame_limits" in self.metadata:
            limits = f"""law limits:
  {{E.limits(code()) == {self.metadata["frame_limits"]}n : Nat}}

def limits():
  {{==}}

"""
        hole = "S.predicate(_)" if capture.predicate else "_"
        # The machine for index arrays is only right about inputs that satisfy
        # the entry condition, see obligations.conditional_run.
        expect(not capture.placed or manual and conditional,
               "a function that places rows in index arrays needs an entry condition and a proof")
        reusable = binder.replace("for ", "for +")
        arguments = ", ".join(names + ["m"])
        given = ", allowed" if conditional else ""
        implementation = "" if manual else f"def execution({arguments}{given}):\n{body}\n"
        prefix = "Target." if manual else ""
        invocation = capture.machine(prefix, vals, self.metadata)
        # A separate backend closes this goal in Verify, where preservation
        # already transports Model.run through the source translation proof.
        transfer = (f"preservation({args}, m, answer, ok)" if manual
                    else f"R.{lemma}(C.tree(), C.inputs({args}), m, answer, ok)")
        # The source prints a number of a table as it is stored, the machine
        # prints its 64 bits. The condition may be needed to equate them.
        premise = (f"  for allowed: {{G.eval(Requires.entry(), C.inputs({args}), S.Exact{{}}) == S.bit(True{{}}) : S.Value}}\n"
                   if conditional else "")
        requires = "import ./Requires.bend as Requires\n" if conditional else ""
        finish = f"""def {prefix}compiled({arguments}{given}, answer, ok):
  %Equal.sym(S.Value, {invocation}, {goose}, {prefix}execution({arguments}{given})) : {{{hole} == {success} : {result}}}
  {transfer}
"""
        # An existing-row proof can execute on arbitrary words first, then
        # specialize to the actual ABI. The audited inputs below still perform
        # every conversion. A helper mismatch fails the final execution proof.
        words = ""
        if manual and (capture.revision is not None or capture.stores) and "S.bits64(" in locals_:
            raw = re.sub(r"S\.bits(?:64|32)\((p\d+)\)", r"\1", locals_)
            words = f"\ndef word_inputs({', '.join(params)}) -> W.Locals:\n  {raw}\n"
        if roles:
            common = list(params)
            arguments_ = list(names)
            if wide:
                del common[3]
                arguments_[3] = "0n" if depth else "False{}"
            if capture.emission and "record" in capture.emission:
                # Local zero holds the queried record. State it for any
                # argument of the query, with nothing in the other inputs.
                own = range(len(capture.projected["observed"]))
                seen = {*(f"p{i}" for i in own), "record", *(f"{part}{i}" for i in own for part in ("data", "header"))}
                blank = lambda p: "Nil{}" if "List<" in p.split(": ", 1)[1] else "0n"
                common = [p for p, name in zip(params, names) if name in seen]
                common.insert(len(own), "key: Nat")
                arguments_ = [name if name in seen else blank(p) for p, name in zip(params, names)]
            words += f"\ndef headers({', '.join(common)}) -> W.Locals:\n  inputs({', '.join(arguments_)})\n"
        plan = ""
        if "procedure" in self.metadata:
            plan = f"\ndef plan() -> W.Plan:\n  {self.metadata['procedure']['plan']}\n"
        program = f"""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as Model
import ./Refine.bend as R
import ./Wasm.bend as W
import ./Encode.bend as E
{requires}{memory_import}
{definitions}

def inputs({", ".join(params)}) -> W.Locals:
  {locals_}
{words}{plan}
law linkage:
  {{E.calls(code()) == [{links}] : List<&2, E.Binding>}}

def linkage():
  {{==}}

law scratch:
  {{E.scratch(code()) == {scratch_literal(self.metadata.get("scratch_bytes", 0))} : Nat}}

def scratch():
  {{==}}

{limits}{recursion}law execution:
{binder}  for m: Nat
{premise}  {{{wasm} == {goose} : S.Value}}

{implementation}
law compiled:
{reusable}  for +m: Nat
{premise}  for answer: {payload}
  for ok: {{Model.run({args}) == {success} : {result}}}
  {{{observed} == {success} : {result}}}

"""
        return (program, finish) if manual else (program + finish, "")


def text_input(function, position, field):
    """The input that holds a byte array of a record parameter."""
    records = projected_records(function)
    which = record_positions(function).index(position)
    ordinal = records[which]["fields"].index(field)
    return (sum(len(r["observed"]) for r in records[:which])
            + next(i for i, f in enumerate(records[which]["observed"]) if f["ordinal"] == ordinal))


def writer_space(ir, functions, index=0, rooms=None):
    """Fixed maximum over early exits, plus every possible slice length.

    `rooms` gives the bytes that writers with their own proof need.
    """
    nodes, sizes = ir["nodes"], {root: (room, []) for root, room in (rooms or {}).items()}
    scratch = {b for f in functions for b in f.get("writer", {}).get("scratch_blocks", ())}
    # A counted digit loop only fills its own array. Its append then
    # copies at most the whole array.
    fills = [x for f in functions for x in f.get("writer", {}).get("scratch_loops", ())]
    suffixes = {x["append"]: x["bytes"] for x in fills}
    fills = {x["loop"] for x in fills}
    limits = {f["root"]: f.get("writer", {}).get("loop_bound") for f in functions}
    # Blocks of a record field writer. Their conditions can appear between
    # calls and need not return.
    fields = {nodes[f["root"]]["right"] for f in functions if "sequence" in f.get("emission", {})}
    counting = {f["root"] for f in functions if "counted" in f.get("emission", {})}

    def reservation(root):
        if root in sizes:
            return sizes[root]
        inputs = {p["symbol"]: i for i, p in enumerate(chain(nodes, nodes[root]["first"]))}

        def image_size(arg):
            """The size of a local floating-point array whose bytes are named, or None."""
            decl = nodes[ir["symbols"][arg["symbol"]]["node"]] if arg["kind"] == 17 else arg
            view = nodes[decl["right"]] if decl["kind"] == 10 else arg
            if view["kind"] != 20 or not ir["symbols"][view["symbol"]]["flags"] & 64:
                return None
            # A view that changes could name another array when it is written.
            expect(decl["kind"] != 10 or not decl["flags"] & 1, "expected a view that never changes")
            ty = ir["types"][nodes[view["first"]]["type_id"]]
            expect(ty["kind"] == 5 and ty["element"] in (10, 11) and ty["count"] == 1, "expected one floating-point element")
            return ty["size"]

        def length_of(arg):
            if arg["kind"] == 23:
                # A part of a record's text is no longer than the text. Name its
                # record by position and its field by declaration.
                text = nodes[arg["left"]]
                text = nodes[text["left"]] if text["kind"] == 18 else text
                holder = nodes[text["left"]]
                name = nodes[holder["left"]] if holder["kind"] == 18 else {}
                expect(root == functions[0]["root"] and text["kind"] == 21 and name.get("kind") == 17
                       and name["symbol"] in inputs, "expected a part of a record's text")
                return inputs[name["symbol"]], text["symbol"]
            expect(arg["kind"] == 17 and arg["symbol"] in inputs
                   and ir["types"][arg["type_id"]]["size"] == 8,
                   "expected a whole input slice in a writer call")
            return inputs[arg["symbol"]]

        def lengths_of(args):
            """The bytes of all literals, and the slices of unknown length."""
            fixed, lengths = 0, []
            for arg in args:
                if arg["kind"] == 14:
                    fixed += len(output_bytes(ir["tokens"][arg["token"]]["text"]))
                elif (size := image_size(arg)) is not None:
                    fixed += size
                else:
                    lengths.append(length_of(arg))
            return fixed, lengths

        def amount(stmt):
            expect(stmt["kind"] == 20, "expected writer call")
            if stmt["id"] in suffixes:
                return suffixes[stmt["id"]], []
            target = ir["symbols"][stmt["symbol"]]
            args = list(chain(nodes, stmt["first"]))
            if target["flags"] & 64:
                total, used = 0, []
                for arg in args[1:]:
                    ty = ir["types"][arg["type_id"]]
                    if ty["kind"] == 6:
                        fixed, lengths = lengths_of([arg])
                    elif suffixes and len(functions) == 1 and ty["id"] in (5, 9):
                        # A direct decimal writer with its own digit loop.
                        # The proof checks this smaller bound against every
                        # write, including the sign of the minimum i64.
                        fixed, lengths = 20, []
                    else:
                        # For format this is the width of its integer in
                        # bits. No decimal text is longer.
                        fixed, lengths = (1 if ty["id"] == 6 else ty["count"]), []
                    total += fixed
                    used += lengths
                return total, used
            added, used = reservation(target["node"])
            fixed, lengths = lengths_of([args[i] for i in used])
            return added + fixed, lengths

        def choice(index):
            n = nodes[index]
            if n["kind"] == 11:
                return block(index)
            if fields and nodes[n["right"]]["kind"] == 11 and root == functions[0]["root"]:
                fields.update(n[k] for k in ("right", "third") if n[k] >= 0)
            expect(n["kind"] == 27, "expected terminal writer condition")
            a, xs = choice(n["right"])
            b, ys = choice(n["third"]) if n["third"] >= 0 else (0, [])
            return max(a, b), xs + ys

        def block(body):
            if body in scratch:
                return 11, []
            size = early = 0
            lengths = []
            # A query selects one of two counting writers.
            chosen = body == nodes[functions[0]["root"]]["right"] and "record" in functions[0].get("emission", {})
            for stmt in chain(nodes, nodes[body]["first"]):
                source = nodes[stmt["right"]] if stmt["kind"] == 10 and stmt["right"] >= 0 else None
                if source and source["kind"] == 20 and ir["symbols"][source["symbol"]]["node"] in counting:
                    # The saved number comes with the text of its writer.
                    added, used = amount(source)
                    size += added
                    lengths.extend(used)
                    continue
                # A range loop here only counts. The source capture refuses writes in it.
                if stmt["kind"] in (10, 29, 36) or stmt["id"] in fills:
                    continue
                if chosen and stmt["kind"] == 27:
                    # The writer in this arm returns, or the last one runs.
                    fields.add(stmt["right"])
                    early, lengths = block(stmt["right"])
                    continue
                if root in counting and stmt["kind"] == 27 and nodes[nodes[stmt["right"]]["first"]]["kind"] == 33:
                    # An early return of a number writes nothing.
                    continue
                if stmt["kind"] == 27 and fields and body in fields:
                    actions = list(chain(nodes, nodes[stmt["right"]]["first"]))
                    fields.update(stmt[k] for k in ("right", "third") if stmt[k] >= 0)
                    added, used = choice(stmt["id"])
                    lengths.extend(used)
                    if actions and actions[-1]["kind"] == 33:
                        early = max(early, size + added)
                    else:
                        size += added
                elif stmt["kind"] == 33 and chosen and nodes[stmt["first"]]["kind"] == 20:
                    added, used = amount(nodes[stmt["first"]])
                    size += added
                    lengths.extend(used)
                elif stmt["kind"] == 33 and (stmt["first"] < 0 or root in counting):
                    # A counting writer returns its saved number last.
                    expect(fields and body in fields, "unexpected empty writer return")
                elif stmt["kind"] == 27:
                    actions = list(chain(nodes, nodes[stmt["right"]]["first"]))
                    if actions and actions[-1]["kind"] == 33:
                        added = 0
                        for action in actions[:-1]:
                            if action["kind"] == 20:
                                fixed, used = amount(action)
                                added += fixed
                                lengths.extend(used)
                        early = max(early, size + added)
                    else:
                        added, used = choice(stmt["id"])
                        size += added
                        lengths.extend(used)
                elif stmt["kind"] == 33:
                    added, used = choice(stmt["first"])
                    size += added
                    lengths.extend(used)
                elif stmt["kind"] == 30:
                    added, used = block(stmt["right"])
                    size += limits[root] * added
                    lengths.extend(used * limits[root])
                else:
                    added, used = amount(stmt)
                    size += added
                    lengths.extend(used)
            return max(size, early), lengths

        sizes[root] = block(nodes[root]["right"])
        return sizes[root]

    return reservation(functions[index]["root"])


def self_call(code, index, query):
    """The test for a call of a bounded query to itself.

    A query that marks its rows makes its calls in the loop over them, and
    any other query makes at least one outside its loops.
    """
    arity = len(query["params"])
    if "marks" in query["deep"]:
        return f"E.site_as({code},{index},{arity}n,False{{}},True{{}})"
    if arity > 3:
        return f"E.site_as({code},{index},{arity}n,True{{}},False{{}})"
    return f"E.{'depth' if arity == 3 else 'direct'}_child({code},{index})"


def scratch_literal(size):
    # Keep byte-sized theorem statements identical. Larger peaks must
    # themselves fit the aligned, positive two-group frame representation.
    expect(type(size) is int and 0 <= size < 16384 and (size < 256 or size % 8 == 0),
           "unsupported scratch reservation")
    return f"{size}n" if size < 256 else f"W.number({groups(size)})"


def frame_peaks(bodies, main, least=0, recursive=None):
    """Each body's own frame, and its simultaneously live frames in total.

    A recursive query counts for one of its calls, because the runner gives
    each nested call a frame of its own.

    Siblings reuse the callee region. A body that touches the scratch
    pointer counts for the least size, with or without a known prologue.
    """
    prologue = re.compile(r"W\.Step\{W\.ReadFrame\{\},W\.Step\{W\.Tee\{[0-9]+n\},"
                          r"W\.Step\{W\.(?:Small32\{([0-9]+)n\},W\.Step\{W\.Add32\{\},"
                          r"|FrameAdd\{W\.Groups\{([0-9]+)n,([0-9]+)n\}\},)")

    def amount(groups):
        small, low, high = groups
        if small:
            return int(small)
        return frame_amount(int(low), int(high))

    own, sizes = {}, {}
    active = set()

    def peak(index):
        if index in sizes:
            return sizes[index]
        if index in active and index == recursive:
            return 0
        expect(index not in active, "recursive scratch reservation")
        if bodies[index].stack is not None:
            own[index] = sizes[index] = bodies[index].stack
            return sizes[index]
        active.add(index)
        code = "".join(bodies[index].code.split())
        framed = least if re.search(r"W\.(?:Read|Write)Frame\{\}", code) else 0
        local = own[index] = max([framed, *map(amount, prologue.findall(code))])
        calls = set(map(int, re.findall(r"callee([0-9]+)\(\)", code)))
        child = max(map(peak, calls), default=0)
        active.remove(index)
        sizes[index] = local + child
        return sizes[index]

    peak(main)
    return own, sizes


def own_proofs(ir, root, order):
    """The ways to read a function that has its own proof: with all bodies, and with the proofs of the functions before it in `order`.

    Its own proof reads it in one of them. The checks that compare the two refuse any other.
    """
    found, error = 0, None
    for known in ((), before(order, root)):
        try:
            own = capture_root(ir, root, general=order[root], known=known)
        except ValueError as reason:
            error = reason
            continue
        found += 1
        yield own
        if not before(order, root):
            break
    if not found:
        raise error


def same_rows(entry, needs):
    """Whether the compiled function needs the free rows that its caller's source reserves for it."""
    return needs["rows"] == [dict(entry.get("emission", {}).get("rows", [])).get(k, 0) for k in needs["keys"]]


def known_body(entry, own, target, globals_):
    """The compiled side of a call whose function has its own proof, and what that proof assumes."""
    places, needs = "W.Complete{}", known_needs(entry, own.evidence, target.metadata)
    for flag in reversed(entry["known"]["flags"]):
        a = next(g["address"] for g in globals_ if g["symbol"] == flag)
        expect(a < 1 << 20, "global address exceeds three signed LEB groups")
        places = f"W.Flagged{{{a & 127}n, {a >> 7 & 127}n, {a >> 14}n, {places}}}"
    records = {r["id"]: r for r in own.records}
    for i, ty in reversed(list(enumerate(entry["params"]))):
        if ty in records:
            fields = records[ty]["observed"]
            offsets, keys = (", ".join(f"{f[k]}n" for f in fields) for k in ("offset", "ordinal"))
            places = f"W.Drawn{{{i}n, [{offsets}], [{keys}], {places}}}"
        else:
            places = f"W.Given{{W.{taken_as(ty)}{{}}, {i}n, {places}}}"
    code = (f"W.Step{{W.Known{{{places}, {entry['known']['shape']}, {entry['known']['answers']}n,\n"
            f"    W.Needed{{{', '.join(number_list(needs[k]) for k in ('offsets', 'keys', 'rows'))}, {needs['room']}n, "
            f"{scratch_literal(needs['stack'])}}}}}, W.End{{}}}}")
    return Body(b"", code, [], stack=needs["stack"]), needs


def number_list(values):
    return "[" + ", ".join(f"{n}n" for n in values) + "]"


def frame_reservation(bodies, main, recursive=None):
    return max(48, frame_peaks(bodies, main, recursive=recursive)[1][main])


def decode(ir, captured, source, indices, module):
    expect(captured.output or captured.offset_ref or captured.writer or captured.product or captured.built or (captured.projected and not captured.results)
           or (len(captured.results) == 1 and captured.returns_view)
           or captured.results in ([1], [2], [3], [4], [5], [6], [7], [8], [9], [11], [5, 5], [9, 9], [12, 1])
           or captured.results in ([i, 1] for i in range(2, 12)), "unsupported result signature")
    functions = captured.evidence["functions"]
    returned_slice = captured.returns_view and len(captured.results) == 1 and not captured.product
    buffers = captured.parameters.count(12) + sum(packed_bytes(t) for t in captured.tables.values())
    reader, meta = locate(ir, functions[0], source, indices, module)
    main = meta["function_index"]
    search = functions[0].get("descent")
    nest = functions[0].get("nest")
    descent = functions[0].get("descent_query")
    deep, tail = functions[0].get("deep"), functions[0].get("tail_query")
    # A frame query also calls itself through one helper. The checked
    # function is that query, or it calls the query from outside.
    pair = next((f for f in functions if "frame" in f), None)
    frame = functions[0].get("frame")
    recursive = functions[0].get("fold") or search or descent or nest or deep or tail or frame
    aggregate = "branches" in functions[0].get("fold", {})
    depth = "depth" in functions[0].get("fold", {})
    found = "stop" in functions[0].get("fold", {})
    if deep:
        fn = functions[0]
        numbers = len(fn["params"]) - 1
        expect(fn["params"] == [fn["projected"]["id"], *[5] * numbers] and fn["slots"] == list(range(1 + numbers))
               and (numbers == 2 if "last" in deep else 1 <= numbers <= (5 if "marks" in deep else 4))
               and fn["results"] in ([1], [5])
               and "fold" not in fn and not search and fn.get("revision") is None and "result_abi" not in meta,
               "invalid depth-limited query ABI")
    elif search:
        fn = functions[0]
        expect("fold" not in fn and fn["params"] == [fn["projected"]["id"], 5] and fn["results"] == [1]
               and fn["slots"] == [0, 1] and fn.get("walk") == [0, search["links"]]
               and fn.get("revision") is None and search["keys"] != search["links"]
               and len(set(search["targets"])) == 2 and "result_abi" not in meta,
               "invalid recursive search ABI")
    elif nest:
        fn = functions[0]
        count = len(fn["params"])
        expect("fold" not in fn and count > 2 and fn["params"] == [fn["projected"]["id"], *[5] * (count - 1)]
               and fn["results"] == [1] and fn["slots"] == list(range(count)) and fn.get("walk", [None])[0] == 0
               and fn.get("revision") is None and len(set(nest["calls"])) > 1 and "result_abi" not in meta,
               "invalid nested call ABI")
    elif depth:
        fn = functions[0]
        expect(fn["params"] == [fn["projected"]["id"], 5, 5] and fn["results"] == [1]
               and fn["slots"] == [0, 1, 2] and fn.get("walk") == [0, recursive["links"]]
               and fn.get("revision") is not None and fn["revision"] != recursive["links"]
               and recursive.get("depth") == 2 and "result_abi" not in meta, "invalid depth query ABI")
    elif found:
        fn = functions[0]
        expect(fn["params"][:2] == [fn["projected"]["id"], 5] and fn["params"][2:] in ([], [1])
               and fn["results"] == [1] and fn["slots"] == list(range(len(fn["params"])))
               and fn.get("walk") == [0, recursive["links"]]
               and fn.get("revision") is not None and fn["revision"] != recursive["links"]
               and ("direct" in recursive) != bool(nested_queries(functions))
               and len({recursive[k] for k in ("loop", "direct", "target", "stop") if k in recursive})
               == 3 + ("direct" in recursive)
               and "result_abi" not in meta, "invalid cached search ABI")
    elif descent:
        fn = functions[0]
        expect(fn["params"] == [fn["projected"]["id"], 5] and fn["results"] == [1]
               and fn["slots"] == [0, 1] and fn.get("walk") == [0, descent["links"]]
               and fn.get("revision") == descent["keys"] != descent["links"]
               and "result_abi" not in meta, "invalid recursive receiver query ABI")
    elif tail:
        fn = functions[0]
        expect(fn["params"] == [fn["projected"]["id"], 5] and fn["results"] == [1]
               and fn["slots"] == [0, 1] and fn.get("walk") == [0, tail["links"]]
               and fn.get("revision") == tail["keys"] != tail["links"]
               and "result_abi" not in meta, "invalid tail query ABI")
    elif frame:
        fn = functions[0]
        expect(fn["params"] == [fn["projected"]["id"], 5] and fn["results"] == [5]
               and fn["slots"] == [0, 1] and fn.get("walk") == [0, frame["links"]]
               and fn.get("revision") == frame["keys"] != frame["links"]
               and "result_abi" not in meta, "invalid frame query ABI")
    elif found:
        fn = functions[0]
        expect(fn["params"][:2] == [fn["projected"]["id"], 5] and fn["params"][2:] in ([], [1])
               and fn["results"] == [1] and fn["slots"] == list(range(len(fn["params"])))
               and fn.get("walk") == [0, recursive["links"]]
               and fn.get("revision") is not None and fn["revision"] != recursive["links"]
               and len({recursive[k] for k in ("loop", "direct", "target", "stop")}) == 4
               and "result_abi" not in meta, "invalid cached search ABI")
    elif pair:
        fn, plan = functions[0], pair["frame"]
        updating = fn.get("guarded_scan", {}).get("updating") is True
        expect(fn["params"] == [fn["projected"]["id"], 5] and fn["results"] == ([1] if updating else [5])
               and fn["slots"] == [0, 1] and fn.get("walk") == [0, plan["links"]]
               and fn.get("revision") == plan["keys"] != plan["links"]
               and pair["root"] in indices and "result_abi" not in meta, "invalid ABI of a frame query's caller")
    elif recursive:
        fn = functions[0]
        expect(fn["params"] == [fn["projected"]["id"], 5] and fn["results"] == [5]
               and fn["slots"] == [0, 1] and fn.get("walk") == [0, recursive["links"]]
               and fn.get("revision") is not None and fn["revision"] != recursive["links"]
               and "result_abi" not in meta, "invalid recursive field ABI")
    if pair:
        expect(functions[pair["frame"]["helper"]]["root"] in indices, "helper of a frame query has no Wasm binding")
        helper = indices[functions[pair["frame"]["helper"]]["root"]]
        query = indices[pair["root"]]
    else:
        helper = query = None
    located = {main: (reader, meta)}
    # Inlining can leave an unused out-of-line specialization with a
    # different ABI. Resolve its signature only on an actual call edge.
    candidates = {}
    for fn in functions[1:]:
        if fn["root"] in indices:
            index = indices[fn["root"]]
            if index == helper == main != query:
                # The caller is read a second time, as the query's helper.
                continue
            expect(index != main and index not in candidates, "two declarations mapped to the same body")
            candidates[index] = fn
    nested = {}
    for fn in nested_queries(functions):
        expect(fn["root"] in indices, "recursive callee has no Wasm binding")
        nested[indices[fn["root"]]] = 1 if "descent_query" in fn else self_calls(fn)
    entry = nested_entry(functions)
    if entry:
        expect(entry["root"] in indices, "recursive callee has no Wasm binding")
        nested = {indices[entry["root"]]: len(entry["nest"]["calls"])}
    expect(helper is None or helper != query and helper not in nested and query not in nested,
           "the helper of a frame query must be a function of its own")
    limited = []
    for fn in limited_queries(functions):
        expect(fn["root"] in indices and indices[fn["root"]] not in nested, "recursive callee has no Wasm binding")
        limited.append(indices[fn["root"]])
        nested[limited[-1]] = len(fn["deep"]["targets"])
    arities = {indices[fn["root"]]: len(fn["params"]) - holds_variables(fn) for fn in functions if fn["root"] in indices}
    if aggregate:
        branches = recursive["branches"]
        targets = {b["target"] for b in branches}
        expect(len(branches) == len({b["loop"] for b in branches}) == len(targets) == 3
               and (not depth or recursive["array"] not in targets)
               and sorted(nested.values()) == [1, 2], "expected three recursive loops and two nested queries")
    bodies = {}
    active = set()
    reporter = None
    empty_views = any(n["kind"] == 14 for n in captured.evidence["nodes"])
    variables = ({a for a, _ in places(captured.records[0], 1)} if holds_variables(functions[0]) else set())
    images = (Static({g["address"] for g in captured.globals}, set(), empty_views)
              if captured.writer or captured.globals or empty_views or variables else None)
    if variables:
        expect(images.flags.isdisjoint(variables), "a module variable is read in two ways")
        images.variables = variables
    if "steps" in (captured.emission or {}) and any(
            t.get("append") and t["fields"] and t["stride"] == 8 for t in captured.tables.values()):
        images = images or Static(set(), set(), empty_views)
        images.copies = True
    if images and "steps" in (captured.emission or {}):
        images.frame_copies = set()

    if captured.output:
        meta["streams"] = output_imports(module)
        if functions[0].get("output_globals"):
            meta["output_globals"] = initialized_output(module, functions[0])
        images = Static(set(), set(), empty_views, set(), meta["streams"])
    elif (captured.emission and "sequence" in captured.emission
          or captured.writer and captured.writer.get("deferred") and not captured.projected):
        images = Static(set(), set(), empty_views, set())
    elif captured.trace is not None:
        meta["streams"] = output_imports(module)
        images = Static(set(), set(), empty_views, set(), meta["streams"])
    elif captured.report is not None:
        expect(captured.report in indices, "error reporter has no Wasm binding")
        reporter = meta["report"] = indices[captured.report]
        images = Static(set(), set(), empty_views, set())
        if "local_text" in functions[0]:
            images.empty_limit = module.page_limits()["initial"] * 65536
    elif empty_views:
        strings = {n["token"] for n in captured.evidence["nodes"] if n["kind"] == 14}
        if any(t["id"] in strings and t["text"] != '""' for t in captured.evidence["tokens"]):
            tag = (captured.results == [5] and captured.projected and buffers == 1
                   and not captured.link and not captured.emission and not captured.product and not captured.built)
            # A writer without modes of its own appends its literals to one buffer.
            plain = captured.writer and (captured.projected or set(captured.writer) == {"name", "id", "element"})
            # A procedure hands its literals to the writers that it calls.
            steps = "steps" in (captured.emission or {})
            expect((captured.results == [1] or tag or returned_slice or plain or steps)
                   and (steps or not captured.globals)
                   and not captured.reference and captured.revision is None,
                   "static views require a read-only predicate, i64 tag or byte view")
            images.views = set()
    if images:
        images.longest = longest_text(captured.evidence, "streams" in meta or reporter is not None)

    marks = set()
    # The bodies of the functions with their own proof, and the bytes that each can append.
    known = {}

    def call_arity(i):
        # Descriptions include the synthetic record of module variables.
        # Only the actual arguments (and any result pointer) are on the stack.
        meta = located[i][1]
        return arities.get(i, len(meta["parameters"])) + int(meta.get("result_abi") == "indirect")

    def visit(i):
        expect(i in located and i not in active, f"unresolved or recursive call to function {i}")
        if i not in bodies:
            if i in known:
                bodies[i] = known[i][0]
                located[i][1]["known"] = known[i][1]
                return call_arity(i)
            active.add(i)
            reader, entry = located[i]
            if not entry.get("runtime") and saves_page_mark(reader):
                marks.add(i)
            calls = []

            def call(j):
                if j == reporter:
                    # The one call without a quoted body. The proof ends there.
                    return None
                if (i == j and ((recursive and i == main) or i in nested or i == query)
                        or i == helper and j == query and j in active or i == query and j == helper == main):
                    # The recursive query laws count the receiver as a stack
                    # argument. A projected module record occupies no slot.
                    callee = functions[0] if j == main else candidates[j]
                    expect(not holds_variables(callee), "expected an explicit receiver for a recursive query")
                    arity = call_arity(j)
                    calls.append([j, arity])
                    return arity
                if j not in located and j in candidates:
                    fn = candidates[j]
                    located[j] = locate(ir, fn, Path(ir["sources"][fn["source"]]), indices, module)
                    if "known" in fn:
                        # Its own proof fixes what the call needs.
                        for own in own_proofs(ir, fn["root"], dict(captured.order)):
                            target = decode(ir, own, Path(ir["sources"][fn["source"]]), indices, module)
                            body = known_body(fn, own, target, captured.globals)
                            known.setdefault(j, body)
                            if same_rows(fn, body[1]):
                                known[j] = body
                                break
                if (captured.memory or captured.globals) and j not in located:
                    # The runtime can forward a store or resolve a
                    # pointer before a load. Bind the actual code and
                    # signature even though there is no Goose AST.
                    runtime, sig, fields = module.body(j)
                    head = runtime.data[runtime.i:runtime.i + len(PAGE_PREFIX)]
                    appends = (sig == APPEND_SIGNATURE and head.startswith(b"\x20\x00\x28\x02\x14")
                               and any("G.SignedText{" in d for d in captured.definitions))
                    if not (appends or head.startswith((b"\x02\x40\x03\x40\x23\x0b", PAGE_PREFIX))):
                        expect(captured.writer or captured.tables, f"unresolved call to function {j}")
                        return None
                    located[j] = runtime, {**fields, **helper_signature(sig)}
                arity = visit(j)
                calls.append([j, arity])
                calls.extend(bodies[j].calls)
                return arity

            literals = None if (captured.output or captured.trace is not None) and i != main else images
            appends = entry.get("name") == "$append"
            word_last = {indices[f["root"]] for f in functions if "known" in f and f["root"] in indices
                         and f["params"][-1:] in ([4], [8])}
            bodies[i] = Body.read(reader, call, calls, None if appends else literals,
                                  i == main and captured.results in ([6], [7], [8]),
                                  functions[0].get("idle_loops", 0) if i == main else 0, "pushes" in functions[0], appends,
                                  word_last=word_last, local_text=i == main and "local_text" in functions[0])
            if i in nested:
                # A nested leaf must refer to this body, never to the
                # outer caller or to a different recursive query.
                # Only the queries of a tail search can contain others.
                expect(calls.count([i, arities[i]]) == nested[i] and "result_abi" not in entry
                       and (tail or pair or not any(k in nested and k != i for k, _ in calls)),
                       "invalid nested recursive calls")
                bodies[i].rename(f"callee{i}()", f"return{i}()")
            if query != main and (i == query or i == helper != main):
                bodies[i].rename(f"callee{query}()", f"return{query}()")
            active.remove(i)
        return call_arity(i)

    visit(main)
    meta = located[main][1]
    if "pushes" in functions[0]:
        # An array with its own capacity has raw branches for a move.
        meta["push_arena"] = bodies[main].code.count("W.Unentered{") == functions[0].get("idle_loops", 0)
    meta["memory"] = captured.memory
    if captured.returns_view:
        # Without a backing input, require an actual nonempty module
        # view in the decoded instructions. The execution proof checks
        # which view is returned, including its length and contents.
        # A table of byte views carries an address and payload with
        # each row. Comparing its return observes the payload and offset.
        text_table = captured.text_slices and len(functions) == 1
        expect(buffers == 1 or (buffers == 0 and returned_slice and (text_table or images and images.views)),
               "returned view needs one input buffer, a table of byte slices or static literals")
    views = set(images.views or ()) if images else set()
    if images and images.frame_copies:
        views.update(images.frame_copies)
    for _, needs in known.values():
        expect("views" not in needs or "steps" in (captured.emission or {}), "only a procedure can call a function that reads fixed bytes")
        views |= {(v["address"], len(v["bytes"])) for v in needs.get("views", [])}
    if views:
        meta["static_views"] = [module.image(a, n) for a, n in sorted(views)]
    emission = captured.emission
    if emission and "sequence" in emission:
        # The flat proof inputs place the record's fields first.
        spare, lengths = writer_space(ir, functions)
        expect(spare <= 8191, "writer exceeds supported reservation")
        meta["spare_bytes"] = spare
        if lengths:
            meta["spare_lengths"] = [i + len(captured.fields) - 1 for i in lengths]
    elif emission:
        if emission.get("procedure"):
            targets, spaces = [], []
        elif "calls" in emission:
            sites, targets, spaces = {}, [], []
            for item in emission["calls"]:
                fn = functions[item["function"]]
                writer = functions[fn["emission"]["writer"]] if item["kind"] == "events" else fn
                spare, lengths = writer_space(ir, functions, writer["index"])
                expect(not lengths, "unsupported byte reservation")
                targets.append(writer["index"])
                spaces.append(spare)
                index = indices.get(fn["root"])
                if index in dict(bodies[main].calls):
                    fields = {f["ordinal"]: f["offset"] for f in captured.fields}
                    sites[index] = {"function": index, "kind": item["kind"], "room": spare,
                                    **({"fields": [fields[k] for k in item["fields"]]} if "fields" in item else {})}
            meta["emission_sites"] = [sites[i] for i in sorted(sites)]
        elif "pair" in emission:
            targets = emission["pair"]
            spaces = [11, 1]
        else:
            targets = emission["branches"] if "branches" in emission else [emission["writer"]]
            spaces = [emission["capacity"]] * len(targets)
        for index, room in zip(targets, spaces, strict=True):
            spare, lengths = writer_space(ir, functions, index)
            expect(not lengths and spare == room, "unsupported byte reservation")
        if emission.get("procedure"):
            if variables:
                meta["variable_step"] = module.variable_step([located[i][1] for i in bodies])
                moved = dict(places(captured.records[0], meta["variable_step"]))
            rooms = {f["root"]: located[indices[f["root"]]][1]["known"]["room"] for f in functions
                     if "known" in f and "writer" in f and indices.get(f["root"]) in located}
            meta["procedure"] = procedure.plan(captured, bodies, located, indices, main,
                                               lambda index: writer_space(ir, functions, index, rooms), frame_peaks(bodies, main, 48),
                                               moved if variables else None)
            meta["spare_bytes"] = meta["procedure"]["room"]
            if appends := emission.get("appends"):
                positions = value_positions(functions[0])
                meta["spare_lengths"] = [len(captured.fields) + positions.index(i) for i in appends]
        else:
            meta["spare_bytes"] = sum(spaces) if "calls" in emission else emission["capacity"]
    for i, table in captured.tables.items():
        if table.get("append") and not captured.rebuild and not captured.placed:
            if emission and emission.get("procedure"):
                continue
            if emission and captured.fields[i]["ordinal"] == emission.get("locals"):
                meta["reserved_local_bytes"] = table["stride"]
                continue
            expect("reserved_row_bytes" not in meta, "multiple table writes")
            count = functions[0].get("append_count", 1)
            expect(1 <= count <= 255 and table["stride"] * count < 1 << 32, "invalid row reservation")
            if count > 1:
                meta["reserved_rows"] = count
            meta["reserved_row_bytes"] = table["stride"] * count
    if captured.writer and captured.writer.get("growth"):
        meta["growth_stride"] = captured.writer["growth"]
        if captured.writer.get("record") and images.ranges:
            expect(all(n <= 48 for _, n in images.ranges), "unsupported length of a copied text")
            meta["growth_images"] = [module.image(a, n) for a, n in sorted(images.ranges)]
    elif captured.writer:
        # Count the projected source writes, independent of how many
        # temporary stores the optimizer uses. Wasm checks the limit
        # on each actual payload write and both final header values.
        rooms = {f["root"]: located[indices[f["root"]]][1]["known"]["room"] for f in functions
                 if "known" in f and "writer" in f and indices.get(f["root"]) in located}
        spare, lengths = writer_space(ir, functions, rooms=rooms)
        if lengths:
            if captured.projected:
                # Name the inputs. They list the fields of all records first.
                lengths = [text_input(functions[0], *i) if type(i) is tuple else
                           len(captured.fields) + value_positions(functions[0]).index(i) for i in lengths]
            meta["spare_lengths"] = lengths
        if images.ranges:
            expect(len(images.ranges) == 1, "expected one static byte range")
            expect(all(n <= 48 for _, n in images.ranges), "unsupported length of a copied text")
            meta["static_data"] = module.image(*next(iter(images.ranges)))
        # A fixed reservation is a size in W.Output, separate from the
        # individual bytes. Quote it in the same range as record sizes.
        expect(spare <= 8191, "writer exceeds supported reservation")
        meta["spare_bytes"] = spare
    pages = any(located[i][1]["name"] == "$resolve_pages" for i in bodies)
    resolver = any(located[i][1].get("runtime") and located[i][1]["name"] != "$resolve_pages"
                   for i in bodies)
    # An inlined call on a root record can still save and restore the
    # forwarding list even after its last resolver call has disappeared.
    saves_aliases = bool(joined_records(functions[0]) and not array_pair(functions[0])
                         and functions[0]["emission"]["calls"] and
                         any("W.ReadAliases{}" in b.code or "W.RestoreAliases{}" in b.code for b in bodies.values()))
    # Opening an array beside a resize needs space for a copy of the
    # input rows in a separate channel, in addition to the array's pool.
    if captured.emission and any("W.OpenList{" in b.code for b in bodies.values()):
        meta["table_snapshot"] = True
    if saves_aliases:
        module.check_globals(12, (11,))
        meta["empty_channels"] = True
    if pages or marks:
        module.check_pages()
        meta["empty_pages"] = True
    for i, body in bodies.items():
        if "W.ReturnOne{}" in body.code:
            expect(located[i][1]["name"] == "$resolve_pages", "return outside single-result helper")
        if "W.RestoreAliases{}" in body.code:
            expect(saves_aliases or (captured.tables or captured.writer or captured.receiver is not None) and resolver,
                   "unexpected forwarding list restore")
        if "W.ReadAliases{}" in body.code and not captured.writer:
            expect(saves_aliases or located[i][1].get("runtime")
                   or ((captured.tables or captured.receiver is not None) and resolver),
                   "forwarding list read outside resolver profile")
    # A called function's own proof can need the same.
    if resolver and not captured.writer or any(needs["channels"] for _, needs in known.values()):
        meta["empty_channels"] = True
    if any("W.ReadFrame{}" in b.code or "W.WriteFrame{}" in b.code for b in bodies.values()):
        meta["scratch_bytes"] = frame_reservation(bodies, main, main if deep and not limited else None)
        global_limit = any("W.ReadLimit{}" in b.code for b in bodies.values())
        fixed_limit = any("W.Literal32{[0n, 0n, 0n, 4n]}" in b.code for b in bodies.values())
        meta["frame_limits"] = int(global_limit) + 2 * int(fixed_limit)
    elif any(b.stack for b in bodies.values()):
        # Only functions with their own proof have frames, and those state the limit of the stack.
        meta["scratch_bytes"] = frame_peaks(bodies, main)[1][main]
        meta["frame_limits"] = 0
    if "local_text" in functions[0]:
        expect(captured.report is not None and "W.OpenList{" in bodies[main].code
               and meta.get("scratch_bytes") == 48, "expected a local text frame")
        meta["local_text"] = True
    if captured.reference:
        meta["record"] = {"bytes": 16, "slice_offset": 0, "position_offset": 8}
    meta["callees"] = [located[i][1] for i in bodies if i != main]
    expect(len(known) == len(captured.known), "a function with its own proof has no compiled call")
    if variables:
        meta["variable_step"] = module.variable_step([meta, *meta["callees"]])
    meta["calls"] = bodies[main].calls
    if nest:
        expect(meta["calls"].count([main, len(functions[0]["params"])]) == len(nest["calls"])
               and not nested and "scratch_bytes" not in meta,
               "expected the source's recursive calls without scratch allocation")
        meta["recursive"] = True
    elif recursive:
        direct = search or "direct" in recursive
        expected = (len(deep["targets"]) if deep else len(frame["targets"]) if frame else 4 if depth else 3 if aggregate else
                    2 if direct else 1)
        if descent:
            # A call in a loop would need the link table's budget as well.
            expect("W.Loop{" not in bodies[main].code, "unexpected loop in a recursive receiver query")
            meta["descent"] = True
        if tail:
            expect(bodies[main].code.count("W.Loop{") == 1, "expected every field loop of the source in a tail query")
            meta["layered"] = list(nested.values())
        if deep and "scratch_bytes" in meta:
            # Only the query itself may have a frame, one for each call.
            expect(not limited and "marks" not in deep and [i for i, b in bodies.items() if re.search(r"W\.(?:Read|Write)Frame\{\}", b.code)] == [main],
                   "unexpected frame beside a recursive query")
        expect(meta["calls"].count([main, len(functions[0]["params"])]) == expected and (deep or "scratch_bytes" not in meta),
               "expected one Wasm call per recursive call" if deep else
               "expected four direct recursive calls without scratch allocation" if depth else
               "expected three direct recursive calls without scratch allocation" if aggregate else
               "expected two direct recursive calls without scratch allocation" if direct else
               "expected one direct recursive call without scratch allocation")
        meta["recursive"] = True
    if pair:
        # The caller and the helper each enter the query. Every entry is
        # followed by the query's own calls. When the helper is the caller,
        # its entry is counted once and the query's call to it is a leaf.
        plan = pair["frame"]
        expect(query in bodies and helper in bodies and bodies[query].code.count("W.Loop{") == len(plan["loops"])
               and "W.Loop{" not in bodies[helper].code, "expected every field loop of the source in a frame query")
        own = bodies[query].calls.count([query, 2])
        expect(own == len(plan["targets"]) - (helper == main) and bodies[query].calls.count([helper, 2]) == 1
               and (helper == main or bodies[helper].calls.count([query, 2]) == 1),
               "expected one call back from the helper of a frame query")
        meta["layered"], meta["helper"] = list(nested.values()), helper
        if query != main:
            total = meta["calls"].count([query, 2])
            expect(total and total % (own + 1) == 0 and "scratch_bytes" not in meta,
                   "expected complete frame queries without scratch allocation")
            meta["entered"] = {"index": query, "calls": own}
    if limited:
        expect(set(limited) <= bodies.keys() and "scratch_bytes" not in meta and (not recursive or deep)
               and not meta.get("result_abi"), "unbound recursive query")
        meta["limited"] = limited
    elif nested:
        # Only the writers behind a query can use a frame.
        counter = "record" in (captured.emission or {})
        expect(nested.keys() <= bodies.keys() and ("scratch_bytes" not in meta or counter) and (not recursive or aggregate or found or descent or tail or frame)
               and not meta.get("result_abi"), "unbound nested recursive query")
        if aggregate:
            expect(all(meta["calls"].count([i, 2]) == count + 1 for i, count in nested.items()),
                   "expected one entry per nested recursive query")
            aggregate_loops(bodies[main].instructions, main, require_array=depth)
        if found:
            expect(all(meta["calls"].count([i, 2]) % (count + 1) == 0 for i, count in nested.items()),
                   "expected complete nested recursive queries")
            aggregate_loops(bodies[main].instructions, main, require_array=False, loops=1)
        meta["nested"] = list(nested)
        recursions, walks = called_queries(functions)
        if recursions:
            # The caller and the recursions are straight-line code. A
            # walk that is still a call runs one loop of its own, unless
            # it only passes the question on.
            expect(not any("W.Loop{" in bodies[i].code for i in (main, *nested)),
                   "unexpected loop beside a recursive receiver query")
            meta.update(leaves=[], cursors=[], wrappers=[])
            for fn in walks:
                if (i := indices.get(fn["root"])) in bodies:
                    loops = bodies[i].code.count("W.Loop{")
                    expect(loops == 1 or loops == 0 and "receiver_walk" not in fn, "expected one loop in a called walk")
                    meta["cursors" if "receiver_walk" in fn else "leaves" if loops else "wrappers"].append(i)
            # The linker gives a leaf its budget where the caller or a
            # recursion calls it, not inside the body of another leaf.
            expect(not any(f"callee{k}()" in bodies[i].code for i in meta["leaves"] for k in meta["leaves"]),
                   "unexpected loop inside another called loop")
        if "receiver_walk" in functions[0]:
            # Each query runs its own field loop. The caller keeps the
            # cursor loop, so neither loop can use the other's budget.
            expect(all(bodies[i].code.count("W.Loop{") == 1 for i in (main, *nested)),
                   "expected one loop in the receiver walk and each query")
            meta["cursor"] = True
        if entry:
            meta["nested_calls"], = nested.values()
        if tail:
            # Every query has a field loop. All count the same link table.
            expect(all(bodies[i].code.count("W.Loop{") == (3 if count == 3 else 1)
                       for i, count in nested.items()), "expected the field loops of each nested query")
        for key, scan in scan_bindings(functions).items():
            # Require an actual scan body, with its own loop and the
            # recursive fold call. The resolver's loops are not its own.
            index = indices.get(scan["root"])
            expect(index in bodies and index not in nested and bodies[index].code.count("W.Loop{") == 1
                   and any(count == 1 and bodies[index].code.count(f"callee{i}()") == 1
                           for i, count in nested.items()), "unbound guarded scan or recursive fold")
            if key == "entry_scan":
                updating_scan(bodies[index].instructions, query)
            meta[key] = index
    rounds = [indices[f["root"]] for f in functions[1:]
              if "rounds" in f and indices.get(f["root"]) in bodies]
    if rounds:
        meta["rounds"] = rounds
    if any("loops" in f for f in functions):
        # A function without a body of its own here was copied into its callers.
        # Compare the nesting for a clear message. A loop that gets another
        # loop's limit or none can only lose an answer.
        for body in bodies.values():
            body.loop_products()
        if captured.results == [4]:
            bodies[main].integer_exit()
        copied = {}
        for f in reversed(functions[1:]):
            i = indices.get(f["root"])
            if i is not None and i not in bodies:
                nesting = (source_shape(f["loops"], copied) if f.get("loops") else
                           compiled_shape(sequence(module.body(i)[0], lambda _: 0)))
                if nesting:
                    copied[f["root"]] = nesting
        expect(compiled_shape(bodies[main].code) == source_shape(functions[0].get("loops", []), copied),
               "the compiled loops differ from the loops in the source")
        # A function without a body that only calls such callees has no loop to compare.
        looping = [(indices[f["root"]], f) for f in functions[1:] if f.get("loops") and f["root"] not in copied
                   and (indices[f["root"]] in bodies or source_shape(f["loops"], copied))]
        expect(all(i in bodies and compiled_shape(bodies[i].code) == source_shape(f["loops"], copied) for i, f in looping),
               "the compiled loops of a callee differ from the loops in the source")
        meta["loops"] = {"width": local_width(bodies[main].code),
                         "callees": [[i, f["root"], local_width(bodies[i].code)] for i, f in looping],
                         "copied": [[root, len(nesting)] for root, nesting in copied.items()]}
    if meta["calls"]:
        meta["index_encoding"] = "uleb2"
    return Target(meta, bodies)
