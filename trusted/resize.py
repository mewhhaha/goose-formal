"""Recognize constant-fill loops under the reserved, contiguous pool contract.

The source and Wasm projections here are trusted. They produce separate byte
vectors for the kernel-checked Resize.Contract instance.
"""
from . import syntax, wasm as quote
from .capture import chain, row
from .kernel import constructor, digest, nat, packed_images, vector
from .layout import Reader, expect, layout
from .wasm import INDEXED, PLAIN


# Both helpers exit at the first test of global 11 when the alias list is
# empty. Pin their entire bodies (including local declarations) and types.
HELPERS = {
    "Resolve": ("8945d81e2247894a0a4965986db04496651ff89af2a39378c7457826bf01ddbf", b"\x7f"),
    "Mirror": ("9cfd92e5ef1dbd9371b4694a100e6e32034106665f9ade97a55299bd38ca943d", b""),
}
STORES = {"Store8": 1, "Store16": 2, "Store32": 4, "Store64": 8}


def signed(r, bits):
    value = 0
    for bit in range(0, bits, 7):
        x = r.byte()
        value |= (x & 127) << bit
        if x < 128:
            return value - (1 << (bit + 7)) if x & 64 else value
    raise ValueError("invalid signed LEB")


def decode(r):
    # WebAssembly.validate has already checked typing and LEB ranges.
    indexed = {**INDEXED, 0x10: "Call", 0x23: "Global", 0x24: "WriteGlobal"}
    blocks = {2: "Block", 3: "Loop", 4: "If"}
    memory = {0x28: "Load32", 0x29: "Load64", 0x2b: "LoadF64", 0x2d: "Load8",
              0x36: "Store32", 0x37: "Store64", 0x39: "StoreF64", 0x3a: "Store8", 0x3b: "Store16"}
    while r.i < len(r.data):
        op = r.byte()
        if op in indexed:
            yield indexed[op], r.u32()
        elif op in blocks:
            yield blocks[op], r.byte()
        elif op in memory:
            align, offset = r.u32(), r.u32()
            yield memory[op], offset
        elif op in (0x41, 0x42):
            bits = 32 if op == 0x41 else 64
            yield f"I{bits}", signed(r, bits)
        elif op == 0x44:
            yield "F64", int.from_bytes(r.take(8), "little")
        elif op in (0x3f, 0x40):
            expect(r.byte() == 0, "expected memory zero")
            yield ("Pages" if op == 0x3f else "Grow"), None
        elif op == 0xfc:
            sub = r.byte()
            if sub == 11:
                expect(r.byte() == 0, "expected memory.fill on memory zero")
                yield "Fill", None
            else:
                expect(sub == 10 and r.take(2) == b"\0\0", "expected memory.copy")
                yield "Copy", None
        else:
            name = {5: "Else", 11: "End", 0x50: "Eqz64", 0x7f: "DivS64", 0x80: "DivU64",
                    0x81: "RemS64", 0x82: "RemU64", 0x61: "EqF64", 0x62: "NeF64",
                    0x63: "LtF64", 0x64: "GtF64", 0xa0: "AddF64", 0xa1: "SubF64",
                    0xa2: "MulF64", 0xa3: "DivF64", 0xb6: "Demote", 0xbb: "Promote"}.get(op, PLAIN.get(op))
            expect(name, f"unknown growth opcode {op}")
            yield name, None


class Machine:
    def __init__(self, binary, index, inputs=b"\x7f\x7e", outputs=b""):
        self.binary = binary
        r, signature, self.info = binary.body(index)
        expect(signature == (inputs, outputs), "wrong growth signature")
        self.info["body_sha256"] = digest(r.data)
        self.code = []
        self.offsets = [r.base + r.i]
        for op in decode(r):
            self.code.append(op)
            self.offsets.append(r.base + r.i)
        self.i = 0
        self.images = []

    def next(self, name):
        expect(0 <= self.i < len(self.code), f"missing {name} in growth body")
        op, arg = self.code[self.i]
        expect(op == name, f"growth instruction {self.i} expected {name}, got {op}")
        self.i += 1
        return arg

    def match(self, pattern):
        for word in pattern.split():
            op, _, arg = word.partition(":")
            if op in HELPERS:
                r, signature, _ = self.binary.body(self.next("Call"))
                sha, result = HELPERS[op]
                expect(signature == (b"\x7f\x7f", result) and digest(r.data) == sha,
                       f"unexpected {op} helper")
            else:
                value = self.next(op)
                expect(arg == "*" or value == (int(arg) if arg else None),
                       f"growth instruction {self.i-1} expected {word}, got {op}:{value}")

    def abort(self, diagnostic):
        # The first observable effect on this branch is the host abort.
        line = self.next("I32")
        helper = self.next("Call")
        reader, signature, _ = self.binary.body(helper)
        expect(signature == (b"\x7f", b""), "wrong pool failure signature")
        ops = list(decode(reader))
        expect(len(ops) == 6 and ops[0][0] == "I32" and ops[1:3] == [("I32", len(diagnostic)), ("Get", 0)]
               and ops[3][0] == "Call" and ops[4:] == [("Unreachable", None), ("End", None)],
               "wrong pool failure helper")
        host = ops[3][1]
        expect(host < self.binary.imported and self.binary.function_imports[host] ==
               (b"goose", b"abort", (b"\x7f" * 3, b"")), "wrong pool failure import")
        message = self.binary.image(ops[0][1], len(diagnostic))
        expect(bytes(message["bytes"]) == diagnostic, "wrong pool failure diagnostic")
        return {"helper": helper, "import": host, "line": line, "message": message}

    def exhaustion(self):
        self.info["exhaustion"] = self.abort(b"data region exhausted")

    def pages(self, end, frame=False):
        # Pool writes still require reserved storage. For stack frames
        # the page transition is a separate checked obligation.
        self.match(f"""Pages I32:16 Shl32 Gt32 If:64
            Get:{end} I32:16 Shr32 Get:{end} I32:65535 And32 Eqz32 Eqz32 Add32
            Pages Sub32 Grow I32:-1 Eq32 If:64""")
        if frame:
            self.info["page_failure"] = self.abort(b"linear memory exhausted")
        else:
            self.match("I32:* Call:*")
        self.match("Unreachable End End")

    def record(self, frame, width):
        # Evaluate the straight-line initializer with symbolic frame-relative
        # addresses. Never assume that uninitialized frame bytes are zero.
        memory = [None] * frame
        stack = []
        locals_ = {2: ("ptr", 0)}

        def pop(kind):
            expect(stack and stack[-1][0] == kind, f"expected {kind} in record initializer")
            return stack.pop()[1]

        while self.code[self.i:self.i+2] != [("Get", 3), ("Load32", 20)]:
            expect(self.i < len(self.code), "incomplete record initializer")
            op, a = self.code[self.i]
            self.i += 1
            if op == "Get":
                expect(a in locals_, "unexpected record local")
                stack.append(locals_[a])
            elif op in ("Set", "Tee"):
                expect(stack and a >= 4, "record overwrites a live local")
                locals_[a] = stack[-1]
                if op == "Set":
                    stack.pop()
            elif op in ("I32", "I64"):
                stack.append((op, a))
            elif op == "Wrap64":
                stack.append(("I32", pop("I64") & 0xffffffff))
            elif op == "Add32":
                offset = pop("I32")
                p = pop("ptr") + offset
                expect(0 <= p < frame, "record address outside frame")
                stack.append(("ptr", p))
            elif op == "Call":
                self.i -= 1
                self.match("Resolve")
                pop("I32")
                expect(stack and stack[-1][0] == "ptr", "expected frame pointer")
            elif op in STORES or op == "Copy":
                if op == "Copy":
                    size = pop("I32")
                    address = pop("I32")
                    image = self.binary.image(address, size)
                    self.images.append(image)
                    data = image["bytes"]
                else:
                    size = STORES[op]
                    word = pop("I64" if size == 8 else "I32")
                    data = (word % (1 << (8 * size))).to_bytes(size, "little")
                dest = pop("ptr") + (a or 0)
                expect(0 <= dest <= frame - size, "record store outside frame")
                memory[dest:dest+size] = data
            else:
                raise ValueError(f"unsupported initializer instruction {op}")
        expect(not stack and locals_.get(4) == ("ptr", 0) and None not in memory[:width],
               "incomplete record value")
        return bytes(memory[:width])

    def project(self, width, record):
        wide = not record and width == 8
        h = 3 if record else 2
        value = 7 if wide else h + 1
        length = h + (1 if wide else 2)
        pool, cursor, end, size = range(length+1, length+5)
        if wide:
            size += 1
        frame = 0
        if record:
            self.match("Global:0 Tee:2")
            frame = self.next("I32")
            expect(width <= frame < 65536, "bad record frame")
            self.match("Add32 Tee:3 Get:2 Lt32 Get:3 Global:10 Gt32 Or32 If:64")
            self.info["limits"] = self.binary.page_limits()
            self.info["stack_failure"] = self.abort(b"activation stack exhausted")
            self.match("Unreachable End Get:3")
            self.pages(3, frame=True)
            self.match("Get:3 WriteGlobal:0")
        start = self.i
        self.match(f"""Block:64 Block:64 Loop:64 Get:0 I32:24 Resolve Tee:{h}
            Load32:20 Eqz32 If:126 Get:{h} Load64:0 Else Get:{h} I32:* Call:* End
            I64:32 Shr64 Get:1 LtS64 Eqz32 BrIf:1 Get:0 I32:24 Resolve Set:{h}""")
        mode = int(record)
        if record:
            init = self.i
            payload = self.record(frame, width)
        else:
            word = self.next("I64" if wide else "I32")
            payload = (word % (1 << (8 * width))).to_bytes(width, "little")
            self.match(f"Set:{value}")
            init = self.i
        resume = self.i
        self.match(f"""Get:{h} Load32:20 Eqz32 If:127 Get:{h} Load32:4
            Else Get:{h} I32:* Call:* I64:32 Shr64 Wrap64 End I32:1 Add32 Set:{length}
            I64:{width} Set:{size} Get:{h} Load32:8 Tee:{pool} Load32:0 Tee:{cursor}
            Get:{pool} Load32:8 Lt32 Get:{cursor} Get:{pool} Gt32 Or32
            Get:{size} Get:{pool} Get:{cursor} Sub32 Extend32 Gt64 Or32 If:64""")
        self.exhaustion()
        self.match(f"Unreachable End Get:{cursor} Get:{size} Wrap64 Add32 Tee:{end}")
        self.pages(end)
        self.match(f"Get:{cursor} I32:{width} Resolve Get:{value}")
        if record:
            self.match(f"I32:{width} Resolve")
            if width == 8 and self.code[self.i:self.i+1] == [("Load64", 0)]:
                mode = 2
                self.match("Load64:0 Store64:0")
            else:
                self.match(f"I32:{width} Copy")
        else:
            self.match(f"Store{8*width}:0")
        self.match(f"""Get:{pool} Get:{end} Store32:0 Get:{h} Get:{length} Store32:4
            Get:{h} I32:4 Mirror Block:64 Get:{h} Load32:20 Eqz32 BrIf:0
            Get:{h} Get:{length} I32:* Call:* End Get:{cursor} Drop Br:0 End End Br:0 End""")
        if record:
            self.match("Get:2 WriteGlobal:0")
        self.match("End")
        expect(self.i == len(self.code), "trailing growth instructions")
        # Quote the original instruction spans, including all control
        # delimiters. Record construction still uses the evaluator above.
        resolve, read, _ = [arg for op, arg in self.code[start:init] if op == "Call"]
        calls = [arg for op, arg in self.code[resume:] if op == "Call"]
        full, fail = calls[1:3]
        mirror, write = calls[-2:]
        meta = [mode]
        immediates = [self.info["exhaustion"]["line"], resolve, read, full, fail, mirror, write]
        if record:
            stack = self.info["stack_failure"]
            immediates.extend([frame, stack["line"], stack["helper"]])
        for v in immediates:
            expect(0 <= v < 16384, "growth immediate exceeds two payload groups")
            meta.extend([v & 127, v >> 7])
        self.info["loop"] = dict(meta=meta, init=self.offsets[init], resume=self.offsets[resume])
        self.info.update(frame=frame, images=self.images)
        return payload


def source(audit, root):
    """Match the entire loop in the independent token stream and checked IR."""
    index, start, end = audit.bodies[root]
    tokens = audit.sources[index].tokens
    nodes = audit.nodes

    def text(n):
        return row(audit.tokens, n["token"])["text"]

    def child(n, key, kind):
        v = row(nodes, n[key])
        expect(v["kind"] == kind, f"wrong {key} at growth node {n['id']}")
        return v

    def only(n, kind):
        v = child(n, "first", kind)
        expect(v["next"] == -1, "extra growth statement or argument")
        return v

    def builtin(n):
        callee = child(n, "left", 17)
        sym = row(audit.symbols, n["symbol"])
        expect(callee["symbol"] == sym["id"] and callee["token"] == n["token"]
               and sym["flags"] == 65 and sym["node"] == -1
               and row(audit.tokens, sym["name_token"])["text"] == text(n), "wrong growth builtin")

    def use(n, param):
        expect(n["type_id"] == param["type_id"] and n["symbol"] == param["symbol"],
               "wrong growth parameter reference")

    fn = row(nodes, root)
    arr = child(fn, "first", 4)
    request = child(arr, "next", 4)
    ref = row(audit.types, arr["type_id"])
    array = row(audit.types, ref["element"])
    elem = row(audit.types, array["element"])
    expect(fn["left"] == request["next"] == -1 and request["type_id"] == 5
           and ref["kind"] == 7 and ref["flags"] == 0 and array["kind"] == 5
           and array["array_kind"] == 3 and array["size"] == 24, "wrong growth parameters")
    ret = only(child(fn, "right", 11), 33)
    expect(ret["flags"] & 2048 and ret["symbol"] == fn["symbol"], "expected implicit return")
    loop = only(ret, 28)
    test = child(loop, "left", 19)
    length = child(test, "left", 20)
    arg = only(length, 18)
    expect(test["integer"] == 39 and test["type_id"] == 1 and length["type_id"] == 5
           and arg["integer"] == 23 and arg["type_id"] == array["id"], "wrong growth guard")
    read = child(arg, "left", 17)
    target = child(test, "right", 17)
    body = child(loop, "right", 11)
    push = only(body, 20)
    dest = child(push, "first", 17)
    init = row(nodes, dest["next"])
    expect(init["next"] == -1 and init["type_id"] == elem["id"], "wrong push value")
    builtin(length)
    builtin(push)
    use(read, arr)
    use(target, request)
    use(dest, arr)

    pos = start

    def take(word, n=None):
        nonlocal pos
        expect(pos <= end and tokens[pos][1] == word and
               (n is None or audit.position(n, index) == pos), f"expected {word} in growth source")
        pos += 1

    for word, n in [("{", None), ("while", loop), (text(arr), read), (".", None), ("len", length),
                    ("<", test), (text(request), target), ("{", body), (text(arr), dest), (".", None),
                    ("push", push), ("(", None)]:
        take(word, n)

    def number(v):
        expect(v["kind"] == 12 and syntax.integer(text(v)) == v["integer"], "wrong integer literal")
        return v["integer"]

    def constant(v, ty):
        sym = row(audit.symbols, v["symbol"])
        decl = row(nodes, sym["node"])
        literal = child(decl, "right", 12)
        i = row(audit.tokens, decl["token"])["source"]
        p = audit.position(decl, i)
        words = [w for _, w in audit.sources[i].tokens[p-1:p+6]]
        expect(sym["flags"] == 2 and sym["owner"] == -1 and decl["kind"] == 10
               and decl["symbol"] == sym["id"] and decl["type_id"] == ty["id"] == 6
               and words == ["let", text(v), ":", "u8", "=", text(literal), ";"]
               and audit.position(literal, i) == p+4, "expected literal u8 constant")
        return number(literal)

    def encode(v, ty, default=None):
        # The interface pass has parsed each field's original declaration.
        # Link copied defaults recursively back to those exact tokens.
        if default is not None:
            expect(v["token"] == default["token"] and v["kind"] == default["kind"],
                   "initializer differs from declared default")
        kind = v["kind"]
        width = ty["size"]
        if kind == 26:
            record = row(nodes, ty["declaration"])
            name = child(v, "left", 38)
            expect(ty["kind"] == 8 and text(name) == text(record) and v["type_id"] == ty["id"]
                   and not record["flags"] & (1 << 43), "wrong record constructor")
            if default is None:
                take(text(name), name)
                take("{", v)
            else:
                expect(default["first"] == -1 and child(default, "left", 38)["token"] == name["token"],
                       "expected empty nested record constructor")
            members = audit.members[record["id"]]
            values = list(chain(nodes, v["first"]))
            expect(len(members) == len(values), "incomplete record")
            data = bytearray()
            explicit = 0
            for field, item in zip(members.values(), values):
                expect(item["kind"] == 48 and item["symbol"] == field["id"]
                       and item["type_id"] == field["type_id"] and field["integer"] == len(data),
                       "wrong field binding or order")
                original = None
                if item["flags"] & (1 << 24):
                    original = row(nodes, field["right"])
                else:
                    expect(default is None, "unexpected explicit nested initializer")
                    if explicit:
                        take(",")
                    take(text(field), item)
                    take(":")
                    explicit += 1
                data.extend(encode(row(nodes, item["right"]), row(audit.types, field["type_id"]), original))
            if default is None:
                take("}")
            expect(len(data) == width, "wrong record width")
            return bytes(data)
        if kind == 24:
            expect(default is not None and ty["kind"] == 5 and ty["array_kind"] == 0,
                   "expected fixed array default")
            values = list(chain(nodes, v["first"]))
            originals = list(chain(nodes, default["first"]))
            expect(len(values) == len(originals) == ty["count"], "wrong array default count")
            return b"".join(encode(x, row(audit.types, ty["element"]), d) for x, d in zip(values, originals))
        if default is None:
            take(text(v), v)
        expect(1 <= ty["id"] <= 9 and (v["type_id"] == ty["id"] or
               (kind == 18 and v["type_id"] == 5 and ty["id"] == 4)), "wrong scalar type")
        if kind == 15:
            expect(ty["id"] == 1 and text(v) in ("true", "false")
                   and v["integer"] == int(text(v) == "true"), "wrong Boolean")
            x = v["integer"]
        elif kind == 18:
            arg = child(v, "left", 12)
            expect(text(v) == "-" and v["integer"] == 22, "wrong negation")
            if default is None:
                take(text(arg), arg)
            else:
                expect(child(default, "left", 12)["token"] == arg["token"], "wrong negated literal")
            x = -number(arg)
        elif kind == 17:
            x = constant(v, ty)
        else:
            x = number(v)
        return x.to_bytes(width, "little", signed=2 <= ty["id"] <= 5)

    record = elem["kind"] == 8
    expect((record or elem["id"] in (4, 5, 6)) and 0 < elem["size"] <= 65536, "unsupported element")
    data = encode(init, elem)
    for word in (")", ";", "}", "}"):
        take(word)
    expect(pos == end + 1 and len(data) == elem["size"], "incomplete growth projection")
    return data, record


def collect(audit, binary, functions):
    loops = []
    for root, (i, start, end) in audit.bodies.items():
        name = audit.functions[root][0]
        tokens = audit.sources[i].tokens
        # Discover the idiom by syntax. Also require every named compiler
        # growth routine to pass, even if a change breaks the idiom.
        if not (name.startswith("gp_grow_") or (end-start >= 16 and tokens[start+1][1] == "while"
                and tokens[start+4][1] == "len" and tokens[start+10][1] == "push")):
            continue
        try:
            src, record = source(audit, root)
            machine = Machine(binary, functions[root]["index"])
            dst = machine.project(len(src), record)
            expect(src == dst, "different source and Wasm initializer bytes")
        except (ValueError, KeyError, OverflowError) as e:
            raise ValueError(f"{name} growth: {e}") from e
        loops.append({"root": root, "name": name, "record": record, "source": src.hex(),
                      "target": dst.hex(), **machine.info})
    expect(loops, "no constant-fill loops")
    return loops


def sections(loop, wasm):
    part = loop["loop"]
    return (part["meta"], wasm[loop["instruction_offset"]:part["init"]], wasm[part["resume"]:loop["end_offset"]])


def initializer(raw):
    reader = Reader(raw)
    images = quote.Static(set(), set())
    actions = []
    while reader.i < len(raw):
        op = reader.byte()
        if op == 0x10:
            # Bend links the resolver and checks its index against the raw call.
            reader.u32()
            actions.append("C.Resolve{}")
        else:
            actions.append("C.Op{W." + quote.instruction(reader, op, images) + "}")
    return "[" + ",".join(actions) + "]"


def proofs(loops, wasm):
    def literal(xs):
        return "[" + ",".join(f"{n}n" for n in xs) + "]"

    lines = ["import Base", "import ./Resize.bend as R", "import ./Pages.bend as P",
             "import ./ArrayGrow.bend as A", "import ./GrowCode.bend as C", "import ./Wasm.bend as W", ""]
    binary = layout(wasm)
    helpers = {}
    for loop in loops:
        src, dst = [literal(bytes.fromhex(loop[k])) for k in ("source", "target")]
        lines.extend([f"def grow{loop['root']}() -> R.Contract({src},{dst}):", f"  R.certify({src})", ""])
        lines.extend([f"def rows{loop['root']}() -> A.Rows({src},{dst}):", f"  A.grow({src})", ""])
        args = ",".join(literal(s) for s in sections(loop, wasm))
        lines.extend([f"def code{loop['root']}() -> C.Encoding({src},{args}):", "  {==}", ""])
        if loop["record"]:
            frame = loop["frame"]
            lines.extend([f"def page{loop['root']}() -> P.Contract({frame}n,16n):",
                          f"  P.certify({frame}n,16n,{{==}})", ""])
            root, part = loop["root"], loop["loop"]
            raw = wasm[part["init"]:part["resume"]]
            index = part["meta"][3] + 128 * part["meta"][4]
            if index not in helpers:
                reader, _, _ = binary.body(index)
                helper = quote.Body.read(reader, None, [])
                helpers[index] = helper.instructions
                lines.extend([f"def resolver{index}() -> W.Code:", f"  {helper.code}", ""])
            images = quote.packed_images(loop["images"])
            lines.extend([f"def fields{root}() -> List<&2,C.Action>:", f"  {initializer(raw)}", "",
                          f"def init{root}() -> C.Initializer({src},{frame}n,{quote.groups(index)},"
                          f"resolver{index}(),{images},fields{root}(),{literal(raw)},{literal(helpers[index])}):",
                          "  {==}", ""])
    return "\n".join(lines)


def audit_proof(loops, proof, wasm=None):
    if wasm is None:
        wasm = (proof.parent / "Module.wasm").read_bytes()
    binary = layout(wasm)
    statements = {s for s in proof.read_text().splitlines() if s.startswith(("grow", "page", "rows", "code", "init"))}
    for loop in loops:
        src, dst = [vector(nat(b) for b in bytes.fromhex(loop[k])) for k in ("source", "target")]
        expected = f"grow{loop['root']} : (Resize_3a_Contract +{src} +{dst}) ="
        expect(expected in statements, f"wrong growth statement for {loop['name']}")
        if loop["record"]:
            frame = nat(loop["frame"], 65535)
            expected = f"page{loop['root']} : (Pages_3a_Contract +{frame} +{nat(16)}) ="
            expect(expected in statements, f"wrong page statement for {loop['name']}")
        expected = f"rows{loop['root']} : (ArrayGrow_3a_Rows +{src} +{dst}) ="
        expect(expected in statements, f"wrong growth row statement for {loop['name']}")
        machine = Machine(binary, loop["function_index"])
        payload = machine.project(len(bytes.fromhex(loop["source"])), loop["record"])
        expect(payload.hex() == loop["target"] and all(loop.get(k) == v for k, v in machine.info.items()),
               f"wrong growth body for {loop['name']}")
        args = " ".join(vector(nat(b) for b in s) for s in sections(machine.info, wasm))
        expected = f"code{loop['root']} : (GrowCode_3a_Encoding {src} {args}) ="
        expect(expected in statements, f"wrong growth encoding for {loop['name']}")
        if loop["record"]:
            part = machine.info["loop"]
            raw = wasm[part["init"]:part["resume"]]
            low, high = part["meta"][3:5]
            index = low + 128 * high
            reader, _, _ = binary.body(index)
            helper = reader.data[reader.i:]
            groups = constructor("Wasm_3a_Groups", nat(low), nat(high))
            images = packed_images(machine.info["images"])
            root = loop["root"]
            expected = (f"init{root} : (GrowCode_3a_Initializer +{src} {frame} {groups} +resolver{index} "
                        f"{images} fields{root} {vector(map(nat, raw))} {vector(map(nat, helper))}) =")
            expect(expected in statements, f"wrong initializer statement for {loop['name']}")
