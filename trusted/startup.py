"""Execute the validated, loop-free selfhost initializer up to its call to main."""
from collections import Counter
import mmap
import operator

from . import resize
from .kernel import digest
from .layout import Reader, expect

PAGE = 65536
MASK = (1 << 32) - 1
OPS = {"Add32": operator.add, "Sub32": operator.sub, "Mul32": operator.mul,
       "Or32": operator.or_, "And32": operator.and_, "Gt32": operator.gt,
       "Lt32": operator.lt, "Eq32": operator.eq, "Ge32": operator.ge,
       "Gt64": operator.gt, "Shr32": lambda x, y: x >> (y & 31),
       "Shl32": lambda x, y: x << (y & 31)}
STRAIGHT = {*OPS, *resize.STORES, "Load32", "I32", "I64", "Set", "Tee", "Get",
            "Eqz32", "Extend32", "Wrap64", "Drop", "Pages", "Grow", "Global",
            "Copy", "Fill", "Call", "Unreachable"}
ABORTS = {"Eq32": b"linear memory exhausted", "Ge32": b"data-region count exhausted",
          "Or32": b"data region exhausted"}


def initial(binary):
    limits = binary.page_limits()
    maximum = limits["maximum"]
    expect(0 < limits["initial"] <= maximum <= 32768, "unsupported selfhost memory maximum")
    # A self-build reserves up to 2 GiB. Keep a zero-filled anonymous
    # mapping and expose only pages made accessible by memory.grow.
    backing = mmap.mmap(-1, maximum * PAGE, access=mmap.ACCESS_COPY)
    memory = memoryview(backing)[:limits["initial"] * PAGE]
    for base, data in binary.active_segments():
        expect(base+len(data) <= len(memory), "active segment outside memory")
        memory[base:base+len(data)] = data
    reader = Reader(binary.globals)
    globals_ = []
    for _ in range(reader.u32()):
        expect(reader.take(3) == b"\x7f\x01\x41", "unexpected selfhost global")
        globals_.append(resize.signed(reader, 32) & MASK)
        expect(reader.byte() == 11, "missing global end")
    reader.done()
    expect(len(globals_) == 12 and not globals_[11], "expected empty alias list")
    return memory, globals_, maximum


def bindings(m, main):
    # Check every call, even on untaken failure paths. A helper with
    # the same signature can report a different class of failure.
    roles = {}
    counts = Counter()
    end = len(m.code)-5
    expect(m.code[end:] == [("Call",main), ("End",None), ("Get",0), ("WriteGlobal",0), ("End",None)],
           "wrong main call or frame restoration")
    for pos, (op, arg) in enumerate(m.code[:end]):
        if op != "Call":
            continue
        if pos > 3 and m.code[pos-2] == ("If",64) and m.code[pos+1:pos+3] == [("Unreachable",None),("End",None)]:
            msg = b"activation stack exhausted" if pos == 13 else ABORTS.get(m.code[pos-3][0])
            expect(msg, "unexpected startup abort condition")
            expect(m.code[pos-1][0] == "I32", "missing diagnostic line")
            name = msg.decode()
            if arg not in roles:
                m.i = pos-1
                m.abort(msg)
        else:
            body, signature, _ = m.binary.body(arg)
            name = {b"": "Mirror", b"\x7f": "Resolve"}.get(signature[1])
            expect(name and signature[0] == b"\x7f\x7f" and digest(body.data) == resize.HELPERS[name][0],
                   "wrong startup memory helper")
        expect(roles.setdefault(arg, name) == name, "conflicting startup helper identity")
        counts[name] += 1
    return roles, dict(counts)


def snapshot(memory, globals_):
    return dict(pages=len(memory)//PAGE, globals=globals_.copy(), memory_sha256=digest(memory))


def simulate(binary, main, *, views=()):
    expect(not binary.has_start, "unexpected implicit start function")
    [start] = [idx for idx, names in binary.exports.items() if "_start" in names]
    m = resize.Machine(binary, start, b"", b"")
    expect(m.info["local_groups"] == [[6, "i32"], [1, "i64"]], "unexpected startup locals")
    m.match("Global:0 Tee:0 I32:648 Add32 Tee:1 Get:0 Lt32 Get:1 Global:10 Gt32 Or32 If:64")
    m.abort(b"activation stack exhausted")
    m.match("Unreachable End Get:1")
    m.pages(1, frame=True)
    m.match("Get:1 WriteGlobal:0 Block:64")
    roles, counts = bindings(m, main)
    memory, g, maximum = initial(binary)
    before = snapshot(memory, g)
    locals_ = [0]*7
    stack = []
    skipped = 0
    effects = Counter()

    def span(addr, n):
        expect(addr+n <= len(memory), "initializer access outside memory")
        return slice(addr, addr+n)

    # Validation provides the value types. This subset has empty blocks,
    # no else edges, no branches, no indirect calls and no loop backedges.
    depth = 0
    for op, arg in m.code[:-5]:
        if op in ("Block", "If"):
            expect(arg == 64, "unexpected startup block type")
            depth += 1
            if skipped or op == "If" and not stack.pop():
                skipped += 1
        elif op == "End":
            expect(depth > 0, "early initializer end")
            depth -= 1
            if skipped:
                skipped -= 1
        elif op == "WriteGlobal":
            expect(not skipped and arg == 0 and not effects[op], "unexpected global write")
            g[arg] = stack.pop()
            effects[op] += 1
        elif op not in STRAIGHT:
            raise ValueError(f"unsupported startup opcode {op}")
        elif skipped:
            continue
        elif op in ("I32", "I64"):
            stack.append(arg % (1 << int(op[1:])))
        elif op == "Get":
            stack.append(locals_[arg])
        elif op == "Global":
            stack.append(g[arg])
        elif op == "Set":
            locals_[arg] = stack.pop()
        elif op == "Tee":
            locals_[arg] = stack[-1]
        elif op in OPS:
            y, x = stack.pop(), stack.pop()
            stack.append(OPS[op](x,y) & MASK)
        elif op in ("Wrap64", "Extend32"):
            stack[-1] &= MASK
        elif op == "Eqz32":
            stack[-1] = int(stack[-1] == 0)
        elif op == "Drop":
            stack.pop()
        elif op == "Pages":
            stack.append(len(memory)//PAGE)
        elif op == "Grow":
            pages, amount = len(memory)//PAGE, stack.pop()
            expect(pages+amount <= maximum, "startup growth exceeds limit")
            memory = memoryview(memory.obj)[:(pages+amount)*PAGE]
            stack.append(pages)
            effects[op] += 1
        elif op == "Load32":
            stack.append(int.from_bytes(memory[span(stack.pop()+arg,4)], "little"))
            effects[op] += 1
        elif op in resize.STORES:
            width = resize.STORES[op]
            value, addr = stack.pop(), stack.pop()+arg
            memory[span(addr,width)] = value.to_bytes(8, "little")[:width]
            effects[op] += 1
        elif op in ("Copy", "Fill"):
            size, src, dst = stack.pop(), stack.pop(), stack.pop()
            target = span(dst,size)
            memory[target] = bytes(memory[span(src,size)]) if op == "Copy" else bytes([src & 255])*size
            effects[op] += 1
        elif op == "Call":
            # With global 11 clear, Resolve returns its first argument
            # and Mirror exits without writing. Both consume two i32s.
            expect(roles[arg] in ("Resolve", "Mirror") and g[11] == 0, "startup reached abort")
            stack.pop()
            if roles[arg] == "Mirror":
                stack.pop()
        else:
            raise ValueError("startup trapped")
    expect(depth == 1 and not skipped and not stack and locals_[0] == before["globals"][0]
           and g[0] == locals_[0]+648 <= g[10], "invalid frame or stack at main")
    result = dict(body=m.info, helpers=roles, calls=counts, effects=dict(effects),
                  instructions=len(m.code), initial=before, entry=snapshot(memory,g))
    if views:
        expect(g[11] == 0, "output global has active aliases")
        result["views"] = []
        for address in views:
            expect(0 <= address < 1 << 20, "unsupported address of output global")
            packed = int.from_bytes(memory[span(address, 8)], "little")
            pointer, width = packed & MASK, packed >> 32
            image = binary.image(pointer, width, output=True)
            data = list(memory[span(pointer, width)])
            expect(data == image["bytes"], "initialized output differs from module literal")
            result["views"].append(dict(address=address, pointer=pointer, bytes=data))
    return result
