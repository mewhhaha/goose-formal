"""Reject proofs over Wasm that an engine runs differently from the interpreter."""
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import kernel, reference
from trusted.kernel import constructor, nat, vector
from trusted.layout import Reader, helper_signature, layout
from trusted.wasm import Body


def reject(why, action, *args):
    try:
        action(*args)
    except ValueError as error:
        if why in str(error):
            return
        raise
    raise AssertionError(f"accepted {why}")


def uleb(n, width=1):
    out = []
    while n or len(out) < width:
        out.append(n & 127 | 128)
        n >>= 7
    return [*out[:-1], out[-1] & 127]


def sleb(n, width=1):
    out = []
    while True:
        out.append(n & 127 | 128)
        n >>= 7
        if len(out) >= width and n == (-1 if out[-1] & 64 else 0):
            return [*out[:-1], out[-1] & 127]


def value(groups, bits):
    n = sum(x << 7 * i for i, x in enumerate(groups)) % (1 << bits)
    return n - (1 << bits) if n >> bits - 1 else n


def list_ready(header, size, block):
    return [32, header, 32, size, 54, 2, 12, 32, header, 65, 0, 54, 2, 20, 32, header, 40, 2, 8, 32, block, 54, 2, 0]


def open_list(copy, header, block, low, size, none, count, line, *handlers):
    """The setup of a local array as WebAssembly text would assemble it."""
    line = sleb(sum(x << 7 * i for i, x in enumerate(line)))
    channels, memory, full = ([65, *line, 16, *uleb(low + 128 * high), 0, 11] for low, high in handlers)
    get, put, tee = (lambda x, op=op: [op, x] for op in (32, 33, 34))
    load, store = (lambda at, op=op: [op, 2, at] for op in (40, 54))
    grown = [63, 0, 65, 16, 116, 75, 4, 64, *get(block), 65, 16, 118, *get(block), 65, *sleb(65535), 113, 69, 69, 106,
             63, 0, 107, 64, 0, 65, 127, 70, 4, 64, *memory, 11]
    return [
        # Take a channel, find its bounds and enlarge the memory.
        35, 3, *tee(block), 35, 8, 79, 4, 64, *channels, *get(block), 65, 1, 106, 36, 3, 35, 9, *get(block), 65, 4, 108, 106,
        *tee(block), *load(0), *put(low), *get(block), *load(4), *tee(block), *grown,
        # Clear the header and write the control block at the end of the channel.
        *get(block), 65, 16, 107, *put(block), *get(copy), 65, 0, 65, 24, 252, 11, 0,
        *get(copy), *get(low), *store(0), *get(copy), *get(block), *store(8), *get(block), 65, 0, *store(4),
        *get(block), *get(low), *store(8), *get(copy), *load(8), *get(low), *store(0), *get(copy), *load(8), *load(0), 26,
        # Set the length and check that the elements fit.
        65, count, *put(size), *get(header), *load(8), *load(0), 26, 65, 0, 173, *put(none),
        *get(header), *load(8), *tee(block), *load(0), *tee(low), *get(block), *load(8), 73, *get(low), *get(block), 75, 114,
        *get(none), *get(block), *get(low), 107, 173, 86, 114, 4, 64, *full, *get(low), *get(none), 167, 106, *tee(block), *grown,
        *get(header), 65, 0, *store(16), *get(header), *get(block), *store(0), *get(header), *get(size), *store(4)]


def append_text(source, view, header, length, word, size, block, low, after, line, *handlers):
    """Inline contiguous text append, including the complete error paths."""
    line = sleb(sum(x << 7 * i for i, x in enumerate(line)))
    segment, memory, full = ([65, *line, 16, *uleb(a + 128 * b)] for a, b in handlers)
    get, put, tee = (lambda x, op=op: [op, x] for op in (32, 33, 34))
    load, store = (lambda at, op=op: [op, 2, at] for op in (40, 54))
    return [
        # Get the packed slice length and the old length. Reject u32 overflow.
        source, view, 66, 32, 136, 167, *put(length), *get(header), *load(20), 69, 4, 127,
        *get(header), *load(4), 5, *get(header), *segment, 66, 32, 136, 167, 11,
        173, *get(length), 173, 124, *tee(word), 66, *sleb(0xffffffff), 86, 4, 64, *full, 0, 11,
        *get(word), 167, *put(size), *get(length), 173, 66, 1, 126, *put(word),
        # Test both edges of the channel and the free space, then page capacity.
        *get(header), *load(8), *tee(block), *load(0), *tee(low), *get(block), *load(8), 73,
        *get(low), *get(block), 75, 114, *get(word), *get(block), *get(low), 107, 173, 86, 114,
        4, 64, *full, 0, 11, *get(low), *get(word), 167, 106, *tee(after), 63, 0, 65, 16, 116,
        75, 4, 64, *get(after), 65, 16, 118, *get(after), 65, *sleb(65535), 113, 69, 69, 106,
        63, 0, 107, 64, 0, 65, 127, 70, 4, 64, *memory, 0, 11, 11,
        # Copy and publish both the new cursor and the length.
        *get(low), *get(view), 167, *get(length), 252, 10, 0, 0,
        *get(block), *get(after), *store(0), *get(header), *get(size), *store(4)]


# Each entry gives the operands and the bytes of the instruction that the
# interpreter executes. LEB widths follow Encode.bend where it pads.
def faithful():
    for tag, op in (("Get", 32), ("Set", 33), ("Tee", 34), ("Br", 12), ("BrIf", 13)):
        for n in (0, 127):
            yield tag, (n,), [op, *uleb(n)]
    for n in (0, 127):
        yield "Ones64", (n,), [66, 0, 34, *uleb(n), 66, 127, 133]
        yield "Load32", (n,), [40, 2, *uleb(n)]
        yield "Unread", (n,), [40, 0, *uleb(n)]
        yield "Store32", (n,), [54, 2, *uleb(n)]
    for n in (0, 63, 64, 127):
        yield "Const64", (n,), [66, *sleb(n)]
    for n in (0, 63, 64, 127, 128, 255):
        yield "Small32", (n,), [65, *sleb(n)]
    for low, high in ((0, 0), (127, 0), (0, 1), (127, 127)):
        n = low + 128 * high
        pair = (low, high),
        yield "WriteBytes", pair, [16, *uleb(n)]
        yield "DeadCall", pair, [16, *uleb(n)]
        yield "Abort", pair, [16, *uleb(n), 0]
        yield "LoadField", (True, *pair), [41, 3, *uleb(n)]
        yield "LoadField", (False, *pair), [45, 0, *uleb(n)]
        yield "StoreField", (True, *pair), [55, 3, *uleb(n)]
        yield "StoreField", (False, *pair), [58, 0, *uleb(n)]
    for low, high in ((63, 0), (0, 1), (127, 63), (0, 64), (127, 127)):
        n = low + 128 * high
        yield "Large32", ((low, high),), [65, *sleb(n)]
        yield "FrameAdd", ((low, high),), [65, *sleb(n), 106]
        yield "Static32", (low, high, 0), [65, *sleb(n)]
        if high < 64:
            yield "Extended64", ((low, high),), [66, *sleb(n)]
    for a, b, c in ((0, 0, 1), (127, 127, 63)):
        yield "Static32", (a, b, c), [65, *sleb(a + (b << 7) + (c << 14))]
        yield "Variable32", (a, b, c), [65, *sleb(a + (b << 7) + (c << 14))]
    for a, b, c in ((0, 0, 1), (127, 127, 63), (127, 127, 127)):
        n = a + (b << 7) + (c << 14)
        yield "EmptyView", (a, b, c), [66, *sleb(n)]
        for width in (1, 4, 8, 4095):
            yield "StaticView", (a, b, c, width), [66, *sleb(n + (width << 32))]
    for bits in (0, 6, 7, 62):
        yield "Power64", (bits,), [66, *sleb(1 << bits)]
    for bits in (0, 6, 7, 63):
        yield "Boundary64", (True, bits), [66, *sleb(-(1 << bits))]
        yield "Boundary64", (False, bits), [66, *sleb((1 << bits) - 1)]
    for raw in ([0], [127, 128, 255], [16, 133, 128, 0, 26]):
        yield "Unentered", (raw,), raw
    for groups, width in (([], 1), ([63], 1), ([64], 2), ([127] * 4, 5), ([127] * 4 + [7], 5),
                          ([0] * 4 + [8], 5), ([127] * 4 + [15], 5)):
        yield "Literal32", (groups,), [65, *sleb(value(groups, 32), width)]
    for groups, width in (([], 1), ([127], 2), ([127] * 9, 10), ([0] * 9 + [1], 10),
                          ([0, 64] + [127] * 7 + [1], 2)):
        yield "Magnitude64", (groups,), [66, *sleb(value(groups, 64), width)]
    for low in ([], [0], [127] * 3):
        for top in (0, 63):
            groups = [*low, 64 + top, 127, 127, 127, 127, 127]
            yield "Negative32", (low, top), [65, *sleb(value(groups, 32), len(low) + 1)]
    for fields in ((0, 1, 2), (127, 0, 126)):
        yield "ListReady", fields, list_ready(*fields)
    # The copy of the header's address may be the header or the size.
    for fields in ((1, 1, 3, 4, 5, 6, 0, [1], (0, 0), (127, 0), (0, 1)),
                   (5, 1, 3, 4, 5, 6, 1, [64], (5, 0), (6, 0), (7, 0)),
                   (0, 127, 126, 125, 124, 123, 1, [127] * 4, *[(127, 127)] * 3)):
        yield "OpenList", fields, open_list(*fields)
    for fields in (TEXT, (34, 127, 126, 125, 124, 123, 122, 121, 120, [127] * 4, *[(127, 127)] * 3)):
        yield "AppendText", fields, append_text(*fields)


TEXT = 32, 0, 1, 2, 3, 4, 5, 6, 7, [1], (0, 0), (127, 0), (0, 1)
LIST = 1, 1, 3, 4, 5, 6, 0, [1], (0, 0), (127, 0), (0, 1)
# The same bytes start another instruction, or give a different constant.
ALIASES = [
    *((tag, (128,), [op, 128]) for tag, op in (("Get", 32), ("Set", 33), ("Tee", 34), ("Br", 12), ("BrIf", 13))),
    ("Ones64", (128,), [66, 0, 34, 128, 66, 127, 133]),
    ("Load32", (128,), [40, 2, 128]),
    ("Unread", (128,), [40, 0, 128]),
    ("Store32", (128,), [54, 2, 128]),
    *((tag, (pair,), [16, *data]) for tag in ("DeadCall", "WriteBytes")
      for pair, data in (((128, 0), [128]), ((5, 128), [133, 128]))),
    ("Abort", ((128, 0),), [16, 128, 0]),
    ("LoadField", (True, (128, 0)), [41, 3, 128]),
    ("StoreField", (False, (5, 128)), [58, 0, 133, 128]),
    ("Large32", ((64, 0),), [65, *sleb(-64)]),
    ("FrameAdd", ((64, 0),), [65, *sleb(-64), 106]),
    ("Extended64", ((64, 0),), [66, *sleb(-64)]),
    ("Extended64", ((0, 64),), [66, *sleb(-8192)]),
    ("Static32", (64, 0, 0), [65, *sleb(-64)]),
    ("Static32", (0, 0, 64), [65, *sleb(-(1 << 20))]),
    ("Static32", (0, 0, 128), [65, 128, 128, 128]),
    ("Variable32", (64, 0, 0), [65, *sleb(-64)]),
    ("Variable32", (0, 0, 64), [65, *sleb(-(1 << 20))]),
    ("Variable32", (0, 0, 128), [65, 128, 128, 128]),
    ("ListReady", (128, 1, 2), list_ready(128, 1, 2)),
    ("AppendText", (32, 128, *TEXT[2:]), append_text(32, 128, *TEXT[2:])),
    ("OpenList", (128, *LIST[1:]), open_list(128, *LIST[1:])),
    ("OpenList", (*LIST[:2], 128, *LIST[3:]), open_list(*LIST[:2], 128, *LIST[3:])),
    ("Literal32", ([0] * 4 + [16],), [65, 128, 128, 128, 128, 128]),
    ("Negative32", ([], 64), [65, 128]),
]
# These have no Wasm encoding or lie beyond the decoder's range.
OUTSIDE = [
    ("Const64", (128,)), ("Small32", (256,)), ("Power64", (63,)), ("Boundary64", (True, 64)),
    ("EmptyView", (0, 0, 128)), ("StaticView", (0, 128, 0, 1)), ("StaticView", (0, 0, 0, 4096)),
    ("Literal32", ([0] * 6,)), ("Literal32", ([128],)), ("Negative32", ([0] * 4, 0)), ("Negative32", ([128], 0)),
    ("Unentered", ([],)), ("Unentered", ([65, 256],)),
    # The rules follow each local of the setup separately, and an array
    # starts with at most one element.
    ("AppendText", (33, *TEXT[1:])),
    *(("AppendText", (*TEXT[:i], 0, *TEXT[i + 1:])) for i in range(2, 9)),
    *(("AppendText", (*TEXT[:9], line, *TEXT[10:])) for line in ([], [128], [1] * 5)),
    *(("AppendText", (*TEXT[:i], (128, 0), *TEXT[i + 1:])) for i in range(10, 13)),
    ("ListReady", (1, 1, 2)), ("ListReady", (1, 2, 1)), ("ListReady", (3, 2, 2)),
    *(("OpenList", (*LIST[:i], 3, *LIST[i + 1:])) for i in (0, 1, 3, 4, 5)), ("OpenList", (6, *LIST[1:])),
    ("OpenList", (*LIST[:6], 2, *LIST[7:])),
    *(("OpenList", (*LIST[:7], line, *LIST[8:])) for line in ([], [128], [1] * 5)),
    *(("OpenList", (*LIST[:i], (128, 0), *LIST[i + 1:])) for i in (8, 9, 10)),
    ("Magnitude64", ([0] * 9 + [2],)), ("Magnitude64", ([0] * 11,)), ("Magnitude64", ([128],)),
]


def bend(x):
    if type(x) is bool:
        return f"{x}{{}}"
    if type(x) is tuple:
        return f"W.Groups{{{x[0]}n, {x[1]}n}}"
    return "[" + ", ".join(f"{n}n" for n in x) + "]" if type(x) is list else f"{x}n"


def quote(x):
    if type(x) is bool:
        return constructor(str(x))
    if type(x) is tuple:
        return constructor("Wasm_3a_Groups", *map(nat, x))
    return vector(nat(n, 4096) for n in x) if type(x) is list else nat(x, 4096)


END = constructor("Wasm_3a_End")


def step(tag, fields, tail=END):
    return constructor("Wasm_3a_Step", constructor("Wasm_3a_" + tag, *map(quote, fields)), tail)


def define(name, term, hole=False):
    ty, binder = ("∀x0 : Wasm_3a_Code -> ", "λx0 => ") if hole else ("", "")
    return f"\nTarget_3a_{name} : {ty}Wasm_3a_Code =\n  {binder}{term}\n"


def ranges():
    """Compare every boundary of the audit with BendTT's evaluation of the encoder."""
    good, outside = list(faithful()), "operand outside its encoded range"
    for tag, fields, _ in good:
        kernel.audit_code(define("code", step(tag, fields)), "code")
    for tag, fields, *_ in ALIASES + OUTSIDE:
        reject(outside, kernel.audit_code, define("code", step(tag, fields)), "code")
    call = lambda low, high, body: constructor("Wasm_3a_Call", quote((low, high)), nat(2), body, END)
    found = kernel.audit_code(define("code", call(127, 127, "Target_3a_callee16383")), "code")
    assert found[1] == {("callee", 16383)}
    for body in (END, "Target_3a_callee3", "Target_3a_other5"):
        reject("unrecognized Wasm callee", kernel.audit_code, define("code", call(5, 0, body)), "code")
    for pair in ((128, 0), (0, 128)):
        reject(outside, kernel.audit_code, define("code", call(*pair, END)), "code")

    empty = define("code", step("EmptyView", (0, 0, 4)))
    kernel.audit_code(empty, "code", 65536)
    reject("empty text source", kernel.audit_code, empty, "code", 65535)

    # New operands must be given a range here before a proof can use them.
    instr = (ROOT / "src/Wasm.bend").read_text().split("\ntype Instr is Data:\n")[1].split("\n\n")[0]
    fields = set(re.findall(r"^  (\w+)\{[^}]", instr, re.M))
    # The stand-in for a function with its own proof has no bytes, so no code may contain it.
    known = constructor("Wasm_3a_Known", constructor("Wasm_3a_Complete"), constructor("Spec_3a_Numeral"), nat(0),
                        constructor("Wasm_3a_Needed", *["()"] * 3, nat(0), nat(0)))
    reject("unrecognized Wasm code term", kernel.audit_code, define("code", constructor("Wasm_3a_Step", known, END)), "code")
    fields.remove("Known")
    assert fields == kernel.OPERANDS.keys() - {"Call"} == {tag for tag, *_ in good}
    assert {tag for tag, *_ in ALIASES + OUTSIDE} == fields

    laws = "".join(f"def law{i}() -> {{E.instr(W.{tag}{{{', '.join(map(bend, args))}}}, Nil{{}}) == "
                   f"{bend(data)} : List<&2,Nat>}}:\n  {{==}}\n\n"
                   for i, (tag, args, data) in enumerate(good + ALIASES))
    with tempfile.TemporaryDirectory() as work:
        for name in ("Semantics", "Signed", "Bits", "Goose", *reference.LIBRARIES["wasm"]):
            shutil.copyfile(ROOT / f"src/{name}.bend", Path(work) / f"{name}.bend")
        (Path(work) / "Ranges.bend").write_text(
            "import Base\nimport ./Wasm.bend as W\nimport ./Encode.bend as E\n\n" + laws)
        result = subprocess.run(["bend", "Ranges.bend", "--verdict"], cwd=work, capture_output=True, text=True)
        if result.returncode or result.stdout.strip() != kernel.VERDICT:
            raise AssertionError(result.stdout[-1500:] + result.stderr[-1500:])
    print(f"BendTT encoded {len(good)} accepted operands faithfully and {len(ALIASES)} rejected ones as other code")


def hidden():
    """An operand must be written out, not computed or taken from another definition."""
    bad = step("Set", (128,))
    split = define("code", "(Target_3a_code__first Target_3a_code__second)")
    first = define("code__first", step("Get", (0,), "x0"), hole=True)
    kernel.audit_code(split + first + define("code__second", step("Drop", ())), "code")
    outside = "Set operand outside its encoded range"
    reject(outside, kernel.audit_code, split + first + define("code__second", bad), "code")
    reject(outside, kernel.audit_code,
           split + define("code__first", step("Set", (128,), "x0"), hole=True) + define("code__second", END), "code")
    for operand in ("(Nat.add " + nat(100) + " " + nat(28) + ")", "Target_3a_operand", "x0"):
        term = step("Set", (0,)).replace(nat(0), operand, 1)
        reject("unrecognized Set operand", kernel.audit_code, define("code", term), "code")
    for term in ("(Wasm_3a_rewind " + bad + " " + END + ")", "Model_3a_code", "x0"):
        reject("unrecognized Wasm code term", kernel.audit_code, define("code", term), "code")
    for book in ("", define("code", END) * 2, define("code", END) + define("code", END).replace("\n", "\nopaque ", 1)):
        reject("unrecognized Wasm code definition", kernel.audit_code, book, "code")
    print("Rejected computed operands, foreign code terms and ambiguous definitions")


def refused(receipt, why, *commands):
    for command in commands or (["replay", "--kernel-only"],):
        result = subprocess.run([ROOT / "gooxedo", command[0], receipt, *command[1:]], capture_output=True, text=True)
        if result.returncode != 1 or why not in result.stderr:
            raise AssertionError(f"forged receipt with {command}: {result}")


def pinned(result, folder, target, signature, function, scope, post):
    claims, checks = result
    book = (folder / "Proof.bendtt").read_text()
    return claims, {**checks, "interpreters": reference.audit(folder, book, True, scope is not None)}


def code(*steps):
    """Render Bend code from instructions, nested bodies and calls."""
    out = "W.End{}"
    for tag, *args in reversed(steps):
        if tag == "Call":
            index, arity = args
            out = f"W.Call{{{bend((index & 127, index >> 7))}, {arity}n, callee{index}(), {out}}}"
        elif args and isinstance(args[0], list):
            out = f"W.{tag}{{{', '.join(code(*body) for body in args)}, {out}}}"
        else:
            out = f"W.Step{{W.{tag}{{{', '.join(map(bend, args))}}}, {out}}}"
    return out


def rebuild(module, edits):
    out, reader = bytearray(module[:8]), Reader(module)
    reader.i = 8
    while reader.i < len(module):
        kind, section = reader.byte(), reader.part().data
        if kind in edits:
            table = Reader(section)
            count, body = edits[kind](table.u32(), table)
            section = bytes([*uleb(count), *body])
        out += bytes([kind, *uleb(len(section))]) + section
    return bytes(out)


def forge(work, name, source, attack, answer):
    """Prove a claim about f over a replaced body that a Wasm engine runs differently.

    The attack receives the quoted target, its module layout and the exports.
    It returns the local groups, bytes and Bend code of f with other edits of
    module sections.
    """
    path = work / f"{name}.goose"
    path.write_text(source)
    loader = SourceFileLoader("forged_gooxedo", str(ROOT / "gooxedo"))
    cli = module_from_spec(spec_from_loader(loader.name, loader))
    sys.modules[loader.name] = cli  # Dataclasses look up their module.
    loader.exec_module(cli)
    cli.BUILD = work
    model, capture, (quoted, module), record = cli.extract(path, "f", 2)
    binary, index = layout(module), quoted.metadata["function_index"]
    exports = {name: i for i, names in binary.exports.items() for name in names}
    target = quoted.bodies[index]
    target.split = None
    local, data, target.code, edits, added = attack(quoted, binary, exports)
    target.instructions = bytes(data)

    def bodies(count, table):
        found = [table.take(table.u32()) for _ in range(count)]
        found[index - binary.imported] = bytes([*local, *data])
        found.extend(added)
        return len(found), b"".join(bytes(uleb(len(b))) + b for b in found)
    forged = rebuild(module, {**edits, 10: bodies})
    parsed = layout(forged)
    for entry in (quoted.metadata, *quoted.metadata.get("callees", [])):
        entry.update(parsed.body(entry["function_index"])[2])
    run = ("const m = await WebAssembly.compile(require('fs').readFileSync(0));"
           "const host = new Proxy({}, {get: () => new Proxy({}, {get: () => () => 0})});"
           "console.log(String((await WebAssembly.instantiate(m, host)).exports.f(7n)));")
    result = subprocess.run(["node", "-e", "(async () => {" + run + "})()"], input=forged, capture_output=True)
    if result.stdout.strip() != answer:
        raise AssertionError(f"forged module did not return {answer}: {result}")

    # Build the receipt as if these audits did not exist. BendTT accepts it.
    checked, full = kernel.audit_code, cli.audit
    kernel.audit_code = lambda *_: None
    cli.audit = lambda *args, pin, partial=False: pinned(full(*args, partial=partial), *args)
    try:
        folder, _ = cli.verify(model, capture, (quoted, forged), record, None)
    finally:
        kernel.audit_code, cli.audit = checked, full
    folder = Path(folder)
    return folder if folder.is_file() else folder / "receipt.json", forged


IDENTITY = "export fn f(x: i64) -> i64 {\n    return x;\n}\n"
COMMANDS = (["replay", "--kernel-only"], ["replay"], ["predicate", "--wasm"])


def absorbed(work):
    """Prove f(x) = x over bytes that a Wasm engine runs as f(x) = 5."""
    # In the second and third local.set, 128 continues the LEB. An engine
    # reads one large local index and skips i64.const together with it.
    steps = [("Get", 0), ("Set", 26), ("Const64", 5), ("Get", 0), ("Set", 128), ("Const64", 33), ("Drop",),
             ("Get", 0), ("Set", 128), ("Const64", 32), ("Drop",), ("Drop",), ("Get", 26)]
    data = bytes.fromhex("2000211a42052000218042211a2000218042201a1a201a0b")
    receipt, forged = forge(work, "operands", IDENTITY,
                            lambda *_: ([*uleb(1), *uleb(9000), 0x7e], data, code(*steps), {}, []), b"5")
    outside = "Set operand outside its encoded range"
    refused(receipt, outside, *COMMANDS)

    # The same audit covers a callee's instructions.
    book = (receipt.parent / "Proof.bendtt").read_text()
    meta = json.loads(receipt.read_bytes())["wasm"]
    callee = book.replace("Target_3a_code", "Target_3a_callee9").replace("Target_3a_encoding :", "Target_3a_encoding9 :")
    for text, i in ((book, None), (callee, 9)):
        reject(outside, kernel.audit_encoding, text, forged, meta, i)
    print("Rejected operands that turn f(x) = x into f(x) = 5, in replay and predicate checks")


def unlinked(work):
    """Prove f(x) = x over a call to g(x) = 3 * x, whose body the proof replaces."""
    def attack(quoted, binary, exports):
        g, modules = exports["g"], quoted.modules

        def changed(*args):
            text, files = modules(*args)
            # The receipt names no calls and the proof has no law about them.
            short = re.sub(r"law linkage:.*?def linkage\(\):\n  \{==\}\n", "", text, flags=re.S)
            assert short != text
            del quoted.metadata["calls"], quoted.metadata["callees"]
            body = f"def callee{g}() -> W.Code:\n  {code(('Get', 0))}\n\n"
            return short.replace("def code() ->", body + "def code() ->", 1), files
        quoted.modules = changed
        return [0], [32, 0, 16, *uleb(g), 11], code(("Get", 0), ("Call", g, 1)), {}, []
    source = "export fn g(x: i64) -> i64 {\n    return x * 3;\n}\n" + IDENTITY
    receipt, _ = forge(work, "unlinked", source, attack, b"21")
    refused(receipt, "missing Wasm call bindings", *COMMANDS)
    print("Rejected a call that the receipt leaves out")


def runtime_globals(aliases):
    """Add the runtime's mutable i32 globals up to index 11."""
    def edit(count, table):
        assert count < 12
        extra = [b"\x7f\x01\x41" + bytes([aliases * (i == 11)]) + b"\x0b" for i in range(count, 12)]
        return 12, table.data[table.i:] + b"".join(extra)
    return edit


def aliased(work):
    """Prove f(x) = x over a branch on global 11, which starts at one."""
    data = bytes.fromhex("230b047e42050520000b0b")
    steps = code(("ReadAliases",), ("If64", [("Const64", 5)], [("Get", 0)]))
    receipt, forged = forge(work, "aliased", IDENTITY, lambda *_: ([0], data, steps, {6: runtime_globals(1)}, []), b"5")
    refused(receipt, "forwarding list global 11 must start at zero")

    # An honest initial value still needs the assumption in the receipt.
    meta, start = json.loads(receipt.read_bytes())["wasm"], b"\x7f\x01\x41\x01\x0b"
    at = forged.rindex(start, 0, meta["body_offset"])
    honest = forged[:at] + start.replace(b"\x41\x01", b"\x41\x00") + forged[at + len(start):]
    functions = {meta["function_index"]: ({"ReadAliases"}, set())}
    reject("missing runtime forwarding assumption", kernel.audit_profile, honest, meta, functions, {})
    kernel.audit_profile(honest, {**meta, "empty_channels": True}, functions, {})
    print("Rejected a nonzero forwarding list and an unstated assumption about it")


def returned(work):
    """Prove f(x) = x with a value that a function without results returns."""
    def attack(quoted, binary, _):
        helper = binary.imported + len(binary.bodies)
        resolver = helper + 1
        types = []

        def signatures(count, table):
            types.extend([count, count + 1])
            return count + 2, table.data[table.i:] + bytes.fromhex("60027f7f0060027f7f017f")

        def declared(count, table):
            return count + 2, table.data[table.i:] + bytes([*uleb(types[0]), *uleb(types[1])])
        void = bytes.fromhex("20000f0b")
        # The branch out of the block drops the operand that is left over in
        # the interpreter or missing in an engine.
        body = bytes([65, 0, 65, 1, 65, 0, 16, *uleb(helper)]) + bytes.fromhex("2101024020010f0b000b")
        quoted.bodies = {
            helper: Body(void, code(("Get", 0), ("ReturnOne",)), []),
            resolver: Body(body, code(("False32",), ("True32",), ("False32",), ("Call", helper, 2), ("Set", 1),
                                      ("Block", [("Get", 1), ("ReturnOne",)]), ("Unreachable",)), []),
            quoted.metadata["function_index"]: quoted.bodies[quoted.metadata["function_index"]]}
        calls = [[resolver, 2], [helper, 2]]
        quoted.bodies[quoted.metadata["function_index"]].calls = calls
        quoted.metadata.update(
            calls=calls, index_encoding="uleb2", empty_channels=True, empty_pages=True,
            callees=[{"function_index": helper, **helper_signature((b"\x7f\x7f", b""))},
                     {"function_index": resolver, **helper_signature((b"\x7f\x7f", b"\x7f"))}])
        # Save the page mark first, so that the page resolver's premise holds.
        data = (bytes.fromhex("23012102230821034100410010") + bytes(uleb(resolver))
                + bytes.fromhex("047e20000542050b0b"))
        steps = code(("ReadSP",), ("Set", 2), ("ReadMark",), ("Set", 3), ("False32",), ("False32",),
                     ("Call", resolver, 2), ("If64", [("Get", 0)], [("Const64", 5)]))
        return [1, 3, 0x7f], data, steps, {1: signatures, 3: declared, 6: runtime_globals(0)}, [b"\0" + void, b"\0" + body]
    receipt, _ = forge(work, "returned", IDENTITY, attack, b"5")
    refused(receipt, "return outside single-result helper")
    print("Rejected a value returned by a function without results")


def recursion():
    """An empty leaf may only stand for a call inside its own function."""
    def profile(calls, **fields):
        target = {"function_index": 0, "callees": [{"function_index": i} for i in calls if i], **fields}
        kernel.audit_profile(b"", target, {i: (set(), set(found)) for i, found in calls.items()}, {})
    call, leaf = (lambda i: ("callee", i)), (lambda i: ("return", i))
    entry = [call(1), call(2)]
    profile({0: [call(1)], 1: [call(2)], 2: []})
    profile({0: [call(0), *entry], 1: [leaf(1), call(3)], 2: [leaf(2)], 3: []}, nested=[1, 2], recursive=True)
    unbound = "unbound recursive Wasm call"
    for calls in ({0: [call(0)]}, {0: [call(1)], 1: [call(0)]}, {0: [call(1)], 1: [call(1)]}, {0: [call(1)], 1: [leaf(1)]},
                  {0: [leaf(1)], 1: []}, {0: [call(7)]}):
        reject(unbound, profile, calls)
    reject(unbound, lambda: profile({0: [call(1)], 1: [call(0)]}, recursive=True))
    # Two functions may call each other only as a query and its one helper.
    pair = dict(nested=[2], recursive=True, layered=[1], helper=1)
    profile({0: [call(0), *entry], 1: [call(0)], 2: [leaf(2)]}, **pair)
    for calls in ({0: [call(0), *entry], 1: [call(0)], 2: [leaf(2), call(0)]}, {0: entry, 1: [call(1)], 2: []},
                  {0: entry, 1: [leaf(1)], 2: []}):
        reject("", lambda: profile(calls, **pair))
    reject("helper of a pair query called by another function",
           lambda: profile({0: entry, 1: [call(0)], 2: [call(1)]}, **pair))
    # Function 0 enters query 1. It can also be the helper that the query calls.
    entered = dict(nested=[2], layered=[1], entered={"index": 1, "calls": 1})
    own, other = dict(entered, helper=0), dict(entered, helper=3)
    profile({0: [call(1)], 1: [leaf(1), call(0), call(2)], 2: [leaf(2)]}, **own)
    profile({0: [call(1), call(2)], 1: [leaf(1), call(3), call(2)], 2: [leaf(2)], 3: [leaf(1)]}, **other)
    for calls in ({0: [call(1), call(0)], 1: [], 2: []}, {0: [call(1), leaf(1)], 1: [], 2: []},
                  {0: [call(1)], 1: [call(1)], 2: []}, {0: [call(1)], 1: [call(2)], 2: [call(1)]},
                  {0: [call(1)], 1: [call(2)], 2: [leaf(1)]}, {0: [call(1)], 1: [call(2)], 2: [call(0)]}):
        reject(unbound, lambda: profile(calls, **own))
    for calls in ({0: [call(1)], 1: [call(0)], 2: [], 3: []}, {0: [call(1)], 1: [call(3)], 2: [], 3: [call(1)]},
                  {0: [call(1)], 1: [call(3)], 2: [], 3: [call(0)]}):
        reject(unbound, lambda: profile(calls, **other))
    reject("helper of a pair query called by another function",
           lambda: profile({0: [call(1), call(3)], 1: [call(3)], 2: [], 3: [leaf(1)]}, **other))
    crossed = "nested query calls another recursive query"
    for calls in ({0: entry, 1: [leaf(1), call(2)], 2: [leaf(2)]},
                  {0: entry, 1: [leaf(1), call(3)], 2: [leaf(2)], 3: [call(2)]}):
        reject(crossed, lambda: profile(calls, nested=[1, 2]))
    print("Rejected unbound recursive calls and nested queries that call each other")


def check(work):
    ranges()
    hidden()
    recursion()
    absorbed(work)
    unlinked(work)
    aliased(work)
    returned(work)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
