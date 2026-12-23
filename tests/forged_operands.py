"""Reject proofs whose operands encode as different Wasm instructions."""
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
from trusted.layout import Reader, layout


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


# Each entry gives the operands and the bytes of the instruction that the
# interpreter executes. LEB widths follow Encode.bend where it pads.
def faithful():
    for tag, op in (("Get", 32), ("Set", 33), ("Tee", 34), ("Br", 12), ("BrIf", 13)):
        for n in (0, 127):
            yield tag, (n,), [op, *uleb(n)]
    for n in (0, 127):
        yield "Ones64", (n,), [66, 0, 34, *uleb(n), 66, 127, 133]
        yield "Load32", (n,), [40, 2, *uleb(n)]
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


# The same bytes start another instruction, or give a different constant.
ALIASES = [
    *((tag, (128,), [op, 128]) for tag, op in (("Get", 32), ("Set", 33), ("Tee", 34), ("Br", 12), ("BrIf", 13))),
    ("Ones64", (128,), [66, 0, 34, 128, 66, 127, 133]),
    ("Load32", (128,), [40, 2, 128]),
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
    ("Literal32", ([0] * 4 + [16],), [65, 128, 128, 128, 128, 128]),
    ("Negative32", ([], 64), [65, 128]),
]
# These have no Wasm encoding or lie beyond the decoder's range.
OUTSIDE = [
    ("Const64", (128,)), ("Small32", (256,)), ("Power64", (63,)), ("Boundary64", (True, 64)),
    ("EmptyView", (0, 0, 128)), ("StaticView", (0, 128, 0, 1)), ("StaticView", (0, 0, 0, 4096)),
    ("Literal32", ([0] * 6,)), ("Literal32", ([128],)), ("Negative32", ([0] * 4, 0)), ("Negative32", ([128], 0)),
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
    return vector(map(nat, x)) if type(x) is list else nat(x, 4096)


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
        kernel.audit_operands(define("code", step(tag, fields)), "code")
    for tag, fields, *_ in ALIASES + OUTSIDE:
        reject(outside, kernel.audit_operands, define("code", step(tag, fields)), "code")
    call = lambda *pair: constructor("Wasm_3a_Call", quote(pair), nat(2), END, END)
    kernel.audit_operands(define("code", call(127, 127)), "code")
    for pair in ((128, 0), (0, 128)):
        reject(outside, kernel.audit_operands, define("code", call(*pair)), "code")

    # New operands must be given a range here before a proof can use them.
    instr = (ROOT / "src/Wasm.bend").read_text().split("\ntype Instr is Data:\n")[1].split("\n\n")[0]
    fields = set(re.findall(r"^  (\w+)\{[^}]", instr, re.M))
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
    kernel.audit_operands(split + first + define("code__second", step("Drop", ())), "code")
    outside = "Set operand outside its encoded range"
    reject(outside, kernel.audit_operands, split + first + define("code__second", bad), "code")
    reject(outside, kernel.audit_operands,
           split + define("code__first", step("Set", (128,), "x0"), hole=True) + define("code__second", END), "code")
    for operand in ("(Nat.add " + nat(100) + " " + nat(28) + ")", "Target_3a_operand", "x0"):
        term = step("Set", (0,)).replace(nat(0), operand, 1)
        reject("unrecognized Set operand", kernel.audit_operands, define("code", term), "code")
    for term in ("(Wasm_3a_rewind " + bad + " " + END + ")", "Model_3a_code", "x0"):
        reject("unrecognized Wasm code term", kernel.audit_operands, define("code", term), "code")
    for book in ("", define("code", END) * 2, define("code", END) + define("code", END).replace("\n", "\nopaque ", 1)):
        reject("unrecognized Wasm code definition", kernel.audit_operands, book, "code")
    print("Rejected computed operands, foreign code terms and ambiguous definitions")


def refused(command, receipt, why):
    result = subprocess.run([ROOT / "gooxedo", command[0], receipt, *command[1:]], capture_output=True, text=True)
    if result.returncode != 1 or why not in result.stderr:
        raise AssertionError(f"forged receipt with {command}: {result}")


def pinned(result, folder, target, signature, function, scope, post):
    claims, checks = result
    book = (folder / "Proof.bendtt").read_text()
    return claims, {**checks, "interpreters": reference.audit(folder, book, True, scope is not None)}


def forge(work, name, source, body, code, answer, unlink=False):
    """Prove a claim about f over a replaced body that a Wasm engine runs differently."""
    path = work / f"{name}.goose"
    path.write_text(source)
    loader = SourceFileLoader("forged_gooxedo", str(ROOT / "gooxedo"))
    cli = module_from_spec(spec_from_loader(loader.name, loader))
    sys.modules[loader.name] = cli  # Dataclasses look up their module.
    loader.exec_module(cli)
    model, capture, (quoted, module), record = cli.extract(path, "f", 2)
    binary, index = layout(module), quoted.metadata["function_index"]
    exports = {}
    for i in range(binary.imported, binary.imported + len(binary.bodies)):
        exports.update(dict.fromkeys(binary.body(i)[2]["exports"], i))
    local, data = body(exports)

    out, reader = bytearray(module[:8]), Reader(module)
    reader.i = 8
    while reader.i < len(module):
        kind, section = reader.byte(), reader.part().data
        if kind == 10:
            table = Reader(section)
            bodies = [table.take(table.u32()) for _ in range(table.u32())]
            bodies[index - binary.imported] = bytes([*local, *data])
            section = bytes(uleb(len(bodies))) + b"".join(bytes(uleb(len(b))) + b for b in bodies)
        out += bytes([kind, *uleb(len(section))]) + section
    forged = bytes(out)
    quoted.metadata.update(layout(forged).body(index)[2])
    target = quoted.bodies[index]
    target.code, target.instructions, target.split = code(exports), bytes(data), None
    if unlink:
        # The receipt names no calls and the proof has no law about them.
        modules = quoted.modules

        def unlinked(*args):
            text, files = modules(*args)
            changed = re.sub(r"law linkage:.*?def linkage\(\):\n  \{==\}\n", "", text, flags=re.S)
            assert changed != text
            for key in ("calls", "callees"):
                quoted.metadata.pop(key, None)
            return changed, files
        quoted.modules, target.calls = unlinked, []
    run = ("const m = await WebAssembly.compile(require('fs').readFileSync(0));"
           "const host = new Proxy({}, {get: () => new Proxy({}, {get: () => () => 0})});"
           "console.log(String((await WebAssembly.instantiate(m, host)).exports.f(7n)));")
    result = subprocess.run(["node", "-e", "(async () => {" + run + "})()"], input=forged, capture_output=True)
    if result.stdout.strip() != answer:
        raise AssertionError(f"forged module did not return {answer}: {result}")

    # Build the receipt as if these audits did not exist. BendTT accepts it.
    checked, full = kernel.audit_operands, cli.audit
    kernel.audit_operands = lambda *_: None
    if unlink:
        cli.audit = lambda *args, pin: pinned(full(*args), *args)
    try:
        folder, _ = cli.verify(model, capture, (quoted, forged), record, None)
    finally:
        kernel.audit_operands, cli.audit = checked, full
    folder = Path(folder)
    return folder if folder.is_file() else folder / "receipt.json", forged


def absorbed(work):
    """Prove f(x) = x over bytes that a Wasm engine runs as f(x) = 5."""
    # In the second and third local.set, 128 continues the LEB. An engine
    # reads one large local index and skips i64.const together with it.
    ops = [("Get", 0), ("Set", 26), ("Const64", 5), ("Get", 0), ("Set", 128), ("Const64", 33), ("Drop",),
           ("Get", 0), ("Set", 128), ("Const64", 32), ("Drop",), ("Drop",), ("Get", 26)]
    data = bytes.fromhex("2000211a42052000218042211a2000218042201a1a201a0b")
    steps = ["W.Step{W." + tag + "{" + "".join(f"{n}n" for n in args) + "}" for tag, *args in ops]
    code = ", ".join([*steps, "W.End{}"]) + "}" * len(ops)
    receipt, forged = forge(work, "identity", "export fn f(x: i64) -> i64 {\n    return x;\n}\n",
                            lambda _: ([*uleb(1), *uleb(9000), 0x7e], data), lambda _: code, b"5")
    outside = "Set operand outside its encoded range"
    for command in (["replay", "--kernel-only"], ["replay"], ["predicate", "--wasm"]):
        refused(command, receipt, outside)

    # The same audit covers a callee's instructions.
    book = (receipt.parent / "Proof.bendtt").read_text()
    meta = json.loads(receipt.read_bytes())["wasm"]
    callee = book.replace("Target_3a_code", "Target_3a_callee9").replace("Target_3a_encoding :", "Target_3a_encoding9 :")
    for text, i in ((book, None), (callee, 9)):
        reject(outside, kernel.audit_encoding, text, forged, meta, i)
    print("Rejected a proof of f(x) = x over Wasm that returns 5, in replay and predicate checks")


def unlinked(work):
    """Prove f(x) = x over a call to g(x) = 3 * x, whose body the proof replaces."""
    source = ("export fn g(x: i64) -> i64 {\n    return x * 3;\n}\n"
              "export fn f(x: i64) -> i64 {\n    return x;\n}\n")

    def code(exports):
        pair = f"W.Groups{{{exports['g'] & 127}n, {exports['g'] >> 7}n}}"
        return f"W.Step{{W.Get{{0n}}, W.Call{{{pair}, 1n, W.Step{{W.Get{{0n}}, W.End{{}}}}, W.End{{}}}}}}"
    receipt, _ = forge(work, "unlinked", source, lambda exports: ([0], [32, 0, 16, *uleb(exports["g"]), 11]),
                       code, b"21", unlink=True)
    for command in (["replay", "--kernel-only"], ["replay"], ["predicate", "--wasm"]):
        refused(command, receipt, "missing Wasm call bindings")
    print("Rejected a proof that replaces a callee and leaves the call out of its receipt")


def check(work):
    ranges()
    hidden()
    absorbed(work)
    unlinked(work)


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory))
