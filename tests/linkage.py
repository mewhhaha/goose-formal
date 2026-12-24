"""Redirect calls and exchange bodies in valid modules. Each must be rejected."""

from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import copy
import json
from pathlib import Path
import subprocess
import sys
import tempfile
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from trusted import linkage, modulecheck
from trusted.kernel import digest
from trusted.layout import Reader, checked_indices, layout


def leb(n):
    out = bytearray()
    while n > 127:
        out.append(n & 127 | 128)
        n >>= 7
    return bytes([*out, n])


def bodies(binary):
    return [binary.code[at:at + size] for _, at, size in binary.bodies]


def rebuild(data, replacement, sections={}):
    """Write other function bodies and sections into an otherwise unchanged module.

    A replacement maps the old contents of a section to its new contents.
    """
    code = leb(len(replacement)) + b"".join(leb(len(b)) + b for b in replacement)
    r = Reader(data)
    out = bytearray(r.take(8))
    while r.i < len(data):
        kind, content = r.byte(), r.vector()
        if kind == 10:
            if 8 in sections:
                out += b"\x08" + leb(len(sections[8])) + sections[8]
            content = code
        elif kind in sections:
            content = sections[kind](content)
        out += bytes([kind]) + leb(len(content)) + content
    return bytes(out)


def call_sites(body):
    """Yield the offset of each call operand and the encoded target."""
    r = Reader(body)
    for _ in range(r.u32()):
        r.u32()
        r.byte()
    starts = []
    targets = iter(linkage.direct_calls(body, r.i, len(body), starts))
    for start, stop in zip(starts, [*starts[1:], len(body)]):
        if body[start] == 0x10:
            yield start + 1, stop, next(targets)


def retarget(body, change):
    """Replace call targets without moving any other instruction."""
    out = bytearray()
    end = 0
    for start, stop, target in call_sites(body):
        out += body[end:start] + leb(change.get(target, target))
        end = stop
    return bytes(out + body[end:])


def valid(data):
    return not subprocess.run(["node", "-e", "if (!WebAssembly.validate(require('node:fs').readFileSync(0))) "
                                             "process.exit(1)"], input=data).returncode


def exchange_bodies(binary, first, second):
    """Swap two functions and every call to them. The program stays the same."""
    code = [retarget(b, {first: second, second: first}) for b in bodies(binary)]
    a, b = first - binary.imported, second - binary.imported
    code[a], code[b] = code[b], code[a]
    return code


def check_receipts(work, prove):
    """Exchange two functions without proofs next to a proved one."""
    folder = Path(tempfile.mkdtemp(dir=work))
    example = HERE.parent / "examples/select"
    source = folder / "linkage.goose"
    source.write_text((HERE / source.name).read_text() + (example / "select.goose").read_text())
    plan = folder / "plan.json"
    plan.write_text(json.dumps([{"function": "select", "proofs": str(example)}]))
    out = prove("batch", source, plan, "--coverage", folder, "--wasm")
    saved = Path(out.decode().splitlines()[-1])
    archive = saved.parent
    record = json.loads(saved.read_bytes())
    assert modulecheck.inventory(archive, True, folder, complete=False) == record
    module = archive / "Module.wasm"
    data = module.read_bytes()
    binary = layout(data)
    ir = json.loads((archive / "Checked.json").read_bytes())
    names = {ir["tokens"][ir["nodes"][root]["token"]]["text"]: index
             for root, index in checked_indices(ir, binary, json.loads((archive / "Stats.json").read_bytes())).items()}
    forged = rebuild(data, exchange_bodies(binary, names["up"], names["down"]))
    assert forged != data and len(forged) == len(data) and valid(forged)
    module.write_bytes(forged)
    path = modulecheck.member(archive, record["functions"][0]["root"])
    receipt = json.loads(path.read_bytes())
    receipt["artifacts_sha256"]["Module.wasm"] = digest(forged)
    path.write_text(json.dumps(receipt))
    try:
        modulecheck.inventory(archive, True, folder, complete=False)
    except ValueError as error:
        assert "its source cannot reach" in str(error), error
    else:
        raise AssertionError("accepted exchanged functions beside a proof")
    print("Rejected exchanged functions that no proof covers in a coverage receipt")


def check_swap(work):
    """Prove a function against the body of another one with the same type.

    The call check misses many such exchanges at -O2. The proof itself has
    to fail then, because it quotes the body at the function's own index.
    """
    loader = SourceFileLoader("gooxedo", str(HERE.parent / "gooxedo"))
    cli = module_from_spec(spec_from_loader("gooxedo", loader))
    loader.exec_module(cli)
    source = Path(tempfile.mkdtemp(dir=work)) / "swap.goose"
    source.write_text((HERE.parent / "examples/select/select.goose").read_text().replace("export ", "")
                      + "fn reject(condition: bool, yes: bool, no: bool) -> bool { if condition { no } else { yes } }\n")
    names = []

    def exchanged(ir, binary, stats):
        roots = {ir["tokens"][ir["nodes"][root]["token"]]["text"]: root for root in checked_indices(ir, binary, stats)}
        result = checked_indices(ir, binary, stats)
        first, second = (roots[name] for name in ("select", "reject"))
        names.append((result[first], result[second]))
        return {**result, first: result[second], second: result[first]}

    plain = ["gooxedo", "verify", str(source), "select", str(HERE.parent / "examples/select"), "--wasm", "-O2"]
    for bindings, accepted in ((checked_indices, True), (exchanged, False)):
        with patch.object(cli, "checked_indices", bindings), patch.object(sys, "argv", plain):
            try:
                cli.main()
            except ValueError as error:
                assert not accepted and "bend failed" in str(error), error
            else:
                assert accepted, "proved a function against the body of another one"
    assert len(names) == 1
    print("Rejected the proof of a function whose private body was exchanged")


DEAD = """
var off: bool = false;
var on = true;
var none = 0;
var set: bool = false;
fn work(x: i64) -> i64 { return x + 1; }
fn test(x: i64) -> bool { return x > 3; }
fn change(flag: bool&) { flag = true; }
export fn turn() { change(set); }
export fn go(x: i64) -> i64 {
    var y = x;
    if off { y = work(y); }
    if !on || off && test(y) { y = work(y); } else { y += 2; }
    if set && test(y) { y = work(y); }
    if test(y) && off { y += 3; }
    return if on { y } else { work(y) };
}
export fn stop(x: i64) -> i64 {
    while off { work(x); }
    let copied = off;
    if copied || none > 0 { return work(x); }
    if !off || test(x) { return x; }
    return work(x);
}
"""


# A mutable reference can change a local or module variable declared with let.
CHANGED = """
let kept = false;
let shared = false;
fn work(x: i64) -> i64 { return x + 1; }
fn change(flag: bool&) { flag = true; }
export fn turn() { change(shared); }
export fn go(x: i64) -> i64 {
    let local = false;
    change(local);
    var y = x;
    if kept { y = work(y); }
    if shared { y = work(y); }
    if local { y = work(y); }
    return y;
}
"""


def changed_lets(work, compiler):
    folder = Path(tempfile.mkdtemp(dir=work))
    source = folder / "changed.goose"
    source.write_text(CHANGED)
    ir = json.loads(subprocess.run([compiler, "--library", "-O0", "--check", "--dump-ir", source], check=True,
                                   capture_output=True).stdout)
    names = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == linkage.FUNCTION}
    indices = {names[name]: at for at, name in enumerate(("work", "change", "turn", "go"))}
    found, _, _ = linkage.source_calls(ir, indices, {})
    assert found[3] == [1, 0, 0], f"wrong calls beside changed variables: {found[3]}"
    print("Kept the calls behind immutable variables that a reference changes")


def dead_branches(work, compiler):
    """The compiler drops the branches of a module variable that nothing assigns."""
    folder = Path(tempfile.mkdtemp(dir=work))
    source = folder / "dead.goose"
    source.write_text(DEAD)
    flags = ["--library", "-O0"]
    subprocess.run([compiler, *flags, source, "--wasm-stats", folder / "stats.json", "-o", folder / "Module.wasm"],
                   check=True, stdout=subprocess.DEVNULL)
    ir = json.loads(subprocess.run([compiler, *flags, "--check", "--dump-ir", source], check=True,
                                   capture_output=True).stdout)
    binary = layout((folder / "Module.wasm").read_bytes())
    indices = checked_indices(ir, binary, json.loads((folder / "stats.json").read_bytes()))
    linkage.check(ir, binary, indices, 0)
    # With other starting values the same code leaves out calls that count.
    for name in ("off", "on"):
        changed = copy.deepcopy(ir)
        decl, = (n for n in changed["nodes"] if n["kind"] == linkage.VARIABLE and changed["tokens"][n["token"]]["text"] == name)
        value = changed["nodes"][decl["right"]]
        value["integer"] = 1 - value["integer"]
        try:
            linkage.check(changed, binary, indices, 0)
        except ValueError as error:
            assert "in source order it is" in str(error), error
        else:
            assert False, f"accepted missing calls under {name}"
    print("Left out the calls behind module variables that nothing assigns, and no others")


def check(work, compiler):
    source = HERE / "linkage.goose"
    dead_branches(work, compiler)
    changed_lets(work, compiler)
    for level in (0, 1, 2):
        folder = Path(tempfile.mkdtemp(dir=work))
        flags = ["--library", f"-O{level}"]
        subprocess.run([compiler, *flags, source, "--wasm-stats", folder / "stats.json", "-o", folder / "Module.wasm"],
                       check=True, stdout=subprocess.DEVNULL)
        ir = json.loads(subprocess.run([compiler, *flags, "--check", "--dump-ir", source], check=True,
                                       capture_output=True).stdout)
        stats = json.loads((folder / "stats.json").read_bytes())
        data = (folder / "Module.wasm").read_bytes()
        original = layout(data)
        indices = checked_indices(ir, original, stats)
        roots = {}
        for root, index in indices.items():
            roots.setdefault(ir["tokens"][ir["nodes"][root]["token"]]["text"], []).append(index)
        result = linkage.check(ir, original, indices, level)
        assert result["functions"] == len(indices) and result["calls"] >= 10, result
        assert rebuild(data, bodies(original)) == data

        def rejected(label, code, message, sections={}, unread=None):
            """The engine and the checks of single functions accept all of these."""
            forged = rebuild(data, code, sections)
            assert valid(forged), f"{label} is not a valid module"
            try:
                binary = layout(forged)
            except ValueError as error:  # Refused before any call is compared.
                assert unread and unread in str(error), f"-O{level} {label}: {error}"
                return
            assert not unread, label
            assert checked_indices(ir, binary, stats) == indices, label
            assert binary.signatures[:len(indices)] == original.signatures[:len(indices)], label
            assert binary.exports == original.exports or 7 in sections, label
            try:
                linkage.check(ir, binary, indices, level)
            except ValueError as error:
                assert message in str(error), f"-O{level} {label}: {error}"
            else:
                raise AssertionError(f"-O{level} accepted {label}")

        def body(name):
            return roots[name][0] - original.imported

        def redirected(caller, change):
            code = bodies(original)
            before = code[body(caller)]
            code[body(caller)] = retarget(before, change)
            assert code[body(caller)] != before, f"{caller} does not call {change}"
            return code

        up, down = roots["up"][0], roots["down"][0]
        exchange = {up: down, down: up}
        rejected("a redirected call", redirected("rise", {up: down}), "rise")
        hosts = [i for i, (_, field, _) in enumerate(original.function_imports) if field.endswith(b"_host")]
        assert len(hosts) == 2
        rejected("another host function", redirected("fall", {hosts[1]: hosts[0]}), "first_host")
        rejected("a redirected self call", redirected("up", {up: down}), "up")
        # The program behaves as before. Only the names of the private
        # bodies are wrong, which no single function proof can notice.
        rejected("two exchanged private functions", exchange_bodies(original, up, down), "at line")
        # Exchange the bodies alone. Each still calls itself by its old index.
        code = bodies(original)
        code[up - original.imported], code[down - original.imported] = (
            code[down - original.imported], code[up - original.imported])
        rejected("two exchanged bodies", code, "at line")
        def inserted(rank, prefix, groups=0):
            """Put instructions, or groups of locals before them, in front of a body."""
            code = bodies(original)
            r = Reader(code[rank])
            count = r.u32()
            for _ in range(count):
                r.u32()
                r.byte()
            head = leb(count + groups) + code[rank][1:r.i]
            code[rank] = head + prefix + code[rank][r.i:]
            return code

        # A reader that knows only the usual operands can lose a call after these.
        rise = body("rise")
        call = b"\x42\x00\x10" + leb(down) + b"\x1a"
        rejected("a memory index", inserted(rise, b"\x41\x00\x42\x00\x37\x43\x00\x00" + call), "memory operand")
        rejected("a reference block", inserted(rise, b"\x02\x63\x00\xd0\x00\x0b\x1a" + call), "block type")
        rejected("a reference local", inserted(rise, b"\x01\x63\x00" + call, groups=1), "local type", unread="unexpected byte 63")
        # No function body calls a source function through a helper.
        start = next(i for i, names in original.exports.items() if "_start" in names) - original.imported
        rejected("a call in a runtime helper", inserted(start + 1, call), "runtime helper")
        # Each helper is known by its code. Two failures may differ only in
        # their messages.
        helpers = [i for i in range(len(code)) if i != start and i + original.imported not in indices.values()]
        assert len(helpers) == len(result["helpers"])
        for i in helpers:
            rejected("a changed runtime helper", inserted(i, b"\x01"), "unknown runtime helper")
        failures = [i for i in helpers if original.body(i + original.imported)[1] == (b"\x7f", b"")]
        code = bodies(original)
        assert len(failures) > 1 and len({code[i] for i in failures}) == len(failures)
        code[failures[0]] = code[failures[1]]
        rejected("the same failure twice", code, "two copies of one runtime helper")
        code[failures[0]] = b"\x00\x0b"
        rejected("a failure that returns", code, "unknown runtime helper")
        # The host reads each message from memory, at an address it takes as unsigned.
        text = bodies(original)[failures[0]]
        r = Reader(text[2:])
        address, length = r.u32(), text[2 + r.i + 1]
        assert text[:2] == b"\x00\x41" and address >= 64 and text[2 + r.i] == 0x41 and 8 < length < 64

        def segment(at, content):
            base = leb(at)
            if base[-1] & 0x40:  # The constant is signed.
                base = base[:-1] + bytes([base[-1] | 0x80, 0])
            return lambda old: leb(old[0] + 1) + old[1:] + b"\x00\x41" + base + b"\x0b" + leb(len(content)) + content

        rejected("a message overwritten in part", bodies(original), "not in one data segment",
                 {11: segment(address + 2, b"EVIL")})
        message = next(data[address - base:address - base + length] for base, data in original.active_segments()
                       if base <= address < base + len(data))
        code = bodies(original)
        code[failures[0]] = b"\x00\x41\x40" + text[2 + r.i:]
        rejected("a negative address", code, "negative address", {11: segment(64, message)})
        # Without operands this import still validates before unreachable.
        found = {field: signature for module, field, signature in original.function_imports if module == b"goose"}
        assert found[b"newline"] == (b"", b"")

        def retyped(old):
            typed = old[old.index(b"\x05goose\x07newline\x00") + 15:][:1]
            at = old.index(b"\x05goose\x05abort\x00") + 13
            return old[:at] + typed + old[at + 1:]

        rejected("an abort without a message", bodies(original), "unknown runtime helper", {2: retyped})
        if "$forward" in result["helpers"] or "$resolve" in result["helpers"]:
            # The last global is the list of moved regions.
            rejected("an initial list of moved regions", bodies(original), "must start at zero",
                     {6: lambda old: old[:-2] + b"\x08\x0b"})
        for names in (b"\x0cgoose.worker", b"\x0dgoose.reserve"):
            rejected("a second name of the start wrapper", bodies(original), "unknown export of runtime helper",
                     {7: lambda old: leb(old[0] + 1) + old[1:] + names + b"\x00" + leb(start + original.imported)})
        code = bodies(original)
        code[start] = retarget(code[start], {roots["main"][0]: roots["other"][0]})
        rejected("another function started as main", code, "start wrapper")
        main = b"\x10" + leb(roots["main"][0])
        code = bodies(original)
        assert code[start].count(main) == 1
        code[start] = code[start].replace(main, main * 2)
        rejected("main called twice", code, "start wrapper")
        rejected("exchanged exports", bodies(original), "is exported as",
                 {7: lambda old: old.replace(b"\x04rise", b"\x04tmp1").replace(b"\x04fall", b"\x04rise")
                  .replace(b"\x04tmp1", b"\x04fall")})
        rejected("an exported private function", bodies(original), "is exported as",
                 {7: lambda old: leb(old[0] + 1) + old[1:] + b"\x02up\x00" + leb(up)})
        rejected("a restarted program", inserted(rise, b"\x10" + leb(start + original.imported)), "call of the start")
        rejected("a start section", bodies(original), "start section", {8: leb(roots["other"][0])},
                 unread="unexpected byte 08")
        for before, after, message in ((b"\x03env\x0afirst_host", b"\x05goose\x0afirst_host", "unknown runtime import"),
                                       (b"\x03env\x0afirst_host", b"\x04evil\x0afirst_host", "unknown module"),
                                       (b"\x0afirst_host", b"\x0afirst_hosT", "expected one import"),
                                       (b"\x03env\x05trunc", b"\x05goose\x09print_i64", "expected one import")):
            rejected("a renamed import", bodies(original), message, {2: lambda old: old.replace(before, after)})
        if level == 0:
            # Optimized code may call what the source reaches indirectly.
            rejected("a wrong dispatch target", redirected("choose", {roots["area"][0]: up}), "choose")
            code = redirected("both", exchange)
            rejected("two calls in the wrong order", code, "in source order")
            tail = bodies(original)
            # local.get 0, call up, drop
            tail[body("rise")] = tail[body("rise")][:-1] + b"\x20\x00\x10" + leb(up) + b"\x1a\x0b"
            rejected("an extra call", tail, "in source order it is nothing")
    unknown = b"\x00\x20\x00\x11\x00\x00\x0b"
    try:
        linkage.direct_calls(unknown, 1, len(unknown))
    except ValueError as error:
        assert "instruction 11" in str(error)
    else:
        raise AssertionError("accepted an indirect call")
    print("Rejected redirected calls and exchanged private functions at three optimization levels")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as directory:
        check(Path(directory), sys.argv[1])
