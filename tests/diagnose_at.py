"""Check the depth <= 0 path of diagnose_at in the pinned -O2 library."""
import json
import os
import re
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import proof_machine as pm
import record_diagnostic as record
from changes import reached
from diagnostic_call import RESOLVER, altered
from trusted import bend, kernel, reference, wasm
from trusted.layout import Reader, checked_indices, layout


def sections(body):
    """Split at the two blocks, the signed branch and the recording call."""
    top = pm.sequence(pm.parse(body.code))
    at, = record.heads(top, "W.Block")
    inner = pm.sequence(top[at][1][0])
    _, test = record.heads(inner, "W.Block")
    guard = pm.sequence(inner[test][1][0])
    end = next(i + 1 for i, (head, args) in enumerate(guard)
               if head == "W.Step" and pm.show(args[0]).startswith("W.BrIf{"))
    send, = [i for i, (tag, args) in enumerate(inner) if tag == "W.Call" and args[1] == "7n"]
    pieces = {"alloc": top[:at], "init": inner[:test], "guard": guard[:end], "notes": guard[end:],
              "args": inner[test + 1:send], "drop_channel": inner[send + 1:], "restore": top[at + 1:]}
    return {name: pm.body(items, "W.End{}").replace("Target.", "") for name, items in pieces.items()}


def steps(body, data, calls, callee):
    names = sections(body)
    names.update((f"variant{at}", code) for at, _, code, _ in variants(data, calls, callee))
    return "".join(f"\ndef {name}() -> W.Code:\n  {code}\n" for name, code in names.items())


def quote(data, helpers, callee, child, calls):
    """Quote every byte, including the skipped construction of notes."""
    def link(i):
        if i not in helpers:
            return None
        calls.append([i, 2])
        return 2

    nested = wasm.Body.read(child, link, calls)
    declaration = nested.declaration(callee)
    links = calls.copy()
    calls.clear()

    def call(i):
        if i != callee:
            return link(i)
        calls.append([i, 7])
        calls.extend(links)
        return 7

    body = wasm.Body.read(Reader(data), call, calls, local_text=True)
    links_text = ", ".join(f"E.Link{{{wasm.groups(i)},{n}n,callee{i}()}}" for i, n in calls)
    quoted = "\n\n".join(h.declaration(i) for i, h in helpers.items())
    return f"""{pm.IMPORTS}import ./Encode.bend as E

{quoted}

{declaration}
{record.sections(declaration, callee)}
{body.declaration(None)}
{steps(body, data, calls, callee)}
def target() -> W.Immediate:
  {wasm.groups(callee)}

law linkage:
  {{E.calls(code()) == [{links_text}] : List<&2,E.Binding>}}

def linkage():
  {{==}}
"""


def source(printer, root, callee):
    """Match the checked statements on this path and return mutations to reject."""
    nodes, types = printer.nodes, printer.types
    chain = printer.chain

    def need(ok):
        if not ok:
            raise ValueError("changed diagnose_at source")

    fn = nodes[root]
    params = chain(fn["first"])
    need(fn["kind"] == 3 and printer.text(fn) == "diagnose_at")
    need([printer.text(p) for p in params] == ["p", "source", "start", "end", "message"])
    need([printer.type(p["type_id"]) for p in params] == ["&Program", "i64", "i64", "i64", "[]u8#1"])
    program = types[types[params[0]["type_id"]]["element"]]
    fields = chain(program["first"])
    block = nodes[fn["right"]]
    need(program["size"] == 374 and block["kind"] == 11)
    local, append, branch, send = chain(block["first"])
    array = types[local["type_id"]]
    empty = nodes[local["right"]]
    need(local["kind"] == 10 and array["size"] == 24 and printer.type(array["id"]) == "[..]u8#1"
         and empty["kind"] == 24 and empty["type_id"] == array["id"] and empty["first"] == -1)
    need(printer.symbols[local["symbol"]]["node"] == local["id"])

    def same(node, binding):
        need(node["kind"] == 17 and node["symbol"] == binding["symbol"] and node["type_id"] == binding["type_id"])

    def call(node, name, declared):
        ident = nodes[node["left"]]
        sym = printer.symbols[node["symbol"]]
        need(node["kind"] == 20 and node["type_id"] == 0 and ident["kind"] == 17
             and ident["symbol"] == node["symbol"] and printer.text(ident) == name and sym["node"] == declared
             and printer.tokens[sym["name_token"]]["text"] == name)
        return chain(node["first"])

    def cell(node, name, offset, ty):
        field, owner = nodes[node["symbol"]], nodes[node["left"]]
        need(node["kind"] == 21 and field in fields and printer.text(field) == name and field["integer"] == offset
             and node["type_id"] == field["type_id"] and printer.type(field["type_id"]) == ty)
        need(owner["kind"] == 18 and owner["integer"] == 23 and owner["type_id"] == program["id"])
        same(nodes[owner["left"]], params[0])

    def literal(node, value):
        need(node["kind"] == 12 and node["type_id"] == 5 and node["integer"] == value)

    dest, view = call(append, "append", -1)
    same(dest, local)
    same(view, params[4])
    test = nodes[branch["left"]]
    need(branch["kind"] == 27 and branch["third"] == -1 and nodes[branch["right"]]["kind"] == 11
         and test["kind"] == 19 and test["integer"] == 40 and test["aux"] == 5 and test["type_id"] == 1)
    depth = nodes[test["left"]]
    cell(depth, "instantiation_depth", 221, "i64")
    literal(nodes[test["right"]], 0)
    owner, table, a, b, c, msg, level = call(send, record.NAME, callee)
    cell(table, "diagnostics", 52, "&[..]Diagnostic#64")
    for arg, param in zip([owner, a, b, c, msg], [*params[:4], local]):
        same(arg, param)
    literal(level, 1)
    return [(local, "next", branch["id"]), (array, "element", 5), (empty, "first", view["id"]),
            (dest, "symbol", params[0]["symbol"]), (view, "symbol", params[1]["symbol"]),
            (append, "symbol", send["symbol"]), (branch, "third", branch["right"]),
            (test, "aux", 9), (test, "integer", 42), (nodes[test["right"]], "integer", 1),
            (nodes[depth["symbol"]], "integer", 229), (nodes[table["symbol"]], "integer", 56),
            (nodes[nodes[table["left"]]["left"]], "symbol", params[1]["symbol"]),
            (a, "symbol", b["symbol"]), (b, "symbol", c["symbol"]), (c, "symbol", a["symbol"]),
            (msg, "symbol", view["symbol"]), (level, "integer", 0), (send, "symbol", fn["symbol"])]


def roots(folder, module):
    """Match live symbols, layouts, bodies and source mutations before elaboration."""
    ir, stats = (json.loads((folder / name).read_bytes()) for name in ("Checked.json", "Stats.json"))
    indices = checked_indices(ir, module, stats)

    def root(name):
        item, = [f["id"] for f in stats["function_names"] if f["name"] == name]
        return item

    main, callee = root("diagnose_at"), root(record.NAME)
    assert record.printed(ir, callee) == record.SOURCE
    printer = record.Printer(ir)
    changes = source(printer, main, callee)
    for node, key, value in changes:
        with altered(node, key, value):
            try:
                source(printer, main, callee)
            except ValueError:
                continue
            raise AssertionError(f"accepted source mutation at {node['id']}.{key}")
    print("diagnose_at rejected", len(changes), "changed source operands")
    return indices[main], indices[callee], indices[root("diagnose")]


def target(raw, module, index, callee):
    """Build the bound child table and keep the live instruction offsets."""
    module.check_globals(12, (11,))
    _, abi, entry = module.body(index)
    assert abi == (b"\x7f" + b"\x7e" * 4, b"") and entry["local_groups"] == [[8, "i64"], [17, "i32"]]
    helpers, children = {}, []
    for i, result in ((RESOLVER, b"\x7f"), (record.FORWARD, b"")):
        body, abi, child = module.body(i)
        assert abi == (b"\x7f\x7f", result)
        helpers[i] = wasm.Body.read(body, None, [])
        children.append(dict(child, parameters=["i32", "i32"]))
    child, abi, location = module.body(callee)
    assert abi == (b"\x7f\x7f" + b"\x7e" * 5, b"") and location["local_groups"] == [[7, "i32"], [6, "i64"]]
    children.append(dict(location, parameters=["i32", "i32"] + ["i64"] * 5))
    data = raw[entry["instruction_offset"]:entry["end_offset"]]
    calls = []
    code = quote(data, helpers, callee, child, calls)
    return code, dict(entry, calls=calls, index_encoding="uleb2", callees=children)


def prepare(work, code):
    for path in (*(ROOT / "src").glob("*.bend"), *(ROOT / "tests/record").glob("*.bend"),
                 ROOT / "tests/LineCount.bend", ROOT / "tests/DiagnosticMessage.bend"):
        shutil.copyfile(path, work / path.name)
    (work / "Target.bend").write_text(code)
    (work / "Verify.bend").write_text("import Base\nimport ./DiagnosticMessage.bend as D\n")


def prove(work):
    env = os.environ.copy()
    command = bend.command("bend", work, env)
    run = subprocess.run([*command, "Verify.bend", "-o", "Proof.bendtt"], cwd=work, env=env,
                         capture_output=True, text=True)
    assert run.returncode == 0, (run.stdout + run.stderr)[-2000:]
    kernel.kernel_check(work)


def audit(work, raw, entry):
    book = (work / "Proof.bendtt").read_text()
    reference.audit(work, book, target=True, contracts=False)
    kernel.audit_encoding(book, raw, entry)
    kernel.audit_links(book, raw, entry)
    terms = reference.declarations(book)
    assert {"Record_3a_" + name for name in record.THEOREMS} <= terms.keys()
    laws = ("split", "frames", "copied", "tested", "entered", "recorded", "exits", "saved")
    assert {"DiagnosticMessage_3a_" + name for name in laws} <= terms.keys()
    return book


def edits(data, callee):
    """Single-byte changes to the caller, preserving instruction lengths."""
    def edit(pattern, at, new, lemma):
        place, = [m.start() for m in re.finditer(re.escape(bytes.fromhex(pattern)), data)]
        assert data[place + at] != new
        return place + at, new, lemma

    yield edit("20042206422088", 1, 3, "appended")      # end instead of message
    yield edit("41dd016a410810fd17410810fd17290300420057", 1, 0xd5, "tested")  # depth offset
    yield edit("4200570d004200", 2, 0x53, "tested")     # negative only
    yield edit("4200570d004200", 4, 1, "tested")        # exit outer block
    yield edit("41346a410410fd17", 1, 56, "operands")  # p.warnings
    for at, wrong in ((1, 2), (3, 3), (5, 1)):
        yield edit("200120022003200f", at, wrong, "operands")
    call = bytes([0x42, 1, 0x10, callee & 127 | 128, callee >> 7]).hex()
    yield edit(call, 1, 0, "operands")                   # severity
    yield edit("201224030b200e", 1, 14, "exits")
    yield edit("200d24000b", 1, 17, "exits")
    # Stale evidence is rejected for these as well, even in skipped code.
    yield edit(call, 3, (callee + 1) & 127 | 128, None)
    yield edit("20064208590d01", 3, 7, None)            # positive-depth limit


def variants(data, calls, callee):
    """Requote the edited steps to exercise the execution laws independently."""
    arities = dict(calls)

    def cut(raw):
        return sections(wasm.Body.read(Reader(raw), arities.get, [], local_text=True))

    original = cut(data)
    for position, new, lemma in edits(data, callee):
        changed = bytearray(data)
        changed[position] = new
        if lemma is None:
            continue
        pieces = cut(bytes(changed))
        key, = [k for k in original if pieces[k] != original[k]]
        yield position, key, pieces[key], lemma


def reject_changes(work, book, raw, entry, callee):
    start, end = entry["instruction_offset"], entry["end_offset"]
    data = raw[start:end]
    for at, new, _ in edits(data, callee):
        changed = bytearray(raw)
        changed[start + at] = new
        try:
            kernel.audit_encoding(book, changed, entry)
        except ValueError as error:
            assert str(error) == "Wasm instructions differ from the BendTT encoding theorem"
        else:
            raise AssertionError(f"accepted edited diagnose_at at offset {at}")

    # Keep the checked execution lemma and all of its dependencies.
    # Substitute only the independently requoted instruction sequence.
    proof = reference.declarations(book)
    probe = work / "Probe.bendtt"
    for at, name, _, lemma in variants(data, entry["calls"], callee):
        piece = "Target_3a_" + name.replace("_", "__")
        goal, alt = "DiagnosticMessage_3a_" + lemma, f"Target_3a_variant{at}"
        seen = reached(proof, [goal])
        assert piece in seen and alt not in seen
        terms = {k: v for k, v in proof.items() if k in seen}
        terms[piece] = proof[alt].replace(alt, piece)
        assert terms[piece] != proof[piece]
        probe.write_text("\n\n".join(terms.values()) + "\n")
        result = subprocess.run([kernel.kernel_path(), probe], capture_output=True, text=True)
        assert result.returncode == 1 and result.stdout.startswith(
            f"SOME PROOFS FAIL\nIn {goal}:\nexpected: "), (at, result.stdout[:200], result.stderr[:200])


def check(folder):
    raw = (folder / "Module.wasm").read_bytes()
    module = layout(raw)
    index, callee, caller = roots(folder, module)
    code, entry = target(raw, module, index, callee)
    subprocess.run(["node", ROOT / "tests/diagnose_at.mjs", folder / "Module.wasm", str(index), str(caller)],
                   check=True, timeout=120)
    with tempfile.TemporaryDirectory() as path:
        work = Path(path)
        prepare(work, code)
        prove(work)
        book = audit(work, raw, entry)
        reject_changes(work, book, raw, entry, callee)
    print("diagnose_at checked through record_diagnostic at signed depth <= 0")


if __name__ == "__main__":
    check(Path(sys.argv[1]))
