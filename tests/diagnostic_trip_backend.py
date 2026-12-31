"""Combine the untrusted modular reader and the machine proof in one backend."""
import gc
import re
import shutil

import diagnostic_modular
import diagnostic_query
import diagnostic_rows
import diagnostic_sweep
import diagnostic_total
import diagnostic_trip_columns
from decimal_initializer import reject
from prefix_frames import HERE
from trusted import kernel, layout, reference

IMPORT = re.compile(r'^import \./(\w+)\.bend as (\w+)\n', re.M)
LOCAL = re.compile(r'^def (\w+)\(', re.M)
DATA = re.compile(r'^type (\w+) is Data:|^  ([A-Z]\w*)\{', re.M)
NAME = re.compile(r'(?<![.\w])(?:(\w+)\.(\w+)|(\w+)(?=\()|([A-Z]\w*)\b)')
LAW = re.compile(r'^law (\w+):', re.M)


def flatten(work, roots):
    # The verifier accepts a single BACKEND.bend with library imports.
    # Flatten the local proofs in dependency order. Keep the verifier's
    # own names for the real capture, target and library definitions.
    imports = set()
    scripts = {}
    labels = {}
    seen = set()

    def add(module):
        if module in scripts:
            return
        assert module not in seen
        seen.add(module)
        source = (work / f"{module}.bend").read_text()
        aliases = {}
        for dep, alias in IMPORT.findall(source):
            assert alias not in aliases, (module, alias)
            aliases[alias] = dep
            if dep in ('Allocation', 'Fragments', 'Helper', 'LowerSource', 'Modular', 'Quotes') or dep.startswith(
                    ('Diagnostic', 'Distance', 'Source', 'Trip')):
                add(dep)
            else:
                imports.add(dep)
        own = {name: module.lower() + '_' + name for name in LOCAL.findall(source)}
        data = {a or b: module + (a or b) for a, b in DATA.findall(source)}
        assert not own.keys() & data.keys(), module
        labels[module] = {**own, **data}

        def name(match):
            alias, label, call, symbol = match.groups()
            if alias is not None:
                if alias not in aliases:
                    return match[0]
                origin = aliases[alias]
                if origin == 'Target' and label in ('prefix', 'callee594'):
                    add('Quotes')
                    origin = 'Quotes'
                if origin == 'Capture' and module in ('DiagnosticLower', 'DiagnosticByte', 'Fragments', 'Helper'):
                    add('LowerSource')
                    origin = 'LowerSource'
                if origin in labels:
                    assert label in labels[origin], (module, origin, label)
                    return labels[origin][label]
                return origin + '.' + label
            if call:
                return own.get(call, call)
            return data.get(symbol, symbol)

        source = IMPORT.sub("", source).replace("import Base\n", "").strip()

        def rewrite(line):
            code, sep, note = line.partition("#")
            transformed = NAME.sub(name, code)
            transformed = LAW.sub(lambda m: "law " + own[m[1]] + ":", transformed)
            return transformed + sep + note

        scripts[module] = "\n".join(map(rewrite, source.splitlines()))

    for root in roots:
        add(root)
    return ('import Base\n' + ''.join(f'import ./{dep}.bend as {dep}\n' for dep in sorted(imports))
            + '\n' + '\n\n'.join(scripts.values()) + '\n')


def dependencies(script, roots):
    # Keep both the law and definition of each referenced symbol.
    # This leaves out independent diagnostics that have their own
    # proof books. Bend still parses and checks the entire result.
    entries = []
    uses = {}
    keep = {"", *roots}
    for block in re.split(r"(?=^(?:def |law |type ))", script, flags=re.M):
        decl = re.match(r"(def|law|type) ([.\w]+)", block)
        label = decl[2] if decl else ""
        if decl and decl[1] == "type":
            keep.add(label)
        entries.append((label, block))
        code = re.sub(r"#.*", "", block)
        uses.setdefault(label, set()).update(re.findall(r"(?<![.\w])\w+", code))
    assert keep <= uses.keys()
    pending = list(keep)
    for label in pending:
        for name in (uses[label] & uses.keys()) - keep:
            pending.append(name)
            keep.add(name)
    return "".join(text for name, text in entries if name in keep).rstrip() + "\n"


def assemble(work, target):
    text = flatten(work, ('TripWhole', 'SourceQuery'))
    # Use the actual trip list verbatim. Leave the loop inert until its
    # input registers and schedule have been checked against the proof.
    law = target.split("law execution:\n")[1].split("\n\n")[0]
    [schedule] = re.findall(r'32n, (W\.Trip\{.*\}), W\.NoCallee\{\}', law)
    schedule = schedule.replace("W.", "Wasm.").replace("S.", "Semantics.")
    script = text + """
def conclude(+code:Wasm.Code,+ls:Wasm.Locals,+prepared:Wasm.Locals,+m:Nat,+actual:Wasm.Trips,+expected:Wasm.Trips,
             +model:Semantics.Value,+source:Semantics.Value,
             entry:{ls == prepared : Wasm.Locals},clock:{actual == expected : Wasm.Trips},
             loop:{Wasm.looped(code,prepared,m,32n,expected,Wasm.NoCallee{}) == model : Semantics.Value},
             linked:{model == source : Semantics.Value}) ->
  {Wasm.looped(code,ls,m,32n,actual,Wasm.NoCallee{}) == source : Semantics.Value}:
  %Equal.sym(Wasm.Locals,ls,prepared,entry) :
    {Wasm.looped(code,_,m,32n,actual,Wasm.NoCallee{}) == source : Semantics.Value}
  %Equal.sym(Wasm.Trips,actual,expected,clock) :
    {Wasm.looped(code,prepared,m,32n,_,Wasm.NoCallee{}) == source : Semantics.Value}
  Equal.trans(Semantics.Value,Wasm.looped(code,prepared,m,32n,expected,Wasm.NoCallee{}),model,source,loop,linked)

def Target.execution(p0,p1,p2,ptr0,ptr1,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +ptr0 = ptr0
  +ptr1 = ptr1
  +m = m
  +actual : Wasm.Trips = """ + schedule + """
  conclude(Target.code(),Target.inputs(p0,p1,p2,ptr0,ptr1),diagnosticguards_args(ptr0,p0,ptr1,p1,Semantics.bits64(p2)),
    m,actual,tripcaller_trips(p0,p1),modular_run(m,p0,p1,p2),
    Goose.eval(Capture.tree(),Capture.inputs(p0,p1,p2),Semantics.Modulo{m}),{==},{==},
    tripwhole_complete(ptr0,p0,ptr1,p1,p2,m),sourcequery_translation(m,p0,p1,p2))
"""
    return dependencies(script, ("Target.execution", "quotes_encoding594"))



def symbol(module, name):
    return "BACKEND_3a_" + module.lower() + "__" + name.replace("_", "__")


def backend(work, data, companion, inline, target):
    lower, _, metadata, helper, fragments = inline
    diagnostic_modular.generate(work)
    diagnostic_rows.allocation(work)
    for path in (HERE / "diagnostic_row_proofs").glob("*.bend"):
        shutil.copyfile(path, work / path.name)
    (work / "LowerSource.bend").write_text(lower)
    (work / "Helper.bend").write_text(helper)
    (work / "Fragments.bend").write_text(fragments)

    # Export the caller prologue and the separately generated helper to
    # the proof. Only the verifier can supply Target.code and its resolver.
    assert target.count("def prefix()") == target.count("def prepare()") == 1
    prefix = "def prefix()" + target.split("def prefix()")[1].split("def prepare()")[0]
    quotes = "import Base\nimport ./Wasm.bend as W\nimport ./Encode.bend as E\n\n"
    quotes += prefix + diagnostic_rows.standalone(data, metadata).declaration(594) + "\n"
    (work / "Quotes.bend").write_text(quotes)
    return assemble(work, companion[2])


def audit_lower(book, data, inline):
    # Present the checked declarations to the existing auditors under
    # their usual names. Keep the standalone body separate from the
    # optimized caller, where the reader gave this parameter slot 14.
    lower, functions, metadata, _, _ = inline
    terms = reference.declarations(book)
    name = symbol("LowerSource", "tree")
    tree = terms[name].replace(name + " : ", "Capture_3a_tree : ", 1)
    kernel.audit_tree(tree, lower, functions)
    # The lower endpoint of the ASCII interval is 65 in both readings.
    # Shift it by one without changing the operand width in the binary.
    assert lower.count("G.Integer{65n}") == 1
    reject("captured tree differs from BendTT", kernel.audit_tree, tree,
           lower.replace("G.Integer{65n}", "G.Integer{66n}"), functions)
    audit_linked(terms, data, metadata)
    print("Rejected changes to the helper's lower bound in its capture and standalone Wasm")


def audit_linked(terms, data, metadata):
    # The helper is inlined in function 595. Match every occurrence
    # of its single parameter with the standalone proof's slot zero.
    local, param = (kernel.constructor("Goose_3a_Name", kernel.nat(i)) for i in (14, 0))
    name = symbol("LowerSource", "tree")
    body = terms["Capture_3a_body1"]
    assert body.count(local) == 4
    assert body.replace("Capture_3a_body1", name, 1).replace(local, param) == terms[name]
    code = symbol("Quotes", "callee594")
    encoding = symbol("Quotes", "encoding594")
    standalone = "\n" + terms[code] + "\n\n" + terms[encoding] + "\n"
    standalone = standalone.replace(code, "Target_3a_callee594").replace(encoding, "Target_3a_encoding594")
    kernel.audit_encoding(standalone, data, metadata, 594)
    offset = metadata["instruction_offset"] + 19
    assert data[offset - 1:offset + 3] == bytes.fromhex("41 c1 00 49")
    changed = data[:offset] + b"\xc2" + data[offset + 1:]
    reject("Wasm instructions differ from the BendTT encoding theorem",
           kernel.audit_encoding, standalone, changed, metadata, 594)


def audit_receipt(book, data):
    _, signature, metadata = layout.layout(data).body(594)
    assert signature == (b"\x7f", b"\x7f")
    terms = reference.declarations(book)
    # These characterize every column, including the endpoints of
    # a full row and the untouched suffix of a shorter row.
    for theorem in ("seed", "rotate"):
        assert "BINDINGS_3a_distancesweep__" + theorem + "__at" in terms
    audit_linked(terms, data, metadata)
    del terms
    audit_execution(book)


def audit(book, data, inline):
    audit_lower(book, data, inline)
    audit_execution(book)


def audit_execution(book):
    terms = diagnostic_sweep.closure(book, "Target_3a_execution")
    for term in ("Target_3a_code", "Target_3a_inputs", "Target_3a_callee3069", "Capture_3a_tree", "Capture_3a_body1"):
        assert term in terms, term
    for module, names in [
        ("SourceQuery", "translation"), ("Modular", "run fn89451 fn89472 loop0_0 loop0_1 loop0_2 loop0_3"),
        ("Helper", "execution"), ("DiagnosticLower", "lower standalone"), ("TripLower", "complete inline"),
        ("LowerSource", "tree"), ("Quotes", "callee594"),
        ("TripWhole", "complete"), ("TripCaller", "reduce split continuation"), ("TripGuard", "reduce machine"),
        ("TripInitial", "complete"), ("TripSeedEntry", "complete"), ("TripRelation", "complete"),
        ("TripOuter", "repeat"), ("TripRow", "complete"), ("TripInnerRelation", "complete"),
        ("TripInnerSource", "repeat"), ("TripInnerMachine", "repeat"), ("TripSwap", "complete"),
        ("TripCutoff", "complete"), ("TripRotation", "complete"), ("TripAnswer", "complete"),
    ]:
        for name in names.split():
            term = symbol(module, name)
            assert term in terms, term
    print("Checked the complete distance execution proof and the linked lower-byte theorem")


def reject_initial(work, book):
    # The instruction exposed after the guards selects the first array.
    # Point it at the second one, keeping both addresses in the frame.
    target = symbol("TripCaller", "continuation")
    terms = diagnostic_sweep.closure(book, target)
    before, after = (f"(.Wasm_3a_Get, ({kernel.nat(i)}" for i in [23, 24])
    diagnostic_sweep.reject(work / "WrongRow.bendtt", target,
                            *diagnostic_sweep.substitute(terms, symbol("TripGuard", "resume"), before, after))
    print("BendTT rejected local 24 in place of 23 for the first row")


def prove(work, data, companion, inline, target, checkout, proofs):
    diagnostic_query.prepare(work, companion)
    proofs.mkdir(parents=True, exist_ok=True)
    diagnostic_total.assemble(work, proofs)
    script = backend(work, data, companion, inline, target)
    (proofs / "BACKEND.bend").write_text(script)
    gc.collect()
    folder = diagnostic_total.verify(checkout, proofs, optimized=True)
    for name in ("Model.bend", "Capture.bend"):
        assert (work / name).read_bytes() == (folder / name).read_bytes(), name
    assert (folder / "Module.wasm").read_bytes() == data
    assert (folder / "BACKEND.bend").read_text() == script
    book = (folder / "Proof.bendtt").read_text()
    audit(book, data, inline)
    reject_initial(work, book)
    diagnostic_total.reject_changes(work, book)
    diagnostic_trip_columns.reject_changes(work, book, symbol)
