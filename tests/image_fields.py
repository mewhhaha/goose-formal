"""Bind both kinds of recursive image search to the original compiler."""
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from changes import reject_ir
from closed_terms import ClosedBook
from recursive_wasm import reject
from tools import extractor
from trusted import capture, contracts, kernel, syntax, wasm
from trusted.layout import audit_layout, layout

ROOT = Path(__file__).resolve().parents[1]


def challenge(ir, root, plan):
    rows = ir["nodes"]
    loop = rows[plan["loop"]]
    row = rows[rows[loop["right"]]["first"]]
    guard = rows[row["next"]]
    step = rows[guard["next"]]
    left, right = [rows[i] for i in plan["targets"]]
    changes = [(loop, "captures", root), (guard, "third", guard["right"]),
               (step, "left", step["right"]), (step, "right", guard["left"]),
               (row, "next", step["id"])]
    for call in (left, right):
        owner = rows[call["first"]]
        key = rows[owner["next"]]
        changes.extend([(call, "symbol", owner["symbol"]), (owner, "symbol", row["symbol"]),
                        (key, "left", owner["id"]), (call, "type_id", key["type_id"])])
    # A legitimate member of the other row is still the wrong key.
    changes.append((rows[right["first"]], "next", rows[left["first"]]["next"]))
    reject_ir(ir, root, changes)


def run(path, *args, reject=False):
    proof = subprocess.run(["bend", *args], cwd=path, text=True, capture_output=True, timeout=180)
    report = proof.stdout + proof.stderr
    if reject:
        assert proof.returncode and "- expected : " in report and "Location: " in report, report[-700:]
    else:
        assert proof.returncode == 0, report[-700:]
        if "--verdict" in args:
            assert proof.stdout.strip() == "ALL PROOFS CHECK", report[-700:]


def project(path, ir, root, checked):
    body = capture.capture_root(ir, root)
    entry = body.evidence["functions"][0]
    syntax.check_syntax(body.evidence, body.checked_rows,
                        {i: Path(name).read_bytes() for i, name in enumerate(ir["sources"])})
    with checked.open("rb") as source, (path / "Model.bend").open("wb") as out:
        subprocess.run([*extractor.command(checked.stat().st_size), entry["function"], str(root)], stdin=source,
                       stdout=out, check=True, timeout=60)
    code = body.modules(manual_translation=True)["Capture.bend"]
    (path / "Capture.bend").write_text(code)
    return body, entry, code


def graph(path, body):
    source = (ROOT / "examples/memo/image_fields/conditions.json").read_bytes()
    spec = contracts.parse_contracts(source, body.evidence)
    (path / "Requires.bend").write_text(spec.program())
    shutil.copyfile(ROOT / "tests/image_cases.bend", path / "ImageCases.bend")
    run(path, "ImageCases.bend", "--verdict")
    run(path, "ImageCases.bend", "-o", "Cases.bendtt")
    terms = (path / "Cases.bendtt").read_text()
    spec.audit(terms, kernel.contract_nat, kernel.constructor)
    for before, after in ((b'"next", "type_id"', b'"type_id", "next"'), (b'"flags", 19', b'"flags", 18'),
                          (b'"count", "element"', b'"element", "count"'), (b'1, 2, "count"', b'2, 1, "count"')):
        assert source.count(before) == 1
        changed = contracts.parse_contracts(source.replace(before, after), body.evidence)
        reject("unexpected entry", changed.audit, terms, kernel.contract_nat, kernel.constructor)
    for before, after, reason in ((b'"type_id"', b'"flags"', "i32 column"),
                                  (b'"element"', b'"absent"', "column"),
                                  (b'"arrays", 5', b'"arrays", 8', "kind tag"),
                                  (b'1, 2, "count"', b'1, 1, "count"', "mode tags")):
        reject(reason, contracts.parse_contracts, source.replace(before, after), body.evidence)
    book = ClosedBook(terms)
    # The graph is sufficient. A successful early exit can still leave
    # a reachable tail invalid, so compare both observations separately.
    yes = ("fixed", "variable", "limited", "nested", "enum")
    no = ("scalar", "concrete", "shared", "skip")
    bad = ("empty", "negative", "stale", "cycle", "alternating", "missing", "escaped", "repeated")
    for name in yes + no + bad + ("early",):
        observed = book.quote(book.invoke(name, ())).pretty()
        entry = "True{}" if name in yes + no else "False{}"
        result = "None{}" if name in bad else "Some{False{}}" if name in no else "Some{True{}}"
        assert observed == "Tuple{S.Good{S.Bit{" + entry + "}}, " + result + "}", (name, observed)
    print("Checked 18 image graphs and outcomes, rejected eight wrong graph rules")
    rule = (path / "ImageRule.bend").read_text()
    for before, after in (("Nat.is_eq(mode,2n)", "Nat.is_eq(mode,3n)"),
                          ("B.single(19n", "B.single(20n"), ("S.cell(row,11n)", "S.cell(row,10n)"),
                          ("case Some{True{}}: Some{True{}}", "case Some{True{}}: tail")):
        assert rule.count(before) == 1
        (path / "ImageRule.bend").write_text(rule.replace(before, after))
        run(path, "ImageSource.bend", "--check-only", reject=True)
    (path / "ImageRule.bend").write_text(rule)
    print("Rejected four independent changes to the image decision")


def execution(path, ir, body, raw, source, indices, meta):
    # Re-quote each valid changed module from scratch. Refute the
    # specific execution lemma without relying on an old byte binding.
    changes = [
        ("2000200441b40110fd1741086a", "2000200441b40110fd1741106a", "ImageArray", "load"),
        ("420251", "420151", "ImageArray", "load"),  # limited mode
        ("41306a", "41206a", "ImageCall", "invoke"),  # next as type
        ("41206a", "41306a", "ImageCall", "guard"),  # type as next
        ("4280802083420052", "4280801083420052", "ImageCall", "guard"),
        ("410121020c03", "410121020c02", "ImageCall", "found"),
        ("410121020c01", "410021020c01", "ImageQuery", "load"),
        ("2003240120020b", "2002240120020b", "ImageExit", "unlock"),
    ]
    start, end = meta["instruction_offset"], meta["end_offset"]
    for old, new, library, lemma in changes:
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        assert raw[start:end].count(before) == 1, old
        changed = raw[:start] + raw[start:end].replace(before, after) + raw[end:]
        subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                       input=changed, check=True)
        other = wasm.decode(ir, body, source, indices, layout(changed))
        quote, _ = other.modules(body, manual=True)
        (path / "Target.bend").write_text(quote.partition("law execution:")[0])
        trial = subprocess.run(["bend", library + ".bend", "--check-only"], cwd=path, text=True,
                               capture_output=True, timeout=120)
        output = trial.stdout + trial.stderr
        assert trial.returncode and f"Location: {lemma}\n" in output, (old, output[-600:])
    print(f"Rejected {len(changes)} freshly quoted changes to the image search")


def child_guards(path, caller):
    # Use the same entry formulas as both standalone callees. They must
    # hold under their new argument slots on every reached backedge.
    memo = ROOT / "examples/memo"
    rules = [item for name in ("size_class", "image_fields")
             for item in json.loads((memo / name / "conditions.json").read_text())]
    source = json.dumps(rules).encode()

    def install(raw):
        spec = contracts.parse_contracts(raw, caller.evidence)
        (path / "Requires.bend").write_text(spec.program())

    install(source)
    (path / "Children.bend").write_text("import Base\nimport ./CheckedSize.bend as A\n"
                                         "import ./CheckedImage.bend as B\n")
    run(path, "Children.bend", "--verdict")
    for name, changes, goal in (
        ("cc_size_class", (b'"bit-set", "flags", 19', b'"bit-set", "flags", 18'), "CheckedSize.bend"),
        ("cc_image_fields", (b'"count", "element"', b'"element", "count"'), "CheckedImage.bend"),
    ):
        before, after = changes
        index, = [i for i, rule in enumerate(rules) if rule["function"] == name]
        changed = json.dumps(rules[index]).encode()
        assert changed.count(before) == 1
        install(source.replace(changed, changed.replace(before, after)))
        run(path, goal, "--check-only", reject=True)
        install(json.dumps(rules[:index] + rules[index + 1:]).encode())
        run(path, goal, "--check-only", reject=True)
    install(source)
    print("Bend checked both recursive guards and rejected four changed or missing contracts")


def statements(folder):
    """Tie both budgets and the writable receiver to a real proof, through certification."""
    record = json.loads((folder / "receipt.json").read_text())
    source = json.loads((folder / "capture.json").read_text())
    rules = kernel.read_contracts(folder / "contracts.json", source)
    proof = (folder / "Proof.bendtt").read_text()
    bound = capture.walk_parameter(source["functions"][0])

    def audit(book):
        return kernel.exact_checks(book, record["signature"], record["wasm"], rules, None, bound)

    checks = audit(proof)
    for name in ("execution", "compiled", "certified"):
        label = "certified" if name == "certified" else f"Target_3a_{name}"
        statement = checks[name]
        for old, new in (("Target_3a_queries +x1 ", "Target_3a_queries x1 "),
                         ("Target_3a_queries +x1 ", "Target_3a_queries +x0 "),
                         ("Semantics_3a_blank)) +x0)", "Semantics_3a_blank)) +x1)"),
                         ("Target_3a_queries ", "other_queries ")):
            assert statement.count(old) == 1, (name, old)
            before = f"{label} : {statement} ="
            after = before.replace(old, new)
            reject(f"unexpected {label} statement", audit, proof.replace(before, after))
    print(f"Rejected 12 altered nested statements for {record['function']}")


def enum_guard(path):
    # The classifier remains correct in isolation in every case below.
    # Check that the wrapper uses it only on enums and forwards its rows.
    src = path / "Capture.bend"
    code = src.read_text()
    prefix, declaration, root = code.partition("def tree()")
    call = "G.Call{2n, G.Let{4n, G.Name{0n}, G.Let{5n, G.Name{1n}, body2()}}}"
    assert declaration and root.count(call) == 1
    try:
        for wrong in (call.replace("body2()", "body1()"),
                      f"G.Pair{{G.First{{{call}}}, G.Name{{0n}}}}"):
            src.write_text(prefix + declaration + root.replace(call, wrong))
            run(path, "EnumImageSource.bend", "--check-only", reject=True)
    finally:
        src.write_text(code)
    target = path / "Target.bend"
    original = target.read_text()
    prefix, declaration, root = original.partition("def code()")
    assert declaration and root.count("W.Const64{9n}") == 1
    try:
        target.write_text(prefix + declaration + root.replace("W.Const64{9n}", "W.Const64{8n}"))
        run(path, "EnumImageCode.bend", "--check-only", reject=True)
    finally:
        target.write_text(original)
    print("Rejected a wrong enum callee, a stale receiver and a changed Wasm kind")


def nested(path, ir, raw, caller, binary, indices):
    name = caller.evidence["function"]
    functions = caller.evidence["functions"]
    source = Path(ir["sources"][functions[0]["source"]])
    target = wasm.decode(ir, caller, source, indices, binary)
    meta = target.metadata
    fold, search = meta["nested"]
    assert meta["calls"].count([fold, 2]) == 2 and meta["calls"].count([search, 2]) == 3
    bindings = ROOT / "examples/memo" / name.removeprefix("cc_") / "BINDINGS.bend"
    shutil.copyfile(bindings, path / "BINDINGS.bend")
    child_guards(path, caller)
    quoted, _ = target.modules(caller, manual=True)
    (path / "Target.bend").write_text(quoted.partition("law execution:")[0])
    shutil.copyfile(ROOT / "tests/shifted_memo.bend", path / "Shift.bend")
    (path / "Checked.bend").write_text("import Base\nimport ./Target.bend as T\n"
                                        "import ./LayoutChildren.bend as A\n"
                                        "import ./ImageTypeProbe.bend as B\n"
                                        "import ./Shift.bend as U\n"
                                        "import ./LayoutSource.bend as S\n"
                                        "import ./ImageTypeSource.bend as I\n"
                                        "import ./ImagePreserve.bend as P\n")
    run(path, "Checked.bend", "--verdict")
    run(path, "Checked.bend", "-o", "Caller.bendtt")
    compiled = (path / "Caller.bendtt").read_text()
    abi = {**functions[0], "parameters": caller.parameters, "memory": caller.memory}
    kernel.audit_inputs(compiled, abi, caller.evidence, name, meta)
    kernel.audit_tree(compiled, (path / "Capture.bend").read_text(), functions)
    audit_layout(raw, meta, functions)
    kernel.audit_encoding(compiled, raw, meta)
    kernel.audit_links(compiled, raw, meta)
    for wrong in ([search, fold], [fold], [search, search], []):
        reject("nested query", kernel.audit_inputs, compiled, abi, caller.evidence, name,
               {**meta, "nested": wrong})
    for label in (f"return{fold}", f"target{search}", f"backedge{fold}", f"direct{search}", "queries"):
        stale = compiled.replace(f"Target_3a_{label} :", "other :")
        reject("nested", kernel.audit_links, stale, raw, meta)
    for fn in functions:
        if "descent" in fn or "fold" in fn:
            changed = {**fn, "walk": [fn["slots"][0], 5]}
            other = {**caller.evidence, "functions": [changed if x is fn else x for x in functions]}
            reject("traversal", kernel.audit_inputs, compiled, abi, other, name, meta)
    # Check that the ordinary caller and both recursive bodies have
    # their own byte bindings, independent of the order of the links.
    for i in [meta["function_index"], fold, search]:
        binding, = [c for c in [meta, *meta["callees"]] if c["function_index"] == i]
        pos = binding["instruction_offset"]
        altered = raw[:pos] + bytes([raw[pos] ^ 1]) + raw[pos+1:]
        if i == meta["function_index"]:
            reject("instructions differ", kernel.audit_encoding, compiled, altered, meta)
        else:
            reject("instructions differ", kernel.audit_links, compiled, altered, meta)
    # Lexical slots differ between the root and a nested call. Bind the
    # size field to the wrong parameter, then change the padding symbol.
    original = bindings.read_text()
    for before, after in (("def size_owner() -> Nat:\n  ", "def size_owner() -> Nat:\n  1n+"),
                          ("def pad_index() -> Nat:\n  10n", "def pad_index() -> Nat:\n  8n")):
        assert original.count(before) == 1
        (path / "BINDINGS.bend").write_text(original.replace(before, after))
        run(path, "LayoutSource.bend", "--check-only", reject=True)
    (path / "BINDINGS.bend").write_text(original)
    # Change only a call site. The real callees and their bindings
    # still pass independently for all four mutations.
    code = (path / "Capture.bend").read_text()
    offset = 0 if name == "cc_image_type" else 1
    owner = 4 * offset
    key = f"G.Name{{{owner + 1}n}}"
    mutations = []
    for slot, helper in ((11, 3), (33, 7)):
        call = f"G.Let{{{slot + 2 * offset}n, {key}, body{helper + offset}()"
        mutations.append((call, call.replace(key, "G.Integer{0n}")))
    mutations.extend([
        (f"G.Let{{{owner}n, G.Second{{G.Name{{{31 + 2 * offset}n}}}}", f"G.Let{{{owner}n, G.Name{{{owner}n}}"),
        (f"G.Integer{{2n}}, body{5 + offset}()", f"G.Integer{{2n}}, G.Block{{G.Return{{G.Name{{{24 + 2 * offset}n}}}}}}"),
    ])
    for before, after in mutations:
        assert code.count(before) == 1, before
        (path / "Capture.bend").write_text(code.replace(before, after))
        run(path, "ImageTypeFrame.bend", "--check-only", reject=True)
    (path / "Capture.bend").write_text(code)
    # The header has the original rows. A nested search must use the
    # mutable view at the site, retaining the revised state and reading
    # the correct column for each primitive type.
    original = (path / "Target.bend").read_text()
    shift = "W.Small32{2n},\n    W.Step{W.Shr32{}"
    assert original.count(shift) == 1
    (path / "Target.bend").write_text(original.replace(shift, shift.replace("2n", "4n")))
    run(path, "ImageTypeProbe.bend", "--check-only", reject=True)
    for before, after in (("image_mutable() -> Bool:\n  True{}", "image_mutable() -> Bool:\n  False{}"),
                          ("W.Column{80n, 10n, W.Word{}", "W.Column{80n, 11n, W.Word{}")):
        assert before in original
        (path / "Target.bend").write_text(original.replace(before, after))
        run(path, "LayoutChildren.bend", "--check-only", reject=True)
    (path / "Target.bend").write_text(original)
    if name == "cc_variable_enum_image":
        enum_guard(path)
    print(f"Audited {len(functions)} bodies and {len(meta['calls'])} links for {name}, "
          "rejected 14 changed links, two source bindings, four changed calls, a wrong shift and two child execution views")


def check(ir, root, checked, binary, indices):
    with tempfile.TemporaryDirectory() as work:
        path = Path(work)
        for library in (ROOT / "src").glob("*.bend"):
            shutil.copyfile(library, path / library.name)
        shutil.copyfile(ROOT / "examples/memo/image_fields/BINDINGS.bend", path / "BINDINGS.bend")
        body, entry, code = project(path, ir, root, checked)
        graph(path, body)
        challenge(ir, root, entry["descent"])
        source = Path(ir["sources"][entry["source"]])
        target = wasm.decode(ir, body, source, indices, binary)
        meta = target.metadata
        idx = meta["function_index"]
        assert meta["recursive"] and meta["calls"].count([idx, 2]) == 2
        quoted, _ = target.modules(body, manual=True)
        declarations, label, _ = quoted.partition("law execution:")
        assert label and "law direct:" in declarations and "law backedge:" in declarations
        (path / "Target.bend").write_text(quoted.partition("law compiled:")[0])
        shutil.copyfile(ROOT / "examples/memo/image_fields/BACKEND.bend", path / "BACKEND.bend")
        (path / "Checked.bend").write_text("import Base\nimport ./Target.bend as T\n"
                                          "import ./BACKEND.bend as A\n")
        run(path, "Checked.bend", "--verdict")
        run(path, "Checked.bend", "-o", "Proof.bendtt")
        book = (path / "Proof.bendtt").read_text()
        raw = (checked.parent / "Module.wasm").read_bytes()
        audit_layout(raw, meta, body.evidence["functions"])
        signature = {**entry, "parameters": body.parameters, "memory": body.memory}
        kernel.audit_inputs(book, signature, body.evidence, entry["function"], meta)
        kernel.audit_tree(book, code, body.evidence["functions"])
        kernel.audit_encoding(book, raw, meta)
        kernel.audit_links(book, raw, meta)
        changes = [("G.Ranked{0n, 5n, 4n", "G.Ranked{0n, 4n, 5n"),
                   ("G.Member{2n, 1n}", "G.Member{2n, 3n}"),
                   ("G.Member{4n, 10n}", "G.Member{4n, 6n}"),
                   ("G.Member{4n, 6n}", "G.Member{4n, 10n}"),
                   ("G.NamedPower{8n, 19n}", "G.NamedPower{8n, 18n}"),
                   ("G.Return{G.Boolean{False{}}}", "G.Return{G.Boolean{True{}}}")]
        for before, after in changes:
            assert code.count(before) == 1, before
            changed = code.replace(before, after)
            reject("capture", kernel.audit_tree, book, changed, body.evidence["functions"])
            (path / "Capture.bend").write_text(changed)
            run(path, "ImageAgreement.bend", "--check-only", reject=True)
        (path / "Capture.bend").write_text(code)
        for name in ("direct", "backedge"):
            stale = book.replace(f"Target_3a_{name} :", "other :")
            reject("missing direct", kernel.audit_links, stale, raw, meta)
        start, end = meta["instruction_offset"], meta["end_offset"]
        other, = [index for i, index in indices.items()
                  if ir["tokens"][ir["nodes"][i]["token"]]["text"] == "cc_image_type"]

        def call(i):
            assert 128 <= i < 16384
            return bytes([16, (i & 127) | 128, i >> 7])

        left, middle, right = raw[start:end].split(call(idx))
        for a, b in ((idx, other), (other, idx)):
            changed = raw[:start] + left + call(a) + middle + call(b) + right + raw[end:]
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=changed, check=True)
            reject("instructions differ", kernel.audit_encoding, book, changed, meta)
            reject("two direct recursive calls", wasm.decode, ir, body, source, indices, layout(changed))
        execution(path, ir, body, raw, source, indices, meta)
        print(f"Checked both child keys and {end-start} optimized bytes, rejected both retargeted calls")
        # These callers contain the revised size query and the read-only search.
        remaining = {"cc_image_type", "cc_variable_enum_image"}
        for i in indices:
            name = ir["tokens"][ir["nodes"][i]["token"]]["text"]
            if name in remaining:
                remaining.remove(name)
                caller, _, _ = project(path, ir, i, checked)
                nested(path, ir, raw, caller, binary, indices)
        assert not remaining
