"""Mutate checked inputs and independently re-encode type-correct changes to Wasm bodies."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from tools import ci_fast, extractor
from trusted import bend as elaborator, capture, kernel, reference, syntax, wasm
from trusted.layout import Reader

# The characters of changed bodies that Bend elaborates in one run.
BODIES = 2_000_000
# Shorter declarations of callees stay beside their variants.
SHARE_AT = 2_000


def shaped_model(ir, name, root):
    """Run the extractor on its known shapes alone, without the general rule for loops."""
    return subprocess.run([*extractor.command(len(ir)), name, str(root)], input=ir, capture_output=True)


def checked_rows(folder):
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {k: {n["id"]: n for n in rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    if "module_record" in rows:
        ir["module_record"] = rows["module_record"]
    evidence = json.loads((folder / "capture.json").read_bytes())
    root = evidence["root"]
    # Reconstruct the reading of a caller with its transitive dependencies.
    known = dict(evidence.get("order", [(callee, general) for callee, general, _ in evidence.get("known", ())]))
    original = capture.capture_root(ir, root, general=evidence.get("general", False), known=known)
    return ir, root, original


def separated(nodes, root):
    """Give every place in a changed tree its own node, as the checker does.

    An edit can point a second parent at a node. The readers refuse such a
    tree at once, so the comparison under test would never run.
    """
    nodes, seen = dict(nodes), set()
    extra = max(nodes) + 1
    todo = [root]
    while todo:
        n = nodes[todo.pop()]
        assert n["id"] not in seen
        seen.add(n["id"])
        for field in ("left", "right", "third", "first", "next"):
            child = n[field]
            if child not in nodes:  # The saved rows end with the function.
                continue
            if child in seen or child in todo:
                nodes[extra] = {**nodes[child], "id": extra}
                n = nodes[n["id"]] = {**n, field: extra}
                child, extra = extra, extra + 1
            todo.append(child)
    return nodes


def tell_apart(ir, root, original, changes):
    """Each change gives a program of its own. The reader refuses it or captures another tree."""
    for node, key, wrong in changes:
        prior = node[key]
        assert prior != wrong
        node[key] = wrong
        try:
            other = capture.capture_root(ir, root).modules()["Capture.bend"]
        except ValueError:
            other = None
        assert other != original.modules()["Capture.bend"], f"missed a changed source at {node['id']}.{key}"
        node[key] = prior


def reject_stale_source(folder, ir, root, original, changes, *, reading=None, function=None):
    """Read the changed program the same way, then check it against the original source."""
    data = {int(i): text.encode() for i, text in json.loads((folder / "Sources.json").read_bytes()).items()}
    syntax.check_syntax(original.evidence, original.checked_rows, data)
    general = original.evidence.get("general", False)
    expected = reading
    if expected is None:
        expected = "+" if general else "$=" if "module_record" in ir else "="
    name = function or original.evidence["function"]
    saved = original.modules()["Capture.bend"]
    for node, key, wrong in changes:
        prior = node[key]
        assert prior != wrong
        node[key] = wrong
        try:
            other = capture.capture_root(ir, root, general=general, known=dict(original.order))
            assert other.reading == expected and other.modules()["Capture.bend"] != saved
            try:
                syntax.check_syntax(other.evidence, other.checked_rows, data)
            except ValueError as exc:
                assert f"{name} differs from checked syntax" in str(exc), exc
            else:
                raise AssertionError(f"accepted stale source at {node['id']}.{key}")
        finally:
            node[key] = prior
    print("Rejected stale source for", len(changes), "changed programs")


def reached(proof, names):
    """Keep the named declarations and every type and body they depend on."""
    seen = set(names)
    pending = list(names)
    for name in pending:
        for dep in reference.TOKEN.findall(proof[name]):
            if dep in proof and dep not in seen:
                pending.append(dep)
                seen.add(dep)
    return seen


def reject_ir(ir, root, changes, *, general=False, known=()):
    for node, key, wrong in changes:
        prior = node[key]
        assert prior != wrong
        node[key] = wrong
        try:
            capture.capture_root(ir, root, general=general, known=known)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted changed source at {node['id']}.{key}")
        finally:
            node[key] = prior
    print("Rejected", len(changes), "changes to checked IR")


def reject_body_uses(folder, count):
    """Break each binding, field access or call in this body, including row initializers."""
    ir, root, original = checked_rows(folder)
    assert original.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    # Follow the expression and statement links from just this declaration.
    # This includes the else arm and leaves the separately proved bodies alone.
    by_id = {node["id"]: node for node in original.evidence["nodes"]}
    pending, seen, edits = [by_id[root]["right"]], set(), []
    while pending:
        ident = pending.pop()
        if ident in seen or ident not in by_id:
            continue
        seen.add(ident)
        node = by_id[ident]
        if node["kind"] in (17, 20, 21, 48):
            edits.append((ir["nodes"][ident], "symbol", -1))
        # Follow every syntax link, including loop bodies, ranges and
        # expressions under a cast. The symbol is a separate reference.
        pending.extend((node["first"], node["left"], node["right"], node["third"], node["next"]))
    assert len(edits) == count
    reject_ir(ir, root, edits, general=original.evidence.get("general", False), known=dict(original.order))
    return ir, root, original, [ir["nodes"][i] for i in sorted(seen)]


def callee_prefix(text):
    """Stop before the first fragment of the root, even for split quotations."""
    if len(text) < SHARE_AT:
        return ""
    root = re.search(r"^def code(?:_\w+)?\(", text, re.M)
    return text[:root.start()] if root and root.start() >= SHARE_AT else ""


def share_callees(case, prefixes):
    """Keep long, byte-identical callee declarations in a single module.

    The fast servers know it again in later requests for the same function,
    unless it imports files that are written for each request.
    """
    shared = callee_prefix(prefixes[0])
    if not shared or not all(text.startswith(shared) for text in prefixes):
        return prefixes
    names = set(re.findall(r"^def (\w+)\(", shared, re.M))
    imports = "".join(line for line in shared.splitlines(keepends=True) if line.startswith("import "))
    declared = "".join(line for line in shared.splitlines(keepends=True) if not line.startswith("import "))
    used = set(re.findall(r"(?<![.\w])(\w+)\.", declared))
    needed = "".join(line for line in imports.splitlines(keepends=True)
                     if not (alias := re.search(r" as (\w+)$", line.rstrip())) or alias[1] in used)
    (case / "SharedQuote.bend").write_text(needed + declared)

    def qualify(match):
        name = match[1]
        return ("SharedQuote." if name in names else "") + name

    def body(text):
        # Calls into the unchanged prefix acquire a module qualifier.
        # Each copy still defines the entire root and its encoding proof.
        rest = re.sub(r"(?<![.\w])(\w+)(?=\()", qualify, text[len(shared):])
        return imports + "import ./SharedQuote.bend as SharedQuote\n\n" + rest

    return [body(text) for text in prefixes]


def elaborate_bodies(case, sources):
    """Elaborate changed bodies in one run, since loading the machine takes most of it."""
    env = os.environ.copy()
    command = elaborator.command("bend", case, env)
    modules = [f"Changed{i}" for i in range(len(sources))]
    prefixes = []
    for source in sources:
        prefix, sep, _ = source.partition("law linkage:")
        assert sep
        prefixes.append(prefix)
    for module, prefix in zip(modules, share_callees(case, prefixes), strict=True):
        (case / f"{module}.bend").write_text(prefix)
    (case / "Check.bend").write_text(
        "import Base\n" + "".join(f"import ./{module}.bend as {module}\n" for module in modules)
        + "import ./Wasm.bend as W\n"
        + "".join(f"\ndef check{i}() -> W.Code:\n  {module}.code()\n" for i, module in enumerate(modules)))
    subprocess.run([*command, "Check.bend", "-o", "Body.bendtt"], cwd=case, env=env,
                   check=True, stdout=subprocess.DEVNULL)
    book = reference.declarations((case / "Body.bendtt").read_text())
    found = [{} for _ in modules]
    shared = {}
    for name, text in book.items():
        module, sep, rest = name.partition("_3a_")
        # Check dependencies from the shared module against the original
        # target just like those from the interpreter.
        if "SharedQuote_3a_" in text:
            text = re.sub(r"(?<!\w)SharedQuote_3a_", "Target_3a_", text)
        if sep and module == "SharedQuote":
            shared["Target_3a_" + rest] = text
        if sep and module in modules:
            original = re.sub(rf"(?<!\w){module}_3a_", "Target_3a_", text)
            assert not re.search(r"(?<!\w)Changed\d+_3a_", original), name
            found[modules.index(module)]["Target_3a_" + rest] = original
    assert not shared.keys() & book.keys()
    book.update(shared)
    return book, dict(zip(sources, found, strict=True))


def users_of_code(proof, code):
    """Find every declaration that uses the body, directly or through a helper."""
    # A large loop proof can contain thousands of execution lemmas. Walk
    # their shared dependencies once, starting at the quoted instructions.
    users = {}
    pending = []
    for name, declaration in proof.items():
        if name == code or name.startswith(code + "__"):
            pending.append(name)
        for dep in set(reference.TOKEN.findall(declaration)):
            if dep in proof:
                users.setdefault(dep, []).append(name)
    seen = set(pending)
    for dep in pending:
        for name in users.get(dep, ()):
            if name not in seen:
                pending.append(name)
                seen.add(name)
    return seen


def execution_probe(folder, case, goal, *, group=None):
    """Check a linked execution theorem or one of its lemmas with a new body.

    Bend's front end can spend minutes printing the normal form of an
    incorrect symbolic result. Retain the checked theorem and every
    dependency. Replace only the code and its exact byte encoding, then
    ask the same kernel that checked the receipt for the failing goal.
    """
    proof = reference.declarations((folder / "Proof.bendtt").read_text())
    encoding = "Target_3a_encoding"
    code = "Target_3a_code"

    def executes(name):
        # Long quotes keep code() fixed and split its body across helpers.
        return any(dep == code or dep.startswith(code + "__") for dep in reached(proof, [name]))

    # Bend prints a lemma without its module. Several about this body can share
    # its name, and the first one that fails is reported.
    targets = [goal.replace("_", "__").replace(".", "_3a_")]
    if goal.endswith("*"):
        # The proof of a body with loops has a lemma for each part of it.
        start = "BACKEND_3a_" + targets[0].removesuffix("*")
        users = users_of_code(proof, code)
        targets = [name for name in proof if name.startswith(start) and name in users]
        assert targets, f"no lemma {goal} about this body"
    elif targets[0] not in proof:
        targets = [name for name in proof if name.endswith("_3a_" + targets[0]) and executes(name)]
        assert targets, f"no lemma {goal} about this body"
    seen = reached(proof, [*targets, encoding])
    assert code in seen
    # Re-encode every piece of the root, retaining the original callees.
    pieces = {code} | {name for name in seen if name.startswith(code + "__")}
    executable = [code]
    for name in executable:
        for dep in reference.TOKEN.findall(proof[name]):
            if dep in pieces and dep not in executable:
                executable.append(dep)
    terms = {name: text for name, text in proof.items() if name in seen}
    checker = kernel.kernel_path()

    def elaborate(sources):
        # A group can share one elaboration across several receipts when
        # their bodies are each other's mutations. Match the entire fresh
        # quotation, including the byte encoding, for every lookup.
        book, bodies = elaborate_bodies(case, sources) if group is None else group
        found = [bodies[source] for source in sources]
        # A definition from outside must be the one in the saved proof.
        for changed in found:
            for name in pieces | {encoding}:
                for dep in reference.TOKEN.findall(changed[name]):
                    assert dep not in book or book[dep] == proof[dep], dep
        return found

    def judge(changed, label):
        if label is not None:
            assert changed[encoding] != proof[encoding], label
            assert any(changed[name] != proof[name] for name in executable), label
        for name in pieces | {encoding}:
            if label is None:
                assert changed[name] == proof[name], name
            terms[name] = changed[name]
        path = case / "Probe.bendtt"
        path.write_text("\n\n".join(terms.values()) + "\n")
        if label is not None and ci_fast.refusal(path) in targets:
            return
        verdict = subprocess.run([checker, path], capture_output=True, text=True)
        if label is None:
            assert verdict.returncode == 0 and verdict.stdout.strip() == "ALL PROOFS CHECK", verdict
        elif (verdict.returncode != 1
              or not verdict.stdout.startswith(tuple(f"SOME PROOFS FAIL\nIn {target}:\nexpected: " for target in targets))
              or "\nobserved: " not in verdict.stdout):
            raise AssertionError(f"unexpected {label} verdict: {verdict}")

    def check(changes):
        """Refuse each (source, label), after accepting the original in the same run of Bend."""
        original = ((case / "Target.bend").read_text(), None)
        rows = list(changes)
        common = callee_prefix(original[0])
        extra = len(common) if all(text.startswith(common) for text, _ in rows) else 0
        # A split root carries its prefix and suffix encoding proofs in
        # every variant. Leave room for their expanded byte lists.
        limit = BODIES // 2 if "\ndef code_prefix_ok(" in original[0] else BODIES
        while rows:
            size = len(original[0]) + len(rows[0][0]) - extra
            count = 1
            while count < len(rows) and size + len(rows[count][0]) - extra <= limit:
                size += len(rows[count][0]) - extra
                count += 1
            batch, rows = [original, *rows[:count]], rows[count:]
            for changed, (_, label) in zip(elaborate([source for source, _ in batch]), batch, strict=True):
                judge(changed, label)

    return check


def quoting(folder, record, target, callee=None):
    """Return the bytes of one function of a receipt, and how to quote other bytes in their place."""
    data = (folder / "Module.wasm").read_bytes()
    index = target["function_index"] if callee is not None else None
    body = data[target["instruction_offset"]:target["end_offset"]]
    arities = dict(record["wasm"]["calls"])
    flags = {g["address"] for g in record["signature"].get("globals", [])}
    records = capture.projected_records({"projected": record["signature"].get("projected")})
    variables = {a for a, _ in capture.places(records[0], 1)} if records and records[0].get("variables") else set()
    copies = record["wasm"].get("procedure") and any(
        f["table"].get("append") and f["table"]["fields"] and f["table"]["stride"] == 8
        for r in records for f in r["observed"] if "table" in f)
    # An empty alias list says nothing about string constants. Use the
    # original source evidence to distinguish packed views from powers of two.
    evidence = json.loads((folder / "capture.json").read_bytes())
    nodes = evidence["nodes"]
    loops = evidence["functions"][0].get("idle_loops", 0) if callee is None else 0
    pushes = callee is None and "pushes" in evidence["functions"][0]
    views = any(n["kind"] == 14 for n in nodes)

    def quote(raw):
        byte_result = record["signature"]["results"] in ([6], [7], [8])
        images = None
        if views or flags or record["signature"].get("writer") or "streams" in record["wasm"] or "report" in record["wasm"] or variables or copies:
            images = wasm.Static(flags, set(), views, set() if record["wasm"].get("static_views") else None,
                                 record["wasm"].get("streams"),
                                 longest=wasm.longest_text(evidence, "streams" in record["wasm"] or "report" in record["wasm"]),
                                 variables=variables, copies=bool(copies))
        words = {f["function"] for f in evidence.get("functions", []) if "known" in f and f["params"][-1:] in ([4], [8])}
        last = {e["function_index"] for e in record["wasm"].get("callees", []) if e.get("name") in words}
        changed = wasm.Body.read(Reader(raw), arities.get, [], images, byte_result, loops, pushes, word_last=last,
                                 local_text=callee is None and "local_text" in evidence["functions"][0])
        if any("loops" in fn for fn in evidence["functions"]):
            changed.loop_products()
            if callee is None and record["signature"]["results"] == [4]:
                changed.integer_exit()
        code = changed.declaration(index)
        # A called recursion quotes its own call by the index alone.
        return code if index is None else code.replace(f"n, callee{index}(),", f"n, return{index}(),")

    return body, quote


def reject_wasm(folder, record, cases, goal="Target.execution", callee=None, *, group=None):
    target = record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    selected = target if callee is None else next(c for c in target["callees"] if c["name"] == callee)
    start, end = selected["instruction_offset"], selected["end_offset"]
    body, quote = quoting(folder, record, selected, callee)

    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        path = case / "Target.bend"
        source = path.read_text()
        # The probe requotes only the body itself, so a changed callee needs
        # a whole run of Bend.
        # A writer can have separate execution lemmas for several parts of
        # its body. Quote once and check each edit against its own lemma.
        goals = {}
        if isinstance(cases, dict):
            assert callee is None and goal == "Target.execution" and group is None and cases
            goals = {label: name for name, edits in cases.items() for label, _, _ in edits}
            cases = [edit for edits in cases.values() for edit in edits]
            assert goals and len(goals) == len(cases)
        original = quote(body)
        assert source.count(original) == 1
        changed = []
        for label, old, new in cases:
            before, after = bytes.fromhex(old), bytes.fromhex(new)
            assert len(before) == len(after) and body.count(before) == 1, label
            altered = body.replace(before, after)
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=data[:start] + altered + data[end:], check=True)
            modified = source.replace(original, quote(altered))
            if callee is None:
                changed.append((modified, label))
                continue
            path.write_text(modified)
            run = subprocess.run(["bend", "Verify.bend", "--verdict"], capture_output=True, cwd=case, text=True)
            diagnostic = run.stdout + run.stderr
            if run.returncode == 0 or f"Location: {goal}\n" not in diagnostic:
                raise AssertionError(f"unexpected {label} verdict: {diagnostic[-470:]}")
        if goals:
            group = elaborate_bodies(case, [source, *(text for text, _ in changed)])
            for name in dict.fromkeys(goals.values()):
                execution_probe(folder, case, name, group=group)(
                    [(text, label) for text, label in changed if goals[label] == name])
        elif callee is None:
            execution_probe(folder, case, goal, group=group)(changed)
    print(record["function"], "rejected", len(cases), "type-correct changes during Bend execution")


def changed_steps(folder, receipt, edits, *, allow_abort=False, oracle="step_writers.mjs"):
    """Run each changed body against the same table and return-value oracle."""
    name = receipt["function"]
    runner = Path(__file__).with_name("wasm.mjs")
    target = receipt["wasm"]
    start, end = target["instruction_offset"], target["end_offset"]
    with tempfile.TemporaryDirectory() as work:
        scratch = Path(work)
        # Give the harness just its layout and signature. The proof and
        # its hashes describe the original code only.
        metadata = {k: receipt[k] for k in ("function", "signature", "wasm")}
        (scratch / "receipt.json").write_text(json.dumps({"scratch": True, **metadata}))
        if oracle == "loop_functions.mjs":
            shutil.copyfile(folder / "capture.json", scratch / "capture.json")
        module = scratch / "Module.wasm"
        shutil.copyfile(folder / "Module.wasm", module)
        with module.open("r+b") as data:
            data.seek(start)
            body = data.read(end - start)
            for label, old, new in edits:
                before, after = bytes.fromhex(old), bytes.fromhex(new)
                assert len(before) == len(after) and body.count(before) == 1, label
                offset = start + body.index(before)
                data.seek(offset)
                data.write(after)
                data.flush()
                run = subprocess.run(["node", runner, scratch], text=True, capture_output=True)
                data.seek(offset)
                data.write(before)
                mismatch = (f"[ERR_ASSERTION]: {name}(" in run.stderr
                            or allow_abort and "Error: unexpected import call abort" in run.stderr)
                assert run.returncode == 1 and oracle in run.stderr and mismatch, (label, run.stderr[-500:])
    print("Detected", len(edits), "changes to", name, "in Wasm")
