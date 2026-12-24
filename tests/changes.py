"""Mutate checked inputs and independently re-encode type-correct changes to Wasm bodies."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from tools import extractor
from trusted import bend as elaborator, capture, kernel, reference, wasm
from trusted.layout import Reader


def shaped_model(ir, name, root):
    """Run the extractor on its known shapes alone, without the general rule for loops."""
    return subprocess.run([*extractor.command(len(ir)), name, str(root)], input=ir, capture_output=True)


def checked_rows(folder):
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {k: {n["id"]: n for n in rows[k]} for k in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    evidence = json.loads((folder / "capture.json").read_bytes())
    root = evidence["root"]
    original = capture.capture_root(ir, root, general=evidence.get("general", False))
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


def reject_ir(ir, root, changes):
    for node, key, wrong in changes:
        prior = node[key]
        assert prior != wrong
        node[key] = wrong
        try:
            capture.capture_root(ir, root)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted changed source at {node['id']}.{key}")
        node[key] = prior
    print("Rejected", len(changes), "changes to checked IR")


def execution_probe(folder, case, goal):
    """Check a linked execution theorem or one of its lemmas with a new body.

    Bend's front end can spend minutes printing the normal form of an
    incorrect symbolic result. Retain the checked theorem and every
    dependency. Replace only the code and its exact byte encoding, then
    ask the same kernel that checked the receipt for the failing goal.
    """
    proof = reference.declarations((folder / "Proof.bendtt").read_text())
    module, _, name = goal.rpartition(".")
    target = (module or "BACKEND") + "_3a_" + name.replace("_", "__")
    encoding = "Target_3a_encoding"
    code = "Target_3a_code"
    pending = [target, encoding]
    seen = set(pending)
    for name in pending:
        for dep in reference.TOKEN.findall(proof[name]):
            if dep in proof and dep not in seen:
                pending.append(dep)
                seen.add(dep)
    assert code in seen
    # Long quotes keep code() fixed and split its body across helpers.
    # Re-encode every piece of the root, retaining the original callees.
    pieces = {code} | {name for name in seen if name.startswith(code + "__")}
    executable = [code]
    for name in executable:
        for dep in reference.TOKEN.findall(proof[name]):
            if dep in pieces and dep not in executable:
                executable.append(dep)
    terms = {name: text for name, text in proof.items() if name in seen}
    (case / "Check.bend").write_text(
        "import Base\nimport ./Target.bend as T\nimport ./Wasm.bend as W\n\n"
        "def check() -> W.Code:\n  T.code()\n")
    env = os.environ.copy()
    command = elaborator.command("bend", case, env)
    checker = kernel.kernel_path()

    def check(source, label=None):
        # The program and encoding precede linkage. All callee bodies,
        # inputs and interpreter definitions stay fixed in the proof.
        prefix, sep, _ = source.partition("law linkage:")
        assert sep
        (case / "Target.bend").write_text(prefix)
        subprocess.run([*command, "Check.bend", "-o", "Body.bendtt"], cwd=case, env=env,
                       check=True, stdout=subprocess.DEVNULL)
        changed = reference.declarations((case / "Body.bendtt").read_text())
        if label is not None:
            assert changed[encoding] != proof[encoding], label
            assert any(changed[name] != proof[name] for name in executable), label
        for name in pieces | {encoding}:
            if label is None:
                assert changed[name] == proof[name], name
            terms[name] = changed[name]
        path = case / "Probe.bendtt"
        path.write_text("\n\n".join(terms.values()) + "\n")
        verdict = subprocess.run([checker, path], capture_output=True, text=True)
        if label is None:
            assert verdict.returncode == 0 and verdict.stdout.strip() == "ALL PROOFS CHECK", verdict
        elif (verdict.returncode != 1
              or not verdict.stdout.startswith(f"SOME PROOFS FAIL\nIn {target}:\nexpected: ")
              or "\nobserved: " not in verdict.stdout):
            raise AssertionError(f"unexpected {label} verdict: {verdict}")

    check((case / "Target.bend").read_text())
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
        code = wasm.Body.read(Reader(raw), arities.get, [], images, byte_result, loops, pushes).declaration(index)
        # A called recursion quotes its own call by the index alone.
        return code if index is None else code.replace(f"n, callee{index}(),", f"n, return{index}(),")

    return body, quote


def reject_wasm(folder, record, cases, goal="Target.execution", callee=None, *, isolated=False):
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
        assert not isolated or callee is None
        probe = execution_probe(folder, case, goal) if isolated else None
        original = quote(body)
        assert source.count(original) == 1
        for label, old, new in cases:
            before, after = bytes.fromhex(old), bytes.fromhex(new)
            assert len(before) == len(after) and body.count(before) == 1, label
            altered = body.replace(before, after)
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=data[:start] + altered + data[end:], check=True)
            modified = source.replace(original, quote(altered))
            if probe is not None:
                probe(modified, label)
                continue
            path.write_text(modified)
            run = subprocess.run(["bend", "Verify.bend", "--verdict"], capture_output=True, cwd=case, text=True)
            diagnostic = run.stdout + run.stderr
            if run.returncode == 0 or f"Location: {goal}\n" not in diagnostic:
                raise AssertionError(f"unexpected {label} verdict: {diagnostic[-470:]}")
    print(record["function"], "rejected", len(cases), "type-correct changes during Bend execution")
