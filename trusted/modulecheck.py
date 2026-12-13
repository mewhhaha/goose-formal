"""Bind a set of independently checked functions to one Goose module.

Complete module receipts cover every implemented top-level function of
the entry module. Tree receipts cover selected functions across checked
modules and enumerate every gap. Both include private overloads.
"""

from collections import Counter
import json
from pathlib import Path

from .capture import capture, chain, row
from .kernel import digest
from .layout import layout
from .wasm import decode


FORMAT = "gooxedo-module-1"
TREE_FORMAT = "gooxedo-coverage-1"


def declarations(ir, tree=None):
    """Derive membership from module roots in the checked IR.

    During offline replay these paths belong to the original build.
    Do not enumerate files or follow links on the replaying machine.
    """
    nodes, tokens = ir["nodes"], ir["tokens"]
    root = row(nodes, 0)
    if root["kind"] != 0 or row(tokens, root["token"])["source"] != 0:
        raise ValueError("invalid entry module")
    paths = [Path(p) for p in ir["sources"]]
    if tree is None:
        selected = {0}
    else:
        directory = Path(tree)
        if any(not p.is_absolute() or ".." in p.parts for p in [directory, *paths]):
            raise ValueError("expected absolute normalized source and coverage paths")
        selected = {i for i, p in enumerate(paths) if p.is_relative_to(directory)}
    found = {}
    seen = set()
    for module in (n for n in nodes if n["kind"] == 0):
        index = row(tokens, module["token"])["source"]
        if index not in selected:
            continue
        if index in seen:
            raise ValueError("duplicate module in checked IR")
        seen.add(index)
        for fn in chain(nodes, module["first"]):
            if fn["kind"] == 3 and fn["right"] >= 0:
                t = row(tokens, fn["token"])
                if t["source"] == index:
                    found[fn["id"]] = (t["text"], t["line"], index)
    if not found:
        raise ValueError("no implemented top-level functions in the requested scope")
    return found


def require_selection(ir, selected, tree=None, complete=True):
    declared = declarations(ir, tree)
    counts = Counter(selected)
    missing = [f"{name} at line {line}" for i, (name, line, _) in declared.items()
               if complete and not counts[i]]
    repeated = [i for i in counts if counts[i] != 1]
    extra = counts.keys() - declared.keys()
    issues = []
    if missing:
        issues.append(f"{len(missing)} missing (" + ", ".join(missing) + ")")
    if repeated:
        issues.append(f"duplicate declarations {sorted(repeated)}")
    if extra:
        issues.append(f"outside proof scope {sorted(extra)}")
    if issues:
        raise ValueError("incomplete proof plan, " + ", ".join(issues))


def member(folder, root):
    return folder / f"function-{root}" / "receipt.json"


def same(actual, expected, what):
    if actual != expected:
        raise ValueError("module receipt mismatch for " + what)


def inventory(folder, wasm, tree=None, complete=True):
    """Reconstruct coverage from the archived IR and actual member files.

    Also reproduce each capture projection and Wasm symbol lookup. This
    is possible in kernel-only replay without the original source tree.
    """
    raw = (folder / "Checked.json").read_bytes()
    ir = json.loads(raw)
    ir_digest = digest(raw)
    source = Path(ir["sources"][0])
    result = {"format": FORMAT, "source": str(source), "ir_sha256": ir_digest,
              "wasm": wasm, "functions": []}
    members = declarations(ir, tree)
    if tree is not None:
        selected = {i for i in members if member(folder, i).is_file()}
        if not selected or (complete and len(selected) != len(members)):
            raise ValueError("missing coverage receipts")
        result.update(format=TREE_FORMAT, tree=str(tree), complete=complete, unproved=[])
    if wasm:
        data = (folder / "Module.wasm").read_bytes()
        stats = (folder / "Stats.json").read_bytes()
        result.update(wasm_sha256=digest(data), stats_sha256=digest(stats))
        binary = layout(data)
        stats = json.loads(stats)
    shared = {}
    local = {"Verify.bend", "Safety.bend", "Capture.bend", "Model.bend", "Target.bend", "Requires.bend",
             "LAWS.bend", "PROOF.bend", "BACKEND.bend", "CALLS.bend"}
    for root, (name, line, index) in members.items():
        module = Path(ir["sources"][index])
        if tree is not None and root not in selected:
            result["unproved"].append({"root": root, "function": name,
                                       "module": str(module), "line": line})
            continue
        path = member(folder, root)
        content = path.read_bytes()
        receipt = json.loads(content)
        same(receipt["source"], str(source), "source")
        same(receipt["function"], name, "function name")
        same(receipt["ir_sha256"], ir_digest, "checked IR")
        same(receipt.get("module"), str(module) if index else None, "source module")
        same("wasm" in receipt, wasm, "proof mode")
        for field in ("goosew", "flags", "sources_sha256", "extractor_sha256", "bend", "bendtt"):
            same(receipt[field], result.setdefault(field, receipt[field]), field)
        for filename, sha in receipt["artifacts_sha256"].items():
            if filename.endswith(".bend") and filename not in local:
                same(sha, shared.setdefault(filename, sha), "shared proof library " + filename)
        projected = capture(ir, name, receipt.get("params"), index)
        same(projected.evidence["root"], root, "overload")
        if receipt["format"] >= 7:
            same(list(receipt["sources_sha256"]), ir["sources"], "source file order")
        if receipt["format"] >= 6:
            same((path.parent / "CheckedRows.json").read_text(), projected.rows_json(),
                 "checked rows from full IR")
        same(json.loads((path.parent / "capture.json").read_text()),
             json.loads(json.dumps(projected.evidence)), "captured nodes")
        same((path.parent / "Capture.bend").read_bytes(),
             projected.modules()["Capture.bend"].encode(), "Bend input tree")
        entry = {"root": root, "function": name, "line": line, "params": receipt.get("params"),
                 "claims": list(receipt["claims"]), "requires": receipt.get("contracts", {}).get("entry"),
                 "receipt_sha256": digest(content)}
        if "returns" in receipt:
            entry["returns"] = receipt["returns"]
        if tree is not None:
            entry["module"] = str(module)
        if wasm:
            same(receipt["artifacts_sha256"]["Module.wasm"], result["wasm_sha256"], "compiled module")
            target = receipt["wasm"]
            optimization = target["optimization"]
            same(optimization, result.setdefault("optimization", optimization), "optimization level")
            flags = ["--library", f"-O{optimization}"]
            projected_target = decode(ir, projected, module, stats, binary).metadata
            # Older receipts bound each call to a single natural
            # below 256. The kernel audit still checks that original
            # statement. The physical indices and bytes must agree.
            if ("index_encoding" not in target and projected_target.get("index_encoding") == "uleb2"
                    and all(index < 256 for index, _ in projected_target["calls"])):
                projected_target.pop("index_encoding")
            same(target, {**projected_target, "optimization": optimization, "flags": flags}, "Wasm body")
            entry["function_index"] = target["function_index"]
        result["functions"].append(entry)
    return result


def summarize(archive):
    functions = archive["functions"]
    count = len(functions)
    conditional = sum(entry["requires"] is not None for entry in functions)
    target = f" and Wasm32 -O{archive['optimization']}" if archive["wasm"] else ""
    scope = archive.get("tree", Path(archive["source"]).name)
    total = count + len(archive.get("unproved", []))
    print(f"Checked {count}/{total} implemented top-level functions in {scope}{target}")
    print(f"{count - conditional} without and {conditional} with entry preconditions")
