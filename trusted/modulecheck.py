"""Bind a set of independently checked functions to one Goose module.

Complete module receipts cover every implemented top-level function of
the entry module. Tree receipts cover selected functions across checked
modules and enumerate every gap. Both include private overloads.
"""

from collections import Counter
import json
from pathlib import Path

from .capture import Selector, behind_rows, called_functions, chain, row
from .contracts import parse_contracts
from .kernel import digest
from .known import compare_known
from .layout import checked_indices, layout
from .linkage import check as check_calls
from .wasm import decode


FORMAT = "gooxedo-module-1"
TREE_FORMAT = "gooxedo-coverage-1"
COMPILER_REPORT = "gooxedo-compiler-check-1"
LEGACY_HOSTED_PAGES = 1024
SELFHOST_PAGES = 32768
REGIONS = Path(__file__).resolve().parents[1] / "examples/selfhost.regions"
REGIONS_SHA256 = "20b8792dd648f49d96b30ae6c7963f8d4b98f639a04b78ba2bf679950ab3073d"


def hosted_flags(pages):
    """Reconstruct the only supported hosted builds from local inputs."""
    if pages is None:
        return []
    if type(pages) is not int or pages not in (LEGACY_HOSTED_PAGES, SELFHOST_PAGES):
        raise ValueError("unexpected hosted memory limit")
    flags = ["--wasm-max-pages", str(pages)]
    if pages == SELFHOST_PAGES:
        same(digest(REGIONS.read_bytes()), REGIONS_SHA256, "selfhost region profile")
        flags.extend(["--wasm-region-profile", str(REGIONS)])
    return flags


def hosted_pages(flags):
    if "--wasm-region-profile" in flags:
        return SELFHOST_PAGES
    return LEGACY_HOSTED_PAGES if "--wasm-max-pages" in flags else None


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


def inventory(folder, wasm, tree=None, complete=True, each=map):
    """Reconstruct coverage from the archived IR and actual member files.

    Also reproduce each capture projection and Wasm symbol lookup. This
    is possible in kernel-only replay without the original source tree.
    Each member is checked by itself. `each` can do that in other processes.
    """
    raw = (folder / "Checked.json").read_bytes()
    ir = json.loads(raw)
    lookup = Selector(ir)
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
        wasm_digest = digest(data)
        result.update(wasm_sha256=wasm_digest, stats_sha256=digest(stats))
        binary = layout(data)
        bindings = checked_indices(ir, binary, json.loads(stats))
    shared = {}
    local = {"Verify.bend", "Safety.bend", "Capture.bend", "Model.bend", "Target.bend", "Requires.bend",
             "LAWS.bend", "PROOF.bend", "BINDINGS.bend", "BACKEND.bend", "CALLS.bend", "WriterTrace.bend",
             "MachineTrace.bend", "LoopAgreement.bend"}

    def inspect(root):
        """Check one member. Return its entry and the values that all members share."""
        name, line, index = members[root]
        module = Path(ir["sources"][index])
        path = member(folder, root)
        content = path.read_bytes()
        receipt = json.loads(content)
        same(receipt["source"], str(source), "source")
        same(receipt["function"], name, "function name")
        same(receipt["ir_sha256"], ir_digest, "checked IR")
        same(receipt.get("module"), str(module) if index else None, "source module")
        same("wasm" in receipt, wasm, "proof mode")
        common = {}
        for field in ("goosew", "flags", "sources_sha256", "extractor_sha256", "bend", "bendtt"):
            common[field] = receipt[field]
        libraries = {filename: sha for filename, sha in receipt["artifacts_sha256"].items()
                     if filename.endswith(".bend") and filename not in local}
        saved = json.loads((path.parent / "capture.json").read_bytes())
        called, order = known_calls(saved), known_order(saved)
        names = sorted((name for _, name in order), key=lambda n: n.lstrip("+"))
        same(receipt.get("known", []), names, "list of called functions")
        unique_names(ir, {text for text, _ in called.values()})
        projected = lookup.read(name, receipt.get("params"), index, "general" in receipt,
                                {key: name.startswith("+") for key, name in order})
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
        if "partial" in receipt:
            entry["partial"] = True
        if called:
            entry["known"] = sorted(called)
        reporters = unproved_calls(projected.evidence)
        same(receipt.get("assumes"), reporters, "unproved call")
        if reporters:
            entry["assumes"] = reporters
        if tree is not None:
            entry["module"] = str(module)
        if wasm:
            same(receipt["artifacts_sha256"]["Module.wasm"], wasm_digest, "compiled module")
            target = receipt["wasm"]
            optimization = target["optimization"]
            common["optimization"] = optimization
            flags = ["--library", f"-O{optimization}"]
            pages = hosted_pages(receipt["flags"])
            if pages is not None:
                flags += hosted_flags(pages)
                same(receipt["flags"], [*flags, "--check", "--dump-ir"], "hosted input flags")
                same(binary.page_limits()["maximum"], pages, "hosted memory limit")
            projected_target = decode(ir, projected, module, bindings, binary).metadata
            # Older receipts bound each call to a single natural
            # below 256. The kernel audit still checks that original
            # statement. The physical indices and bytes must agree.
            if ("index_encoding" not in target and projected_target.get("index_encoding") == "uleb2"
                    and all(index < 256 for index, _ in projected_target["calls"])):
                projected_target.pop("index_encoding")
            same(target, {**projected_target, "optimization": optimization, "flags": flags}, "Wasm body")
            entry["function_index"] = target["function_index"]
        return entry, common, libraries

    checked = each(inspect, [root for root in members if tree is None or root in selected])
    for root, (name, line, index) in members.items():
        if tree is not None and root not in selected:
            result["unproved"].append({"root": root, "function": name,
                                       "module": str(Path(ir["sources"][index])), "line": line})
            continue
        entry, common, libraries = next(checked)
        for field, value in common.items():
            same(value, result.setdefault(field, value), "optimization level" if field == "optimization" else field)
        for filename, sha in libraries.items():
            same(sha, shared.setdefault(filename, sha), "shared proof library " + filename)
        result["functions"].append(entry)
    if wasm:
        # The receipts bind single bodies to indices. The calls between
        # all bodies show that no two functions traded places.
        check_calls(ir, binary, bindings, result["optimization"])
    return result


def known_calls(capture):
    """The callees of a captured function with their own proof: their names, and whether it uses the general rule."""
    names = {f["root"]: f["function"] for f in capture["functions"] if "known" in f}
    return {root: (names[root], general) for root, general, _ in capture.get("known", [])}


def unique_names(ir, names):
    """A condition names the function whose answer it means, and says nothing about its module or types."""
    for name in names:
        same(sum(n["kind"] == 3 and n["right"] >= 0 and ir["tokens"][n["token"]]["text"] == name for n in ir["nodes"]), 1,
             f"number of functions named {name}")


def member_proof(folder, item):
    """Read the receipt and the captured source of one member, as the inventory pins them."""
    path = member(folder, item["root"])
    raw = path.read_bytes()
    same(digest(raw), item["receipt_sha256"], "call receipt")
    receipt = json.loads(raw)
    if receipt["format"] != 8:
        raise ValueError("call checks require format 8 members")
    raw = (path.parent / "capture.json").read_bytes()
    same(digest(raw), receipt["artifacts_sha256"]["capture.json"], "call tree")
    return path, receipt, json.loads(raw)


def known_obligations(folder, archive):
    """Compare only the calls that use a function's own proof, also those of partial proofs.

    A full proof shows for all inputs that the code gives every answer of its
    source, and a partial proof shows it wherever that source has an answer.
    A partial proof of a caller only speaks about inputs for which every call
    in its source has one, so it needs no more than that. Nothing is said
    here about entry conditions.
    """
    proofs = {item["root"]: member_proof(folder, item)[1:] for item in archive["functions"]}
    return [f"Compared {match_known(proofs)} calls with the called function's own proof. Entry conditions of calls were not checked."]


def known_order(capture):
    """These callees and those that their own proofs use in turn, with the names that a request has for them."""
    nodes, tokens = {n["id"]: n for n in capture["nodes"]}, {t["id"]: t["text"] for t in capture["tokens"]}
    order = capture.get("order", [[root, general] for root, general, _ in capture.get("known", [])])
    if any(root not in nodes or nodes[root]["token"] not in tokens for root, _ in order):
        raise ValueError("the list of called functions names one that the capture does not have")
    return [(root, ("+" if general else "") + tokens[nodes[root]["token"]]) for root, general in order]


def match_known(proofs):
    """Compare every callee whose own proof a caller uses with exactly that proof.

    The caller's theorem holds for every list of answers. Only with this
    comparison can the answers of the callee's own theorem take their place.
    """
    edges, checked = {}, 0
    for root, (receipt, capture) in proofs.items():
        edges[root] = {f["root"] for f in capture["functions"][1:]}
        called = known_calls(capture)
        for key, (name, general) in called.items():
            label = f"{receipt['function']} (root {root}) -> {name} (root {key})"
            if key not in proofs:
                raise ValueError(f"{label} has no member proof")
            theirs, own = proofs[key]
            # A partial caller only speaks about inputs for which the source gives an answer. Its callees' sources
            # then gave theirs, and that is all that a partial proof needs. A full caller needs the answers to exist.
            if theirs.keys() & {"partial", "assumes"} and not ("partial" in receipt and "partial" in theirs):
                raise ValueError(f"{label} uses an incomplete proof")
            if not set(theirs.get("assumes", ())) <= set(receipt.get("assumes", ())):
                raise ValueError(f"{label} hides an error report at which the called function's proof ends")
            same("general" in theirs, general, f"the reading of {label}")
            same("wasm" in theirs, "wasm" in receipt, f"the proof mode of {label}")
            entry = next(f for f in capture["functions"] if f["root"] == key)
            if "partial" in receipt and "Requires_" in theirs["checks"].get("execution", ""):
                # Such a caller doesn't prove the entry condition of the call.
                raise ValueError(f"{label} needs a statement about the code for all inputs")
            if "wasm" in receipt:
                index = theirs["wasm"]["function_index"]
                bound = [c for c in receipt["wasm"]["callees"] if c["function_index"] == index]
                same(len(bound), 1, f"the compiled call of {label}")
                same("known" in bound[0], True, f"the compiled call of {label}")
                compare_known(capture, entry, own, theirs["wasm"], bound[0]["known"])
            checked += 1
    # No proof may rest on itself.
    for root, (_, capture) in proofs.items():
        for key in known_calls(capture):
            seen, pending = set(), [key]
            while pending:
                at = pending.pop()
                if at == root:
                    raise ValueError(f"the proof of root {root} rests on itself")
                if at not in seen:
                    seen.add(at)
                    pending += edges.get(at, ())
    return checked


def unproved_calls(capture):
    """The functions at whose calls a proof of this captured source ends."""
    if "stops" in capture:
        return capture["stops"]
    if "report" not in capture["functions"][0]:
        return None
    node = next(n for n in capture["nodes"] if n["id"] == capture["functions"][0]["report"])
    return [next(t["text"] for t in capture["tokens"] if t["id"] == node["token"])]


def summarize(archive):
    # A proof that ends at an unproved call does not count, nor does one that
    # leaves open when there is an answer.
    agreed = sum("partial" in entry and "assumes" not in entry for entry in archive["functions"])
    functions = [entry for entry in archive["functions"] if "assumes" not in entry and "partial" not in entry]
    partial = len(archive["functions"]) - len(functions)
    # Nor does a proof that uses the answers of a function without a full proof here.
    full, loose = {entry["root"] for entry in functions}, 0
    while missing := [entry for entry in functions if not full.issuperset(entry.get("known", ()))]:
        loose += len(missing)
        functions = [entry for entry in functions if entry not in missing]
        full = {entry["root"] for entry in functions}
    # A proof that leaves open when there is an answer can also use another one like it.
    enough = [entry for entry in archive["functions"] if "partial" in entry and "assumes" not in entry]
    while missing := [entry for entry in enough if not (full | {e["root"] for e in enough}).issuperset(entry.get("known", ()))]:
        enough = [entry for entry in enough if entry not in missing]
    waiting = agreed - len(enough)
    count = len(functions)
    conditional = sum(entry["requires"] is not None for entry in functions)
    target = f" and Wasm32 -O{archive['optimization']}" if archive["wasm"] else ""
    scope = archive.get("tree", Path(archive["source"]).name)
    total = count + partial + loose + len(archive.get("unproved", []))
    print(f"Checked {count}/{total} implemented top-level functions in {scope}{target}")
    print(f"{count - conditional} without and {conditional} with entry preconditions")
    if partial > agreed:
        print(f"{partial - agreed} more only for inputs that reach no unproved call, not counted")
    if loose + waiting:
        print(f"{loose + waiting} more use the answers of a function without a full proof here, not counted")
    if any("known" in entry for entry in archive["functions"]):
        print("Some use a called function's own proof. Only --check-calls, --check-group or --check-known compares the two.")
    if agreed - waiting:
        print(f"{agreed - waiting} more without a statement of when there is an answer, not counted")


def call_obligations(folder, archive, *, group=False):
    """Match the audited, transitive call rules to independently checked entries.

    The common Checked.json binds the declaration IDs across all members.
    Require all conditional descendants because Safety.calls instruments the
    whole tree, including nested calls. Never infer implications between rules.
    """
    missing = len(archive.get("unproved", []))
    if missing and not group:
        raise ValueError("call checks require complete coverage")
    transfer = archive if group and archive["wasm"] else None
    result = group_obligations(folder, archive["functions"], transfer=transfer)
    if group:
        count = len(archive["functions"])
        result.insert(0, f"Call checks covered {count} of {count + missing} declarations in scope "
                         f"({missing} unproved).")
    return result


def group_obligations(folder, functions, *, transfer=None):
    """Require a member proof for every captured descendant of this group.

    The caller selects members from the reconstructed module inventory.
    No claim is made about outside callers or their entry conditions.
    """
    summary, remaining = _match_calls(folder, functions, transfer, transfer_only=True)
    specialized = summary["specialized_pairs"]
    transferred = "call to its proved origin" if specialized == 1 else "calls to their proved origins"
    return [f"Matched {summary['conditional']} conditional caller-callee pairs including nested calls.",
            *([f"Matched {specialized} generated {transferred}."] if specialized else []),
            *([f"{summary['other_table']} calls pass another table than the callee's own proof covers. "
               "Only the proofs of the callers cover them."] if summary["other_table"] else []),
            *([f"{summary['row_query']} calls are of queries that return a row, or inside them. "
               "Only the proofs of the callers cover them."] if summary["row_query"] else []),
            *([f"{summary['own_proof']} callers use their callee's own proof instead of its body."] if summary["own_proof"] else []),
            f"Matched {summary['returns']} scalar return summaries against independent member proofs.",
            f"Matched {summary['effects']} cursor effect summaries against independent member proofs.",
            "Entry requirements for calls from outside the checked trees", *(remaining or ["None"])]


def compiler_obligations(folder, archive, *, build=False):
    """Check all captured calls in a reconstructed, possibly partial compiler inventory.

    Only the compiler plan can prove a generic instance separately.
    Complete module checks still require every member.
    """
    summary, _ = _match_calls(folder, archive["functions"], archive, build=build)
    return summary


def _specializations(folder, archive, members, missing, *, build, transfer_only):
    from .specializations import check_variant, compare_variant

    def read(name, key):
        data = (folder / name).read_bytes()
        same(digest(data), archive[key], name)
        return data

    ir = json.loads(read("Checked.json", "ir_sha256"))
    binary = layout(read("Module.wasm", "wasm_sha256"))
    bindings = checked_indices(ir, binary, json.loads(read("Stats.json", "stats_sha256")))
    proved = {}
    for root in sorted(missing):
        try:
            if transfer_only:
                # Partial groups may only reuse a proof in this archive.
                # Leave unrelated missing declarations to the ordinary
                # call-site diagnostic, including unproved generic leaves.
                if ir["nodes"][root]["origin"] in members:
                    origin = compare_variant(ir, binary, bindings, archive, members, folder, root)
                    proved[root] = {"root": root, "origin": origin}
            else:
                proved[root] = check_variant(ir, binary, bindings, archive, members, folder, root, build=build)
        except ValueError as exc:
            raise ValueError(f"root {root} has no member proof or matching specialization: {exc}") from exc
    return proved


def another_table(call, member):
    """Whether a call passes another table of its record than the callee's own proof is about.

    That proof says nothing about the call. The proof of the caller runs the
    callee's body on the table that it passes.
    """
    return None not in (call.get("same"), member.get("same")) and call["same"] != member["same"]


def _match_calls(folder, functions, compiler=None, *, build=False, transfer_only=False):
    entries = {}
    returns = {}
    callers = {}
    within = {}
    declared = {}
    exported = set()
    errors = []
    proofs = {}
    for item in functions:
        root = item["root"]
        path, receipt, capture = member_proof(folder, item)
        if next(n for n in capture["nodes"] if n["id"] == root)["flags"] & 4:
            exported.add(root)
        declared[root] = capture["functions"][0]
        proofs[root] = receipt, capture
        rules = {}
        summaries = {}
        entries[root] = None
        if "returns" in receipt:
            if "returns" not in receipt["checks"]:
                raise ValueError("missing LAWS.returns proof")
            returns[root] = json.dumps(receipt["returns"], sort_keys=True)
        if "contracts" in receipt:
            # Resolve names and overloads in the caller's own binding context.
            # Use canonical JSON to distinguish Boolean and integer literals.
            raw = (path.parent / "contracts.json").read_bytes()
            same(digest(raw), receipt["artifacts_sha256"]["contracts.json"], "call conditions")
            conditions = parse_contracts(raw, capture)
            entry = conditions.scope["entry"]
            if entry:
                entries[root] = json.dumps(entry["requires"], sort_keys=True)
                if "returns" in entry:
                    if "effect" not in receipt["checks"]:
                        raise ValueError("missing Safety.effect proof")
                    returns[root] = json.dumps(entry["returns"], sort_keys=True)
            for rule in conditions.scope["calls"]:
                rules[rule["index"]] = json.dumps(rule["requires"], sort_keys=True)
                if "returns" in rule:
                    summaries[rule["index"]] = json.dumps(rule["returns"], sort_keys=True)
            if summaries and "summaries" not in receipt["checks"]:
                raise ValueError("missing Safety.summaries proof")
            if rules and "calls" not in receipt["checks"]:
                raise ValueError("missing Safety.calls proof")
        within[root] = behind_rows(capture)
        callers[root] = (item["function"], called_functions(capture["functions"]), rules, summaries)
        if "report" in capture["functions"][0]:
            errors.append(f"{item['function']} (root {root}) ends at an unproved call of {', '.join(receipt['assumes'])}")
        if "partial" in receipt:
            errors.append(f"{item['function']} (root {root}) has no statement of when there is an answer")
    if errors:
        raise ValueError("unresolved call obligations\n" + "\n".join(errors))
    known = match_known(proofs)

    variants = {}
    if compiler is not None:
        missing = {fn["root"] for root, (_, callees, _, _) in callers.items() for fn in callees
                   if fn["root"] not in within[root]} - entries.keys()
        if missing:
            variants = _specializations(folder, compiler, {f["root"]: f for f in functions}, missing,
                                        build=build, transfer_only=transfer_only)
            for root, variant in variants.items():
                if "proof_sha256" in variant:
                    entries[root] = None  # The concrete leaf was proved for all arguments.
    checked = unconditional = specialized = 0
    remaining = []
    reused = effects = apart = inside = 0
    for root, (caller, functions, rules, summaries) in callers.items():
        if entries[root] is not None:
            role = "export" if root in exported else "internal"
            remaining.append(f"{role} {caller} (root {root}) requires {entries[root]}")
        for fn in functions:
            key = fn["root"]
            label = f"{caller} (root {root}) -> {fn['function']} (root {key})"
            if key in within[root]:
                inside += 1
                if fn["index"] in rules or fn["index"] in summaries:
                    errors.append(f"{label} has a rule, but only the caller's proof covers it")
                continue
            if key in variants:
                specialized += 1
                if "proof_sha256" not in variants[key]:
                    key = variants[key]["origin"]
            if key not in entries:
                errors.append(f"{label} has no member proof")
            elif fn["root"] not in variants and (fn.get("same") is None) != (declared[key].get("same") is None):
                errors.append(f"{label} is about a table of the record on one side only")
            elif fn["root"] not in variants and another_table(fn, declared[key]):
                apart += 1
                if fn["index"] in summaries:
                    errors.append(f"{label} has a return summary for another table")
                continue
            elif entries[key] is not None:
                if fn["index"] not in rules:
                    errors.append(f"{label} has no call condition")
                elif rules[fn["index"]] != entries[key]:
                    errors.append(f"{label} has a different call condition")
                else:
                    checked += 1
            else:
                unconditional += 1
            if fn["index"] in summaries:
                if key not in returns:
                    errors.append(f"{label} has no proved return summary")
                elif summaries[fn["index"]] != returns[key]:
                    errors.append(f"{label} has a different return summary")
                else:
                    if fn.get("reference"):
                        effects += 1
                    else:
                        reused += 1
    if errors:
        raise ValueError("unresolved call obligations\n" + "\n".join(errors))
    return {"pairs": checked + unconditional + apart + inside, "other_table": apart, "row_query": inside, "own_proof": known,
            "conditional": checked, "unconditional": unconditional,
            "returns": reused, "effects": effects, "specialized_pairs": specialized,
            "specializations": list(variants.values())}, remaining
