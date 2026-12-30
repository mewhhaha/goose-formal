"""Check the conditions on calls between planned functions without proving them.

The assembled compiler check rejects a caller that doesn't state its
callee's entry condition, but only after every proof has run. This reads the
checked IR alone and applies the same comparison. It gives no proof credit.
Each function's own proof still has to establish Safety.calls for its rules.

    python3 tools/check_calls.py [function ...]
"""

import argparse
import json
import os
from pathlib import Path
import runpy
import sys
from types import SimpleNamespace

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import modulecheck
from trusted.capture import Selector, behind_rows, called_functions, capture_root
from trusted.contracts import parse_contracts, unique_keys
from trusted.specializations import byte_predicate, byte_writer, receiver_predicate


def canonical(value):
    # Distinguish Boolean and integer literals like the module check does.
    return json.dumps(value, sort_keys=True)


def shown(path):
    return os.path.relpath(path, ROOT) if path else "no conditions file"


def member(request, evidence):
    """The parts of one receipt that the module check compares across members."""
    entry, rules, summaries = None, {}, {}
    returns = canonical(request.returns) if request.returns is not None else None
    if request.contracts:
        scope = parse_contracts(request.contracts.read_bytes(), evidence).scope
        if scope["entry"]:
            entry = canonical(scope["entry"]["requires"])
            if "returns" in scope["entry"]:
                returns = canonical(scope["entry"]["returns"])
        for rule in scope["calls"]:
            rules[rule["index"]] = canonical(rule["requires"])
            if "returns" in rule:
                summaries[rule["index"]] = canonical(rule["returns"])
    covered = behind_rows(evidence)
    calls = [dict(index=fn["index"], root=fn["root"], function=fn["function"], same=fn.get("same"))
             for fn in called_functions(evidence["functions"]) if fn["root"] not in covered]
    return dict(function=request.function, contracts=request.contracts, entry=entry, returns=returns,
                same=evidence["functions"][0].get("same"),
                rules=rules, summaries=summaries, calls=calls)


def problems(members, origins, only=()):
    """Compare every captured call, nested ones included, with its callee's entry."""
    errors, unplanned = [], set()
    for root, caller in members.items():
        if only and caller["function"] not in only:
            continue
        for call in caller["calls"]:
            key, index = call["root"], call["index"]
            # A generated instance follows the member it was generated from.
            if key not in members:
                key = origins.get(key)
            if key not in members:
                unplanned.add(call["function"])
                continue
            callee = members[key]
            if modulecheck.another_table(call, callee):
                continue
            rule, summary = caller["rules"].get(index), caller["summaries"].get(index)
            label = f"{caller['function']} -> {call['function']}"
            where = f"\n    callee: {shown(callee['contracts'])}\n    caller: {shown(caller['contracts'])}"
            if callee["entry"] is not None and rule is None:
                errors.append(f"{label} has no call condition. Add a rule for {call['function']} with "
                              f"\"requires\": {callee['entry']} and prove Safety.calls.{where}")
            elif callee["entry"] is not None and rule != callee["entry"]:
                errors.append(f"{label} has a different call condition.\n    expected {callee['entry']}"
                              f"\n    found    {rule}{where}")
            if summary is not None and callee["returns"] is None:
                errors.append(f"{label} has no proved return summary.{where}")
            elif summary is not None and summary != callee["returns"]:
                errors.append(f"{label} has a different return summary.\n    expected {callee['returns']}"
                              f"\n    found    {summary}{where}")
    return errors, unplanned


def instances(ir, members, origins):
    """Name every callee without a proof, and every called instance that the module check can't take from its origin.

    For transferred leaves, problems() checks the caller's condition against
    the origin. Archive replay checks the generated body and exact guard.
    """
    errors = []
    called = {call["root"]: call["function"] for m in members.values() for call in m["calls"]}
    for root, name in sorted(called.items()):
        if root in members:
            continue
        if root not in origins:
            callers = [m["function"] for m in members.values() if any(call["root"] == root for call in m["calls"])]
            errors.append(f"{', '.join(callers)} call {name} (root {root}), which has no plan entry")
            continue
        try:
            variant = capture_root(ir, root, specialization=True)
            functions = variant.evidence["functions"]
            template = origins[root] not in members and functions[0].get("type_args") == [["T", 5]]
            source = members.get(origins[root])
            leaf = source is not None and (
                (source["entry"] is None and (byte_predicate(variant) or byte_writer(variant)))
                or (source["entry"] is not None and source["returns"] is None and receiver_predicate(variant)))
            if len(functions) == 1 and (name == "min" and template or leaf):
                continue
            why = "expected a byte leaf, a read-only record predicate or a signed minimum"
        except ValueError as error:
            why = str(error)
        callers = [m["function"] for m in members.values() if any(call["root"] == root for call in m["calls"])]
        errors.append(f"{', '.join(callers)} call an instance of {name} (root {root}) that has no proof: {why}")
    return errors


def dependencies(members, origins):
    """Use the same nested calls and instance origins as the condition check."""
    graph = {}
    for caller in members.values():
        targets = set()
        for call in caller["calls"]:
            root = call["root"]
            if root not in members:
                root = origins.get(root)
            if root in members:
                targets.add(members[root]["function"])
        graph[caller["function"]] = sorted(targets)
    return graph


def main(args):
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("function", nargs="*", help="only report calls made by these functions")
    parser.add_argument("--dependencies", type=Path, help="write the checked caller to callee map for CI")
    parser.add_argument("--plan", type=Path, default=ROOT / "examples/compiler.json")
    parser.add_argument("--selfhost", type=Path,
                        default=Path(os.environ.get("SELFHOST", ROOT.parent / "goose-to-wasm/selfhost")))
    options = parser.parse_args(args)
    cli = SimpleNamespace(**runpy.run_path(str(ROOT / "gooxedo")))
    source = (options.selfhost / "main.goose").resolve()
    requests = cli.read_plan(options.plan, source)
    unknown = set(options.function) - {r.function for r in requests}
    if unknown:
        parser.error(f"not in {options.plan}: {', '.join(sorted(unknown))}")
    goosew, _ = cli.compiler()
    _, _, ir = cli.checked_ir(goosew, source, 2, hosted_pages=modulecheck.SELFHOST_PAGES)
    ir = json.loads(ir)
    lookup = Selector(ir)
    paths = [Path(name).resolve() for name in ir["sources"]]
    members, errors = {}, []
    for request in requests:
        try:
            module = paths.index((request.module or source).resolve())
            captured = lookup.read(request.function, request.params, module, request.general,
                                   cli.known_roots(ir, request.known))
            # Use the representation that the receipt stores.
            evidence = json.loads(json.dumps(captured.evidence), object_pairs_hook=unique_keys)
            members[evidence["root"]] = member(request, evidence)
        except (ValueError, OSError) as error:
            errors.append(f"{request.function}: {error}")
    origins = {n["id"]: n["origin"] for n in ir["nodes"] if n["kind"] == 3 and n.get("origin", -1) >= 0}
    found, unplanned = problems(members, origins, options.function)
    errors.extend(found)
    if not options.function:
        errors.extend(instances(ir, members, origins))
    if errors:
        print(f"{len(errors)} problems with calls between planned functions\n" + "\n".join(errors), file=sys.stderr)
        return 1
    print(f"Checked {sum(len(m['calls']) for m in members.values())} calls made by {len(members)} planned functions.")
    if unplanned:
        print(f"Not checked here: {len(unplanned)} callees without a plan entry ({', '.join(sorted(unplanned)[:20])})")
    if options.dependencies:
        if options.function:
            raise ValueError("the dependency map needs the complete plan")
        options.dependencies.write_text(json.dumps(dependencies(members, origins)))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
