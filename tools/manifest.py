"""Report projection, proof, replay and direct dependency coverage by declaration."""

import argparse
from collections import Counter, defaultdict
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from tools import workers
from trusted import modulecheck, syntax
from trusted.capture import TABLES, Projection, ReadTable, behind_rows, called_functions, chain, read_root
from trusted.contracts import unique_keys
from trusted.kernel import digest
from trusted.names import with_fields
from trusted.variables import Nodes


class Trace(Projection):
    """Repeat failed projections to find the innermost blocking callee."""

    blocker = None

    def function(self, fn, **options):
        try:
            return super().function(fn, **options)
        except ValueError:
            if self.blocker is None:
                self.blocker = fn["id"]
            raise


def signature(ir, root):
    records = set()
    for arg in chain(ir["nodes"], ir["nodes"][root]["first"]):
        if arg["type_id"] < 0:
            continue
        ty = ir["types"][arg["type_id"]]
        if ty["kind"] == 7:
            ty = ir["types"][ty["element"]]
        if ty["kind"] == 8 and ty["declaration"] >= 0:
            token = ir["nodes"][ty["declaration"]]["token"]
            records.add(ir["tokens"][token]["text"])
    return sorted(records)


def body(ir, root):
    # Walk checked body links, never the top-level declaration chain.
    seen = set()
    start = ir["nodes"][root]["right"]
    pending = [start]
    while pending:
        i = pending.pop()
        if i < 0 or i in seen:
            continue
        seen.add(i)
        node = ir["nodes"][i]
        yield node
        if i != start:
            pending.append(node["next"])
        # Skip nested declarations, literals and function values.
        if node["kind"] not in (1, 3, 5, 7, 9, 12, 13, 14, 15, 16, 35, 43, 47, 52):
            pending.extend(node[k] for k in ("left", "right", "third", "first"))


def observations(ir, root):
    calls, other, operators, coercions = set(), Counter(), Counter(), Counter()
    casts = Counter()
    for n in body(ir, root):
        if n["kind"] == 20:
            sym = ir["symbols"][n["symbol"]] if n["symbol"] >= 0 else None
            if n["flags"] & (1 << 33):
                other["dispatch"] += 1
            elif sym and sym["flags"] & 64:
                other["builtin"] += 1
            elif sym and sym["flags"] & 1 and sym["node"] >= 0:
                calls.add(sym["node"])
            else:
                other["unresolved"] += 1
        if n["kind"] == 45 and n["left"] >= 0:
            src = ir["nodes"][n["left"]]["type_id"]
            form = "as!" if n["flags"] & 512 else "as"
            casts[f'{src} {form} {n["type_id"]}'] += 1
        if n["kind"] in (18, 19, 36, 51):
            # Implicit operations can reuse an operand's token. Keep opcode
            # and type IDs so they cannot be confused with source spelling.
            operators[f'{n["kind"]}/{n["integer"]}/{n["type_id"]}'] += 1
        if n["coerced_type"] >= 0:
            coercions[f'{n["type_id"]}->{n["coerced_type"]}'] += 1
    return dict(callees=sorted(calls), other_calls=other, operators=operators, casts=casts, coercions=coercions)


def diagnose(ir, root, sources, known=()):
    try:
        cap = read_root(ir, root, known)
    except ValueError as exc:
        # read_root gives the reason of its last reading, with names for slices read as the slices.
        shared = with_fields(ir, root) or ir
        tables = {name: ReadTable(shared[name]) for name in TABLES}
        trace = Trace(dict(tables, pointer_bytes=ir.get("pointer_bytes"), names=shared.get("names", ())),
                      known=known)
        try:
            trace.function(ir["nodes"][root])
        except ValueError as repeated:
            # The second reading adds its own reason. Report the first one, whose blocker is known.
            if str(exc) != str(repeated) and not str(exc).startswith(f"{repeated} (one statement at a time: "):
                raise ValueError(f"inconsistent projection failure for {root}") from repeated
        reason = str(exc).partition(" (one statement at a time: ")[0]
        return reason.removeprefix("IR capture: "), trace.blocker or root
    if known and dict(cap.order) != dict(known):
        return "projection uses different callee proofs", root
    try:
        syntax.check_syntax(cap.evidence, cap.checked_rows,
                            {i: sources[i] for i in syntax.indices(cap.checked_rows)})
    except ValueError as exc:
        return str(exc), root
    if cap.report is not None:
        return f"ends at an unproved call of {cap.reporter}", cap.report
    return None, None


def counts(rows):
    return dict(declarations=len(rows), projected=sum(r["failure"] is None for r in rows),
                blocked_by_callee=sum(r["blocker"] not in (None, r["root"]) for r in rows),
                source_proofs=sum(r["source_proof"] for r in rows),
                wasm_proofs=sum(r["wasm_proof"] for r in rows),
                conditional=sum(r["entry"] is not None for r in rows),
                replayed=sum(r["replayed"] for r in rows))


def load_archive(path, replay, checkout):
    # Replay the outer report, then count just the linked compiler module.
    # Its program receipts have distinct declaration inventories.
    original = path.read_bytes()
    archive = json.loads(original, object_pairs_hook=unique_keys)
    receipts = {path: original}
    calls = None
    if archive["format"] == modulecheck.COMPILER_REPORT:
        if replay != "full":
            raise ValueError("use --replay full for a compiler report or pass its module.json directly")
        calls = archive["calls"]
        module = Path(archive["compiler"])
        receipts[module] = module.read_bytes()
        archive = json.loads(receipts[module], object_pairs_hook=unique_keys)
    else:
        if checkout is not None:
            raise ValueError("--checkout applies only to compiler reports")
        module = path
    if archive["format"] not in (modulecheck.TREE_FORMAT, modulecheck.FORMAT):
        raise ValueError("expected a module receipt")
    if replay:
        command = [ROOT / "gooxedo", "replay", path, "--require-current"]
        if replay == "kernel":
            command.append("--kernel-only")
        if checkout is not None:
            command.extend(["--checkout", checkout])
        subprocess.run(command, check=True, stdout=sys.stderr)
        if any(p.read_bytes() != data for p, data in receipts.items()):
            raise ValueError("receipt changed during replay")
    return module.parent, archive, calls


def report(path, replay, checkout=None):
    return summarize(*load_archive(path, replay, checkout), replay)


def diagnose_all(ir, tree, part=None):
    """Why each declaration can't be read, or None. This depends on the checked IR alone."""
    sources = {i: Path(name).read_bytes() for i, name in enumerate(ir["sources"])}
    declared = list(modulecheck.declarations(ir, tree)) if part is None else part
    ir = ir | {"nodes": Nodes(ir["nodes"])}
    # Reading every function is most of the work. The processes share the IR.
    found = workers.ordered(lambda root: diagnose(ir, root, sources), declared, min(os.cpu_count(), 4))
    return dict(zip(declared, found, strict=True))


def check_call_totals(calls, members, uses, pairs):
    # The module checker also counts each specialization as conditional
    # or unconditional. The manifest gives it a single, distinct status.
    # A transferred call inherits the entry of its origin. A separately
    # proved leaf has an answer for all inputs.
    guarded = sum(uses[s["root"]] for s in calls["specializations"]
                  if "proof_sha256" not in s and members[s["origin"]]["requires"] is not None)
    free = calls["specialized_pairs"] - guarded
    expected = Counter({"matches": calls["conditional"] - guarded, "unconditional": calls["unconditional"] - free,
                        "specialization": calls["specialized_pairs"], "another table": calls["other_table"],
                        "row query": calls["row_query"]})
    if pairs != expected or sum(pairs.values()) != calls["pairs"]:
        raise ValueError("inconsistent compiler call totals")


def summarize(folder, archive, calls, replay, diagnoses=None):
    origins = {s["root"]: s["origin"] for s in calls["specializations"]} if calls else {}
    raw = (folder / "Checked.json").read_bytes()
    if digest(raw) != archive["ir_sha256"]:
        raise ValueError("checked IR digest mismatch")
    ir = json.loads(raw)
    del raw
    sources = {}
    for i, name in enumerate(ir["sources"]):
        data = Path(name).read_bytes()
        if digest(data) != archive["sources_sha256"][name]:
            raise ValueError("source changed: " + name)
        sources[i] = data
    tree = archive.get("tree")
    declared = modulecheck.declarations(ir, tree)
    members = {item["root"]: item for item in archive["functions"]}
    if partial := [item["function"] for item in archive["functions"] if "assumes" in item]:
        raise ValueError("proofs that end at an unproved call: " + ", ".join(partial))
    if partial := [item["function"] for item in archive["functions"] if "partial" in item]:
        raise ValueError("proofs without a statement of when there is an answer: " + ", ".join(partial))
    roots = list(members) + [item["root"] for item in archive.get("unproved", [])]
    if set(roots) != declared.keys() or len(roots) != len(declared) or len(members) != len(archive["functions"]):
        raise ValueError("inconsistent declaration inventory")
    callers = defaultdict(set)
    pairs = Counter()
    uses = Counter()
    modules, families, blockers = defaultdict(list), defaultdict(list), defaultdict(list)
    first = Counter()
    rows = []
    if diagnoses is None:
        diagnoses = diagnose_all(ir, tree)
    if diagnoses.keys() != declared.keys():
        raise ValueError("diagnoses of other declarations")
    for root, (name, line, index) in declared.items():
        failure, blocker = diagnoses[root]
        module = ir["sources"][index]
        row = dict(root=root, module=module, function=name, line=line, records=signature(ir, root),
                   exported=bool(ir["nodes"][root]["flags"] & 4), failure=failure, blocker=blocker,
                   source_proof=False, wasm_proof=False, entry=None, replayed=False,
                   **observations(ir, root))
        for callee in row["callees"]:
            callers[callee].add(root)
        if root in members:
            member = modulecheck.member(folder, root)
            data = member.read_bytes()
            if digest(data) != members[root]["receipt_sha256"]:
                raise ValueError(f"receipt mismatch for {root}")
            receipt = json.loads(data)
            if (receipt["ir_sha256"] != archive["ir_sha256"] or receipt["function"] != name
                    or receipt["verdict"] != "ALL PROOFS CHECK" or "certified" not in receipt["checks"]):
                raise ValueError(f"inconsistent proof for {root}")
            captured = (member.parent / "capture.json").read_bytes()
            if digest(captured) != receipt["artifacts_sha256"]["capture.json"]:
                raise ValueError(f"capture mismatch for {root}")
            evidence = json.loads(captured)
            # The parallel survey only has the IR. A caller can require
            # its callee's own proof even when expanding that body fails.
            # Repeat the projection and syntax check with the same callees
            # as the member, retaining their order and loop readings.
            if "known" in receipt or "known" in evidence:
                order = modulecheck.known_order(evidence)
                names = sorted((label for _, label in order), key=lambda n: n.lstrip("+"))
                if receipt.get("known") != names:
                    raise ValueError(f"inconsistent callee proofs for {root}")
                known = {key: label.startswith("+") for key, label in order}
                row["failure"], row["blocker"] = diagnose(ir, root, sources, known)
            conditions = {r["index"]: r["requires"] for r in receipt.get("contracts", {}).get("calls", [])}
            row["captured_calls"] = []
            covered = behind_rows(evidence)
            for fn in called_functions(evidence["functions"]):
                dep = members.get(fn["root"])
                if fn["root"] in covered:
                    status = "row query"
                elif fn["root"] in origins:
                    status = "specialization"
                elif dep is None:
                    status = "outside plan"
                elif modulecheck.another_table(fn, json.loads(
                        (modulecheck.member(folder, fn["root"]).parent / "capture.json").read_bytes())["functions"][0]):
                    status = "another table"
                elif dep["requires"] is None:
                    status = "unconditional"
                elif fn["index"] not in conditions:
                    status = "missing rule"
                elif json.dumps(dep["requires"]["requires"], sort_keys=True) == json.dumps(
                        conditions[fn["index"]], sort_keys=True):
                    status = "matches"
                else:
                    status = "different rule"
                call = dict(root=fn["root"], function=fn["function"], status=status)
                if status == "specialization":
                    call["origin"] = origins[fn["root"]]
                    uses[fn["root"]] += 1
                row["captured_calls"].append(call)
                pairs[status] += 1
            row.update(source_proof=True, wasm_proof="compiled" in receipt["checks"],
                       entry=receipt.get("contracts", {}).get("entry"), replayed=bool(replay))
        if row["failure"] is not None:
            first[re.sub(r"\b[0-9]+\b", "*", row["failure"])] += 1
            blockers[row["blocker"]].append(root)
        modules[module].append(row)
        for record in row["records"]:
            families[record].append(row)
        rows.append(row)
    if calls is not None:
        check_call_totals(calls, members, uses, pairs)
    for row in rows:
        row["callers"] = sorted(callers[row["root"]])
    external = {}
    for callee in callers.keys() - declared.keys():
        token = ir["tokens"][ir["nodes"][callee]["token"]]
        external[callee] = dict(function=token["text"], line=token["line"],
                                module=ir["sources"][token["source"]], callers=sorted(callers[callee]))
    return dict(ir_sha256=archive["ir_sha256"], replay=replay, totals=counts(rows),
                captured_calls=pairs, external=external,
                modules={k: counts(v) for k, v in modules.items()},
                records={k: counts(v) for k, v in families.items()},
                first_failure=dict(first.most_common()), blocked_declarations=blockers, functions=rows)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path, help="module.json or compiler-check.json (full replay)")
    parser.add_argument("--replay", choices=("kernel", "full"), help="require successful replay before reporting")
    parser.add_argument("--checkout", type=Path, help="trusted goose-to-wasm checkout for a compiler report")
    args = parser.parse_args()
    try:
        result = report(args.module.resolve(), args.replay, args.checkout)
    except subprocess.CalledProcessError as error:
        # gooxedo has already printed the failed check on stderr.
        raise SystemExit(error.returncode)
    except (OSError, KeyError, ValueError, TypeError) as error:
        raise SystemExit(f"manifest: {error}")
    print(json.dumps(result, indent=2))
