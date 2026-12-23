"""Opt-in structural precursor for the declined name arm of check_float_literal_tree.

python3 tests/literal_continuation.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
    --expect-manifest "$MANIFEST_SHA256" --page-wasm "$PAGE"

This checks original syntax, IR links and a scoped continuation lemma.
It does not capture the recursive function or prove Wasm execution.
"""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from prefix_frames import HERE, ROOT, manifest, sources
from decimal_initializer import require, reject
from tools.manifest import body
from trusted import bend, capture, kernel, layout, modulecheck, reference, syntax
from trusted.specializations import checked_json

ROOT_ID = 83766
NAME = "check_float_literal_tree"
CALLEES = {60527: "check_integer", 60541: "check_float", 82097: "check_numeric_value_type",
           82199: "check_literal_tree", ROOT_ID: NAME}


def structure(ir, files):
    nodes, tokens, symbols = ir["nodes"], ir["tokens"], ir["symbols"]
    rows = list(body(ir, ROOT_ID))
    selected = {n["id"]: n for n in rows}
    constants = {}
    for root, name in CALLEES.items():
        fn = nodes[root]
        require(fn["kind"] == 3 and tokens[fn["token"]]["text"] == name
                and symbols[fn["symbol"]]["node"] == root, "callee declaration")
        selected[root] = fn
        selected.update((p["id"], p) for p in capture.chain(nodes, fn["first"]))
    for n in rows:
        if n["kind"] == 17 and n["symbol"] >= 0 and symbols[n["symbol"]]["flags"] == 2:
            decl = nodes[symbols[n["symbol"]]["node"]]
            literal = nodes[decl["right"]]
            require(decl["kind"] == 10 and decl["symbol"] == n["symbol"] and literal["kind"] == 12,
                    "constant binding")
            selected.update({decl["id"]: decl, literal["id"]: literal})
            constants[n["symbol"]] = dict(name=tokens[decl["token"]]["text"], declaration=decl["id"])
    # The regular source checker reparses the entire function, including
    # short-circuit grouping, lexical scopes, arguments and return expressions.
    borrowed = {i: dict(node=i, type=t) for i, t in ((83790, "const Node&"), (83830, "const Symbol&"))}
    checked = syntax.Checked(dict(nodes=list(selected.values()), functions=[], symbols=borrowed,
                                  constants=constants),
                             dict(tokens=[tokens[n["token"]] for n in selected.values()],
                                  symbols=[], types=[]), files)
    for c in constants.values():
        checked.check_constant(c)
    checked.check_function(dict(root=ROOT_ID, function=NAME, results=[1],
                                projected=dict(id=413, name="Program&")))
    # Syntax checks call spelling and arguments. Also check the resolved
    # declaration, callee expression, parameter slots, and actual depth.
    parameters = {}
    for root in CALLEES:
        fn = nodes[root]
        _, params, result = checked.parser(fn).signature()
        formal = list(capture.chain(nodes, fn["first"]))
        require(tuple((checked.at(p), {413: "Program&", 5: "i64"}[p["type_id"]]) for p in formal)
                == params and result == (("i64",) if root == 82097 else ("bool",)), "callee signature")
        parameters[root] = formal
        for p in formal:
            owner = symbols[p["symbol"]]
            require(owner["node"] == p["id"] and owner["owner"] == root, "parameter owner")

    sites = {}
    for n in rows:
        k = n["kind"]
        require(n["captures"] == n["coerced_type"] == -1, "implicit conversion")
        if k == 33:
            require(n["symbol"] == nodes[ROOT_ID]["symbol"], "return owner")
        if k == 10:
            owner = symbols[n["symbol"]]
            require(owner["owner"] == ROOT_ID and owner["node"] == n["id"], "local owner")
        if k == 19:
            op = n["integer"]
            require(op == tokens[n["token"]]["kind"], "binary operator")
            left, right = (nodes[n[k]]["type_id"] for k in ("left", "right"))
            width = -1 if op in (52, 53) else max(left, right)
            require(n["aux"] == width and n["type_id"] == (5 if op in (21, 49) else 1), "operation type")
        if k == 21:
            field = nodes[n["symbol"]]
            base = nodes[n["left"]]["type_id"]
            require(field["kind"] == 6 and tokens[field["token"]]["text"] == checked.at(n)[1]
                    and field["type_id"] == n["type_id"]
                    and (base, n["symbol"]) in FIELDS, "field binding")
        if k == 20:
            target = symbols[n["symbol"]]["node"]
            callee = nodes[n["left"]]
            args = list(capture.chain(nodes, n["first"]))
            require(target in CALLEES and callee["kind"] == 17 and callee["symbol"] == n["symbol"]
                    and callee["token"] == n["token"] and n["type_id"] == (5 if target == 82097 else 1)
                    and len(args) == len(parameters[target]), "call target")
            # In this checked IR the direct name is untyped. The result
            # type belongs to the call, not to the name that selects it.
            require(callee["type_id"] == -1, "direct callee type")
            if target in (82199, ROOT_ID):
                receiver, child, add = args
                if target == 82199:
                    # The integer fallback forwards the original node parameter.
                    # Other calls can instead promote a child field from i32.
                    original = parameters[ROOT_ID][1]
                    require(child["kind"] == 17 and child["symbol"] == original["symbol"]
                            and child["type_id"] == original["type_id"] == parameters[target][1]["type_id"],
                            "crossover argument")
                depth, one = nodes[add["left"]], nodes[add["right"]]
                require(receiver["symbol"] == nodes[83767]["symbol"] and receiver["type_id"] == 413
                        and add["kind"] == 19 and add["integer"] == 21 and add["aux"] == add["type_id"] == 5
                        and depth["symbol"] == nodes[83772]["symbol"] and depth["type_id"] == 5
                        and one["kind"] == 12 and one["type_id"] == 5 and one["integer"] == 1, "depth")
                sites[n["id"]] = (target, child["id"])
    require(sites == {83881: (ROOT_ID, 83877), 83904: (ROOT_ID, 83900), 83924: (ROOT_ID, 83920),
                      83932: (ROOT_ID, 83928), 83953: (ROOT_ID, 83949), 84019: (82199, 84015),
                      84035: (ROOT_ID, 84031), 84050: (ROOT_ID, 84046)}, "recursive sites")

    # Start at the function body and follow actual next links. Never
    # manufacture a suffix from a list of expected guard locations.
    block = nodes[nodes[ROOT_ID]["right"]]
    prefix = list(capture.chain(nodes, block["first"]))[:4]
    require([n["id"] for n in prefix] == [83787, 83790, 83809, 83884], "outer guard")
    outer = prefix[-1]
    arm = list(capture.chain(nodes, nodes[outer["right"]]["first"]))
    require([n["id"] for n in arm] == [83830, 83840, 83883], "declaration scope")
    inner = arm[-1]
    early, = capture.chain(nodes, nodes[inner["right"]]["first"])
    require(early["kind"] == 33 and early["first"] == 83881, "early return")
    *guards, end = capture.chain(nodes, outer["next"])
    for n in [outer, inner, *guards]:
        require(n["kind"] == 27 and n["third"] == -1 and nodes[n["left"]]["type_id"] == 1,
                "guard shape")
    # Bind the value lemma to the promoted kind of the same borrowed row.
    for n, tag in zip([outer, *guards], [17, 11, 27, 18, 19], strict=True):
        eq = nodes[n["left"]]
        for _ in range(2 if n is outer else 1):
            require(eq["integer"] == 52, "conjunction order")
            eq = nodes[eq["left"]]
        field, use = nodes[eq["left"]], nodes[eq["right"]]
        base = nodes[field["left"]]
        decl = nodes[symbols[use["symbol"]]["node"]]
        require(eq["integer"] == 37 and eq["aux"] == 5 and field["symbol"] == 16638
                and base["integer"] == 23 and nodes[base["left"]]["symbol"] == nodes[83790]["symbol"]
                and use["type_id"] == 5 and nodes[decl["right"]]["integer"] == tag, "kind comparison")
    require(end["kind"] == 33 and end["symbol"] == nodes[ROOT_ID]["symbol"]
            and nodes[end["first"]]["kind"] == 15 and nodes[end["first"]]["integer"] == 0
            and nodes[end["first"]]["type_id"] == 1, "terminal false")
    return [[n["id"], n["left"], n["right"]] for n in [outer, inner, *guards]] + [[end["id"], end["first"]]]


# Checked member node IDs depend on the containing record. In particular
# Symbol.flags and Node.flags have the same spelling.
FIELDS = ({(17, i) for i in (16632, 16635, 16638, 16649, 16657, 16661, 16665, 16669, 16673)}
          | {(21, 16993), (21, 17005), (35, 17445), (35, 17472)})


def quote(plan):
    def row(ids):
        return "[" + ",".join(f"{i - ROOT_ID}n" for i in ids) + "]"
    return ("import Base\n\ndef links() -> List<&2,List<&2,Nat>>:\n  ["
            + ",".join(map(row, plan)) + "]\n")


def proof(plan, work):
    for name in ("Bits", "Goose", "Finite", "Semantics", "Signed"):
        shutil.copyfile(ROOT / "src" / (name + ".bend"), work / (name + ".bend"))
    module = "LiteralContinuation.bend"
    shutil.copyfile(HERE / module, work / module)
    target = work / "StatementLinks.bend"
    target.write_text(quote(plan))
    env = dict(os.environ)
    command = bend.command("bend", work, env)
    subprocess.run([*command, module, "-o", "Proof.bendtt"], cwd=work, env=env, check=True)
    book = (work / "Proof.bendtt").read_bytes()
    terms = reference.declarations(book.decode())
    require({"ordered", "joined", "restored", "returned__false", "failed__guard",
             "decline", "name__suffix"} <= terms.keys(), "missing continuation proof")
    kernel.kernel_check(work)
    print("BendTT checked continuation and value lemmas", kernel.digest(book))
    # These controls change the certificate alone, after checking syntax.
    for bad in (plan[:2] + plan[3:], plan[:2] + [plan[3], plan[2]] + plan[4:]):
        target.write_text(quote(bad))
        result = subprocess.run([*command, module, "--check-only"], cwd=work, env=env,
                                text=True, capture_output=True)
        require(result.returncode == 1 and "Location: ordered" in result.stdout + result.stderr,
                "expected rejection of altered continuation order")
    target.write_text(quote(plan))
    print("Bend rejected both omitted and reordered guard certificates")
    return book


def controls(ir, files):
    # Change only checked rows, keeping the original source intact.
    def altered(reason, updates):
        nodes = ir["nodes"].copy()
        for i, fields in updates.items():
            nodes[i] = {**nodes[i], **fields}
        reject(reason, structure, {**ir, "nodes": nodes}, files)

    mismatch = f"source check: {NAME} differs from checked syntax"
    # Bypass each guard separately, then swap the first two without
    # dropping either guard. All five variants can still return false.
    chain = [83884, 83906, 83935, 83955, 84054, 84056]
    for i in range(1, 5):
        altered(mismatch, {chain[i-1]: {"next": chain[i+1]}})
    altered(mismatch, {83884: {"next": 83935}, 83935: {"next": 83906}, 83906: {"next": 83955}})
    altered(mismatch, {83884: {"next": 84056}})
    altered("binary operator", {83869: {"integer": 53}})
    altered("binary operator", {83984: {"integer": 53}})
    altered("call target", {83871: {"symbol": 2031}})
    altered("field binding", {83877: {"symbol": 16657}})
    altered(mismatch, {83879: {"integer": 2}})
    altered(mismatch, {83924: {"first": 83926}})
    altered("operation type", {83959: {"aux": 4}})
    # A redirected recursive call must fail even with a matching callee
    # expression. A suffix reference cannot use the dropped declaration.
    for i, new, message in [(83881, 2031, "names a different function"),
                            (84015, 28558, "resolves to a different binding")]:
        token = ir["tokens"][ir["nodes"][i]["token"]]
        source = files[token["source"]]
        at = source.tokens[source.locate(token)][0]
        label = "call" if i == 83881 else token["text"]
        edits = {i: {"symbol": new}}
        if i == 83881:
            edits[83871] = {"symbol": new}
        altered(f"source check: {label} at byte {at} {message}", edits)
    altered("terminal false", {84055: {"integer": 1}})
    nodes = ir["nodes"]
    altered("return owner", {83882: {"symbol": nodes[82199]["symbol"]}})
    altered("direct callee type", {83871: {"type_id": nodes[83881]["type_id"]}})
    altered("crossover argument", {84015: {"type_id": nodes[83877]["type_id"]}})
    print("Rejected changed return owner, direct callee type and crossover argument type")
    print("Rejected four individual skips, swap, immediate return, two operators, callee, field, depth, arguments, width, redirected call, escaped local and final bit")


def check(path, checkout, expected, page):
    archive, original = manifest(path, expected)
    data = sources(archive, checkout)
    ir = checked_json(path.parent / "Checked.json", archive["ir_sha256"])
    stats = checked_json(path.parent / "Stats.json", archive["stats_sha256"])
    require(ir["sources"] == list(archive["sources_sha256"]) and ir["pointer_bytes"] == 4, "source order")
    files = {}
    for name in ("checker.goose", "model.goose"):
        i = ir["sources"].index(str(Path(archive["tree"]) / name))
        if name == "checker.goose":
            require(capture.Selector(ir).select(NAME, None, i)["id"] == ROOT_ID, "selected function")
        files[i] = syntax.Source(data[i])
    # Identify the retained original modules only. No execution claim.
    for file, sha in ((path.parent / "Module.wasm", archive["wasm_sha256"]),
                      (page, "573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7")):
        raw = file.read_bytes()
        modulecheck.same(kernel.digest(raw), sha, "compiler module")
        binary = layout.layout(raw)
        require(layout.checked_indices(ir, binary, stats)[ROOT_ID] == 569, "Wasm index")
        code, _, _ = binary.body(569)
        modulecheck.same(kernel.digest(code.data),
                         "95ebe5bb830759df6e69706b54e385d9dcb7d7d999ea6834a9a01e232296f997", "function body")
    print("Bound both optimized module identities to root 83766, Wasm 569")
    plan = structure(ir, files)
    print("Checked source and IR links", plan)
    controls(ir, files)
    with tempfile.TemporaryDirectory() as tmp:
        book = proof(plan, Path(tmp))
    modulecheck.same(path.read_bytes(), original, "unchanged module.json")
    return book


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module", type=Path)
    parser.add_argument("--checkout", type=Path, required=True)
    parser.add_argument("--expect-manifest", required=True)
    parser.add_argument("--page-wasm", type=Path, required=True)
    parser.add_argument("--save-book", type=Path)
    args = parser.parse_args()
    book = check(args.module, args.checkout, args.expect_manifest, args.page_wasm)
    if args.save_book:
        with args.save_book.open("xb") as dest:
            dest.write(book)
