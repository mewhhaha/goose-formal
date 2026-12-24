"""M1 checks for extracted models, table update laws and optimized Wasm."""
import json
import os
from concurrent.futures import ThreadPoolExecutor
from dataclasses import replace
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import extractor
from trusted import capture, syntax, wasm
from trusted.layout import Reader


MULTI_ROW = {"operation_member": 2, "check_expansion_fixed": 2, "operation_index": 3, "parse_coro_state_field": 3}
NODE_WRITERS = set(MULTI_ROW) | {"operation_integer", "operation_type", "operation_bool", "operation_binary", "coro_ident"}
ROW_ARGUMENTS = {"parse_append_node": 64, "add_type": 180}


def laws(work):
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, work / path.name)
    shutil.copyfile(ROOT / "tests/row_publication.bend", work / "row_publication.bend")
    subprocess.run(["bend", "row_publication.bend", "--verdict"], check=True, cwd=work)
    source = work / "RowPush.bend"
    cmd = ["bend", source.name, "--verdict"]
    subprocess.run(cmd, check=True, cwd=work)
    for path, before, after, theorem in (
        (source, "updated = S.apply(~S.push_row,table,item)\n  S.apply(~S.pair,saved,updated",
         "+updated = S.apply(~S.push_row,table,item)\n  S.apply(~S.pair,S.length(updated),updated", "saved_index"),
        (work / "Semantics.bend", "head <> extend_rows(tail,row)", "Nil{} <> extend_rows(tail,row)", "prefix"),
        (work / "Semantics.bend", "head <> extend_cells(tail,cells)",
         "Nil{} <> extend_cells(tail,cells)", "materialized"),
    ):
        original = path.read_text()
        assert original.count(before) == 1
        path.write_text(original.replace(before, after))
        result = subprocess.run(cmd, cwd=work, text=True, capture_output=True)
        if not result.returncode or f"Location: {theorem}" not in result.stdout + result.stderr:
            raise AssertionError(result)
        path.write_text(original)
    print("Bend rejected returning the new length and overwriting earlier rows.", flush=True)


def translation(work, ir, root, model):
    # Rebuild the interpreter input from only its archived rows, check
    # the corresponding Goose source, then prove both translation and
    # preservation. No automatic totality or Wasm proof is assumed.
    captured = capture.capture_root(ir, root)
    syntax.check_syntax(captured.evidence, captured.checked_rows, syntax.collect(captured.checked_rows, ir["sources"]))
    (work / "Model.bend").write_bytes(model)
    (work / "CheckedRows.json").write_text(captured.rows_json())
    for name, content in captured.modules().items():
        (work / name).write_text(content)
    capture.replay_rows(work)
    (work / "PROOF.bend").write_text("import Base\n")
    subprocess.run(["bend", "Verify.bend", "--verdict"], check=True, cwd=work)


def rejected(ir, name, reason):
    try:
        capture.capture(ir, name)
    except ValueError as exc:
        if reason in str(exc):
            return
        raise
    raise AssertionError(f"capture accepted {name} despite {reason}")


def changed_constructor(ir):
    # Exercise the independent checker without invoking the
    # extractor. The layout and the caller's source remain unchanged.
    accepted = capture.capture(ir, "insert")
    item = accepted.evidence["functions"][0]["row_constructor"]["item"]
    nodes = ir["nodes"]
    tag, index, spare = capture.chain(nodes, nodes[item]["first"])
    tag["symbol"], index["symbol"] = index["symbol"], tag["symbol"]
    rejected(ir, "insert", "wrong push initializer field")
    tag["symbol"], index["symbol"] = index["symbol"], tag["symbol"]

    # A stale literal fails before the constructor is compared with the
    # declaration. Give the changed value a matching token for that check.
    default = nodes[spare["right"]]
    original = default["integer"], default["token"]
    default["integer"] = 1
    rejected(ir, "insert", "signed integer differs from its token")
    default["token"] = next(t["id"] for t in ir["tokens"] if t["text"] == "1")
    rejected(ir, "insert", "push default differs from declaration")
    default["integer"], default["token"] = original

    # A missing '=' leaves every captured name and literal at its old
    # byte position. The declaration parser must still reject the edit.
    sources = syntax.collect(accepted.checked_rows, ir["sources"])
    syntax.check_syntax(accepted.evidence, accepted.checked_rows, sources)
    source = ir["tokens"][default["token"]]["source"]
    assert sources[source].count(b"spare: i64 = 0") == 1
    sources[source] = sources[source].replace(b"spare: i64 = 0", b"spare: i64   0")
    try:
        syntax.check_syntax(accepted.evidence, accepted.checked_rows, sources)
    except ValueError as exc:
        if "row default differs from source" not in str(exc):
            raise
    else:
        raise AssertionError("missing field default accepted")


def replay_without_field(folder):
    # Older standalone receipts derive the field from the actual push.
    # A caller must retain the callee's effect in its archived evidence.
    path = folder / "capture.json"
    original = path.read_text()
    evidence = json.loads(original)
    functions = evidence["functions"]
    del functions[-1]["append_field"]
    path.write_text(json.dumps(evidence, indent=2) + "\n")
    try:
        capture.replay_rows(folder)
    except ValueError as exc:
        if len(functions) == 1 or "capture.json differs" not in str(exc):
            raise
    else:
        assert len(functions) == 1, "replay accepted a missing callee effect"
    finally:
        path.write_text(original)


def fixture_checks(work, compiler):
    fixture = subprocess.check_output([compiler, "--library", "-O2", Path(__file__).with_suffix(".goose"),
                                       "--check", "--dump-ir"])
    extract = extractor.command(len(fixture))
    example = json.loads(fixture)
    # No rule for one table fits the last four, so they are read one statement
    # at a time. Check.bend compares the answers of their models.
    for name, module in (("insert", "Insert"), ("two_rows", "Two"), ("beyond_end", "Beyond"), ("wrong_write", "Other"),
                         ("hidden", "Hidden"), ("wrong_table", "Wrong"), ("new_length", "Longer")):
        steps = module not in ("Insert", "Two", "Beyond")
        model = subprocess.check_output([*extract, name, *["="] * steps], input=fixture)
        (work / f"{module}.bend").write_bytes(model)
        translation(work, example, capture.select(example, name)["id"], model)
        if not steps:
            replay_without_field(work)
    rejected(example, "unstable", "table mutation in a scalar expression")
    rejected(example, "other_owner", "append must reborrow the same table owner")
    changed_constructor(example)
    for name, reason in (("hidden", "table mutation in a scalar expression"),
                         ("wrong_write", "write outside appended table"),
                         ("wrong_table", "push must update the table whose length was saved"),
                         ("new_length", "expected return of the saved append index")):
        failure = subprocess.run([*extract, name], input=fixture, capture_output=True)
        if not failure.returncode or reason.encode() not in failure.stderr:
            raise AssertionError(f"unexpected extraction result for {name}: {failure}")
    shutil.copyfile(Path(__file__).with_suffix(".bend"), work / "Check.bend")
    subprocess.run(["bend", "Check.bend", "--verdict"], check=True, cwd=work)
    print("Checked M1 helpers, table propagation, invalid writes and hidden mutations.", flush=True)


def changed_row_argument(folder):
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {key: {n["id"]: n for n in rows[key]} for key in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]
    root = rows["root"]
    nodes = ir["nodes"]
    owner = nodes[nodes[root]["first"]]
    parameter = nodes[owner["next"]]
    item, = (n for n in rows["nodes"] if n["kind"] == 17 and n["symbol"] == parameter["symbol"])
    table = capture.capture_root(ir, root).tables[0]
    last = nodes[table["fields"][-1]]
    for node, key, wrong, reason in (
        (item, "symbol", owner["symbol"], "expected the by-value row parameter"),
        (last, "integer", last["integer"] - 1, "invalid table column layout"),
    ):
        original, node[key] = node[key], wrong
        try:
            capture.capture_root(ir, root)
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError(f"capture accepted a changed {key}")
        node[key] = original


def check_row_argument(work, folder, name):
    proof = json.loads((folder / "receipt.json").read_bytes())
    assert proof["function"] == name and "append_argument" in proof["claims"]
    assert {"translation", "preservation", "total", "execution", "compiled", "certified"} <= proof["checks"].keys()
    capture.replay_rows(folder)
    changed_row_argument(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    changed_reservation(work, folder)
    capacity(work, folder, name, proof["wasm"])
    wrong_body(work / name, folder, name, proof["wasm"])


def changed_reservation(work, folder):
    # A shorter reservation must not inherit the original proof of success.
    case = work / ("short_" + folder.name)
    shutil.copytree(folder, case)
    path = case / "receipt.json"
    proof = json.loads(path.read_text())
    if proof["function"] in MULTI_ROW:
        # A self-consistent one-row budget still disagrees with the captured calls.
        assert proof["wasm"].pop("reserved_rows") == MULTI_ROW[proof["function"]]
        proof["wasm"]["reserved_row_bytes"] = 64
    else:
        proof["wasm"]["reserved_row_bytes"] -= 1
    path.write_text(json.dumps(proof))
    result = subprocess.run([ROOT / "gooxedo", "replay", path, "--kernel-only"],
                            capture_output=True, text=True)
    if not result.returncode or "missing row reservation" not in result.stderr:
        raise AssertionError(f"unexpected reservation verdict: {result.stderr[-500:]}")
    print("Replay rejected a shortened row reservation.", flush=True)


def capacity(work, folder, name, target):
    # Check every possible short reservation on arbitrary input tables.
    # At exactly the required size the machine must equal the certified run.
    size = {**ROW_ARGUMENTS, "life_new_set": 37, "cg_local": 8, "revise_item": 24}.get(name, 64) * MULTI_ROW.get(name, 1)
    assert target["reserved_row_bytes"] == size
    case = work / name
    case.mkdir()
    for path in folder.glob("*.bend"):
        shutil.copyfile(path, case / path.name)
    if name == "parse_coro_state_field":
        assert target["scratch_bytes"] == 192
    elif name in NODE_WRITERS or name == "operation_ident":
        assert target["scratch_bytes"] == 64
    types = {"p0": "List<&2,List<&2,Nat>>"}
    # cg_local also reads the parameter count from its owner.
    scalars = (["i64"] if name == "cg_local" else []) + target["parameters"][1:]
    for i, t in enumerate(scalars, 1):
        types[f"p{i}"] = {"i64": "Nat", "bool": "Bool", "Node": "List<&2,Nat>", "Type": "List<&2,Nat>"}[t]
    types.update(record="Nat", data0="Nat")
    if name != "life_new_set":
        types["header0"] = "Nat"
    inputs = f"T.inputs({','.join(types)})"
    params = ", ".join(f"{p}: {t}" for p, t in types.items()) + ", m: Nat"
    source = Path(__file__).with_name("row_capacity.bend").read_text()
    if (case / "BACKEND.bend").exists():
        # External execution and compiled proofs complete the imported target.
        source = "import ./Verify.bend as Verify\n" + source
    source += f"""
def reserved({params}) ->
  {{run({inputs},m,{size}n) == W.run(T.code(),{inputs},m) : S.Value}}:
  {{==}}

def exhausted({params}, +n: Nat, short: Z.Below(n,{size}n)) ->
  {{run({inputs},m,n) == S.Fault{{}} : S.Value}}:
  match n:
"""
    source += "".join(f"    case {i}n: {{==}}\n" for i in range(size))
    source += f"    case {size}n: match short:\n    case {size+1}n+rest: match short:\n"
    (case / "Capacity.bend").write_text(source)
    subprocess.run(["bend", "Capacity.bend", "--verdict"], check=True, cwd=case)
    print(f"{name} rejected all {size} insufficient capacities.", flush=True)


def wrong_body(case, folder, name, target):
    # Requote changed instructions and their encoding together. The
    # execution theorem must fail even when the encoding proof passes.
    edits = {
        "operation_ident": [("42112001", "42122001")],  # change the forwarded kind
        "new_node": [("41106a21092001a7", "41106a21092002a7"),
                     ("41146a21092002a7", "41146a21092001a7")],  # exchange kind and token
        "life_new_set": [("4125fc0a0000", "4124fc0a0000")],     # omit the last byte
        "cg_local": [("200321020c00", "200421020c00")],         # return the payload
    }
    # Each mutation of a post-append store must fail independently.
    mutations = {
        "parse_coro_state_field": [
            ("200c41c0006a220f", "200c41c1006a220f"),  # shift the second scratch row
            ("41112111", "41122111"),                  # change the folded name kind
            ("2007a7210e", "2006a7210e"),              # link the final member to itself
            ("200621050c00", "200721050c00"),          # return the middle index
        ],
        "check_expansion_fixed": [
            ("200020022003108708", "200020012003108708"),  # pass value as the nested type ID
            ("4280808080c000", "42808080808001"),          # wrong synthetic flag
        ],
        "operation_index": [
            ("41286a410410", "41246a410410"),  # overwrite the left link with the right
            ("200221040240", "200121040240"),  # repeat the base token for the key
        ],
        "operation_member": [("2004a72108", "2005a72108"),       # link to self
                             ("200521030c00", "200421030c00"),   # return the second index
                             ("42112006", "42122006")],          # change the second row
        "revise_item": [("200936020c", "2009360210"),            # i32 store to the next field
                        ("2005370304", "2005370308")],           # i64 store across two fields
        "operation_integer": [("2004a7410674", "2001a7410674")],  # arbitrary input as index
        "operation_bool": [("4106746a", "4105746a")],             # stride 32 instead of 64
        "operation_type": [("41306a", "41316a"),                  # unaligned
                           ("41306a", "41006a"),                  # partial i64
                           ("41306a", "41c0006a")],               # past row end
        "operation_binary": [("41286a", "41246a")],               # overwrite left with right
        "coro_ident": [("41012108", "41022108")],                 # wrong auxiliary value
    }
    cases = [[edit] for edit in mutations.get(name, [])]
    if name in ROW_ARGUMENTS:
        width, short = ("c000", "3f") if name == "parse_append_node" else ("b401", "b301")
        cases.extend([
            [("200141" + width, "200041" + width)],          # wrong source argument
            [("41" + width + "fc0a", "41" + short + "fc0a")],  # last byte missing
            [("42" + width + "2104", "42" + short + "2104")],  # wrong cursor stride
            [("200321020c00", "200421020c00")],             # stride instead of saved length
        ])
    if name in edits:
        cases.append(edits[name])
    if not cases:
        return
    binary = (folder / "Module.wasm").read_bytes()
    body = binary[target["instruction_offset"]:target["end_offset"]]
    arities = dict(target["calls"])

    quoted = wasm.Body.read(Reader(body), arities.get, [])
    original = quoted.declaration(None)
    target_file = case / "Target.bend"
    source = target_file.read_text()
    assert source.count(original) == 1

    def reject(candidate, theorem, edit):
        target_file.write_text(source.replace(original, candidate.declaration(None)))
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case, text=True, capture_output=True)
        diagnostics = result.stdout + result.stderr
        if not result.returncode or f"Location: {theorem}" not in diagnostics:
            raise AssertionError(f"unexpected mutant verdict for {name} {edit}: {diagnostics[-500:]}")

    theorem = "Target.execution" if (case / "BACKEND.bend").exists() else "execution"
    if name in ROW_ARGUMENTS:
        # Leave the saved length alone and shift only the destination header.
        header = bytes.fromhex("41106a4104" if name == "parse_append_node" else "41146a4104")
        assert body.count(header) == 2
        changed = bytearray(body)
        changed[body.rindex(header) + 1] += 1
        reject(wasm.Body.read(Reader(bytes(changed)), arities.get, []), theorem, "wrong header offset")
        print(f"Bend rejected the wrong {name} destination offset.", flush=True)
    if name == "parse_coro_state_field":
        # Hold the tree fixed and change a byte in each part of the proof,
        # including the continuation after the nested block's end.
        split = quoted.split
        assert split and 0 < split.start < split.end < len(body) - 1
        for offset, law in ((0, "code_prefix_ok"), (split.start, "code_suffix_ok"), (split.end + 1, "code_prefix_ok")):
            changed = bytearray(body)
            changed[offset] ^= 1
            reject(replace(quoted, instructions=bytes(changed)), law, offset)
        print("Bend rejected byte mismatches before, inside and after the encoding split.", flush=True)

        # Keep the third row's stores intact but copy from slot zero.
        copy = bytes.fromhex("200f41c00010fd1741c000fc0a")
        assert body.count(copy) == 3
        pos = body.rindex(copy)
        changed = body[:pos] + bytes.fromhex("200c") + body[pos + 2:]
        reject(wasm.Body.read(Reader(changed), arities.get, []), theorem, "wrong scratch copy")
        print("Bend rejected the wrong scratch copy at execution.", flush=True)

    for changes in cases:
        changed = body
        for before, after in changes:
            assert changed.count(bytes.fromhex(before)) == 1
            changed = changed.replace(bytes.fromhex(before), bytes.fromhex(after))
        reject(wasm.Body.read(Reader(changed), arities.get, []), theorem, changes)
    print(f"Bend rejected {name} instruction mutations at execution ({len(cases)}).", flush=True)


def packed_writes(work, compiler):
    # This smaller owner uses a multiplied 24-byte stride and nonzero
    # immediates on both stores. The compiler wrappers use a shift and add.
    example = ROOT / "examples/row_push/packed"
    output = subprocess.check_output(
        [ROOT / "gooxedo", "verify", example / "items.goose", "revise_item", example,
         "--contracts", example / "conditions.json", "--wasm", "-O2"],
        env={**os.environ, "GOOSEW": compiler}, text=True)
    receipt = Path(output.splitlines()[-1])
    proof = json.loads(receipt.read_text())
    assert {"inserted"} == set(proof["claims"])
    assert {"total", "compiled", "certified"} <= proof["checks"].keys()
    subprocess.run(["node", ROOT / "tests/wasm.mjs", receipt.parent], check=True)
    capacity(work, receipt.parent, proof["function"], proof["wasm"])
    wrong_body(work / proof["function"], receipt.parent, proof["function"], proof["wasm"])


def machine(work, compiler, tree):
    # Use the same laws, entry conditions and optimized bodies as the
    # coverage batch. Include a wrapper with a nested scratch frame.
    jobs = int(os.environ.get("CI_ROW_JOBS", "1"))
    if not 1 <= jobs <= 3:
        raise ValueError("CI_ROW_JOBS must be between 1 and 3")
    plan = ROOT / "examples/compiler.json"
    names = NODE_WRITERS | set(ROW_ARGUMENTS) | {"operation_ident", "new_node", "parse_node", "life_new_set", "cg_local"}
    selected = [r for r in json.loads(plan.read_text()) if r["function"] in names]
    assert len(selected) == len(names) and {r["function"] for r in selected} == names
    for request in selected:
        for key in ("proofs", "contracts"):
            if key in request:
                request[key] = str(plan.parent / request[key])
    subset = work / "m1.json"
    subset.write_text(json.dumps(selected))
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", tree / "main.goose", subset, "--wasm", "-O2"],
        env={**os.environ, "GOOSEW": compiler}, text=True)
    print(output, end="", flush=True)
    receipts = [Path(line) for line in output.splitlines() if line.endswith("/receipt.json")]
    check_machine_rows(work, selected, receipts, jobs)
    fixture_checks(work, compiler)


def check_machine_rows(work, selected, receipts, jobs):
    def model_file(name):
        return "".join(word.title() for word in name.split("_")) + ".bend"

    def check_one(pair):
        request, receipt = pair
        proof = json.loads(receipt.read_text())
        name = request["function"]
        assert proof["function"] == name and {"total", "compiled", "certified"} <= proof["checks"].keys()
        assert bool(proof.get("contracts", {}).get("entry")) == ("contracts" in request)
        if name in MULTI_ROW:
            assert {"calls", "execution", "satisfiable"} <= proof["checks"].keys()
        folder = receipt.parent
        if name in ROW_ARGUMENTS:
            check_row_argument(work, folder, name)
            return
        capture.replay_rows(folder)
        if name == "new_node" or name in MULTI_ROW:
            changed_reservation(work, folder)
        shutil.copyfile(folder / "Model.bend", work / model_file(name))
        subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
        capacity(work, folder, name, proof["wasm"])
        wrong_body(work / name, folder, name, proof["wasm"])

    pairs = zip(selected, receipts, strict=True)
    if jobs == 1:
        for pair in pairs:
            check_one(pair)
        return

    # Workers only read the generated receipts. Each owns its capacity
    # directory, shortened reservation copy and model for the final fixture.
    names = [request["function"] for request in selected]
    outputs = [*names, *("short_" + path.parent.name for path in receipts),
               *(model_file(name) for name in names if name not in ROW_ARGUMENTS)]
    if len(set(outputs)) != len(outputs):
        raise ValueError("overlapping row check outputs")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        # Consume every result before fixture_checks imports the copied models.
        list(pool.map(check_one, pairs))


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        laws(Path(work))
        packed_writes(Path(work), sys.argv[1])
        machine(Path(work), sys.argv[1], Path(sys.argv[2]))
