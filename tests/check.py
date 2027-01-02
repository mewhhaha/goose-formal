"""Cross-check the real stdlib predicate, both backends and the proof boundary."""

import hashlib
import itertools
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import traceback


ROOT = Path(__file__).resolve().parents[1]
CLI = ROOT / "gooxedo"
COMPILER_PLAN = ROOT / "examples/compiler.json"
AGREED_PARTS = 3


def configure(goosew, selfhost):
    global GOOSEW, LIBRARY, SELFHOST
    GOOSEW = Path(shutil.which(goosew)).resolve()
    LIBRARY = GOOSEW.parent / "stdlib/binary.goose"
    SELFHOST = Path(selfhost)
    # Independently scheduled checks must also be able to import trusted.
    sys.path.insert(0, str(ROOT))


def phase(name, *, case=None):
    # Only phase labels, case IDs and elapsed times are recorded.
    if name and os.environ.get("GOOXEDO_TIMING"):
        from tools.ci_timing import phase as timing
        return timing(name, case=case)
    from contextlib import nullcontext
    return nullcontext()


def run(*args, **kwargs):
    with phase("node" if args[0] == "node" else None):
        return subprocess.check_output(args, **kwargs)


def verify(source, name, proofs, *options, failure=None):
    cmd = [CLI, "verify", source, name, proofs, *options]
    with phase("expected-failure" if failure else None):
        result = subprocess.run(cmd, capture_output=True, text=True)
    output = result.stdout + result.stderr
    if failure:
        if result.returncode == 0 or failure not in output:
            raise AssertionError(f"expected rejection containing {failure!r}\n{output}")
        for line in result.stderr.splitlines():
            if line.startswith("Proof directory "):
                folder = Path(line.removeprefix("Proof directory "))
                if (folder / "receipt.json").exists():
                    raise AssertionError("failed check produced a receipt")
        return output
    if result.returncode:
        raise AssertionError(output)
    return checked_folder(Path(result.stdout.splitlines()[-1]), source, name)


def checked_folder(receipt, source, name):
    record = json.loads(receipt.read_text())
    if record["function"] != name:
        raise AssertionError("wrong function in receipt")
    if "certified" not in record["checks"] or ("total" in record["checks"]) == ("partial" in record):
        raise AssertionError("receipt is missing totality or agreement")
    if record["sources_sha256"][str(source.resolve())] != hashlib.sha256(source.read_bytes()).hexdigest():
        raise AssertionError("receipt is for a different source")
    for artifact, digest in record["artifacts_sha256"].items():
        if hashlib.sha256((receipt.parent / artifact).read_bytes()).hexdigest() != digest:
            raise AssertionError(f"receipt mismatch for {artifact}")
    return receipt.parent


def batch(source, plan, only=None, options=(), jobs=None, *, optimization=2):
    cmd = [CLI, "batch", source, plan, "--wasm", f"-O{optimization}", *options]
    requests = json.loads(plan.read_text())
    if only is not None:
        # Keep paths relative to the original plan. Select each root in plan order.
        requests = [r for r in requests if r["function"] in only]
        if not only or [r["function"] for r in requests] != only:
            raise ValueError("expected a nonempty ordered subset of the batch")
        for name in only:
            cmd.extend(["--only", name])
    env = None if jobs is None else dict(os.environ, GOOXEDO_JOBS=str(jobs))
    result = subprocess.run(cmd, capture_output=True, text=True, env=env)
    if result.returncode:
        raise AssertionError(result.stdout + result.stderr)
    # Keep proof sizes and per-proof phase times for scheduling reviews.
    for line in result.stderr.splitlines():
        if line.startswith(("peak-kb ", "tree-kb ", "over-share-kb ", "case-ns bend proof:")):
            print(line, file=sys.stderr)
    output = result.stdout
    receipts = [Path(line) for line in output.splitlines() if line.endswith("/receipt.json")]
    folders = {}
    hashes = set()
    for request, receipt in zip(requests, receipts, strict=True):
        folder = checked_folder(receipt, source, request["function"])
        record = json.loads(receipt.read_text())
        module = str((source.parent / request["module"]).resolve()) if "module" in request else None
        if (record.get("module"), record["params"]) != (module, request.get("params")):
            raise AssertionError("proof points at a different module or overload")
        hashes.add((record["ir_sha256"], record["artifacts_sha256"]["Module.wasm"]))
        key = (request["function"], request["params"]) if "params" in request else request["function"]
        folders[key] = folder
    if len(hashes) != 1 or len(set(folders.values())) != len(receipts):
        raise AssertionError("expected separate proofs of the same compilation")
    return folders


def changed_resolver(work, folder):
    case = work / "wrong_address"
    shutil.copytree(folder, case)
    record = json.loads((case / "receipt.json").read_text())["wasm"]
    resolver, = [c for c in record["callees"] if c.get("name") == "$resolve"]
    if not record["empty_channels"]:
        raise AssertionError("missing resolver assumption")
    i = resolver["function_index"]
    path = case / "Target.bend"
    original = path.read_text()
    # Change the resolver to return the width of the access. The
    # encoding still matches the changed code. The byte proof must fail.
    # Separately re-encode a different high digit on the first direct
    # call while keeping the old callee, arity and its body.
    for before, after, encoded, changed, reason in [
        ("W.Get{0n},\n    W.End{}", "W.Get{1n},\n    W.End{}",
         "32n, 0n, 11n]", "32n, 1n, 11n]", "execution"),
        (f"W.Call{{W.Groups{{{i % 128}n, {i // 128}n}}",
         f"W.Call{{W.Groups{{{i % 128}n, {i // 128 - 1}n}}",
         f"16n, {128 + i % 128}n, {i // 128}n",
         f"16n, {128 + i % 128}n, {i // 128 - 1}n", "linkage"),
    ]:
        if before not in original or encoded not in original or i < 256:
            raise AssertionError("unexpected address resolver fixture")
        path.write_text(original.replace(before, after, 1).replace(encoded, changed, 1))
        fail = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                              capture_output=True, text=True)
        if not fail.returncode or reason not in fail.stdout + fail.stderr:
            raise AssertionError(f"unexpected resolver verdict: {fail}")
    print("Wrong resolver results and high call-index digits were rejected")


def record_calls(work):
    # The helper and caller use disjoint fields. Skip the unused field
    # without changing its contribution to the byte displacement.
    path = work / "projection.goose"
    path.write_text("""struct Token { code: u8, unused: i64, pending: bool }
fn carry(t: const Token&) -> bool { return t.pending; }
fn current(t: const Token&) -> i64 {
    if carry(t) { return 40; }
    return t.code;
}
export fn sample(code: u8, pending: bool) -> i64 {
    var t = Token {code, 0, pending};
    return current(t);
}
""")
    folder = verify(path, "current", ROOT / "examples/records/kind",
                    "--params", "const Token&", "--wasm", "-O0")
    run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    # A store changes the frame, even when it leaves the returned
    # value untouched. It cannot be treated as a read-only input.
    path.write_text(path.read_text().replace("const Token&", "Token&")
                    .replace("if carry(t)", "t.unused += 1; if carry(t)"))
    verify(path, "current", ROOT / "examples/records/kind", failure="expected one final result")
    print("Record reads through a direct reborrow passed and an unmodeled store was rejected")


def shared_records(work):
    proofs = ROOT / "examples/records/overlap"
    source = proofs / "intervals.goose"
    for level in ("-O0", "-O2"):
        folder = verify(source, "overlap", proofs, "--params", "const Interval&,const Interval&",
                        "--wasm", level)
        run("node", ROOT / "tests/wasm.mjs", folder)
        run(CLI, "replay", folder / "receipt.json", "--kernel-only")

    # The fields themselves do not depend on the symbolic base.
    # Swapping the two pointers must still fail the input audit.
    case = work / "swapped_pointers"
    shutil.copytree(folder, case)
    target = case / "Target.bend"
    text = target.read_text().replace("W.Record{record1,", "W.Record{temp,")
    target.write_text(text.replace("W.Record{record,", "W.Record{record1,")
                      .replace("W.Record{temp,", "W.Record{record,"))
    run("bend", "Verify.bend", "-o", "Proof.bendtt", cwd=case)
    receipt = case / "receipt.json"
    record = json.loads(receipt.read_text())
    for file in ("Target.bend", "Proof.bendtt"):
        record["artifacts_sha256"][file] = hashlib.sha256((case / file).read_bytes()).hexdigest()
    receipt.write_text(json.dumps(record))
    changed = subprocess.run([CLI, "replay", receipt, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "unexpected Target.inputs argument binding" not in changed.stderr:
        raise AssertionError(f"swapped record addresses were accepted: {changed}")
    print("Two same-type borrows passed with reordered calls and aliasing. Swapped addresses were rejected")


def record_updates(work):
    example = ROOT / "examples/records/snapshot"
    # The state model tracks only one writable record. Two outputs
    # would silently lose one update if the extractor chose either.
    pair = work / "two_outputs.goose"
    pair.write_text("struct Cell { value: i64 }\n"
                    "fn both(a: Cell&, b: Cell&) { a.value = 1; b.value = 2; }\n")
    verify(pair, "both", example, failure="expected one writable record")
    slow, fast = [verify(example / "record.goose", "set_depth", example, "--wasm", level)
                  for level in ("-O0", "-O2")]
    for folder in (slow, fast):
        run("node", ROOT / "tests/wasm.mjs", folder)
        receipt = json.loads((folder / "receipt.json").read_text())
        if not {"linear_store", "current_load"} <= receipt["checks"].keys():
            raise AssertionError("missing correspondence between the field map and memory")
    # Send the helper's store to a different *valid* same-width field.
    # The returned control state is unchanged and the overwritten value
    # is dead. The postcondition must still detect the lost snapshot.
    case = work / "lost_write"
    shutil.copytree(fast, case)
    code = case / "Target.bend"
    original = code.read_text()
    store = "W.StoreField{True{}, W.Groups{10n, 0n}}"
    if original.count(store) != 1 or original.count("55n, 3n, 10n") != 1:
        raise AssertionError("missing inlined snapshot store")
    code.write_text(original.replace(store, store.replace("10n", "1n"))
                    .replace("55n, 3n, 10n", "55n, 3n, 1n"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected field update verdict: {check}")
    print("Record writes survived direct calls and inlining. A re-encoded lost snapshot was rejected")


def changed_field(work, folder):
    case = work / "wrong_field"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    if original.count("W.Small32{37n}") != 1 or original.count("65n, 37n, 106n") != 1:
        raise AssertionError("unexpected parser field load")
    # Read the adjacent byte. It lies inside the record, but this
    # program has no right to assume that it holds the same value.
    code.write_text(original.replace("W.Small32{37n}", "W.Small32{36n}")
                    .replace("65n, 37n, 106n", "65n, 36n, 106n"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected field verdict: {check}")
    code.write_text(original)
    # Even if the signature and both digests are consistent, the
    # independent declaration walk must reject a false byte offset.
    path = case / "receipt.json"
    record = json.loads(path.read_text())
    evidence = case / "capture.json"
    capture = json.loads(evidence.read_text())
    for item in (capture["functions"][0], record["signature"]):
        item["projected"]["observed"][0]["offset"] += 1
    evidence.write_text(json.dumps(capture))
    record["artifacts_sha256"]["capture.json"] = hashlib.sha256(evidence.read_bytes()).hexdigest()
    path.write_text(json.dumps(record))
    check = subprocess.run([CLI, "replay", path, "--kernel-only"], capture_output=True, text=True)
    if not check.returncode or "inconsistent projected record fields" not in check.stderr:
        raise AssertionError(f"unexpected projected input verdict: {check}")
    print("A wrong field load and a stale record layout were rejected")


def changed_root_frame(work, folder):
    case = work / "wrong_frame_offset"
    shutil.copytree(folder, case)
    path = case / "receipt.json"
    record = json.loads(path.read_text())
    evidence = case / "capture.json"
    capture = json.loads(evidence.read_text())
    # The checked root contains pointer-sized slots. Substituting
    # their frontend offsets into the aligned frame must be caught,
    # even with the metadata and file digests updated together.
    for item in (capture["functions"][0], record["signature"]):
        owner = item["projected"]
        for field in owner["observed"]:
            i = field["ordinal"]
            owner["frame_offsets"][i] = field["offset"] = 4 * i
    evidence.write_text(json.dumps(capture))
    record["artifacts_sha256"]["capture.json"] = hashlib.sha256(evidence.read_bytes()).hexdigest()
    path.write_text(json.dumps(record))
    check = subprocess.run([CLI, "replay", path, "--kernel-only"], capture_output=True, text=True)
    if not check.returncode or "inconsistent root frame offsets" not in check.stderr:
        raise AssertionError(f"unexpected root frame verdict: {check}")
    print("Substituting frontend offsets for the Wasm root frame was rejected")


def changed_row_copy(work, folder):
    case = work / "short_row"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # The last byte is unread. A partial snapshot could pass every
    # return-value test, but must fail the full-row copy rule.
    size = "W.Small32{180n},\n    W.Step{W.Copy{}"
    encoded = "65n, 180n, 1n, 252n, 10n, 0n, 0n"
    if original.count(size) != 1 or original.count(encoded) != 1:
        raise AssertionError("unexpected type row copy")
    code.write_text(original.replace(size, size.replace("180n", "179n"))
                    .replace(encoded, encoded.replace("180n", "179n")))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected partial copy verdict: {check}")
    print("A re-encoded row copy omitting the unread final byte was rejected")


def changed_table(work, folder):
    case = work / "wrong_table"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # Keep the header read, guard and declared stride unchanged. Only the
    # scale factor of the index changes, along with its actual LEB bytes.
    scale = "W.Small32{180n},\n    W.Step{W.Mul32{}"
    encoded = "65n, 180n, 1n, 108n"
    if original.count(scale) != 1 or original.count(encoded) != 1:
        raise AssertionError("unexpected type table addressing")
    code.write_text(original.replace(scale, scale.replace("180n", "179n"))
                    .replace(encoded, encoded.replace("180n", "179n")))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected table verdict: {check}")
    code.write_text(original)
    wrong_table_layout(case)
    print("A re-encoded wrong stride and a false table column offset were rejected")


def wrong_table_layout(case, header_only=False):
    # A consistently edited receipt and capture still have to match
    # the complete row declaration on standalone replay.
    path = case / "receipt.json"
    evidence = case / "capture.json"
    record = json.loads(path.read_text())
    capture = json.loads(evidence.read_text())
    for item in (capture["functions"][0], record["signature"]):
        table = item["projected"]["observed"][0]["table"]
        if header_only:
            if table["row"] != 4 or table["columns"]:
                raise AssertionError("expected only an i32 array header")
            table["columns"].append({"name": "value", "type": 4, "offset": 0, "ordinal": 0})
        else:
            table["columns"][0]["offset"] += 8
    evidence.write_text(json.dumps(capture))
    record["artifacts_sha256"]["capture.json"] = hashlib.sha256(evidence.read_bytes()).hexdigest()
    path.write_text(json.dumps(record))
    check = subprocess.run([CLI, "replay", path, "--kernel-only"], capture_output=True, text=True)
    if not check.returncode or "inconsistent projected record fields" not in check.stderr:
        raise AssertionError(f"unexpected table layout verdict: {check}")


def unobserved_element(work, folder):
    case = work / "unobserved_element"
    shutil.copytree(folder, case)
    wrong_table_layout(case, header_only=True)
    print("An extra column in a length-only integer array receipt was rejected")


def table_contract(work, folder):
    case = work / "unchecked_row"
    shutil.copytree(folder, case)
    # Admitting id == len would allow a real out-of-bounds load.
    # Check that the proof cannot be reused under that weaker premise.
    req = case / "Requires.bend"
    original = req.read_text()
    req.write_text(original.replace("S.Lt{}", "S.Le{}"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Safety.total" not in check.stdout + check.stderr:
        raise AssertionError(f"weakened table bound was accepted: {check}")
    req.write_text(original)
    # A caller cannot silently bind a same-named parameter to a
    # different table with no matching projection.
    record = case / "receipt.json"
    rules = case / "contracts.json"
    receipt = json.loads(record.read_text())
    entry = receipt["contracts"]["entry"]
    entry["requires"][2][2][1][2] = "nodes"
    rules.write_text(json.dumps([entry]))
    receipt["artifacts_sha256"]["contracts.json"] = hashlib.sha256(rules.read_bytes()).hexdigest()
    record.write_text(json.dumps(receipt))
    check = subprocess.run([CLI, "replay", record, "--kernel-only"], capture_output=True, text=True)
    if not check.returncode or "unknown or unobserved field p.nodes" not in check.stderr:
        raise AssertionError(f"unobserved table was accepted: {check}")
    print("Off-by-one bounds and switching the precondition to an unobserved table were rejected")


def dependent_contract(work, folder):
    case = work / "dependent_contract"
    shutil.copytree(folder, case)
    req = case / "Requires.bend"
    original = req.read_text()
    # Admit type_id == len(types), retaining both earlier guards.
    prefix, comparison, suffix = original.rpartition("S.Lt{}")
    if not comparison or "G.Column{" not in suffix or "G.Widen32{" not in suffix:
        raise AssertionError("missing dependent type bound")
    req.write_text(prefix + "S.Le{}" + suffix)
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Safety.total" not in check.stdout + check.stderr:
        raise AssertionError(f"weakened type bound was accepted: {check}")
    req.write_text(original)
    # Rehash the condition after changing the column read. The new
    # column exists in the source but has no corresponding input here.
    record = case / "receipt.json"
    rules = case / "contracts.json"
    receipt = json.loads(record.read_text())
    entry = receipt["contracts"]["entry"]
    entry["requires"] = json.loads(json.dumps(entry["requires"]).replace('"type_id"', '"node"'))
    rules.write_text(json.dumps([entry]))
    receipt["artifacts_sha256"]["contracts.json"] = hashlib.sha256(rules.read_bytes()).hexdigest()
    record.write_text(json.dumps(receipt))
    check = subprocess.run([CLI, "replay", record, "--kernel-only"], capture_output=True, text=True)
    if not check.returncode or "unknown or unobserved column" not in check.stderr:
        raise AssertionError(f"unobserved column was accepted: {check}")
    print("A weakened dependent bound and an unobserved column were rejected")


def impossible_call_bound(work, folder):
    case = work / "impossible_call_bound"
    shutil.copytree(folder, case)
    req = case / "Requires.bend"
    # cg_emit_type accepts a real row. Make cg_diverges require a
    # negative index even when its caller supplies an in-bounds row.
    prefix, marker, rule = req.read_text().partition("def rules()")
    length = "G.Length{G.Member{3n, 4n}}"
    if rule.count(length) != 1:
        raise AssertionError("missing node bound in the call rule")
    req.write_text(prefix + marker + rule.replace(length, "G.Integer{0n}"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Safety.calls" not in check.stdout + check.stderr:
        raise AssertionError(f"impossible helper bound was accepted: {check}")


def changed_call_mask(work, folder):
    case = work / "changed_call_mask"
    shutil.copytree(folder, case)
    req = case / "Requires.bend"
    original = req.read_text()
    # Check bit 1 in the helper and bit 2 on entry. A symbol whose
    # address is taken can then need a type row that the caller skipped.
    before, middle, after = original.rpartition("G.Integer{4n}")
    if not middle or "S.BitAnd{32n}" not in before.partition("def rules()")[2]:
        raise AssertionError("missing optimizer flag test")
    req.write_text(before + "G.Integer{2n}" + after)
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Safety.calls" not in check.stdout + check.stderr:
        raise AssertionError(f"helper mask change was accepted: {check}")
    req.write_text(original)
    # A consistently rehashed, well-typed condition must still agree
    # with the actual term checked by the kernel.
    record = case / "receipt.json"
    rules = case / "contracts.json"
    receipt = json.loads(record.read_text())
    scope = receipt["contracts"]
    helper = scope["calls"][0]
    helper["requires"] = json.loads(json.dumps(helper["requires"]).replace('"flags"], 4]', '"flags"], 2]'))
    rules.write_text(json.dumps([scope["entry"], {k: v for k, v in helper.items() if k != "index"}]))
    receipt["artifacts_sha256"]["contracts.json"] = hashlib.sha256(rules.read_bytes()).hexdigest()
    record.write_text(json.dumps(receipt))
    check = subprocess.run([CLI, "replay", record, "--kernel-only"], capture_output=True, text=True)
    if not check.returncode or "unexpected rules definition" not in check.stderr:
        raise AssertionError(f"altered mask in saved contract was accepted: {check}")
    print("Changing the callee's flag mask failed the call proof and standalone replay")


def changed_restore(work, folder):
    case = work / "bad_restore"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # Replace the first saved empty channel list with a nonzero
    # value and update the corresponding Wasm instruction bytes.
    restore = "W.Get{5n},\n    W.Step{W.RestoreAliases{}"
    encoded = "32n, 5n, 36n, 11n"
    if original.count(restore) != 2 or original.count(encoded) != 2:
        raise AssertionError("unexpected inlined channel save/restore")
    code.write_text(original.replace(restore, restore.replace("Get{5n}", "True32{}"), 1)
                    .replace(encoded, "65n, 1n, 36n, 11n", 1))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"wrong channel restore was accepted: {check}")
    print("A nonempty channel restore after an inlined lookup was rejected")


def changed_threshold(work, folder):
    case = work / "bad_threshold"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # Lower the 16-bit cutoff to 15 bits. Keep the executable model
    # and signed LEB in agreement so only the semantics can reject it.
    if original.count("W.Power64{16n}") != 1 or original.count("66n, 128n, 128n, 4n") != 1:
        raise AssertionError("unexpected two-byte prefix threshold")
    code.write_text(original.replace("W.Power64{16n}", "W.Power64{15n}")
                    .replace("66n, 128n, 128n, 4n", "66n, 128n, 128n, 2n"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"wrong length threshold was accepted: {check}")
    print("A re-encoded 15-bit cutoff for the 16-bit length field was rejected")


def changed_cursor_guard(work, folder):
    case = work / "bad_cursor_guard"
    shutil.copytree(folder, case)
    guard = case / "Requires.bend"
    original = guard.read_text()
    # With at = -1 and end = 0, an unsigned comparison would let
    # the caller skip the required token bounds check.
    if original.count("S.SignedLt{}") != 1:
        raise AssertionError("missing signed cursor condition")
    guard.write_text(original.replace("S.SignedLt{}", "S.Lt{}"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Safety.total" not in check.stdout + check.stderr:
        raise AssertionError(f"unsigned cursor guard was accepted: {check}")
    print("An unsigned replacement for the signed token cursor test was rejected")


def changed_column_width(work, folder):
    case = work / "bad_column_width"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # Reading an adjacent field as well would preserve the flags'
    # low bits. A value-only runtime test could miss this wrong load.
    load = "W.Load32{0n},\n    W.Step{W.Small32{6n}"
    if original.count(load) != 1 or original.count("40n, 2n, 0n, 65n, 6n") != 1:
        raise AssertionError("unexpected optimizer flags load")
    code.write_text(original.replace(load, load.replace("W.Load32{0n}", "W.Load64{}"))
                    .replace("40n, 2n, 0n, 65n, 6n", "41n, 3n, 0n, 65n, 6n"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"wrong column load width was accepted: {check}")
    print("A re-encoded eight-byte load at a four-byte column was rejected")


def changed_list(work, folder):
    import pair_writes
    pair_writes.check_push(folder, json.loads((folder / "receipt.json").read_bytes()))


def changed_distance(work, folder):
    import diagnostic_sweep
    import diagnostic_total
    import diagnostic_trip_backend
    import diagnostic_trip_columns
    record = json.loads((folder / "receipt.json").read_text())
    assert record["verdict"] == "ALL PROOFS CHECK"
    assert set(record["claims"]) == {"answer"} and "contracts" in record
    assert "partial" not in record and "assumes" not in record
    assert {"translation", "preservation", "total", "satisfiable",
            "execution", "compiled", "certified"} <= record["checks"].keys()
    case = work / "changed_distance"
    case.mkdir()
    book = (folder / "Proof.bendtt").read_text()
    diagnostic_trip_backend.audit_receipt(book, (folder / "Module.wasm").read_bytes())
    diagnostic_trip_backend.reject_initial(case, book)
    diagnostic_total.reject_changes(case, book)
    diagnostic_sweep.reject_steps(case, book, bindings=True)
    diagnostic_trip_columns.reject_changes(case, book, diagnostic_trip_backend.symbol)


def changed_live(work, folder):
    import pair_writes
    pair_writes.check_live(folder)


def changed_mark_limit(work, folder):
    case = work / "mark_past_end"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # Admit index == length in both the decoded guard and its actual Wasm byte.
    encoded = "66n, 32n, 136n, 83n, 5n"
    if original.count("W.LtS64{}") != 1 or original.count(encoded) != 1:
        raise AssertionError("unexpected mark upper bound")
    code.write_text(original.replace("W.LtS64{}", "W.LeS64{}")
                    .replace(encoded, encoded.replace("83n", "87n")))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected mark bound verdict: {check}")
    print("A re-encoded one-past-end mark guard was rejected")


def changed_epoch(work, folder):
    case = work / "double_epoch"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # Advancing by two leaves all sentinel stores and flags unchanged.
    # Change the encoded immediate as well, so only execution can catch it.
    add = "W.Const64{1n},\n    W.Step{W.Add64{}"
    encoded = "66n, 1n, 124n"
    if original.count(add) != 1 or original.count(encoded) != 1:
        raise AssertionError("unexpected epoch increment")
    code.write_text(original.replace(add, add.replace("1n", "2n"))
                    .replace(encoded, "66n, 2n, 124n"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected epoch increment verdict: {check}")
    print("A re-encoded double increment of the validation epoch was rejected")


def changed_extension(work, folder, local=3, occurrences=2):
    case = work / f"zero_extend_{local}"
    shutil.copytree(folder, case)
    code = case / "Target.bend"
    original = code.read_text()
    # Leave the index checks intact and change just the returned i32.
    store = f"W.ExtendS32{{}},\n    W.Step{{W.Set{{{local}n}}"
    encoded = f"172n, 33n, {local}n"
    if original.count(store) != occurrences or original.count(encoded) != occurrences:
        raise AssertionError("unexpected signed field conversion")
    code.write_text(original.replace(store, store.replace("ExtendS32", "Extend32"), 1)
                    .replace(encoded, f"173n, 33n, {local}n", 1))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"zero-extended type ID was accepted: {check}")
    print("A zero-extended signed type ID was rejected")


def changed_bulk_write(work, folder):
    case = work / "wrong_bulk_write"
    shutil.copytree(folder, case)
    # Point the last memory.copy at the *end* of the reservation. Even
    # a matching encoding law cannot establish the execution theorem.
    path = case / "Target.bend"
    original = path.read_text()
    dest = "W.Get{6n},\n    W.Step{W.Get{8n},\n    W.Step{W.Wrap64{},\n    W.Step{W.Get{2n},\n    W.Step{W.Copy{}"
    encoded = "32n, 6n, 32n, 8n, 167n, 32n, 2n, 252n, 10n, 0n, 0n"
    if original.count(dest) != 1 or original.count(encoded) != 1:
        raise AssertionError("wb_copy layout changed")
    path.write_text(original.replace(dest, dest.replace("6n", "7n")).replace(encoded, encoded.replace("6n", "7n")))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "Location: execution" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected bulk write proof result: {result}")
    path.write_text(original)
    # The last occurrence in this build is the byte array in the data
    # section. Change its second byte without touching any instructions.
    module = case / "Module.wasm"
    contents = bytearray(module.read_bytes())
    literal = bytes([0xfc, 10, 0, 0])
    offset = contents.rindex(literal)
    contents[offset + 1] = 11
    module.write_bytes(contents)
    path = case / "receipt.json"
    receipt = json.loads(path.read_text())
    receipt["artifacts_sha256"]["Module.wasm"] = hashlib.sha256(contents).hexdigest()
    for expected in ("saved literal differs", "unexpected Target.inputs argument binding"):
        path.write_text(json.dumps(receipt))
        changed = subprocess.run([CLI, "replay", path, "--kernel-only"], capture_output=True, text=True)
        if not changed.returncode or expected not in changed.stderr:
            raise AssertionError(f"unexpected static data replay result: {changed}")
        # Updating the metadata as well must still fail against BendTT.
        receipt["wasm"]["static_data"]["bytes"][1] = 11
    print("A shifted bulk write and a changed Wasm data segment were rejected")


def changed_accumulator_type(work, folder):
    # The annotation has its own token in the file, but no expression
    # row. Keep every captured token at exactly the same byte offset.
    case = work / "wrong_accumulator"
    shutil.copytree(folder, case)
    receipt = case / "receipt.json"
    data = json.loads(receipt.read_text())
    path = case / "Sources.json"
    files = json.loads(path.read_text())
    key = str(list(data["sources_sha256"]).index(data["module"]))
    original = "var hash: u32 = 2166136261;"
    if files[key].count(original) != 1:
        raise AssertionError("unexpected byte hash declaration")
    files[key] = files[key].replace(original, original.replace("u32", "u64"))
    path.write_text(json.dumps(files) + "\n")
    data["sources_sha256"][data["module"]] = hashlib.sha256(files[key].encode()).hexdigest()
    data["artifacts_sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    receipt.write_text(json.dumps(data))
    result = subprocess.run([CLI, "replay", receipt, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "bytes_hash differs from checked syntax" not in result.stderr:
        raise AssertionError(f"unexpected accumulator annotation verdict: {result}")
    print("A changed accumulator width with matching file hashes was rejected")


def oversized_decimal(work, folder):
    # The unsigned literal and its out-of-range alias have the same low
    # bits and the same number of digits. Update both copies of the token
    # as well as the source, preserving the original signed IR field.
    case = work / "oversized_decimal"
    shutil.copytree(folder, case)
    receipt = case / "receipt.json"
    data = json.loads(receipt.read_text())
    original = "11400714819323198485"
    other = str(int(original) + (1 << 64))
    for name in ("Sources.json", "capture.json", "CheckedRows.json"):
        path = case / name
        raw = path.read_text()
        if original not in raw:
            raise AssertionError(f"missing multiplier in {name}")
        path.write_text(raw.replace(original, other))
        data["artifacts_sha256"][name] = hashlib.sha256(path.read_bytes()).hexdigest()
    files = json.loads((case / "Sources.json").read_text())
    key = str(list(data["sources_sha256"]).index(data["module"]))
    data["sources_sha256"][data["module"]] = hashlib.sha256(files[key].encode()).hexdigest()
    receipt.write_text(json.dumps(data))
    result = subprocess.run([CLI, "replay", receipt, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "node_extra_bucket differs from checked syntax" not in result.stderr:
        raise AssertionError(f"unexpected unsigned literal verdict: {result}")
    print("A decimal multiplier enlarged by 2^64 with matching tokens and hashes was rejected")


def changed_token_start(work, folder):
    # Read end twice and adjust the encoded bytes to match. The returned
    # view is always empty on a successful lookup, even for nonempty spans.
    case = work / "wrong_token_start"
    shutil.copytree(folder, case)
    path = case / "Target.bend"
    original = path.read_text()
    operand = "W.Small32{8n}"
    encoded = "65n, 8n, 106n, 65n, 4n"
    if original.count(operand) != 1 or original.count(encoded) != 1:
        raise AssertionError("unexpected token start address")
    changed = original.replace(operand, "W.Small32{12n}")
    path.write_text(changed.replace(encoded, encoded.replace("8n", "12n")))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "Location: Target.execution" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected token slice proof result: {result}")
    print("A re-encoded load of the token end in place of its start was rejected")


def changed_slot_hash(work, folder):
    from changes import reject_wasm
    from trusted import contracts, kernel

    args = {"bytes": ("bytes", 1), "number": ("i64", 0)}
    for wrong in ([], ["missing"], ["number"], [1], ["bytes", "bytes"], [["len", "bytes"]]):
        try:
            contracts.condition(["fnv1a32", *wrong], args)
        except ValueError as exc:
            assert "byte slice parameter" in str(exc), exc
        else:
            raise AssertionError(f"accepted malformed FNV-1a input {wrong!r}")

    capture = json.loads((folder / "capture.json").read_bytes())
    rules = contracts.read_contracts(folder / "contracts.json", capture)
    proof = (folder / "Proof.bendtt").read_text()
    encode = kernel.contract_nat, kernel.constructor
    rules.audit(proof, *encode)
    entry = contracts.render(rules.entry, encode)
    # Pin the two constants independently of the contract translator.
    for groups in ([69, 59, 114, 8, 8], [19, 3, 0, 8]):
        value = kernel.vector(kernel.nat(x) for x in groups)
        assert entry.count(value) == 1
        altered = entry.replace(value, kernel.vector(kernel.nat(x) for x in [groups[0] ^ 1, *groups[1:]]))
        try:
            rules.audit(proof.replace(entry, altered), *encode)
        except ValueError as exc:
            assert "unexpected entry definition" in str(exc), exc
        else:
            raise AssertionError("accepted a changed FNV-1a contract")

    record = json.loads((folder / "receipt.json").read_bytes())
    # This is the execution proof's first equality against the emitted code.
    reject_wasm(folder, record, [("change offset basis", "41c5bbf28878", "41c4bbf28878"),
                                 ("change prime", "4193838008", "4192838008")], "BACKEND.initial_code_same")


def changed_compiler_code(work, folder, name):
    # Also re-encode the change so encoding and linkage still hold.
    case = work / f"wrong_{name}_code"
    shutil.copytree(folder, case)
    path = case / "Target.bend"
    original = path.read_text()
    if name == "bytes_hash":
        # Change the top group of the initial hash and its signed LEB.
        literal = "W.Literal32{[69n, 59n, 114n, 8n, 8n]}"
        encoded = "65n, 197n, 187n, 242n, 136n, 120n"
        if original.count(literal) != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected FNV offset basis")
        modified = original.replace(literal, literal.replace("8n]}", "9n]}"))
        modified = modified.replace(encoded, encoded.replace("120n", "121n"))
        location = "enter"
    elif name == "lin_scope_is_inside":
        # Exit after loading just one parent instead of testing it.
        edge = "W.Set{6n},\n    W.Step{W.Br{0n}"
        encoded = "41n, 3n, 0n, 33n, 6n, 12n, 0n"
        if original.count(edge) != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected parent walk backedge")
        modified = original.replace(edge, edge.replace("Br{0n}", "Br{1n}"))
        modified = modified.replace(encoded, encoded[:-2] + "1n")
        location = "stop"
    elif name == "node_extra_slot":
        # Invert the occupied-row test and its opcode together.
        encoded = "172n, 32n, 1n, 81n, 11n, 69n"
        if original.count("W.Eq64{}") != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected signed key comparison")
        modified = original.replace("W.Eq64{}", "W.Ne64{}").replace(encoded, encoded.replace("81n", "82n"))
        location = "stop"
    elif name == "operation_value_type":
        # Follow a different type tag while preserving code and byte agreement.
        tag = "W.Const64{7n}"
        encoded = "66n, 7n, 81n"
        if original.count(tag) != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected reference tag")
        modified = original.replace(tag, "W.Const64{8n}").replace(encoded, "66n, 8n, 81n")
        location = "stop"
    elif name == "cg_memo_bits":
        # Reading a different predicate must break semantic agreement.
        encoded = "66n, 2n, 32n, 2n, 126n, 135n"
        if original.count("W.Const64{2n}") != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected predicate multiplier")
        modified = original.replace("W.Const64{2n}", "W.Const64{3n}")
        modified = modified.replace(encoded, "66n, 3n, 32n, 2n, 126n, 135n")
        location = "Target.execution"
    elif name == "life_mask_has":
        # The reserved index 62 must match only the all-ones sentinel.
        encoded = "66n, 62n, 83n"
        if original.count("W.Const64{62n}") != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected lifetime mask cutoff")
        modified = original.replace("W.Const64{62n}", "W.Const64{63n}")
        modified = modified.replace(encoded, "66n, 63n, 83n")
        location = "Target.execution"
    elif name == "ws_restore_prog_scalars":
        # Load the source declaration index instead of the program entry.
        encoded = "65n, 40n, 106n, 65n, 8n"
        if original.count("W.Small32{40n}") != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected saved entry offset")
        modified = original.replace("W.Small32{40n}", "W.Small32{48n}")
        modified = modified.replace(encoded, "65n, 48n, 106n, 65n, 8n")
        location = "Target.execution"
    elif name in ("cache_rotr32", "cache_rotl64"):
        # A wrong complementary shift is still well-typed and re-encodes.
        narrow = name == "cache_rotr32"
        literal = "W.Small32{32n}" if narrow else "W.Const64{64n}"
        encoded = "65n, 32n, 32n" if narrow else "66n, 192n, 0n"
        if original.count(literal) != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected rotation width")
        modified = original.replace(literal, "W.Small32{33n}" if narrow else "W.Const64{65n}")
        modified = modified.replace(encoded, "65n, 33n, 32n" if narrow else "66n, 193n, 0n")
        location = "Target.execution"
    elif name == "cc_memo_get2":
        encoded = "118n, 65n, 3n, 113n"
        if original.count("W.Shr32{}") != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected flag shift")
        modified = original.replace("W.Shr32{}", "W.Shl32{}").replace(encoded, "116n, 65n, 3n, 113n")
        location = "Target.execution"
    elif name == "same_name":
        # Admit a zero key on the left. The other token can then
        # bypass spelling comparison even though the first lacks a key.
        test, encoded = "W.LeS32{}", "65n, 0n, 76n, 13n, 0n"
        if original.count(test) != 2 or original.count(encoded) != 2:
            raise AssertionError("unexpected interned key checks")
        modified = original.replace(test, "W.LtS32{}", 1)
        modified = modified.replace(encoded, encoded.replace("76n", "72n"), 1)
        location = "read_both"
    elif name == "token_is":
        # Change only the second loop. Advancing two bytes per step
        # can miss a difference inside an otherwise valid interval.
        head, op, tail = original.rpartition("W.Const64{1n}")
        before, encoded, after = tail.rpartition("66n, 1n, 124n")
        if not op or not encoded or head.count(op) != 1 or before.count(encoded) != 1:
            raise AssertionError("unexpected inlined token loop")
        modified = head + "W.Const64{2n}" + before + "66n, 2n, 124n" + after
        location = "step"
    elif name == "same_bytes":
        # Skip every other byte while retaining the two load checks.
        encoded = "66n, 1n, 124n"
        if original.count("W.Const64{1n}") != 1 or original.count(encoded) != 1:
            raise AssertionError("unexpected byte loop increment")
        modified = original.replace("W.Const64{1n}", "W.Const64{2n}").replace(encoded, "66n, 2n, 124n")
        location = "stop"
    elif name == "wb_s_width":
        # Changing the second shift drops sign extension at the back edge.
        head, op, tail = original.rpartition("W.ShrS64{}")
        if not op or head.count(op) != 1 or tail.count("66n, 7n, 135n") != 1:
            raise AssertionError(f"{name} shifts changed")
        modified = head + "W.Shr64{}" + tail.replace("66n, 7n, 135n", "66n, 7n, 136n")
        location = "emitted"
    else:
        encoded = {"wb_u": "82n, 13n, 0n, 12n, 3n", "wb_s": "82n, 5n, 65n, 0n, 11n, 11n"}[name]
        if original.count("W.Ne64{}") != 1 or original.count(encoded) != 1:
            raise AssertionError(f"{name} exit changed")
        modified = original.replace("W.Ne64{}", "W.Eq64{}").replace(encoded, encoded.replace("82n", "81n"))
        location = "step"
    path.write_text(modified)
    # A failed symbolic equality can print a large expanded proof term.
    with tempfile.TemporaryFile() as output:
        check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                               stdout=output, stderr=subprocess.STDOUT)
        output.seek(max(0, output.tell() - 2048))
        tail = output.read().decode(errors="replace")
    if not check.returncode or f"Location: {location}" not in tail:
        raise AssertionError(f"unexpected compiler proof result: {tail}")
    print(f"A re-encoded change to {name} was rejected")


def unchecked_probe(work, folder):
    case = work / "full_table"
    shutil.copytree(folder, case)
    # Positive length alone admits a full table with no matching key.
    req = case / "Requires.bend"
    condition = "G.OpenTable{0n, 6n, 0n, 8n}"
    if req.read_text().count(condition) != 1:
        raise AssertionError("missing probe condition")
    positive = "G.Binary{S.SignedGt{}, G.Length{G.Member{0n, 6n}}, G.Integer{0n}}"
    req.write_text(req.read_text().replace(condition, positive))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Safety.total" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected probe verdict: {(check.stdout + check.stderr)[-512:]}")
    print("A weakened probe contract admitting a full table was rejected")


def unchecked_links(work, folder):
    case = work / "cyclic_scope"
    shutil.copytree(folder, case)
    shutil.copyfile(ROOT / "tests/sentinel.bend", case / "sentinel.bend")
    run("bend", "sentinel.bend", "--verdict", cwd=case)
    # Checking only the starting row admits parent cycles. Ensure the
    # proof cannot be reused without the ordering premise.
    req = case / "Requires.bend"
    original = req.read_text()
    condition = "G.Earlier{0n, 7n, 0n, False{}}"
    if original.count(condition) != 1:
        raise AssertionError("missing parent order check")
    req.write_text(original.replace(condition, "G.Boolean{True{}}"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Safety.total" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected cyclic scope verdict: {check}")
    print("A weakened scope contract admitting parent cycles was rejected")


def changed_signature(work, folder):
    # Work directly on the saved proof. This exercises the standalone
    # kernel and avoids elaborating the whole loop for a diagnostic.
    sys.path.insert(0, str(ROOT))
    from trusted.kernel import constructor, kernel_check, nat, vector
    sys.path.pop(0)

    def operand(index):
        return constructor("Wasm_3a_Get", nat(index)) + ", ((.Wasm_3a_Step, ((.Wasm_3a_Count64, ()),"

    book = (folder / "Proof.bendtt").read_text()
    header, start, body = book.partition("Target_3a_code : ")
    code, end, rest = body.partition("\n\n")
    target = json.loads((folder / "receipt.json").read_text())["wasm"]
    data = (folder / "Module.wasm").read_bytes()[target["instruction_offset"]:target["end_offset"]]
    # Keep both copies. Give the second length encoder the parameter
    # list instead of the result list. Change the encoding law to match.
    pattern = bytes([32, 2, 66, 32, 136, 16])
    if code.count(operand(2)) != 1 or data.count(pattern) != 1:
        raise AssertionError("wb_signature length operands changed")
    modified = header + start + code.replace(operand(2), operand(1)) + end + rest
    changed = data.replace(pattern, bytes([32, 1, 66, 32, 136, 16]))
    case = work / "wrong_signature_length"
    case.mkdir()
    (case / "Proof.bendtt").write_text(modified.replace(vector(map(nat, data)), vector(map(nat, changed))))
    try:
        kernel_check(case)
    except ValueError as error:
        if "In BACKEND_3a_program:" not in str(error) or "In Target_3a_encoding:" in str(error):
            raise
    else:
        raise AssertionError("wb_signature wrote the parameter count in both fields")
    print("A re-encoded signature with the parameter count in both fields was rejected")


def changed_reservation(work, folder):
    import frame_allocation
    frame_allocation.check(folder / "Module.wasm")
    case = work / "wrong_capacity"
    shutil.copytree(folder, case)
    path = case / "receipt.json"
    receipt = json.loads(path.read_text())
    # Remove the input length, leaving only the zero fixed reservation.
    # Otherwise this could claim success with no space for the append.
    del receipt["wasm"]["spare_lengths"]
    path.write_text(json.dumps(receipt))
    result = subprocess.run([CLI, "replay", path, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "unexpected Target.inputs argument binding" not in result.stderr:
        raise AssertionError(f"ignored the variable part of the reservation: {result}")
    print("A slice copy with its input length omitted from the reservation was rejected")


def changed_scratch(work, folder):
    case = work / "missing_scratch"
    shutil.copytree(folder, case)
    path = case / "receipt.json"
    receipt = json.loads(path.read_text())
    del receipt["wasm"]["scratch_bytes"]
    receipt["checks"]["scratch_bytes"] = 0
    path.write_text(json.dumps(receipt))
    result = subprocess.run([CLI, "replay", path, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "scratch reservation differs" not in result.stderr:
        raise AssertionError(f"ignored the missing scratch reservation: {result}")
    print("Omitting a linked writer's scratch allowance was rejected")


def division_laws(work):
    sys.path.insert(0, str(ROOT))
    from trusted import division
    from trusted.layout import layout
    sys.path.pop(0)
    source = ROOT / "tests/division.goose"
    binary = work / "division.wasm"
    for level in ("-O0", "-O2"):
        report = json.loads(run(CLI, "frontend", "--source", source, "--prove-division", level, "--json"))
        receipt = Path(report["division"])
        run(CLI, "replay", receipt)
        run(GOOSEW, "--library", level, source, "-o", binary)
        subprocess.run(["node", ROOT / "tests/division.mjs", receipt, binary], check=True)
        proof = json.loads(receipt.read_bytes())
        raw = binary.read_bytes()
        for entry in proof["bodies"].values():
            info = entry["info"]
            mod, unsigned = proof["shapes"][entry["proof"]]
            start, end = info["instruction_offset"], info["end_offset"]
            body = raw[start:end]
            # Change signedness without changing the operand stack type.
            opcode = 0x7f + 2*mod + unsigned
            old = bytes([0x20, 3, opcode])
            new = bytes([0x20, 3, opcode + (-1 if unsigned else 1)])
            assert body.count(old) == 1
            changed = raw[:start] + body.replace(old, new) + raw[end:]
            run("node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))", input=changed)
            try:
                division.machine(layout(changed), info["function_index"], mod, unsigned)
            except ValueError as exc:
                if "expected Div" in str(exc) or "expected Rem" in str(exc):
                    continue
                raise
            raise AssertionError("incorrect division opcode accepted")
    print("Both Wasm builds rejected reversed division and remainder signedness")


def growth_laws(work):
    project = work / "growth-laws"
    project.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, project / path.name)
    run("bend", "Growth.bend", "--verdict", cwd=project)
    path = project / "Growth.bend"
    original = path.read_text()
    stale = original.replace("W.Frontier{1n+cursor,cap}", "W.Frontier{cursor,cap}")
    if stale == original:
        raise AssertionError("missing grow cursor publication")
    path.write_text(stale)
    check = subprocess.run(["bend", "Growth.bend", "--verdict"], cwd=project,
                           text=True, capture_output=True)
    if not check.returncode or "one_more" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected stale cursor verdict: {check}")
    print("Reserved growth passed for arbitrary lengths and a stale cursor failed")

    # The model must distinguish enough room from one missing slot.
    path = project / "Resize.bend"
    run("bend", path.name, "--verdict", cwd=project)
    path.write_text(path.read_text().replace("Nat.add(gap(n,target(t)),r)) : Outcome}",
                                             "Nat.add(pred(gap(n,target(t))),r)) : Outcome}"))
    check = subprocess.run(["bend", path.name, "--verdict"], cwd=project, text=True, capture_output=True)
    if not check.returncode or "postcondition" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected capacity verdict: {check}")
    print("Bend rejected a growth guarantee with one missing slot")

    path = project / "Buffer.bend"
    original = path.read_text()
    for before, after, theorem in (
        ("Published{1n+v,n,", "Published{v,n,", "retired"),
        ("allocate(acquire(True{},readers,writer),", "allocate(True{},", "suspended"),
        ("L.Then{L.Call{0n,L.Write{used}}", "L.Then{L.Call{1n,L.Write{used}}", "moved"),
    ):
        path.write_text(original.replace(before, after))
        result = subprocess.run(["bend", path.name, "--verdict"], cwd=project, text=True, capture_output=True)
        if not result.returncode or f"Location: {theorem}" not in result.stdout + result.stderr:
            raise AssertionError(result)
    print("Bend rejected stale views, conflicting loans and a displaced relocation copy")


def compiler_driver(work, name, modules, cases):
    project = work / name
    project.mkdir()
    for module in modules:
        shutil.copyfile(SELFHOST / module, project / module)
    driver = project / f"{name}.goose"
    shutil.copyfile(ROOT / "tests" / driver.name, driver)
    for level in ("-O0", "-O2"):
        wasm = project / f"{name}{level}.wasm"
        run(GOOSEW, driver, "--library", level, "-o", wasm)
        run("node", "-e", """const mod = new WebAssembly.Module(require("fs").readFileSync(process.argv[1]));
const imports = {};
for (const {module, name} of WebAssembly.Module.imports(mod)) {
  (imports[module] ??= {})[name] = () => { throw Error(name); };
}
for (const args of JSON.parse(process.argv[2])) {
  const instance = new WebAssembly.Instance(mod, imports);
  const code = instance.exports.check(...args.map(BigInt));
  if (code !== 0n) throw Error(process.argv[1] + " check " + code + " for " + args);
}""", wasm, json.dumps(cases), timeout=30)


def interner(work):
    # These are type-correct edits. A receipt for the original producer
    # must not be issued for either variant.
    model = (SELFHOST / "model.goose").read_text()
    source = work / "changed_interner.goose"
    clear = "p.ident_table.clear();"
    resize = "p.ident_table.resize(new_size, 0);"
    for old, new in (("text_start = entry;", "text_start = entry + 1;"),
                     (clear + "\n        " + resize, resize + "\n        " + clear)):
        if model.count(old) != 1:
            raise AssertionError("unexpected interner template")
        source.write_text(model.replace(old, new))
        result = subprocess.run([CLI, "frontend", "--source", source, "--prove-interner"],
                                text=True, capture_output=True)
        if not result.returncode or "intern_ident differs from the verified source template" not in result.stderr:
            raise AssertionError(result)
    case = work / "changed_producer"
    case.mkdir()
    for library in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(library, case / library.name)
    producer = case / "Producer.bend"
    original = producer.read_text()
    for before, after, theorem in (
        ("ScratchAbort{size,m,n,rows}", "ScratchAbort{0n,B.Cleared{},n,rows}", "dispatch"),
        ("I.Hit{rep}: Committed{size,m,n,", "I.Hit{rep}: Committed{size,m,1n+n,", "success"),
    ):
        producer.write_text(original.replace(before, after, 1))
        result = subprocess.run(["bend", producer.name, "--verdict"], cwd=case, text=True, capture_output=True)
        if not result.returncode or f"Location: {theorem}" not in result.stdout + result.stderr:
            raise AssertionError(result)
    producer.write_text(original)
    print("Rejected changed duplicate ID and reversed allocation order")
    # Default allocation, immediate growth, growth on a duplicate and
    # a large enough initial table to keep every insertion in place.
    compiler_driver(work, "interner", ["model.goose"], [[n] for n in (0, 1, 2, 4, 8, 16, 32)])
    print("Both Wasm builds retained identifier IDs and occupancy across seven initial capacities")


def compiler_reads(work):
    scope = work / "reads"
    scope.mkdir()
    for path in SELFHOST.glob("*.goose"):
        shutil.copyfile(path, scope / path.name)
    source = scope / "reads.goose"
    shutil.copyfile(ROOT / "tests" / source.name, source)
    for level in ("-O0", "-O2"):
        report = run(CLI, "frontend", "--source", source, "--wasm", "--prove-reads", "--prove-writes", level, "--json")
        (scope / "report.json").write_bytes(report)
        binary = scope / "Module.wasm"
        run(GOOSEW, "--library", level, source, "-o", binary)
        subprocess.run(["node", ROOT / "tests/reads.mjs", scope / "report.json", binary], check=True)


def moved_loads(work):
    import hoists

    scope = work / "hoists"
    scope.mkdir()
    hoists.check(scope, GOOSEW, SELFHOST)


def growth(work):
    for level in ("-O0", "-O2"):
        extra = ["--prove-control", "--prove-casts", "--prove-interner",
                 "--prove-shifts", "--prove-bitwise"] if level == "-O2" else []
        report = json.loads(run(CLI, "frontend", "--source", SELFHOST / "main.goose",
                                "--tree", SELFHOST, "--prove-growth", "--prove-cursor", "--prove-stamp",
                                "--prove-summary", "--prove-append", "--prove-lexer", "--prove-precedence", "--prove-division",
                                *extra, level, "--json"))
        subprocess.run(["node", ROOT / "tests/interner.mjs", report["growth"]], check=True)
        subprocess.run([sys.executable, ROOT / "tests/float_fold.py", report["division"],
                        Path(report["growth"]).with_name("Module.wasm"), GOOSEW], check=True)
        subprocess.run(["node", ROOT / "tests/keywords.mjs", report["growth"],
                        report["lexer"], report["precedence"]], check=True)
        subprocess.run([sys.executable, ROOT / "tests/precedence.py", report["growth"],
                        report["precedence"]], check=True)
        subprocess.run([sys.executable, ROOT / "tests/stamp.py", report["growth"]], check=True)
        subprocess.run([sys.executable, ROOT / "tests/cursor.py", report["cursor"],
                        Path(report["growth"]).with_name("Module.wasm")], check=True)
        subprocess.run(["node", ROOT / "tests/append.mjs", report["append"],
                        Path(report["growth"]).with_name("Module.wasm")], check=True)
        subprocess.run([sys.executable, ROOT / "tests/summary.py", report["summary"],
                        Path(report["growth"]).with_name("Module.wasm")], check=True)
        subprocess.run([sys.executable, ROOT / "tests/resize.py", report["growth"]], check=True)
        if extra:
            run(CLI, "replay", report["interner"])
            subprocess.run(["node", ROOT / "tests/wordops.mjs", GOOSEW, work,
                            report["shifts"], report["bitwise"]], check=True)
            subprocess.run([sys.executable, ROOT / "tests/mixed_bits.py", GOOSEW, work / "wordops.goose",
                            report["bitwise"]], check=True)
            subprocess.run([sys.executable, ROOT / "tests/detached.py", GOOSEW], check=True)
            subprocess.run(["node", ROOT / "tests/casts.mjs", GOOSEW, work, report["casts"]], check=True)
            subprocess.run([sys.executable, ROOT / "tests/control.py", report["control"]], check=True)
    compiler_driver(work, "growth", ["model.goose", "parallel.goose"],
                    [[0, 0], [0, 1], [9, 9], [7, -1], [257, 3], [7, 8193], [8193, 65537], [65537, 131091]])
    print("Both Wasm builds of gp_grow_u8 preserved old bytes, zeroed new bytes and left a separate array intact")


def relocation_failures(work, folder):
    case = work / "wrong_relocation"
    case.mkdir()
    for path in folder.glob("*.bend"):
        shutil.copyfile(path, case / path.name)
    for module, before, after, obligation in (
        ("Relocation", "I.Masked{Z.weight(k),Z.mask(k)}", "I.Masked{Z.mask(k),Z.mask(k)}", "place"),
        ("Relocation", "case I.Hit{rep}: 1n+rep", "case I.Hit{rep}: 1n+i", "hit"),
        ("Capacity", "Nat.is_lt(n,Z.twice(1n+count))", "Nat.is_lt(n,Z.twice(count))", "space"),
        ("Occupancy", "case I.Hit{rep}: count", "case I.Hit{rep}: 1n+count", "exact"),
        ("Buckets", "PutSlot{mem,at,1n+i}", "PutSlot{mem,at,i}", "apply"),
        ("Buckets", "H.push(get(mem,i),collect(i,mem))", "H.push(get(mem,1n+i),collect(i,mem))", "scan_step"),
        ("Buckets", "Nat.is_eq(h,saved(c,rep))", "Nat.is_eq(h,1n+saved(c,rep))", "passes"),
    ):
        source = case / (module + ".bend")
        original = source.read_text()
        if original.count(before) != 1:
            raise AssertionError(f"unexpected relocation proof for {obligation}")
        source.write_text(original.replace(before, after))
        result = subprocess.run(["bend", source.name, "--verdict"], cwd=case,
                                capture_output=True, text=True)
        source.write_text(original)
        if not result.returncode or f"Location: {obligation}" not in result.stdout + result.stderr:
            raise AssertionError(f"unexpected relocation verdict: {result}")
    print("Bend rejected changes to the probe circuit, numbering, occupancy, bucket scan, stored ID and hash comparison")


def source_predicate(work, folder, name):
    options = [] if name == "lex_digit" else ["--wasm"]
    run(CLI, "predicate", folder / "receipt.json", *options)


def different_comparison(work, folder):
    sys.path.insert(0, str(ROOT))
    from trusted import predicate
    sys.path.pop(0)
    case = work / "different_comparison"
    case.mkdir()
    predicate.assemble(ROOT / "src", folder, case)
    # x < 58 and x <= 57 agree on every byte. The independent source
    # translation must still reject the wrong comparison and literal.
    target = case / "Capture.bend"
    original = target.read_text()
    before = "S.Le{}, G.Name{0n}, G.Integer{57n}"
    if original.count(before) != 1:
        raise AssertionError("unexpected digit classifier")
    target.write_text(original.replace(before, "S.Lt{}, G.Name{0n}, G.Integer{58n}"))
    result = subprocess.run(["bend", "Check.bend", "--verdict"], cwd=case, text=True, capture_output=True)
    if not result.returncode or "Location: quotation" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected source correspondence verdict: {result}")
    print("Bend rejected an equivalent but differently translated digit comparison")


def compiler_runtime(name, folder):
    import after_walk
    import bitmap
    import buffer_writers
    import numbered_output
    import control_words
    import decimal_compiled
    import events
    import written_calls
    import field_writers
    import region_call
    import grow32
    import integer_slices
    import keywords
    import known_calls
    import list_links
    import lookahead
    import branch_walks
    import record_slices
    import record_writers
    import stored_records
    import scalar_outputs
    import text_writers
    import row_search
    import row_slices
    import span
    import memo_updates
    import node_walks
    import packing
    import paged
    import word_ops

    if name in bitmap.SCANS:
        bitmap.check_member(folder, name)
    elif name == "parse_rebase_node":
        import rebased_nodes
        run("node", ROOT / "tests/wasm.mjs", folder)
        rebased_nodes.check(folder)
    elif name == "life_is_holder_cell":
        import holder_cell
        from changes import checked_rows
        from trusted import layout
        path = folder / "receipt.json"
        record = json.loads(path.read_bytes())
        _, root, cap = checked_rows(folder)
        target = record["wasm"]
        assert root == holder_cell.ROOT_ID and target["function_index"] == holder_cell.INDEX
        assert target["flags"] == ["--library", "-O2"] and set(record["claims"]) == {"lookup", "outside"}
        body, signature, _ = layout.layout((folder / "Module.wasm").read_bytes()).body(holder_cell.INDEX)
        assert signature == (b"\x7f\x7e", b"\x7f") and hashlib.sha256(body.data).hexdigest() == holder_cell.BODY
        assert record["checks"]["encoded_callees_sha256"] == {"3069": holder_cell.RESOLVER}
        assert target["calls"] == [[3069, 2]] * 7
        holder_cell.controls(cap, record, path)
    elif name in ("life_mark_root_read", "life_mark_cell_read"):
        import root_read
        root_read.check(folder)
    elif name == "life_set_contents":
        import set_contents
        set_contents.check(folder)
    elif name == "wchk_note_op_fn":
        import note_op
        note_op.check(folder)
    elif name == "life_set_kept":
        import array_argument
        array_argument.check(folder)
    elif name == "cc_zero_initializer":
        import record_output
        record_output.check(folder)
    elif name == "cg_normalize":
        import normalize
        normalize.check(folder)
    elif name in control_words.NAMES:
        control_words.check(folder)
    elif name == "cg_ws_pack_hflags":
        packing.check(folder, json.loads((folder / "receipt.json").read_bytes()))
    elif name in span.NAMES:
        span.check(folder)
    elif name in row_slices.NAMES:
        row_slices.check(folder)
    elif name in record_slices.NAMES:
        record_slices.check(folder)
    elif name in stored_records.NAMES:
        stored_records.check(folder)
    elif name in record_writers.CHANGES:
        record_writers.compiled(folder, name)
    elif name in row_search.CHANGES:
        row_search.check(folder)
    elif name in branch_walks.NAMES:
        branch_walks.check(folder)
    elif name in after_walk.NAMES:
        after_walk.check(folder)
    elif name == "token_ident_key":
        import ident_key
        ident_key.check(folder)
    elif (name in ("driver_error", "driver_help", "gp_barrier", "gp_daemon_serve_finish",
                 "guide_header", "guide_list_topics", "guide_usage", "gp_editor_tool")
          or name.startswith("guide_section_")):
        import output
        output.check(folder)
    elif name in ("driver_set_error_format", "driver_set_color", "driver_set_runner", "driver_set_target"):
        import option_setters
        option_setters.check(folder)
    elif name in ("ws_count", "ws_len"):
        import signed_ops
        signed_ops.slice_size(folder)
    elif name == "opt_mul_safe":
        import division
        division.product_guard(folder)
    elif name == "check_effect_remove":
        import effect_remove
        effect_remove.check(folder)
    elif name == "check_align":
        import division
        division.check(folder)
    elif name in ("ww", "cg_vector_offset", "life_assume_hash", "life_leaf_offered", "life_leaf_offered_in"):
        import products
        products.check(folder)
    elif name in ("wb_signed_op", "wb_i32", "wb_i64", "wa_const", "wa_add", "cg_const_integer", "cg_scale_index"):
        import signed_ops
        signed_ops.check(folder)
    elif name in ("cg_allocator_body", "cg_float_wrap_body", "cg_header_publish_body", "cg_prefix_mapping_body",
                  "cg_resolver_body"):
        import fixed_writers
        fixed_writers.check(folder)
    elif name in ("wb_slice_s", "wb_slice_u"):
        import cursor_groups
        cursor_groups.check(folder)
    elif name == "check_numeric_value_type":
        import numeric_types
        numeric_types.check(folder)
    elif name == "opt_float_value":
        import float_value
        float_value.check(folder)
    elif name in ("float_bits", "set_token_float", "set_node_float", "wb_f32", "wb_f64"):
        import float_bits
        float_bits.check(folder)
    elif name == "check_bottom":
        import bottom
        bottom.check(folder)
    elif name in ("cc_loop_path", "cg_replayable", "check_empty_tree", "check_branch_array_literal", "check_proven_nonnull",
                  "source_embed_literal", "opt_diverges", "type_holds_linear", "cg_index_effects", "cc_has_yield", "opt_has_defer",
                  "model_top_const_eq", "model_may_same_type", "cg_private_place",
                  "cg_heap_expr_mentions_global", "cg_heap_expr_has_call_or_mut", "cg_snapshot_field",
                  "cg_heap_type_has_ref_or_slice", "cg_heap_type_can_grow", "life_has_generics",
                  "cg_from_bytes_needs_check", "cg_may_contain_owner",
                  "cg_field_defaults", "type_has_field_defaults", "model_zero_is_value",
                  "check_pattern_literal", "check_tail_contains", "check_obvious_void_body", "check_valueless_tail",
                  "operation_unsigned_leaf"):
        import recursive_queries
        recursive_queries.check(folder, GOOSEW)
    elif name == "check_literal_tree":
        import literal_tree
        literal_tree.check(folder)
    elif name == "check_float_constant_tree":
        import float_tree
        float_tree.check(folder)
    elif name == "check_float_literal_tree":
        import float_literal_tree
        float_literal_tree.check(folder)
    elif name == "check_literal_scalar":
        import literal_scalar
        literal_scalar.check(folder)
    elif name == "life_watch_decode_lsym":
        import formal_condition
        formal_condition.check(folder)
    elif name == "check_root_head":
        import formal_symbol
        import root_head
        root_head.check(folder)
        goals = run(CLI, "goals", SELFHOST / "main.goose", "life_watch_decode_lsym",
                    "--module", SELFHOST / "checker_lifetimes.goose", "--wasm", "-O2")
        formal_symbol.check(folder / "Module.wasm", Path(goals.decode().splitlines()[-1]))
    elif name == "check_root_index":
        import root_writer
        root_writer.check(folder)
    elif name == "check_add_root":
        import root_append
        root_append.check(folder)
    elif name == "check_copy_roots":
        import root_copy
        root_copy.check(folder)
    elif name == "opt_mul_bits":
        import word_products
        word_products.check(folder)
    elif name in ("opt_add_bits", "opt_isqrt_lt"):
        import word_loops
        word_loops.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "validation_c_nested_ref":
        import nested_ref
        run("node", ROOT / "tests/wasm.mjs", folder)
        nested_ref.check(folder)
    elif name == "cg_result_types":
        import number_list
        number_list.check(folder)
    elif name in ("expansion_hide", "life_named_result_push", "wchk_add_mdep", "ws_push_unique_i32", "cg_ws_push_unique_res"):
        import array_push
        array_push.check(folder)
    elif name in ("life_paged_set", "life_par_sr_set", "life_par_ss_set"):
        import paged_writer
        paged_writer.check(folder)
    elif name == "life_par_set_wl_r2s":
        import array_helpers
        import source_map
        source_map.check(folder)
        array_helpers.check()
    elif name == "parse_find_ns_alias":
        import ns_alias
        ns_alias.check(folder)
    elif name == "check_resolve_component":
        import resolve_component
        resolve_component.check(folder)
    elif name == "validation_contains_binding":
        import nested_calls
        nested_calls.check(folder)
    elif name == "validation_fresh_local":
        import nested_entry
        nested_entry.check(folder)
    elif name in ("life_find", "life_effect_recursive"):
        import nested_scans
        nested_scans.check(folder)
    elif name == "cg_heap_expr_mentions_sym":
        import heap_search
        heap_search.check(folder)
    elif name == "check_in_defer_body":
        import defer_body
        defer_body.check(folder)
    elif name == "cc_region_width":
        import region_capture
        import region_conditions
        import region_links
        import region_width
        import region_writes
        for test in (region_capture, region_links, region_conditions, region_width, region_writes):
            test.check(folder)
    elif name == "cc_needs_clone":
        import clone_capture
        import clone_conditions
        import clone_layout
        import clone_links
        import clone_writes
        for test in (clone_capture, clone_links, clone_conditions, clone_layout, clone_writes):
            test.check(folder)
    elif name == "cc_variable_prefix_frame":
        import guarded_layout
        import prefix_frame
        prefix_frame.check(folder)
        guarded_layout.check(folder)
    elif name == "cc_run_reference":
        import guard_links
        import run_reference
        guard_links.check(folder)
        run_reference.check(folder)
    elif name == "cc_fixed_storage":
        import fixed_storage
        fixed_storage.check(folder)
    elif name == "cc_relative_tail_struct":
        import relative_tail_struct
        relative_tail_struct.check(folder)
    elif name == "cc_frame_size":
        import frame_size
        frame_size.check(folder)
    elif name == "cc_root_component_size":
        import root_component_size
        root_component_size.check(folder)
    elif name == "cc_stage_kind":
        import stage_kind
        stage_kind.check_member(folder)
    elif name == "cc_relative_fields":
        import relative_fields
        relative_fields.check(folder)
    elif name == "cc_self_run":
        import guard_links
        import guarded_layout
        import guarded_cases
        import run_selection
        guard_links.check(folder)
        guarded_cases.check(folder, name)
        guarded_layout.check(folder)
        run_selection.check(folder)
    elif name == "cc_self_relative_image":
        import guard_capture
        import guard_links
        import guarded_cases
        import guarded_layout
        import guarded_writes
        guard_capture.check(folder)
        guard_links.check(folder)
        guarded_cases.check(folder)
        guarded_layout.check(folder)
        guarded_writes.check(folder, fast=True)
    elif name in memo_updates.CASES:
        memo_updates.check(folder)
    elif name in ("life_has_bytes", "life_set_has_nonstatic", "life_has_class_root",
                  "check_init_binding", "cg_record_initializer", "cg_decl_diverges",
                  "cg_record_has_self", "check_namespace_in", "life_slice_slot_params"):
        import narrow_walks
        narrow_walks.check(folder)
    elif name == "cg_hoist_array_types_disjoint":
        import array_disjoint
        array_disjoint.check(folder)
    elif name.startswith("cache_get_"):
        import byte_cursor
        byte_cursor.check(folder)
    elif name == "cache_expect":
        import byte_cursor
        byte_cursor.match(folder)
    elif name == "format_token_location":
        import location_text
        location_text.check(folder)
    elif name == "life_isl_can_decode_set":
        import decode_sets
        decode_sets.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "cc_compiler_parallel_used":
        import parallel_marker
        parallel_marker.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name in ("cc_parse_helper_id", "cache_parse_uint", "driver_number", "driver_size"):
        import decimal_text
        decimal_text.check(folder)
    elif name in ("cache_sip_round", "cache_sp_i64", "cache_sp_u8", "cache_sp_bytes"):
        import cache_round
        cache_round.check(folder)
    elif name in ("cg_scan_node_flag", "cg_scan_symbol_flag"):
        import scan_flags
        scan_flags.check(folder)
    elif name == "cg_scan_region":
        import scan_flags
        scan_flags.region(folder)
    elif name == "opt_bound_proven":
        import scan_flags
        scan_flags.proven(folder)
    elif name == "life_fpw_field_ord":
        import field_ord
        field_ord.check(folder)
    elif name == "life_fpw_hash_type":
        import hash_type
        hash_type.check(folder)
    elif name in ("cg_scan_patch", "cg_scan_print_root"):
        import scan_patch
        scan_patch.check(folder)
    elif name == "type_link":
        import type_link
        type_link.check(folder)
    elif name == "type_index_sync":
        import type_index
        type_index.check(folder)
    elif name == "node_extra_index":
        import node_extras
        node_extras.check(folder)
    elif name == "type_find":
        import type_find
        type_find.check(folder)
    elif name in ("cg_scan_edge", "cg_scan_capture_edge"):
        import scan_edge
        scan_edge.check(folder)
    elif name == "cg_frame_owner":
        import frame_owner
        frame_owner.check(folder)
    elif name == "cg_record_image":
        import record_image_proof
        record_image_proof.check(folder)
        # Run the functions that call this recursion on fixed tables.
        import image_callers
        for caller in image_callers.CALLERS:
            output = run(CLI, "goals", SELFHOST / "main.goose", caller,
                         "--module", SELFHOST / "codegen.goose", "--wasm", "-O2")
            image_callers.check(output.decode().splitlines()[-1])
    elif name == "cg_byte_record":
        import byte_record
        byte_record.check(folder)
        # Replay the generated goals of two callers on fixed tables. One
        # queries this predicate in a loop of its own and has a general
        # proof too. The other asks before a recursive call.
        import receiver_walk
        import record_image

        def goals(source, function):
            output = run(CLI, "goals", source / "main.goose", function,
                         "--module", source / "codegen.goose", "--wasm", "-O2")
            return output.decode().splitlines()[-1]

        receiver_walk.check(goals(SELFHOST, receiver_walk.NAME))
        with tempfile.TemporaryDirectory() as work:
            guarded = receiver_walk.guarded_source(SELFHOST, Path(work))
            receiver_walk.check_guarded(goals(guarded, receiver_walk.NAME))
        record_image.check(goals(SELFHOST, record_image.NAME))
    elif name == "opt_pool_path":
        import record_transfer
        record_transfer.pool_path(folder)
    elif name == "opt_index_key_into":
        import record_answers
        record_answers.index_key(folder)
    elif name == "opt_array_path_into":
        import record_answers
        record_answers.array_path(folder)
    elif name == "opt_len_target_into":
        import record_answers
        record_answers.len_target(folder)
    elif name == "opt_length_le":
        import length_le
        length_le.check(folder, GOOSEW)
    elif name == "opt_has_len_min_raw":
        import length_minimum
        length_minimum.check(folder)
    elif name == "opt_sym_const_ub":
        import constant_bound
        constant_bound.check(folder, GOOSEW)
    elif name == "opt_add_nonneg":
        import slot_append
        slot_append.check(folder, GOOSEW)
    elif name in ("push_instantiation", "life_push_future"):
        import row_slot
        row_slot.check(folder, GOOSEW if name == "push_instantiation" else None)
    elif name == "opt_add_guard_raw":
        import guard_append
        guard_append.check(folder, GOOSEW)
    elif name == "opt_collect_dep_val":
        import collect_dep_val
        run("node", ROOT / "tests/wasm.mjs", folder)
        collect_dep_val.check(folder, GOOSEW)
    elif name == "opt_collect_name_owner":
        import collect_name_owner
        run("node", ROOT / "tests/wasm.mjs", folder)
        collect_name_owner.check(folder, GOOSEW)
    elif name == "opt_collect_name":
        import collect_name
        run("node", ROOT / "tests/wasm.mjs", folder)
        collect_name.check(folder)
    elif name == "opt_collect_fact":
        import collect_fact
        collect_fact.check(folder, GOOSEW)
    elif name == "opt_add_len_eq_raw":
        import length_append
        length_append.check(folder)
    elif name in ("check_place_root", "check_reference_kind", "append_child"):
        node_walks.check(folder)
    elif name in ("operation_field_operand", "operation_array_operand"):
        import operands
        operands.check(folder)
    elif name in ("lin_var_named", "lin_is_storage_place"):
        import linear_lookup
        linear_lookup.check(folder)
    elif name in ("life_paged_get", "life_par_sr_get", "life_par_ss_get"):
        paged.check(folder)
    elif name in known_calls.ENGINE:
        # tests/wasm_functions.py compares these with the engine, with the callees' real code.
        pass
    elif name in ("life_alt_hash_step", "life_atom_hash"):
        import lifetime_words
        run("node", ROOT / "tests/wasm.mjs", folder)
        lifetime_words.check(folder)
    elif name in word_ops.CASES:
        word_ops.check(folder)
    elif name in events.CASES:
        events.check(folder)
    elif name in ("cg_wire_advance", "cg_sp_node_ptr"):
        import emission_calls
        emission_calls.check(folder)
    elif name in ("record_diagnostic", "warn_at", "warn"):
        import record_diagnostic
        record_diagnostic.runtime(folder)
    elif name == "cg_frame_address":
        import frame_address
        frame_address.check(folder)
    elif name in written_calls.CASES:
        written_calls.check(folder)
    elif name in ("cg_begin", "cg_end"):
        import procedures
        procedures.check(folder)
    elif name == "cg_mark_publications":
        import procedures
        procedures.beside(folder)
    elif name in ("cache_append_int_field", "cache_append_field", "cc_thread_emit_image", "cc_stage_caught",
                  "cc_storage_type", "ci_array_args", "ci_emit_type_decls"):
        import inline_digits
        inline_digits.check_writer(folder)
    elif name in decimal_compiled.CASES:
        decimal_compiled.check(folder)
    elif name in numbered_output.CHANGES:
        numbered_output.check(folder)
    elif name in buffer_writers.CASES:
        buffer_writers.check(folder)
    elif name in text_writers.CASES:
        text_writers.check(folder)
    elif name in scalar_outputs.CHANGES:
        scalar_outputs.check(folder)
    elif name in field_writers.CASES:
        field_writers.check(folder)
    elif name in region_call.CASES:
        region_call.check(folder)
    elif name in ("cc_ref_temp", "cc_ref_start", "cc_temporary_ref", "cc_array_value_ref"):
        import field_counters
        field_counters.check(folder)
    elif name in list_links.CASES:
        list_links.check(folder)
    elif name in grow32.NAMES:
        grow32.check(folder)
    elif name in integer_slices.CHANGES:
        integer_slices.check(folder, integer_slices.CHANGES[name])
    elif name in lookahead.CHANGES:
        lookahead.verify(name, folder)
    elif name in keywords.NAMES:
        keywords.check(folder)
    elif name == "check_name_literal":
        import name_literal
        name_literal.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "driver_daemon_sock":
        import daemon_sock
        daemon_sock.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "life_prep_ev":
        import prep_event
        prep_event.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "life_mod_map_get":
        import module_map
        module_map.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "validation_checkfree":
        import checkfree
        checkfree.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name in ("lin_real_fn", "lin_in_trusted"):
        import stack_scan
        stack_scan.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "lex_float_integer":
        import float_integer
        float_integer.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "lex_skip_body":
        import skip_body
        skip_body.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "token_column":
        import token_column
        token_column.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "source_spmd_find_file":
        import path_lookup
        path_lookup.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "cc_queue_type":
        import queue_type
        queue_type.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "life_par_enc_root":
        import encoded_roots
        encoded_roots.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "life_cycle_destination":
        import cycle_destination
        cycle_destination.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "cg_capture_pair_slot":
        import pair_slots
        pair_slots.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "life_class_frame":
        import class_frames
        class_frames.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name in ("life_class_slot", "life_target_activation"):
        import lifetime_scan
        lifetime_scan.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    elif name == "life_walk_set_has":
        import walk_set
        walk_set.check(folder)
        run("node", ROOT / "tests/wasm.mjs", folder)
    else:
        if name == "check_list_at":
            import list_cached
            list_cached.check(folder)
        elif name == "check_find_member":
            import member_lookup
            member_lookup.check(folder)
        elif name in ("check_binding_at", "check_interval_at"):
            import counting_rows
            counting_rows.check(folder)
        elif name == "check_has_format_hooks":
            import format_hooks
            format_hooks.check(folder)
        elif name in ("ws_restore_pre_cg_flags", "ws_apply_post_cg_flags"):
            import watch_flags
            watch_flags.check(folder)
        elif name in ("cc_is_packed", "cc_field_index"):
            import layout_queries
            layout_queries.check(folder)
        elif name in ("cg_push_parameter_use", "cg_region_call", "life_summary_seen",
                      "life_summary_base_hash", "wchk_commit_guses", "wchk_set_fn_syms", "wchk_set_replay_key",
                      "check_nonnegative_set"):
            import record_entries
            record_entries.check(folder)
        elif name in ("cg_index_add_scaled", "cg_publish_header", "cg_sp_resolve_params",
                      "cg_resolve_location", "cg_temporary", "cg_wire_add_i64",
                      "wB_slice_repoint", "cg_sp_call_fix", "cg_message_bytes",
                      "cg_frame_tail_destination", "cg_region_cursor_slot", "cg_region_publish_at", "cg_owner_read_capacity",
                      "cg_set_array_anchor", "cg_copy_frame_prefix"):
            import writer_entries
            writer_entries.check(folder)
        elif name in ("cg_record_prefix", "cg_byte_record_bound", "cg_sroa_has_padding"):
            import record_layouts
            record_layouts.check(folder)
        elif name == "check_names_storage":
            import storage_names
            storage_names.check(folder)
        elif name == "life_watch_can_decode_lsyms":
            import decode_symbols
            decode_symbols.check(folder)
        elif name == "life_isl_cmp_fn":
            import island_compare
            island_compare.check(folder)
        elif name == "life_isl_enc_root":
            import island_encode
            island_encode.check(folder)
        elif name == "life_root_relation":
            import root_relations
            root_relations.check(folder)
        elif name == "life_same_path":
            import paired_paths
            paired_paths.check(folder)
        elif name == "life_par_vis_mark":
            import page_marks
            page_marks.check(folder)
        elif name == "check_logical_capture":
            import logical_capture
            logical_capture.check(folder)
        elif name == "lin_fresh_remove":
            import fresh_remove
            fresh_remove.check(folder)
        elif name == "life_holds":
            import held_types
            held_types.check(folder)
        elif name == "life_tf_holds":
            import held_types
            held_types.check_flags(folder)
        elif name == "parse_rewind":
            import rewind
            rewind.check(folder)
        elif name in ("parse_refresh", "parse_next", "parse_accept"):
            import parse_entries
            parse_entries.check(folder)
        elif name == "life_reads_rehash":
            import read_rehash
            read_rehash.check(folder)
        elif name in ("life_list_rehash", "life_summary_reserve", "life_span_rehash", "life_typed_rehash"):
            import list_rehash
            list_rehash.check(folder)
        elif name in ("life_nearest_recursive", "life_nearest_recursive_slow"):
            import nearest_frames
            nearest_frames.check(folder)
        elif name == "cc_split_source_path":
            import source_path
            source_path.check(folder)
        elif name == "location_token":
            import location_lookup
            location_lookup.check(folder)
        elif name in ("life_summary_insert", "life_depth_note"):
            import lifetime_entries
            lifetime_entries.check(folder)
        elif name == "cg_bundled_host_param":
            import node_origins
            node_origins.bundled_host(folder)
        elif name == "library_node":
            import node_origins
            node_origins.declared_receiver(folder)
        elif name in ("node_layout_aux", "cg_inline_argument", "cg_callback_expression", "cg_named_result",
                      "cc_has_capture", "cc_inline_argument", "thread_queue_declaration", "cc_queue_declaration",
                      "ws_fn_is_eligible", "cg_index_simple_local", "cg_hoist_find"):
            import node_origins
            node_origins.check(folder)
        elif name in ("operation_return", "operation_reject_if", "operation_variant_arm"):
            import operation_entries
            operation_entries.check(folder)
        elif name in ("check_flow_set", "check_set_assigned", "check_set_narrowed", "check_flow_set_full", "lin_set"):
            import flow_entries
            flow_entries.check(folder)
        elif name in ("lin_clear_empties", "lin_release_scope_claims", "check_logical_apply"):
            import flow_scans
            flow_scans.check(folder)
        elif name == "cc_flat_relative_image":
            import flat_entries
            flat_entries.check(folder)
        elif name == "cc_bounded_relative_image":
            import bounded_entries
            bounded_entries.check(folder)
        elif name == "cc_flat_image_reference":
            import reference_entries
            reference_entries.check(folder)
        elif name in ("cc_tuple_channels", "cc_stage_leave", "cc_channel_target", "cc_emit_simple_while_leaf"):
            import channel_entries
            channel_entries.check(folder)
        elif name in ("cg_image_owner", "cg_region_value"):
            import image_owner
            image_owner.check(folder)
        elif name == "check_mark_literal_binding":
            import literal_binding
            literal_binding.check(folder)
        elif name == "check_push_function":
            import push_function
            push_function.check(folder)
        elif name == "coro_path_pop":
            import coro_pop
            coro_pop.check(folder)
        elif name in ("check_note_literal_use", "cg_abort_helper", "life_fp_map_clear",
                    "check_binding_push", "check_interval_push", "check_push_type_chain",
                    "opt_watch_dependency", "cg_value_array_adaptation", "cg_forward_span",
                    "cg_canonical_address", "cg_sp_slot_addr", "cg_sp_load64", "cg_resolve_pointer", "cg_vector_memory",
                    "ws_pack", "cg_mark_regions",
                    "cc_run_skip", "cc_run_writer", "cc_image_padding", "cg_emit_in_span",
                    "cc_indirect", "cc_helper_indirect", "life_bump_gval_cell", "cc_transfer_width", "cc_map_value",
                    "opt_kill_mutable_arrays"):
            import step_entries
            step_entries.check(name, folder)
        run("node", ROOT / "tests/wasm.mjs", folder)


def word_operators():
    import word_ops
    directory = ROOT / "examples/word_ops"
    for folder in batch(directory / "words.goose", directory / "plan.json").values():
        word_ops.check(folder)


def float_comparisons(work):
    import float_compare
    directory = ROOT / "examples/floats/compare"
    float_compare.unsupported(work, GOOSEW)
    float_compare.laws(work)
    folders = batch(directory / "compare.goose", directory / "plan.json")
    float_compare.check_all(work, folders.values())


def narrow_integers():
    import integers
    directory = ROOT / "examples/integers"
    source = directory / "integers.goose"
    integers.cast_flags(GOOSEW, source)
    integers.narrowing_operands(GOOSEW)
    integers.refused_shifts(GOOSEW)
    integers.checked_bounds(GOOSEW)
    # Wasm folds this to true. The captured global still holds packed bits.
    with tempfile.TemporaryDirectory() as work:
        packed = Path(work) / "packed.goose"
        packed.write_text("let V: i32 = -5;\nfn lower(x: i32) -> bool { return V >= -64; }\n")
        verify(packed, "lower", "--returns", "true", "--wasm", "-O2")
        # Both release comparisons return false. The first low word is
        # INT32_MAX. The next is negative, so only the first cast is defined.
        for low in ((1 << 31) - 1, 1 << 31):
            packed.write_text(f"let V: i64 = {(1 << 32) + low};\n"
                              "fn checked_u(x: u32) -> bool { return ((V as! i32) as u32) == 0; }\n")
            failure = "Location: L.defined" if low == 1 << 31 else None
            verify(packed, "checked_u", "--returns", "false", "--wasm", "-O2", failure=failure)
        # The last in-range word and the first wrapping one both
        # compare unequal to 1 in release. Check the source fault
        # separately, before a failed target claim can obscure it.
        for width in (8, 16):
            for low in ((1 << width) - 1, 1 << width):
                packed.write_text(f"let V: i64 = {(1 << 32) + low};\n"
                                  f"export fn checked_u(x: u{width}) -> bool {{ return ((V as! i32) as u{width}) == 1; }}\n")
                if low == 1 << width:
                    verify(packed, "checked_u", "--returns", "false", failure="Location: L.defined")
                else:
                    verify(packed, "checked_u", "--returns", "false", "--wasm", "-O2")
    # A range one bit wider admits 128 or 32768. The release code
    # still wraps, but the checked source would fault.
    with tempfile.TemporaryDirectory() as work:
        wide = Path(work) / "wide.json"
        for width in (8, 16):
            name = f"i32_to_i{width}"
            shift = 64 - (width + 1)
            value = ["widen", "a"]
            entry = ["==", ["i64.shr", ["i64.shl", value, shift], shift], value]
            wide.write_text(json.dumps([{"function": name, "requires": entry}]))
            verify(source, name, directory / name, "--wasm", "-O2", "--contracts", wide, failure="Location: Safety.total")
        # Dropping the range check would admit the pattern 0x80000000
        # for either checked conversion between i32 and u32.
        for name in ("from_u32", "to_u32"):
            wide.write_text(json.dumps([{"function": name, "requires": ["==", "a", "a"]}]))
            verify(source, name, directory / name, "--wasm", "-O2", "--contracts", wide, failure="Location: L.value")
    folders = batch(source, directory / "plan.json")
    integers.conditions(folders["or_i32"])
    for folder in folders.values():
        integers.check(folder)


# Each extra check consumes one compiler receipt. Keep serial order here and
# schedule a check only alongside its own freshly checked receipt in CI.
COMPILER_CASES = (
    *((name, changed_compiler_code, name) for name in (
        "wb_u", "wb_s", "wb_s_width", "same_bytes", "same_name", "token_is", "bytes_hash", "lin_scope_is_inside",
        "operation_value_type", "node_extra_slot", "cc_memo_get2", "cg_memo_bits",
        "life_mask_has", "ws_restore_prog_scalars", "cache_rotr32", "cache_rotl64")),
    *((name, source_predicate, name) for name in (
        "lex_digit", "parse_assignment", "check_integer", "gp_native_available")),
    ("lex_digit", different_comparison),
    ("same_name", relocation_failures),
    ("token_text", changed_token_start),
    ("lin_scope_is_inside", unchecked_links),
    ("node_extra_slot", unchecked_probe),
    ("bytes_hash", changed_accumulator_type),
    ("cg_signature_slot", changed_slot_hash),
    ("cg_data_slot", changed_slot_hash),
    ("node_extra_bucket", oversized_decimal),
    ("wb_signature", changed_signature),
    ("wb_name", changed_scratch),
    ("wb_raw", changed_reservation),
    ("wb_copy", changed_bulk_write),
    ("source_absolute", changed_resolver),
    ("parse_kind", changed_field),
    ("cg_type_kind", changed_table),
    ("life_index_bucket", unobserved_element),
    ("cc_physical_cell_width", changed_row_copy),
    ("life_is_ref", table_contract),
    ("cg_result_type", dependent_contract),
    ("opt_receiver_stable", changed_call_mask),
    ("cg_emit_type", impossible_call_bound),
    ("cg_relative_type", changed_restore),
    ("life_mark_set", changed_mark_limit),
    ("life_mark_dirty_gcell", changed_list),
    ("life_mark_dirty_groot", changed_list),
    ("life_set_live", changed_live),
    ("diag_edit_distance", changed_distance),
    ("life_reset_validation", changed_epoch),
    ("cg_static_prefix", changed_threshold),
    ("parse_at_fatal_eof", changed_cursor_guard),
    ("opt_sym_immutable", changed_column_width),
    ("life_dest_reached", changed_root_frame),
    ("life_alt_type", changed_extension),
    ("cg_function", changed_extension, 2, 1),
)


def compiler_examples(work, only=None, cost=lambda name: 0):
    # Only CI selects a subset. Keep make test serial even when the proof
    # batch itself uses multiple workers.
    jobs = int(os.environ.get("GOOXEDO_JOBS", "1")) if only is not None else 1
    if jobs < 1:
        raise ValueError("GOOXEDO_JOBS must be a positive integer")
    folders = batch(SELFHOST / "main.goose", COMPILER_PLAN, only)

    def runtime(item):
        name, folder = item
        case = f"compiler_runtime:{name}"
        try:
            with phase("example-runtime", case=case):
                compiler_runtime(name, folder)
        except Exception:
            traceback.print_exc()
            raise
        return case

    from tools import workers
    # Name every failed oracle, not only the first one.
    guarded = workers.attempt(runtime, Exception)
    if jobs > 1:
        # Each oracle has a distinct verified folder and uses private copies
        # for mutations. Most of it is Python, so threads would use one core.
        # Start the longest first, so that no core waits for one at the end.
        # Join all workers before the shared cases.
        items = sorted(folders.items(), key=lambda item: cost(item[0]), reverse=True)
        outcomes = workers.ordered(guarded, items, min(jobs, 4))
    else:
        outcomes = map(guarded, folders.items())
    finished = set(workers.settled(outcomes, AssertionError))
    done = [case for name in folders if (case := f"compiler_runtime:{name}") in finished]
    for name, check, *args in COMPILER_CASES:
        if only is None or name in only:
            case = f"{check.__name__}:{name}"
            with phase("source-predicate" if check is source_predicate else "example-negatives", case=case):
                check(work, folders[name], *args)
            done.append(case)
    # CI runs this pair on the assembled compiler. The two proofs may
    # have different shards. A local full batch already has both.
    if only is None and "cc_run_skip" in folders:
        import known_calls
        known_calls.writers(folders["cc_run_skip"], folders["cc_number"], work)
    print(f"{len(folders)} compiler functions passed runtime checks against independent oracles")
    return folders, done


def view_answer(name, sample, n, at, size):
    ok = at >= 0 and size >= 0 and at + size <= n
    field = bytes(sample[at:at + size]) if ok else b""
    returned = field.split(b"\0", 1)[0] if name == "read_name" else field
    result = bytes([ok, len(returned)]) + returned
    return result * 2 + (at + len(field)).to_bytes(8, "little", signed=True)


def view_driver(name):
    return f"""    for n in 17 {{
        for offset in cases {{
            for size in cases {{
                let part, ok = binary::{name}(data[..n], offset, size);
                results.push(if ok {{ 1 }} else {{ 0 }});
                results.push(part.len as u8);
                results.append(part);
                var r = binary::reader(data[..n]);
                r.pos = offset;
                let slice, success = binary::{name}(r, size);
                results.push(if success {{ 1 }} else {{ 0 }});
                results.push(slice.len as u8);
                results.append(slice);
                binary::write_i64le(results, r.pos);
            }}
        }}
    }}
"""


def compare_view_models(work, name, borrow, consume, cases, sample, indices, views):
    run("bend", borrow / "Model.bend", "-o", work / "borrow.mjs")
    run("bend", consume / "Model.bend", "-o", work / "consume.mjs")
    js = """import borrow from './borrow.mjs';
import consume from './consume.mjs';
import { readFileSync } from 'node:fs';
import { deepStrictEqual } from 'node:assert';
const {sample, cases} = JSON.parse(readFileSync(0, 'utf8'));
for (const [n, at, size] of cases) {
  const data = sample.slice(0, n).reduceRight((tail, head) => ({$: 'Con', head, tail}), {$: 'Nil'});
  const view = borrow.run(data, at, size).value;
  const {first: answer, second: record} = consume.run(data, at, size).value;
  deepStrictEqual(view, answer);
  deepStrictEqual(record.first.buffer, data);
  deepStrictEqual(view.first.buffer, data);
  const {offset, size: len} = view.first;
  if (offset !== (view.second.value ? at : 0)) throw Error('wrong view origin');
  const part = Buffer.from([Number(view.second.value), len, ...sample.slice(offset, offset + len)]);
  const next = Buffer.alloc(8);
  next.writeBigInt64LE(BigInt(record.second.value));
  process.stdout.write(Buffer.concat([part, part, next]));
}"""
    data = json.dumps({"sample": sample, "cases": [cases[i] for i in indices]}).encode()
    model = run("node", "--input-type=module", "-e", js, cwd=work, input=data)
    if model != b"".join(views[i] for i in indices):
        raise AssertionError(f"Bend {name} readers disagree with the borrowed bytes or cursor position")
    print(f"{len(cases)} {name} cases per overload and backend, {len(indices)} per Bend model passed")


def compare(work, folder, reader, cursor, advance, skip, children, fields):
    # The independent oracle uses signed inputs and arbitrary-precision sums.
    values = [-(2**63), -1, *range(18), 2**31, 2**47 - 1, 2**53 + 1, 2**63 - 1]
    cases = list(itertools.product(range(17), values, values))
    expected = bytes(49 if a >= 0 and b >= 0 and a + b <= n else 48 for n, a, b in cases)
    sample = [0, 255, 17, 128, 1, 0, 42, 63, 254, 127, 91, 13, 10, 32, 192, 7]
    reads = [(sample[:n], a) for n in range(17) for a in values]
    answers = [bytes([xs[i], 1]) if 0 <= i < len(xs) else bytes(2) for xs, i in reads]
    transitions = [answer + (offset + answer[1]).to_bytes(8, "little", signed=True)
                   for (_, offset), answer in zip(reads, answers)]
    views = {name: [view_answer(name, sample, *case) for case in cases] for name in fields}
    request = json.dumps({"bytes": sample, "offsets": list(map(str, values))}).encode()
    for pair in fields.values():
        for form in pair:
            run("node", ROOT / "tests/wasm.mjs", form, input=request)
    run("node", ROOT / "tests/wasm.mjs", cursor, input=request)
    run("node", ROOT / "tests/wasm.mjs", advance, input=request)
    run("node", ROOT / "tests/wasm.mjs", skip, input=request)
    for child in children:
        run("node", ROOT / "tests/wasm.mjs", child, input=request)
    observed = run("node", ROOT / "tests/wasm.mjs", reader, input=request)
    if observed != b"".join(answers):
        raise AssertionError("verified Wasm reader disagrees with byte specification")
    literals = ", ".join(str(i) if i != -(2**63) else "-9223372036854775807 - 1" for i in values)
    source = work / "driver.goose"
    source.write_text(f"""import binary;
import os;

fn main() {{
    var data: u8[16] = [{", ".join(map(str, sample))}];
    let cases: i64[{len(values)}] = [{literals}];
    var results: u8[>..] = [];
    for n in 17 {{
        for offset in cases {{
            for size in cases {{
                results.push(if binary::range_ok(data[..n], offset, size) {{ '1' }} else {{ '0' }});
            }}
        }}
    }}
    for n in 17 {{
        for offset in cases {{
            let value, ok = binary::read_u8(data[..n], offset);
            results.push(value);
            results.push(if ok {{ 1 }} else {{ 0 }});
        }}
    }}
    for n in 17 {{
        for offset in cases {{
            var r = binary::reader(data[..n]);
            r.pos = offset;
            let value, ok = binary::read_u8(r);
            results.push(value);
            results.push(if ok {{ 1 }} else {{ 0 }});
            binary::write_i64le(results, r.pos);
        }}
    }}
{"".join(view_driver(name) for name in fields)}    write_stdout(results);
}}
""")
    run(GOOSEW, source, "--target", "c", "-O2", "-o", work / "driver.c")
    run("clang", "-std=gnu11", work / "driver.c", "-o", work / "native", "-lm", "-ldl", "-pthread")
    native = run(work / "native")
    wasm = run(GOOSEW, source, "-O2", "-o", work / "driver.wasm", "--runner", "node", "--run")
    proven = run("node", ROOT / "tests/wasm.mjs", folder,
                 input=json.dumps([str(i) for i in values]).encode())
    for backend, actual in [("native", native), ("Wasm", wasm)]:
        state_start = len(cases) + 2 * len(reads)
        if actual[len(cases):state_start] != b"".join(answers):
            raise AssertionError(f"{backend} disagrees with the byte reader specification")
        slice_start = state_start + 10 * len(reads)
        if actual[state_start:slice_start] != b"".join(transitions):
            raise AssertionError(f"{backend} disagrees with the reader state transitions")
        for name, rows in views.items():
            block = b"".join(rows)
            if actual[slice_start:slice_start + len(block)] != block:
                raise AssertionError(f"{backend} disagrees with {name} bytes or cursor position")
            slice_start += len(block)
        if slice_start != len(actual):
            raise AssertionError(f"unexpected trailing data from {backend}")
    for backend, actual in [("native", native[:len(cases)]), ("Wasm", wasm[:len(cases)]),
                            ("proven Wasm body", proven)]:
        if len(actual) != len(expected):
            raise AssertionError(f"{backend} returned {len(actual)} answers for {len(cases)} cases")
        for case, got, want in zip(cases, actual, expected):
            if got != want:
                raise AssertionError(f"{backend} disagrees with the specification on {case}")

    # Bend's JS interface accepts Nats as host Numbers. Keep all these
    # arguments below 2^48. The universal kernel proof has no such limit.
    run("bend", folder / "Model.bend", "-o", work / "model.mjs")
    js = """import model from './model.mjs';
import { readFileSync } from 'node:fs';
for (const row of JSON.parse(readFileSync(0, 'utf8'))) {
  const x = model.run(...row);
  if (x.$ !== 'Some') throw Error('undefined result on ' + row);
  process.stdout.write(x.value ? '1' : '0');
}"""
    indices = [i for i, (_, a, b) in enumerate(cases) if 0 <= a < 2**48 and 0 <= b < 2**48]
    data = json.dumps([cases[i] for i in indices]).encode()
    model = run("node", "--input-type=module", "-e", js, cwd=work, input=data)
    if model != bytes(native[i] for i in indices):
        raise AssertionError("compiled Bend model disagrees with native Goose")
    print(f"{len(cases)} cases per Goose backend, {len(indices)} direct Bend comparisons passed")

    for name, (borrow, consume) in fields.items():
        compare_view_models(work, name, borrow, consume, cases, sample, indices, views[name])

    run("bend", reader / "Model.bend", "-o", work / "reader.mjs")
    js = """import reader from './reader.mjs';
import { readFileSync } from 'node:fs';
for (const [bytes, offset] of JSON.parse(readFileSync(0, 'utf8'))) {
  const data = bytes.reduceRight((tail, head) => ({$: 'Con', head, tail}), {$: 'Nil'});
  const result = reader.run(data, offset);
  if (result.$ !== 'Good' || result.value.$ !== 'Pair') throw Error('missing reader result');
  const {first, second} = result.value;
  process.stdout.write(Buffer.from([first.value, Number(second.value)]));
}"""
    chosen = [i for i, (_, offset) in enumerate(reads) if 0 <= offset < 2**48]
    data = json.dumps([reads[i] for i in chosen]).encode()
    model = run("node", "--input-type=module", "-e", js, cwd=work, input=data)
    if model != b"".join(answers[i] for i in chosen):
        raise AssertionError("Bend reader model disagrees with the byte specification")
    print(f"{len(reads)} byte reads per backend and per Wasm placement, {len(chosen)} Bend comparisons passed")
    run("bend", cursor / "Model.bend", "-o", work / "cursor.mjs")
    js = """import cursor from './cursor.mjs';
import { readFileSync } from 'node:fs';
for (const [bytes, offset] of JSON.parse(readFileSync(0, 'utf8'))) {
  const data = bytes.reduceRight((tail, head) => ({$: 'Con', head, tail}), {$: 'Nil'});
  const result = cursor.run(data, offset);
  const {first: answer, second: record} = result.value;
  const output = Buffer.alloc(10);
  output[0] = answer.first.value;
  output[1] = Number(answer.second.value);
  output.writeBigInt64LE(BigInt(record.second.value), 2);
  process.stdout.write(output);
}"""
    trace = run("node", "--input-type=module", "-e", js, cwd=work, input=data)
    if trace != b"".join(transitions[i] for i in chosen):
        raise AssertionError("Bend reader model disagrees with the state transitions")
    print(f"{len(reads)} cursor transitions per backend, {len(chosen)} Bend comparisons passed")


def rejection_checks(work):
    source = LIBRARY.read_text()
    path = work / "mutant.goose"
    guard = "start <= data.len as u64"
    bound = "(size as! u64) <= data.len as u64 - start"
    for before, after, reason in [
        ("(size as! u64) <=", "(size as! u64) <", "SOME PROOFS FAIL"),
        (guard + " && ", "", "SOME PROOFS FAIL"),
        (guard + " && " + bound, bound + " && " + guard, "SOME PROOFS FAIL"),
        (guard + " && " + bound,
         "let left = data.len as u64 - start; " + guard + " && (size as! u64) <= left",
         "SOME PROOFS FAIL"),
        ("at as! u64", "at as u64", "SOME PROOFS FAIL"),
        ("let start = at as! u64;", "var start = at as! u64; start = 0;", "SOME PROOFS FAIL"),
    ]:
        if before not in source:
            raise AssertionError("range fixture has changed")
        path.write_text(source.replace(before, after, 1))
        verify(path, "range_ok", ROOT / "examples/range", failure=reason)

    # A true theorem about something else cannot certify this function.
    (work / "LAWS.bend").write_text("""import Base
import ./Model.bend as Model

law unrelated:
  {True{} == True{} : Bool}
""")
    (work / "PROOF.bend").write_text("""import Base
import ./LAWS.bend as Laws

def Laws.unrelated(): {==}
""")
    verify(ROOT / "examples/select/select.goose", "select", work,
           failure="must refer directly to Model.run")
    verify(LIBRARY, "read_u8", ROOT / "examples/read_u8", failure="ambiguous function")
    for before, after in [
        ("(size as! u64) <=", "(size as! u64) <"),
        ("!range_ok(data, at, 1)", "!range_ok(data, at, 0)"),
        ("return data[at], true", "return data[0], true"),
    ]:
        if before not in source:
            raise AssertionError("byte reader fixture has changed")
        path.write_text(source.replace(before, after, 1))
        verify(path, "read_u8", ROOT / "examples/read_u8", "--params", "const u8[:],i64",
               failure="SOME PROOFS FAIL")
    for before, after in [("advance(r, ok, 1)", "advance(r, ok, 2)"),
                          ("if ok { r.pos += size; }", "if !ok { r.pos += size; }")]:
        if before not in source:
            raise AssertionError("cursor fixture has changed")
        path.write_text(source.replace(before, after))
        verify(path, "read_u8", ROOT / "examples/reader", "--params", "Reader&",
               failure="SOME PROOFS FAIL")
    for before, after, example, params in [
        ("data[at..at + size]", "data[0..at + size]", "read_bytes", "const u8[:],i64,i64"),
        ("data[..0], false", "data[..1], false", "read_bytes", "const u8[:],i64,i64"),
        ("r.pos += size;", "r.pos += 1;", "reader_bytes", "Reader&,i64"),
    ]:
        if before not in source:
            raise AssertionError("slice fixture has changed")
        path.write_text(source.replace(before, after, 1))
        verify(path, "read_bytes", ROOT / "examples" / example, "--params", params,
               failure="SOME PROOFS FAIL")
    for before, after, reason in [
        ("size < field.len", "size <= field.len", "expected i < view.len"),
        ("field[size] != 0", "field[size] != 1", "SOME PROOFS FAIL"),
        ("{ size++; }", "{ size += 2; }", "single i++"),
    ]:
        if before not in source:
            raise AssertionError("name scan fixture has changed")
        path.write_text(source.replace(before, after, 1))
        verify(path, "read_name", ROOT / "examples/read_name", "--params", "const u8[:],i64,i64",
               failure=reason)
    path.write_text(source.replace("r.pos += width;", "r.pos += name.len;", 1))
    verify(path, "read_name", ROOT / "examples/reader_name", "--params", "Reader&,i64",
           failure="SOME PROOFS FAIL")
    print("Source mutations, unsupported operations and unrelated law rejected")


def partial_contract(work):
    # This law is true and does refer directly to Model.run. It leaves all
    # but one input uncovered, including an access to an empty slice.
    path = work / "lookup.goose"
    path.write_text("fn lookup(data: const u8[:], at: i64) -> u8 { data[at] }\n")
    (work / "LAWS.bend").write_text("""import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law first:
  {Model.run([7n], 0n) == S.Good{S.Word{7n}} : S.Value}
""")
    (work / "PROOF.bend").write_text("""import Base
import ./LAWS.bend as Laws

def Laws.first():
  {==}
""")
    verify(path, "lookup", work, failure="Safety.total")
    print("A true but incomplete law cannot cover an out-of-bounds read")


def mistranslation(work, verified):
    # A model that always returns the first branch satisfies the true-branch
    # law on its own. Only the universal translation check sees the error.
    case = work / "mistranslated"
    case.mkdir()
    for path in verified.glob("*.bend"):
        shutil.copyfile(path, case / path.name)
    for name in ("LAWS.bend", "PROOF.bend"):
        path = case / name
        path.write_text("\n\n".join(path.read_text().split("\n\n")[:2]) + "\n")
    (case / "Model.bend").write_text("""import Base

def run(+condition: Bool, +yes: Bool, +no: Bool) -> Maybe<&2, Bool>:
  Some{yes}
""")
    run("bend", "PROOF.bend", "--verdict", cwd=case)
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if check.returncode == 0 or "translation" not in check.stdout + check.stderr:
        raise AssertionError(f"mistranslation did not fail as expected: {check}")
    print("A mistranslated model satisfying its user law failed the IR proof")


def returning_branches(work):
    source = work / "branch.goose"
    source.write_text("""fn branch(outer: bool, inner: bool) -> i64 {
    var value: i64 = 1;
    if outer {
        value = 2;
        if inner { value = 3; return value; }
        return value;
    }
    return value;
}
""")
    # The second update belongs only to the nested return. A stale
    # local on that path or a leaked update on either exit changes the law.
    spec = ["if", "outer", ["if", "inner", 3, 2], 1]
    verify(source, "branch", "--returns", json.dumps(spec), "--wasm", "-O2")
    spec[2][2] = 2
    verify(source, "branch", "--returns", json.dumps(spec), failure="L.returns")


def module_flags(work):
    # The caller reads the later flag first. The helper must still see
    # the earlier flag under both direct calls and inlining.
    source = ROOT / "examples/flags/flags.goose"
    condition = '["if", "override", "enabled", "fallback"]'
    for level in ("-O2", "-O0"):
        folder = verify(source, "choose", "--returns", condition, "--wasm", level)
        run("node", ROOT / "tests/wasm.mjs", folder)
        run(CLI, "replay", folder / "receipt.json", "--kernel-only", "--require-current")

    sys.path.insert(0, str(ROOT))
    from trusted.kernel import constructor, kernel_check, nat, vector
    sys.path.pop(0)
    # Point the caller at the callee's input and update the code bytes.
    # This still encodes and links, but disagrees on mixed flag values.
    def address(low):
        return constructor("Wasm_3a_Static32", nat(low), nat(8), nat(0))

    meta = json.loads((folder / "receipt.json").read_text())["wasm"]
    data = (folder / "Module.wasm").read_bytes()[meta["instruction_offset"]:meta["end_offset"]]
    pattern = bytes([65, 129, 8, 45])
    book = (folder / "Proof.bendtt").read_text()
    if book.count(address(1)) != 1 or data.count(pattern) != 1:
        raise AssertionError("unexpected module flag addresses")
    changed = data.replace(pattern, bytes([65, 128, 8, 45]))
    book = book.replace(address(1), address(0)).replace(vector(map(nat, data)), vector(map(nat, changed)))
    case = work / "wrong_flag"
    case.mkdir()
    (case / "Proof.bendtt").write_text(book)
    try:
        kernel_check(case)
    except ValueError as error:
        if "In Target_3a_execution:" not in str(error) or "In Target_3a_encoding:" in str(error):
            raise
    else:
        raise AssertionError("a load from the other module flag was accepted")
    print("Both flag layouts matched the exported setter. A re-encoded swapped load was rejected")


def draft_checks(work):
    project = work / "draft"
    shutil.copytree(ROOT / "examples/guard", project)
    source = project / "guard.goose"
    laws = project / "LAWS.bend"
    options = ["--contracts", project / "contracts.json", "--wasm"]
    result = subprocess.run([CLI, "goals", source, "guarded", laws, *options],
                            check=True, capture_output=True, text=True)
    draft = Path(result.stdout.strip())
    if (draft / "receipt.json").exists() or (draft / "LAWS.bend").read_bytes() != laws.read_bytes():
        raise AssertionError("draft issued a verdict or changed the law")
    if "Safety.calls" not in result.stderr or f"{source}:3:" not in result.stderr:
        raise AssertionError("missing call obligation or location")
    verified = verify(source, "guarded", draft, *options)
    run(CLI, "replay", verified / "receipt.json", "--kernel-only")
    # Editing the draft's model cannot change what verify checks. A law
    # that describes the edited model must fail against the Goose source.
    (draft / "Model.bend").write_text("invalid model")
    (draft / "LAWS.bend").write_text(laws.read_text().replace("Some{flag}", "Some{False{}}"))
    verify(source, "guarded", draft, *options, failure="L.identity")
    print("Draft promoted to a checked proof. Edited false law rejected")

    # A renamed slice comparison can use the compiler's induction proof.
    # Dropping the offset must invalidate it on the new source.
    paired = ROOT / "examples/iterate"
    source = work / "paired.goose"
    shutil.copyfile(paired / source.name, source)
    options = ["--wasm", "-O2", "--contracts", paired / "window.json"]
    draft = Path(run(CLI, "goals", source, "at_position", *options).decode().strip())
    assert (draft / "BACKEND.bend").is_file() and not (draft / "receipt.json").exists()
    verified = verify(source, "at_position", draft, *options)
    run(CLI, "replay", verified / "receipt.json", "--require-current")
    source.write_text(source.read_text().replace("data[start + k]", "data[k]"))
    verify(source, "at_position", draft, *options, failure="Location: step")


def output_law(work):
    import output

    example = ROOT / "examples/output"
    source = example / "announce.goose"
    laws = example / "announce.bend"
    folder = verify(source, "announce", laws, "--wasm", "-O2")
    output.check(folder)
    wrong = work / "wrong-stream.bend"
    wrong.write_text(laws.read_text().replace("write(False{},message", "write(True{},message"))
    verify(source, "announce", wrong, "--wasm", "-O2", failure="L.ordered")


def law_files(work):
    # A standalone project with no handwritten proof files, outside the checkout.
    project = work / "calendar"
    shutil.copytree(ROOT / "examples/calendar", project)
    source = project / "calendar.goose"
    laws = project / "weekday.bend"
    out = run(CLI, "batch", source, project / "plan.json", "--complete", "--wasm", "-O2")
    module = Path(out.decode().splitlines()[-1])
    run(CLI, "replay", module)
    claims = {}
    for result in module.parent.glob("function-*/receipt.json"):
        record = json.loads(result.read_text())
        folder = checked_folder(result, source, record["function"])
        run("node", ROOT / "tests/wasm.mjs", folder)
        claims[record["function"]] = set(record["claims"])
    if claims != {"weekday": {"monday_to_friday"}, "working_day": {"holiday", "ordinary_day"}}:
        raise AssertionError(f"lost an input law: {claims}")

    # The archived statement remains checkable, but full replay must bind
    # the user's current law file. Saturday is a counterexample to the edit.
    laws.write_text(laws.read_text().replace("6n", "7n"))
    run(CLI, "replay", module, "--kernel-only")
    stale = subprocess.run([CLI, "replay", module], capture_output=True, text=True)
    if not stale.returncode or "LAWS.bend mismatch" not in stale.stderr:
        raise AssertionError(f"changed law file escaped replay: {stale}")
    failure = verify(source, "weekday", laws, "--wasm", "-O2", failure="L.monday_to_friday")
    if (f"{source}:2:11" not in failure or f"{laws}:4:" not in failure or "day = 6n" not in failure):
        raise AssertionError(f"missing original source, law or failed case: {failure}")
    laws.write_text("""import Base
import ./Model.bend as Model

law unrelated:
  {True{} == True{} : Bool}
""")
    verify(source, "weekday", laws, "--library", failure="must refer directly to Model.run")
    recursive = project / "until.goose"
    recursive.write_text("""export recursive fn until(day: i64) -> bool {
    if day == 0 { return false; }
    return until(day - 1);
}
""")
    verify(recursive, "until", "--auto", "--library", failure="recursive call graph")
    print("Bend law files passed module replay and 260 Wasm cases. False and unrelated laws failed")


def checkpoints(work):
    project = work / "resume"
    shutil.copytree(ROOT / "examples/calendar", project)
    command = [CLI, "batch", project / "calendar.goose", project / "plan.json", "--complete", "--wasm"]

    def batch_run(*options, error=None, jobs="1"):
        result = subprocess.run([*command, *options], env=dict(os.environ, GOOXEDO_JOBS=jobs),
                                capture_output=True, text=True)
        if error:
            if not result.returncode or error not in result.stderr or "/module.json" in result.stdout:
                raise AssertionError(f"checkpoint should have failed: {result}")
        elif result.returncode:
            raise AssertionError(result)
        return result

    def pins(result):
        return [s.split()[1] for s in result.stderr.splitlines() if s.startswith("Checkpoint ")]

    # Fail after the first success. Fix the second law, leave the first
    # unchanged and require a fresh complete module with one resumed member.
    second = project / "holidays.bend"
    good = second.read_text()
    second.write_text(good.replace("Some{False{}}", "Some{True{}}"))
    batch_run("--only", "weekday", "--only", "not_planned", error="no proof request for not_planned")
    batch_run("--only", "weekday", error="incomplete proof plan, 1 missing")
    failed = batch_run("--checkpoint", error="could not prove law holiday")
    first, = pins(failed)
    second.write_text(good)
    resumed = batch_run("--resume", first, jobs="2")
    if resumed.stderr.count("Rechecked checkpoint proof") != 1 or "proof for weekday" not in resumed.stderr:
        raise AssertionError(resumed)
    run(CLI, "replay", resumed.stdout.splitlines()[-1], "--kernel-only")
    complete = pins(resumed)[-1]
    original = project / "weekday.bend"
    correct = original.read_text()
    original.write_text(correct.replace("6n", "7n"))
    changed = batch_run("--resume", complete, error="day = 6n", jobs="2")
    module = json.loads(Path(resumed.stdout.splitlines()[-1]).read_bytes())
    root = next(f["root"] for f in module["functions"] if f["function"] == "weekday")
    if f"Bend failed for weekday (root {root})" not in changed.stderr:
        raise AssertionError(f"missing parallel failure location: {changed}")
    if "Rechecked checkpoint proof for weekday" in changed.stderr:
        raise AssertionError("an edited law reused an old proof")
    original.write_text(correct)
    # A compiler edit changes the IR and Wasm for the whole module. Only
    # the proof whose generated Bend inputs are unchanged may be reused.
    source = project / "calendar.goose"
    text = source.read_text()
    source.write_text(text.replace("!is_holiday", "is_holiday"))
    edited = batch_run("--resume", complete, error="could not prove law holiday")
    if edited.stderr.count("Rechecked checkpoint proof") != 1 or "proof for weekday" not in edited.stderr:
        raise AssertionError(edited)
    source.write_text(text)
    # Corrupt only the interrupted copy. The fresh module stays independent.
    member = Path(failed.stdout.splitlines()[-1]).parent / "Proof.bendtt"
    member.write_bytes(b"corrupt")
    batch_run("--resume", first, error="checkpoint proof mismatch")
    run(CLI, "replay", resumed.stdout.splitlines()[-1])
    index = ROOT / "build" / "checkpoints" / (first + ".json")
    index.write_text("{}")
    batch_run("--resume", first, error="checkpoint index mismatch")
    print("Interrupted batch resumed. Altered law, proof and checkpoint index rejected")


def automatic_checks(work):
    # The helper and its caller each use symbolic short-circuit conditions.
    # An ignored let still has to evaluate successfully on every input.
    path = work / "decide.goose"
    path.write_text("""fn outside(x: u8) -> bool { x < 42 || x > 45 }
export fn decide(x: u8) -> i64 {
    if outside(x) && x != 44 { return 7; }
    return 3;
}
fn strict(data: const u8[:], at: i64) -> bool {
    let ignored = data[at];
    return true;
}
""")
    plan = work / "automatic.json"
    plan.write_text(json.dumps([{"function": "decide", "auto": True}]))
    output = run(CLI, "batch", path, plan, "--wasm", "-O0")
    receipt = Path(output.decode().splitlines()[-1])
    record = json.loads(receipt.read_text())
    if (record["claims"] != {"defined": record["checks"]["total"]} or record["proofs"] is not None
            or not record["wasm"]["callees"]):
        raise AssertionError("automatic proof lost a call or misstated its scope")
    run(CLI, "replay", receipt)
    verify(path, "strict", "--auto", failure="L.defined")

    # The independent interval omits the redundant x != 44 comparison.
    # Altering either end must lose the proof, even for one byte.
    inside = ["&&", [">=", "x", 42], ["<=", "x", 45]]
    spec = ["if", inside, 3, 7]
    named = {
        "define": [
            ["between", ["value", "lo", "hi"],
             ["&&", [">=", ["arg", "value"], ["arg", "lo"]], ["<=", ["arg", "value"], ["arg", "hi"]]]],
            ["inside", ["x"], ["use", "between", ["arg", "x"], 42, 45]],
        ],
        "result": ["if", ["use", "inside", "x"], 3, 7],
    }
    folder = verify(path, "decide", "--returns", json.dumps(named), "--wasm", "-O2")
    result = folder / "receipt.json"
    run(CLI, "replay", result)
    changed = json.loads(result.read_text())
    assert changed["returns"] == spec
    for bad in [
        {"define": [["f", [], ["use", "f"]]], "result": ["use", "f"]},
        {"define": [["f", [], 0], ["f", [], 1]], "result": ["use", "f"]},
        {"define": [["f", ["a", "a"], 0]], "result": ["use", "f", 0, 1]},
        {**named, "result": ["use", "between", 42, 45]},
        {**named, "result": ["arg", "value"]},
        {**named, "result": ["use", "missing"]},
    ]:
        verify(path, "decide", "--returns", json.dumps(bad), failure="return definitions")
    named["define"][1][2][-1] = 44
    verify(path, "decide", "--returns", json.dumps(named), failure="L.returns")
    changed["returns"][1][2][2] = 44
    result.write_text(json.dumps(changed))
    audit = subprocess.run([CLI, "replay", result, "--kernel-only"], capture_output=True, text=True)
    if not audit.returncode or "unexpected return expression" not in audit.stderr:
        raise AssertionError(f"unbound return contract: {audit}")
    verify(path, "decide", "--returns", json.dumps(changed["returns"]), failure="L.returns")
    verify(path, "decide", "--returns", "false", failure="integer word result")
    print("Automatic totality and return proofs checked. A dropped let and changed interval were rejected")


def automatic_table(work):
    path = work / "guards.goose"
    path.write_text("""struct Cell { code: i64, flags: u32 }
struct Table { cells: Cell[>..] }
fn query(t: const Table&, id: i64) -> i64 {
    if id < 0 || id >= t.cells.len { return 0; }
    return t.cells[id].code;
}
fn accepts(t: const Table&, id: i64) -> bool {
    query(t, id) == 1 && t.cells[id].flags != 0
}
fn unchecked(t: const Table&, id: i64) -> i64 {
    if id < 0 || id > t.cells.len { return 0; }
    return t.cells[id].code;
}
fn other_index(t: const Table&, id: i64) -> bool {
    query(t, 1) == 1 && t.cells[id].code != 0
}
fn ignored(t: const Table&, id: i64) -> bool {
    let c: const Cell& = t.cells[id];
    return true;
}
fn too_late(t: const Table&, id: i64) -> bool {
    let c: const Cell& = t.cells[id];
    if id < 0 || id >= t.cells.len { return false; }
    return c.code == 42;
}
fn copied(t: const Table&, id: i64) -> bool {
    if id < 0 || id >= t.cells.len { return false; }
    let c = t.cells[id];
    return c.code == 42;
}
""")
    # A nonzero result from the helper licenses the second read only
    # when the call and the read have the same index.
    folder = verify(path, "accepts", "--auto")
    run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    verify(path, "unchecked", "--auto", failure="Location: checked")
    verify(path, "other_index", "--auto", failure="L.defined")
    # Indexing at a let is strict, including when optimization could
    # remove every subsequent use of the local value.
    for name in ("ignored", "too_late"):
        verify(path, name, "--auto", "--library", failure="Location: checked")
    verify(path, "copied", "--auto", "--library")
    # Slice-backed tables compile to two signed lt tests. At -O2 the
    # compiler inlines query and removes its explicit range check.
    path.write_text(path.read_text().replace("cells: Cell[>..]", "cells: const Cell[:]"))
    for level in ("-O0", "-O2"):
        folder = verify(path, "accepts", "--auto", "--wasm", level)
        run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    # A u16 column is zero extended, also from a row copied to the frame.
    rows = work / "halfword.goose"
    rows.write_text("""struct Token { start: i32, end: i32, source: u16, kind: u8, flags: u8 }
struct Program { text: i64, tokens: Token[>..] }
fn guarded(p: const Program&, token: i64) -> u16 {
    if token < 0 || token >= p.tokens.len { return 0; }
    return p.tokens[token].source;
}
fn copied(p: const Program&, token: i64) -> i64 {
    let t = p.tokens[token];
    return t.source as i64;
}
""")
    conditions = work / "halfword.json"
    conditions.write_text(json.dumps([{"function": "copied", "requires":
                                       ["<", "token", ["len", ["field", "p", "tokens"]]]}]))
    folder = verify(rows, "copied", "--auto", "--contracts", conditions, "--wasm", "-O2")
    target = (folder / "Target.bend").read_text()
    assert "W.LoadU16{}" in target and "W.Copy{}" in target
    run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    verify(rows, "guarded", "--auto", "--wasm", "-O2")
    print("Guarded rows passed. Missing, late and unrelated bounds checks were rejected")


def dependent_queries(work):
    path = work / "linked.goose"
    path.write_text("""struct Link { target: i64 }
struct Item { code: i64 }
struct Tables { links: const Link[:], items: const Item[:] }
fn lookup(t: const Tables&, id: i64) -> bool {
    let n = t.links[id].target;
    if n < 0 { return false; }
    return t.items[n].code == 7;
}
""")
    conditions = work / "linked.json"
    links = ["field", "t", "links"]
    items = ["field", "t", "items"]
    index = ["cell", links, "id", "target"]

    def bound(key):
        requires = ["&&", ["<", "id", ["len", links]],
                    ["||", ["negative", index], ["<", key, ["len", items]]]]
        conditions.write_text(json.dumps([{"function": "lookup", "requires": requires}]))

    def result(tag):
        return json.dumps(["if", ["negative", index], False, ["==", ["cell", items, index, "code"], tag]])

    args = ("--contracts", conditions, "--returns")
    bound(index)
    folder = verify(path, "lookup", *args, result(7), "--wasm", "-O2")
    run(CLI, "replay", folder / "receipt.json")
    # Use the same proof with a different tag in the return statement.
    # This checks that the independently elaborated goal constrains the proof.
    folder = Path(shutil.copytree(folder, work / "wrong-link-law"))
    law = folder / "LAWS.bend"
    text = law.read_text()
    if "G.Integer{7n}" not in text:
        raise AssertionError("missing literal in linked table contract")
    law.write_text(text.replace("G.Integer{7n}", "G.Integer{8n}"))
    bad = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
    if bad.returncode == 0 or "L.returns" not in bad.stdout + bad.stderr:
        raise AssertionError(f"altered dependent return contract: {bad}")
    verify(path, "lookup", *args, result(8), failure="could not prove the remaining branch")
    # The first ID need not be the index stored in that row.
    bound("id")
    verify(path, "lookup", "--contracts", conditions, "--auto", failure="could not prove the remaining branch")
    print("Linked queries passed. A changed answer and a bound on the wrong table index were rejected")

    # Dynamic arrays here use a page-indexed resolver with one argument.
    # The compiler library uses a different, two-argument channel resolver.
    fixture = ROOT / "examples/linked"
    plan = json.loads((fixture / "plan.json").read_text())[0]
    for level in ("-O0", "-O2"):
        folder = verify(fixture / "lookup.goose", "lookup", "--contracts", fixture / plan["contracts"],
                        "--returns", json.dumps(plan["returns"]), "--wasm", level)
        run("node", ROOT / "tests/wasm.mjs", folder)
        run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    page_resolver(work, folder)


def page_resolver(work, folder):
    case = Path(shutil.copytree(folder, work / "wrong-page-return"))
    receipt = case / "receipt.json"
    data = json.loads(receipt.read_text())
    if not data["wasm"].pop("empty_pages"):
        raise AssertionError("missing empty range assumption")
    receipt.write_text(json.dumps(data))
    bad = subprocess.run([CLI, "replay", receipt, "--kernel-only"], capture_output=True, text=True)
    if bad.returncode == 0 or ("page" not in bad.stderr and "inputs" not in bad.stderr):
        raise AssertionError(f"unexpected page resolver receipt check: {bad}")
    # Change only global 6, the exclusive upper endpoint. Restore all
    # claims and update the binary hash to exercise the initializer check.
    data["wasm"]["empty_pages"] = True
    image = case / "Module.wasm"
    contents = image.read_bytes()
    tail = bytes.fromhex("7f 01 41 00 0b 7f 01 41 7f 0b 7f 01 41 00 0b")
    if contents.count(tail) != 1:
        raise AssertionError("unexpected page global layout")
    image.write_bytes(contents.replace(tail, tail[:3] + bytes([1]) + tail[4:]))
    data["artifacts_sha256"]["Module.wasm"] = hashlib.sha256(image.read_bytes()).hexdigest()
    receipt.write_text(json.dumps(data))
    bad = subprocess.run([CLI, "replay", receipt, "--kernel-only"], capture_output=True, text=True)
    if bad.returncode == 0 or "page resolver global 6" not in bad.stderr:
        raise AssertionError(f"changed page range: {bad}")
    # Re-encode the helper to return local 1 instead of the address.
    path = case / "Target.bend"
    text = path.read_text()
    get = "W.Get{0n},\n    W.Step{W.ReturnOne{}"
    encoded = "32n, 0n, 15n, 11n"
    if get not in text or encoded not in text:
        raise AssertionError("unexpected page resolver fixture")
    path.write_text(text.replace(get, get.replace("0n", "1n"), 1)
                    .replace(encoded, "32n, 1n, 15n, 11n", 1))
    bad = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case, capture_output=True, text=True)
    if bad.returncode == 0 or "execution" not in bad.stdout + bad.stderr:
        raise AssertionError(f"changed page resolver result: {bad}")
    print("The page resolver passed. A missing range assumption and a re-encoded wrong address failed")


def local_updates(work):
    from changes import checked_rows, reject_ir, reject_wasm
    fixture = ROOT / "examples/updates"
    source = fixture / "math.goose"
    folders = batch(source, fixture / "plan.json")
    for folder in folders.values():
        run(CLI, "replay", folder / "receipt.json", "--require-current")
    folder = folders["optional_advance"]
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    change, = [n for n in nodes.values() if n["kind"] == 36]
    local, = [n for n in nodes.values() if n["kind"] == 10]
    reject_ir(ir, root, [
        (change, "integer", 27),
        (local, "flags", local["flags"] & ~1),
        (nodes[change["left"]], "symbol", nodes[nodes[root]["first"]]["symbol"]),
        (nodes[change["right"]], "type_id", 9),
    ])
    reject_wasm(folder, json.loads((folder / "receipt.json").read_bytes()), [
        ("subtract", "20 05 7c", "20 05 7d"),
        ("wrong operand", "20 05 7c", "20 04 7c"),
        ("stale result", "20 04 21 03", "20 00 21 03"),
    ])
    for name in ("advance", "rewind", "optional_advance"):
        result = subprocess.run([CLI, "verify", source, name, "--auto"], text=True, capture_output=True)
        if not result.returncode or "Safety.total: could not prove" not in result.stdout + result.stderr:
            raise AssertionError(f"unexpected unchecked update: {result}")
    print("Bend required safety of each reachable signed update")


def bitmap_scans(work):
    from changes import checked_rows, reject_ir, reject_wasm
    fixture = ROOT / "examples/bitmap"
    source = fixture / "math.goose"
    folders = batch(source, fixture / "plan.json")
    for folder in folders.values():
        run(CLI, "replay", folder / "receipt.json", "--require-current")
        subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)

    folder = folders["first_from"]
    ir, root, cap = checked_rows(folder)
    nodes = ir["nodes"]
    shift, = [n for n in nodes.values() if n["kind"] == 19 and n["integer"] == 43]
    decl, = cap.evidence["intrinsics"]
    reject_ir(ir, root, [
        (shift, "aux", 5),
        (nodes[shift["left"]], "type_id", 5),
        (nodes[shift["right"]], "type_id", 4),
        (nodes[shift["right"]], "coerced_type", 9),
        (nodes[nodes[decl]["first"]], "type_id", 5),
        (ir["tokens"][nodes[decl]["integer"]], "text", '"gs_clz"'),
    ])
    reject_wasm(folder, json.loads((folder / "receipt.json").read_bytes()), [
        ("sixth bit", "42 3f 83", "42 1f 83"),
        ("wrong shift", "83 86 83", "83 88 83"),
        ("mask inversion", "22 05 42 7f 85", "22 05 42 00 85"),
        ("empty mask", "42 00 51", "42 00 52"),
        ("ctz argument", "20 03 7a", "20 01 7a"),
    ])
    for count in ("cell", "(cell & 127)"):
        bad = work / "shift.goose"
        bad.write_text(f"export fn shift(x: u64, cell: i64) -> u64 {{ return x << {count}; }}\n")
        result = subprocess.run([CLI, "verify", bad, "shift", "--auto"], text=True, capture_output=True)
        if not result.returncode or "Safety.total: could not prove" not in result.stdout + result.stderr:
            raise AssertionError(f"unexpected signed count verdict: {result}")
    print("Both signed counts admitting an offset above 63 were rejected")


def decimal_digits(work):
    import division
    fixture = ROOT / "examples/division"
    folders = batch(fixture / "digits.goose", fixture / "digits.json")
    for folder in folders.values():
        run(CLI, "replay", folder / "receipt.json", "--require-current")
        division.digit(folder)


def decimal_writer(work):
    import decimal_writer as writer
    folder = work / "decimal-writer"
    folder.mkdir()
    writer.check(folder)


def unsigned_division(work):
    import division
    fixture = ROOT / "examples/division"
    source = fixture / "unsigned.goose"
    folders = batch(source, fixture / "unsigned.json")
    for folder in folders.values():
        run(CLI, "replay", folder / "receipt.json", "--require-current")
        division.unsigned(folder)
    for name, op in (("ratio", "u64.div"), ("residue", "u64.rem")):
        missing = subprocess.run([CLI, "verify", source, name,
                                  "--returns", json.dumps([op, "value", "divisor"])],
                                 text=True, capture_output=True)
        if not missing.returncode or "Safety.total: could not prove" not in missing.stdout + missing.stderr:
            raise AssertionError(f"unexpected unsigned verdict: {missing}")
    print("Bend required nonzero unsigned divisors")


def signed_division(work):
    import division
    fixture = ROOT / "examples/division"
    source = fixture / "math.goose"
    folders = batch(source, fixture / "plan.json")
    for name, folder in folders.items():
        run(CLI, "replay", folder / "receipt.json", "--require-current")
        if name == "divide":
            division.check(folder)
        else:
            division.modulo(folder)
    missing = subprocess.run([CLI, "verify", source, "remainder",
                              "--returns", '["i64.rem","value","divisor"]'], text=True, capture_output=True)
    if not missing.returncode or "Safety.total: could not prove" not in missing.stdout + missing.stderr:
        raise AssertionError(f"unexpected remainder verdict: {missing}")
    for condition in (None, ["!=", "divisor", 0]):
        options = []
        if condition:
            partial = work / "nonzero.json"
            partial.write_text(json.dumps([{"function": "divide", "requires": condition}]))
            options = ["--contracts", partial]
        result = subprocess.run([CLI, "verify", source, "divide", *options,
                                 "--returns", '["i64.div","value","divisor"]'], text=True, capture_output=True)
        if not result.returncode or "Safety.total: could not prove" not in result.stdout + result.stderr:
            raise AssertionError(f"unexpected division verdict for {condition}: {result}")
    print("Bend required a nonzero divisor and checked signed overflow for division")


def signed_products(work):
    fixture = ROOT / "examples/products"
    source = fixture / "math.goose"
    folders = batch(source, fixture / "plan.json")
    for folder in folders.values():
        run("node", ROOT / "tests/wasm.mjs", folder)
        run(CLI, "replay", folder / "receipt.json", "--require-current")
    wrong = work / "wrong-product.json"
    wrong.write_text(json.dumps([{"function": "multiply", "requires": ["mul-safe", "a", 16]}]))
    for contract, op, goal in [
        (None, "i64.mul", "Safety.total"),
        (wrong, "i64.mul", "Safety.total"),
        (fixture / "multiply.json", "i64.add", "L.returns"),
    ]:
        options = ["--contracts", contract] if contract else []
        run_case = subprocess.run([CLI, "verify", source, "multiply", *options,
                                   "--returns", json.dumps([op, "a", "b"])], capture_output=True, text=True)
        if not run_case.returncode or f"{goal}: could not prove" not in run_case.stdout + run_case.stderr:
            raise AssertionError(f"unexpected product verdict for {contract} and {op}: {run_case}")
    print("Signed product proofs rejected missing and incorrect guards and a false result")


def signed_math(work):
    import signed_sums
    signed_sums.result_width(GOOSEW, work)
    fixture = ROOT / "examples/arithmetic"
    source = fixture / "arithmetic.goose"
    folders = batch(source, fixture / "plan.json")
    words = batch(fixture / "i32.goose", fixture / "i32.json", options=("--complete",))
    mixed = batch(fixture / "mixed.goose", fixture / "mixed.json", options=("--complete",))
    offsets = fixture / "offsets.goose"
    signed_sums.offset_bounds(GOOSEW, offsets)
    shifted = batch(offsets, fixture / "offsets.json", options=("--complete",))
    for group, inspect in ((folders, signed_sums.check), (words, signed_sums.check),
                           (mixed, signed_sums.check), (shifted, signed_sums.offset)):
        for folder in group.values():
            inspect(folder)
            run("node", ROOT / "tests/wasm.mjs", folder)
            run(CLI, "replay", folder / "receipt.json", "--kernel-only", "--require-current")
    # INT32_MAX - 1 fits, but INT32_MAX + 1 does not.
    wrong = work / "wrong_guard.json"
    wrong.write_text('[{"function":"add_i32","requires":["defined",["i32.sub","a","b"]]}]')
    verify(fixture / "i32.goose", "add_i32", fixture / "add_i32", "--library", "--contracts", wrong,
           failure="Location: L.value")
    # 0 - INT64_MIN overflows even though INT64_MIN - 0 fits.
    wrong.write_text('[{"function":"sub_narrow_left","requires":["sub-safe","b",["widen","a"]]}]')
    verify(fixture / "mixed.goose", "sub_narrow_left", "--returns", '["i64.sub",["widen","a"],"b"]',
           "--library", "--contracts", wrong, failure="Safety.total: could not prove")
    # The word check alone admits INT32_MAX. Subtracting it from -2 overflows.
    wrong.write_text('[{"function":"from_minus_two","requires":["==",["i32.add","x",0],"x"]}]')
    verify(offsets, "from_minus_two", fixture / "from_minus_two", "--library", "--contracts", wrong,
           failure="Location: L.value")
    # Omitting the premise must leave an overflow branch with no result.
    # An adequate guard for subtraction cannot justify an addition result.
    post = '["i64.add","a","b"]'
    for name, options, expected in [
        ("add", [], "S.Fault"),
        ("subtract", ["--contracts", fixture / "subtract.json"], "S.difference"),
    ]:
        result = subprocess.run([CLI, "verify", source, name, "--returns", post, *options],
                                capture_output=True, text=True)
        if not result.returncode or expected not in result.stderr:
            raise AssertionError(f"unexpected signed arithmetic result: {result}")
    # Re-encode the changed opcode to leave encoding intact.
    case = work / "wrong_arithmetic"
    shutil.copytree(folders["add"], case)
    code = case / "Target.bend"
    original = code.read_text()
    if original.count("W.Add64{}") != 1 or original.count("124n, 33n") != 1:
        raise AssertionError("unexpected i64.add encoding")
    code.write_text(original.replace("W.Add64{}", "W.Sub64{}").replace("124n, 33n", "125n, 33n"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Target.execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected arithmetic verdict: {check}")
    # This rejects a + b == INT64_MAX when b is positive. Both source
    # captures agree on the mistake, so the independent law must catch it.
    wrong = work / "strict.goose"
    wrong.write_text("""export fn opt_add_safe(a: i64, b: i64) -> bool {
    if b > 0 { return a < 9223372036854775807 - b; }
    if b < 0 { return a >= -9223372036854775808 - b; }
    return true;
}
""")
    verify(wrong, "opt_add_safe", ROOT / "examples/optimizer/overflow", "--library",
           failure="Location: reduces")
    print("Signed sums and differences passed. A missing guard, wrong opcode and strict endpoint failed")


def compact_masks(work):
    fixture = ROOT / "examples/masks"
    folders = batch(fixture / "masks.goose", fixture / "plan.json")
    for folder in folders.values():
        run("node", ROOT / "tests/wasm.mjs", folder)
        run(CLI, "replay", folder / "receipt.json", "--kernel-only", "--require-current")
    case = work / "wrong_high_bit"
    shutil.copytree(folders["exact"], case)
    code = case / "Target.bend"
    original = code.read_text()
    # Change bit 56. Both the instruction and its final nonzero group
    # change together. Keep the final zero sign byte and total length.
    operand = "127n, 127n, 127n]}"
    encoded = "255n, 255n, 255n, 0n, 81n"
    if original.count(operand) != 1 or original.count(encoded) != 1:
        raise AssertionError("unexpected i64.const encoding")
    code.write_text(original.replace(operand, "127n, 127n, 126n]}")
                    .replace(encoded, "255n, 255n, 254n, 0n, 81n"))
    check = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                           capture_output=True, text=True)
    if not check.returncode or "Location: execution" not in check.stdout + check.stderr:
        raise AssertionError(f"unexpected constant verdict: {check}")
    print("Large masks passed. Changing bit 56 of a re-encoded i64 constant was rejected")


def signed_index(work):
    path = work / "narrow.goose"
    path.write_text("""struct Cell { code: i64 }
struct Table { cells: const Cell[:] }
fn at(t: const Table&, key: i32) -> i64 {
    if key >= 0 && key < t.cells.len { return t.cells[key].code; }
    return -1;
}
""")
    table = ["field", "t", "cells"]
    valid = ["&&", ["signed>=", "key", 0], ["signed<", ["widen", "key"], ["len", table]]]
    answer = ["if", valid, ["cell", table, "key", "code"], -1]
    for level in ("-O0", "-O2"):
        folder = verify(path, "at", "--returns", json.dumps(answer), "--wasm", level)
        run("node", ROOT / "tests/wasm.mjs", folder)
        run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    answer[-1] = -2
    verify(path, "at", "--returns", json.dumps(answer), failure="could not prove the remaining branch")
    path.write_text(path.read_text().replace("key < t.cells", "key <= t.cells"))
    verify(path, "at", "--auto", failure="could not prove the remaining branch")
    print("Signed index promotion passed. A changed sentinel and a one-past-end access were rejected")


def automatic_conditions(work):
    # Both the empty table and a first index just past the end are
    # excluded by the strict bound. A witness has to supply a row.
    path = work / "access.goose"
    path.write_text("""struct Item { code: i64 }
struct Table { cells: const Item[:] }
fn at(t: const Table&, id: i64) -> i64 { return t.cells[id].code; }
fn query(t: const Table&, id: i64) -> i64 {
    if id < 0 || id >= t.cells.len { return 0; }
    return t.cells[id].code;
}
""")
    conditions = work / "conditions.json"

    def require(name, expression):
        conditions.write_text(json.dumps([{"function": name, "requires": expression}]))

    table = ["field", "t", "cells"]
    cell = json.dumps(["cell", table, "id", "code"])
    length = ["len", table]
    require("at", ["<", "id", length])
    folder = verify(path, "at", "--contracts", conditions, "--returns", cell, "--wasm")
    run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    require("at", ["<=", "id", length])
    verify(path, "at", "--contracts", conditions, "--auto", failure="Location: checked")
    require("query", ["&&", ["signed>=", "id", 0], ["signed<", "id", length]])
    verify(path, "query", "--contracts", conditions, "--returns", cell)
    require("query", ["&&", ["signed>=", "id", 0], ["signed<=", "id", length]])
    verify(path, "query", "--contracts", conditions, "--returns", cell, failure="check_return")

    select = ROOT / "examples/select/select.goose"
    require("select", "condition")
    verify(select, "select", "--contracts", conditions, "--returns", '"yes"')
    require("select", ["&&", "condition", ["!", "condition"]])
    verify(select, "select", "--contracts", conditions, "--returns", '"yes"', failure="Safety.satisfiable")
    guarded = ROOT / "examples/guard"
    options = ("--contracts", guarded / "contracts.json", "--returns", '"flag"')
    verify(guarded / "guard.goose", "guarded", *options, "--wasm")
    path.write_text((guarded / "guard.goose").read_text().replace("flag && identity", "identity"))
    verify(path, "guarded", *options, failure="check_calls")
    print("Conditional return proved. Weaker bounds, an empty domain and an unguarded call failed")


def changed_interpreter(work, verified):
    # The selected program never evaluates literals. Reversing the
    # interpretation of a literal leaves every selected theorem provable.
    # Require the saved kernel to use the exact reference evaluator even
    # on operations that are not exercised by this particular program.
    case = work / "different_interpreter"
    shutil.copytree(verified, case)
    path = case / "Goose.bend"
    original = path.read_text()
    branch = "case Boolean{b}:\n      S.bit(b)"
    if original.count(branch) != 1:
        raise AssertionError("Goose Boolean branch changed")
    path.write_text(original.replace(branch, branch.replace("S.bit(b)", "S.bit(Bool.not(b))")))
    run("bend", "Verify.bend", "-o", "Proof.bendtt", cwd=case)
    # Restore the original library text and change just the elaborated
    # definitions. Checking archived source hashes alone misses this.
    path.write_text(original)
    receipt = case / "receipt.json"
    data = json.loads(receipt.read_text())
    data["artifacts_sha256"]["Proof.bendtt"] = hashlib.sha256((case / "Proof.bendtt").read_bytes()).hexdigest()
    receipt.write_text(json.dumps(data))
    result = subprocess.run([CLI, "replay", receipt, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "unrecognized source interpreter" not in result.stderr:
        raise AssertionError(f"unexpected interpreter replay result: {result}")
    # Requiring the current format must cover an attempted downgrade.
    data["format"] = 7
    del data["checks"]["interpreters"]
    receipt.write_text(json.dumps(data))
    cmd = [CLI, "replay", receipt, "--kernel-only"]
    old = subprocess.run(cmd, capture_output=True, text=True)
    if old.returncode or "Legacy receipt" not in old.stderr:
        raise AssertionError(f"missing legacy notice: {old}")
    result = subprocess.run([*cmd, "--require-current"], capture_output=True, text=True)
    if not result.returncode or "expected format" not in result.stderr:
        raise AssertionError(f"legacy interpreter passed current replay: {result}")
    print("A different but well-typed evaluator and a receipt downgrade were rejected")


def replay_checks(work, verified, source):
    receipt = verified / "receipt.json"
    run(CLI, "replay", receipt, "--require-current")
    # Keep the theorem statement, but replace its proof and update the
    # artifact digest. Full replay must bind the regenerated kernel input.
    case = work / "different-proof"
    shutil.copytree(verified, case)
    book = case / "Proof.bendtt"
    lines = book.read_text().splitlines(keepends=True)
    start = next(i for i, line in enumerate(lines) if line.startswith("LAWS_3a_select__true :"))
    lines[start + 1] = "  (.True, ())\n"
    book.write_text("".join(lines))
    data = json.loads(receipt.read_text())
    data["artifacts_sha256"][book.name] = hashlib.sha256(book.read_bytes()).hexdigest()
    (case / receipt.name).write_text(json.dumps(data))
    altered = subprocess.run([CLI, "replay", case / receipt.name], capture_output=True, text=True)
    if not altered.returncode or "recompiled receipt / artifacts_sha256 / Proof.bendtt mismatch" not in altered.stderr:
        raise AssertionError(f"saved proof was not bound to the checked one: {altered}")
    changed_interpreter(work, verified)
    source.write_text(source.read_text().replace("{ yes }", "{ no }"))
    stale = subprocess.run([CLI, "replay", receipt], capture_output=True, text=True)
    if not stale.returncode or f"{source} mismatch" not in stale.stderr:
        raise AssertionError(f"source change not detected: {stale}")
    run(CLI, "replay", receipt, "--kernel-only")

    # Insert an operator into whitespace. Every saved token still has
    # the exact same spelling, byte offset and line. Recomputing both
    # digests cannot make the proof apply to the different expression.
    case = work / "missing_operator"
    shutil.copytree(verified, case)
    path = case / "Sources.json"
    files = json.loads(path.read_text())
    files["0"] = files["0"].replace("{ yes }", "{!yes }")
    path.write_text(json.dumps(files) + "\n")
    data = json.loads(receipt.read_text())
    data["sources_sha256"][str(source.resolve())] = hashlib.sha256(files["0"].encode()).hexdigest()
    data["artifacts_sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    (case / receipt.name).write_text(json.dumps(data))
    changed = subprocess.run([CLI, "replay", case / receipt.name, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "select differs from checked syntax" not in changed.stderr:
        raise AssertionError(f"source and checked tree disagree: {changed}")

    # Change both the source and recorded token. The type and use
    # position survive, but the IR still points at the other parameter.
    case = work / "wrong_symbol"
    shutil.copytree(verified, case)
    data = json.loads(receipt.read_text())
    path = case / "Sources.json"
    files = json.loads(path.read_text())
    files["0"] = files["0"].replace("{ yes }", "{ no  }")
    path.write_text(json.dumps(files) + "\n")
    data["sources_sha256"][str(source.resolve())] = hashlib.sha256(files["0"].encode()).hexdigest()
    data["artifacts_sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    for artifact, style in [("capture.json", {"indent": 2}), ("CheckedRows.json", {"separators": (",", ":")})]:
        path = case / artifact
        changed = json.loads(path.read_text())
        token = next(t for t in changed["tokens"] if t["text"] == "yes" and t["line"] == 2)
        token["text"] = "no"
        path.write_text(json.dumps(changed, **style) + "\n")
        data["artifacts_sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    (case / receipt.name).write_text(json.dumps(data))
    changed = subprocess.run([CLI, "replay", case / receipt.name, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "resolves to a different binding" not in changed.stderr:
        raise AssertionError(f"unbound reference in checked source: {changed}")

    # Swap the checked branches, keeping all the original names, types
    # and proof terms intact. This used to need the original checkout.
    case = work / "swapped_rows"
    shutil.copytree(verified, case)
    path = case / "CheckedRows.json"
    rows = json.loads(path.read_text())
    branch = next(n for n in rows["nodes"] if n["kind"] == 27)
    branch["right"], branch["third"] = branch["third"], branch["right"]
    path.write_text(json.dumps(rows, separators=(",", ":")) + "\n")
    data = json.loads(receipt.read_text())
    data["artifacts_sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    (case / receipt.name).write_text(json.dumps(data))
    changed = subprocess.run([CLI, "replay", case / receipt.name, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "Capture.bend differs from checked rows" not in changed.stderr:
        raise AssertionError(f"unbound checked branches in proof: {changed}")

    # Extra blocks preserve the interpreter result, so the kernel can
    # prove all the original laws about a different tree. Restore the
    # real projection to make the mismatch visible only across artifacts.
    case = work / "different_tree"
    shutil.copytree(verified, case)
    captured = case / "Capture.bend"
    program = captured.read_text()
    old = "G.Block{G.Name{1n}}"
    if program.count(old) != 1:
        raise AssertionError("selection tree changed")
    captured.write_text(program.replace(old, "G.Block{" + old + "}"))
    run("bend", "Verify.bend", "-o", "Proof.bendtt", cwd=case)
    captured.write_text(program)
    data = json.loads(receipt.read_text())
    path = case / "Proof.bendtt"
    data["artifacts_sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    (case / receipt.name).write_text(json.dumps(data))
    changed = subprocess.run([CLI, "replay", case / receipt.name, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "captured tree differs from BendTT" not in changed.stderr:
        raise AssertionError(f"unbound interpreter input in proof: {changed}")

    # Changing the answer in a theorem and updating its file digest should
    # still fail in the standalone kernel, even without the source checkout.
    case = work / "changed"
    shutil.copytree(verified, case)
    path = case / "Proof.bendtt"
    text = path.read_text()
    before = next(line for line in text.splitlines() if line.startswith("LAWS_3a_select__true :"))
    after = before.replace("(.Some, (x0, ()))", "(.Some, (x1, ()))")
    if before == after:
        raise AssertionError("BendTT encoding changed")
    path.write_text(text.replace(before, after))
    data = json.loads(receipt.read_text())
    data["artifacts_sha256"][path.name] = hashlib.sha256(path.read_bytes()).hexdigest()
    (case / receipt.name).write_text(json.dumps(data))
    changed = subprocess.run([CLI, "replay", case / receipt.name, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "BendTT rejected" not in changed.stderr:
        raise AssertionError(f"changed theorem not rejected by the kernel: {changed}")
    # This time the theorem and its proof are both valid, but the
    # conclusion has acquired an impossible extra premise.
    case = work / "narrowed"
    shutil.copytree(verified, case)
    verify_file = case / "Verify.bend"
    prefix, claim = verify_file.read_text().split("law certified:")
    claim = claim.replace("  (&answer:", "  for impossible: Empty\n  (&answer:", 1)
    claim = claim.replace("def certified(p0, p1, p2, m):", "def certified(p0, p1, p2, m, impossible):")
    verify_file.write_text(prefix + "law certified:" + claim)
    run("bend", "Verify.bend", "-o", "Proof.bendtt", cwd=case)
    data = json.loads(receipt.read_text())
    for file in ("Verify.bend", "Proof.bendtt"):
        data["artifacts_sha256"][file] = hashlib.sha256((case / file).read_bytes()).hexdigest()
    line = next(s for s in (case / "Proof.bendtt").read_text().splitlines() if s.startswith("certified : "))
    data["checks"]["certified"] = line.removeprefix("certified : ").removesuffix(" =")
    (case / receipt.name).write_text(json.dumps(data))
    changed = subprocess.run([CLI, "replay", case / receipt.name, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "unexpected certified statement" not in changed.stderr:
        raise AssertionError(f"narrowed conclusion not rejected by statement audit: {changed}")
    print("Full and standalone replay passed, stale source and changed theorem rejected")


def certificate_checks(work, verified):
    offline = work / "detached"
    offline.mkdir()
    tool = shutil.copy(ROOT / "tools/certificate.py", offline)
    cert = offline / "contract.json"
    run(sys.executable, "-I", tool, "issue", verified / "receipt.json", cert, "--gooxedo", CLI)
    pin = hashlib.sha256(cert.read_bytes()).hexdigest()
    kernel = run(sys.executable, "-c", "from trusted.kernel import kernel_path; print(kernel_path())",
                 cwd=ROOT).decode().strip()
    evidence = offline / "evidence"
    shutil.copytree(verified, evidence)
    receipt = evidence / "receipt.json"
    cmd = [sys.executable, "-I", tool, "check", receipt, cert, "--kernel", kernel, "--expect", pin]

    def check(error=None):
        result = subprocess.run(cmd, cwd=offline, env={"PATH": "", "TMPDIR": str(offline)},
                                capture_output=True, text=True)
        if error is None:
            if result.returncode or "BendTT confirmed" not in result.stdout:
                raise AssertionError(result)
        elif result.returncode == 0 or error not in result.stderr:
            raise AssertionError(result)

    # Remove the original proof and Goose files from their recorded paths.
    (work / "guard").rename(work / "hidden")
    try:
        check()
        for name, old, new in [
            ("Sources.json", b"flag", b"swap"),
            ("contracts.json", b"identity", b"guarded"),
            ("Proof.bendtt", b"Capture_3a_inputs", b"Capture_3a_other"),
            ("Proof.bendtt", b"Goose_3a_eval", b"Goose_3a_test"),
            ("LAWS.bend", b"Some{flag}", b"Some{True{}}"),
        ]:
            path = evidence / name
            original = path.read_bytes()
            assert old in original, name
            path.write_bytes(original.replace(old, new))
            check(f"{name} digest mismatch")
            # Updating both the receipt and an externally supplied certificate
            # cannot extend the reviewer's previously trusted pin.
            raw = receipt.read_bytes()
            record = json.loads(raw)
            record["artifacts_sha256"][name] = hashlib.sha256(path.read_bytes()).hexdigest()
            receipt.write_text(json.dumps(record))
            check("unrecognized receipt digest")
            approved = cert.read_bytes()
            forged = json.loads(approved)
            forged["receipt_sha256"] = hashlib.sha256(receipt.read_bytes()).hexdigest()
            cert.write_text(json.dumps(forged))
            check("unrecognized certificate digest")
            cert.write_bytes(approved)
            receipt.write_bytes(raw)
            path.write_bytes(original)
    finally:
        (work / "hidden").rename(work / "guard")
    print("Detached proof checked without project inputs. Evidence and certificate edits rejected")


def cursor_summaries(work):
    # A complete module built from the unmodified declarations for the
    # single-byte path in binary.goose. Keep both overloads in scope.
    lib = LIBRARY.read_text()
    source = work / "cursor.goose"
    parts = ["namespace cursor;\nimport std;", next(line for line in lib.splitlines()
                                                 if line.startswith("struct Reader "))]
    for signature in ("range_ok(", "read_u8(data:", "advance(", "read_u8(r:"):
        start = lib.index("fn " + signature)
        parts.append(lib[start:lib.index("\n}", start) + 2])
    source.write_text("\n".join(parts) + "\n")
    examples = ROOT / "examples"
    plan = work / "cursor.json"
    members = []
    for item in json.loads((examples / "read.json").read_bytes()):
        if item["function"] in ("read_u8", "range_ok", "advance"):
            for key in ("proofs", "contracts"):
                if key in item:
                    item[key] = str(examples / item[key])
            members.append(item)
    plan.write_text(json.dumps(members))
    report = run(CLI, "batch", source, plan, "--wasm", "-O2", "--check-calls").decode()
    module = Path(report.splitlines()[-1])
    replay = run(CLI, "replay", module, "--kernel-only", "--check-calls").decode()
    for results in (report, replay):
        if "Matched 1 cursor effect" not in results:
            raise AssertionError(results)

    # Keeping the return flag but discarding a successful increment
    # must fail even before comparing the two members.
    wrong = work / "discarded_increment.json"
    rules = json.loads((examples / "advance/conditions.json").read_bytes())
    rules[0]["returns"][-1] = 0
    wrong.write_text(json.dumps(rules))
    verify(source, "advance", examples / "advance", "--library", "--contracts", wrong, failure="Safety.effect")
    print("Cursor substitution matched both overloads. A discarded increment failed")


def contract_checks(work, advance, cursor):
    root = json.loads((advance / "receipt.json").read_text())
    caller = json.loads((cursor / "receipt.json").read_text())
    if "satisfiable" not in root["checks"] or root["contracts"]["entry"] is None:
        raise AssertionError("conditional receipt is missing its precondition or witness")
    if "calls" not in caller["checks"] or caller["contracts"]["entry"] is not None:
        raise AssertionError("reader must discharge the call without an entry precondition")
    run(CLI, "replay", advance / "receipt.json")
    run(CLI, "replay", cursor / "receipt.json")

    # Change both the saved contract and its display metadata, with the
    # correct new hash. The existing proof still checks the old condition.
    case = work / "changed_condition"
    shutil.copytree(advance, case)
    root["contracts"]["entry"]["requires"] = True
    rules = case / "contracts.json"
    rules.write_text(json.dumps([root["contracts"]["entry"]]))
    root["artifacts_sha256"]["contracts.json"] = hashlib.sha256(rules.read_bytes()).hexdigest()
    receipt = case / "receipt.json"
    receipt.write_text(json.dumps(root))
    changed = subprocess.run([CLI, "replay", receipt, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "unexpected entry definition" not in changed.stderr:
        raise AssertionError(f"precondition change escaped the audit: {changed}")

    # Both programs implement Boolean identity. Only the short-circuit
    # version satisfies the callee's precondition on all executed calls.
    example = work / "guard"
    shutil.copytree(ROOT / "examples/guard", example)
    source = example / "guard.goose"
    contracts = example / "contracts.json"
    verified = verify(source, "guarded", example, "--contracts", contracts, "--wasm")
    certificate_checks(work, verified)
    source.write_text(source.read_text().replace("flag && identity", "identity"))
    verify(source, "guarded", example, "--wasm")
    verify(source, "guarded", example, "--contracts", contracts, "--wasm", failure="Safety.calls")
    contracts.write_text('[{"function": "guarded", "requires": false}]')
    with (example / "PROOF.bend").open("a") as proof:
        proof.write("\ndef Safety.satisfiable():\n  (False{}, {==})\n")
    verify(source, "guarded", example, "--contracts", contracts, failure="Safety.satisfiable")
    print("Precondition replay passed, altered assumptions, invalid calls and vacuity rejected")


def direct_call_checks(work, module, gate):
    sys.path.insert(0, str(ROOT))
    from tools import extractor
    sys.path.pop(0)
    # A dispatch flag overrides a perfectly plausible symbol link. A
    # non-function symbol cannot identify a statically called declaration.
    rows = module.parent / f"function-{gate['root']}" / "CheckedRows.json"
    call = next(n for n in json.loads(rows.read_bytes())["nodes"] if n["kind"] == 20)
    for mode in ("dispatch", "nonfunction"):
        case = work / mode
        shutil.copytree(rows.parent, case)
        for path in (module.parent / "Checked.json", case / rows.name):
            ir = json.loads(path.read_bytes())
            if mode == "dispatch":
                next(n for n in ir["nodes"] if n["id"] == call["id"])["flags"] |= 1 << 33
            else:
                next(s for s in ir["symbols"] if s["id"] == call["symbol"])["flags"] &= ~1
            data = json.dumps(ir, separators=(",", ":")).encode()
            if path.name == "Checked.json":
                check = subprocess.run([*extractor.command(len(data)), "gate", str(gate["root"])],
                                       input=data, capture_output=True)
                if not check.returncode or b"direct call" not in check.stderr:
                    raise AssertionError(check)
            else:
                path.write_bytes(data)
                member = case / "receipt.json"
                record = json.loads(member.read_bytes())
                record["artifacts_sha256"][rows.name] = hashlib.sha256(data).hexdigest()
                member.write_text(json.dumps(record))
                result = subprocess.run([CLI, "replay", member, "--kernel-only"], capture_output=True)
                if not result.returncode or b"IR capture:" not in result.stderr or b"direct" not in result.stderr:
                    raise AssertionError(result)


def group_checks(command):
    # relay -> accept is closed, though the exported caller is outside it.
    selected = [*command, "--only", "relay", "--only", "accept"]
    report = run(*selected, "--check-group").decode()
    module = Path(report.splitlines()[-1])
    replay = run(CLI, "replay", module, "--kernel-only", "--check-group").decode()
    for output in (report, replay):
        assert "2 of 3 declarations in scope (1 unproved)" in output, output
        assert "Matched 1 conditional" in output and "internal relay" in output, output
    members = json.loads(module.read_bytes())["functions"]
    relay = module.parent / f"function-{next(f['root'] for f in members if f['function'] == 'relay')}"
    for args, why in [
        ([*command, "--only", "relay", "--check-group"], "has no member proof"),
        ([*selected, "--check-calls"], "incomplete proof plan"),
        ([CLI, "replay", module, "--kernel-only", "--check-calls"], "require complete coverage"),
        ([CLI, "replay", module, "--check-group", "--check-calls"], "not allowed with"),
        ([CLI, "replay", relay / "receipt.json", "--check-group"], "requires a module receipt"),
    ]:
        failure = subprocess.run(args, text=True, capture_output=True)
        if not failure.returncode or why not in failure.stderr:
            raise AssertionError(failure)


def gate_checks(work):
    project = work / "gate"
    shutil.copytree(ROOT / "examples/gate", project)
    source = project / "gate.goose"
    plan = project / "plan.json"
    command = [CLI, "batch", source, plan, "--wasm", "-O2"]
    group_checks(command)
    report = run(*command, "--check-calls").decode()
    module = Path(report.splitlines()[-1])
    receipt = json.loads(module.read_bytes())
    gate = next(e for e in receipt["functions"] if e["function"] == "gate")
    run("node", ROOT / "tests/wasm.mjs", module.parent / f"function-{gate['root']}")
    replay = run(CLI, "replay", module, "--check-calls", "--kernel-only").decode()
    for results in (report, replay):
        if ("Matched 3 conditional" not in results or "internal relay" not in results
                or "Matched 2 scalar return summaries" not in results):
            raise AssertionError(results)

    direct_call_checks(work, module, gate)

    # A true constant agrees on reachable inputs, but is not the return
    # expression independently proved by relay. The module must reject it.
    standalone = project / "gate.json"
    rules = json.loads(standalone.read_bytes())
    rules[1]["returns"] = True
    standalone.write_text(json.dumps(rules))
    failure = subprocess.run([*command, "--check-calls"], text=True, capture_output=True)
    if not failure.returncode or "different return summary" not in failure.stderr:
        raise AssertionError(failure)
    # A false constant disagrees on the live branch even in isolation.
    rules[1]["returns"] = False
    standalone.write_text(json.dumps(rules))
    verify(source, "gate", "--auto", "--library", "--contracts", standalone, failure="check_summaries")

    # All individual proofs still succeed with an absent or weaker rule.
    # Prove this with a normal complete batch, then require composition.
    rules = json.loads((project / "relay.json").read_bytes())
    standalone.write_text(json.dumps(rules[1:]))
    archive = Path(run(*command, "--complete").decode().splitlines()[-1])
    for mode in ("--check-calls", "--check-group"):
        failure = subprocess.run([CLI, "replay", archive, "--kernel-only", mode], text=True, capture_output=True)
        if not failure.returncode or "has no call condition" not in failure.stderr or "-> accept" not in failure.stderr:
            raise AssertionError(failure)
    rules[0]["requires"] = True
    standalone.write_text(json.dumps(rules))
    failure = subprocess.run([*command, "--check-calls"], text=True, capture_output=True)
    if not failure.returncode or "different call condition" not in failure.stderr:
        raise AssertionError(failure)
    folder = Path(next(line for line in failure.stderr.splitlines()
                       if line.startswith("Module directory ")).removeprefix("Module directory "))
    if (folder / "module.json").exists():
        raise AssertionError("failed composition produced a module receipt")
    rules[0]["requires"] = False
    standalone.write_text(json.dumps(rules))
    verify(source, "gate", "--auto", "--library", "--contracts", standalone, failure="check_calls")
    print("Three nested call obligations matched. Missing, weaker and contradictory rules rejected")


def module_checks(work):
    import linkage
    linkage.check_receipts(work, lambda *args: run(CLI, *args))
    linkage.check_swap(work)
    # Two indistinguishable implementations still need distinct bindings.
    # Prove both under one build, including the private function.
    source = work / "two.goose"
    example = ROOT / "examples/select"
    code = (example / "select.goose").read_text()
    source.write_text(code.replace("export fn select", "fn second") + code)
    plans = []
    for name in ("select", "second"):
        plan = work / (name + ".json")
        plan.write_text(json.dumps([{"function": name, "proofs": str(example)}]))
        plans.append(plan)
    for requests, error in [([plans[0]], "1 missing"), ([*plans, plans[0]], "duplicate declarations")]:
        result = subprocess.run([CLI, "batch", source, *requests, "--complete"], capture_output=True, text=True)
        if not result.returncode or error not in result.stderr:
            raise AssertionError(f"unreliable coverage check: {result}")
    out = run(CLI, "batch", source, *plans, "--complete", "--wasm", "-O2")
    manifest = Path(out.decode().splitlines()[-1])
    run(CLI, "replay", manifest)
    record = json.loads(manifest.read_text())
    first, second = record["functions"]
    # Even an internally rehashed compiler report cannot move an
    # ordinary function by dropping its private predecessor.
    stats = manifest.with_name("Stats.json")
    raw_stats = stats.read_bytes()
    forged = json.loads(raw_stats)
    entries = forged["function_names"]
    entries.remove(next(e for e in entries if e["id"] == first["root"]))
    altered = manifest.with_name("incomplete-stats.json")
    try:
        stats.write_text(json.dumps(forged))
        altered.write_text(json.dumps({**record, "stats_sha256": hashlib.sha256(stats.read_bytes()).hexdigest()}))
        result = subprocess.run([CLI, "replay", altered, "--kernel-only"], capture_output=True, text=True)
        if not result.returncode or "missing function in build statistics" not in result.stderr:
            raise AssertionError(f"unreliable function rank: {result}")
    finally:
        stats.write_bytes(raw_stats)
        altered.unlink(missing_ok=True)
    source.rename(work / "hidden.goose")
    run(CLI, "replay", manifest, "--kernel-only", "--require-current")
    # A standalone proof still encodes exactly the same bytes if we
    # redirect it to its twin and update every saved boundary. Visibility
    # must come from the archived source and the actual export section.
    for own, twin in ((first, second), (second, first)):
        folder = manifest.parent / f"function-{own['root']}"
        moved = json.loads((folder / "receipt.json").read_bytes())
        other = manifest.parent / f"function-{twin['root']}" / "receipt.json"
        target = json.loads(other.read_bytes())["wasm"]
        for key in ("function_index", "exports", "body_offset", "instruction_offset", "end_offset"):
            moved["wasm"][key] = target[key]
        swapped = folder / "swapped.json"
        swapped.write_text(json.dumps(moved))
        result = subprocess.run([CLI, "replay", swapped, "--kernel-only"], capture_output=True, text=True)
        if not result.returncode or "Wasm entry exports differ from source" not in result.stderr:
            raise AssertionError(f"wrong Wasm body visibility: {result}")
        swapped.unlink()
    # An unobserved part of a symbol can leave the projection unchanged.
    # A module also binds these rows to the common checked artifact.
    rows = manifest.parent / f"function-{first['root']}" / "CheckedRows.json"
    raw = rows.read_bytes()
    checked = json.loads(raw)
    checked["symbols"][0]["scope"] += 1
    rows.write_text(json.dumps(checked, separators=(",", ":")) + "\n")
    result = subprocess.run([CLI, "replay", manifest, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "checked rows from full IR" not in result.stderr:
        raise AssertionError(f"unbound module rows: {result}")
    rows.write_bytes(raw)

    # Omitting a member from the list must fail even with every file
    # still present and all individual proofs valid.
    manifest.write_text(json.dumps({**record, "functions": [first]}))
    result = subprocess.run([CLI, "replay", manifest, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "module receipt / functions mismatch" not in result.stderr:
        raise AssertionError(f"missing receipt accepted: {result}")
    # Replacing a proof with another valid one cannot change the
    # declaration it belongs to, even after updating the member digest.
    path = manifest.parent / f"function-{first['root']}" / "receipt.json"
    other = manifest.parent / f"function-{second['root']}" / "receipt.json"
    path.write_bytes(other.read_bytes())
    first["receipt_sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    manifest.write_text(json.dumps(record))
    result = subprocess.run([CLI, "replay", manifest, "--kernel-only"], capture_output=True, text=True)
    if not result.returncode or "module receipt mismatch for function name" not in result.stderr:
        raise AssertionError(f"substituted function accepted: {result}")
    print("Module coverage, full replay, standalone replay and omitted or substituted members checked")


def cast_checks(work):
    sys.path.insert(0, str(ROOT))
    from trusted import conversion, frontend
    sys.path.pop(0)
    source = work / "convert.goose"
    source.write_text("""fn widen(a: i32) -> i64 { return a as i64; }
fn narrow(a: i64) -> u8 { return a as! u8; }
fn pass(a: i32) -> u8 { return narrow(a); }
""")
    raw = run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", source)
    report = json.loads(run(CLI, "frontend", "--source", source, "--prove-casts", "-O2", "--json"))
    receipt = Path(report["casts"])
    saved = json.loads(receipt.read_bytes())
    assert len(saved["sites"]) == 2 and len(saved["arguments"]) == 1
    assert {tuple(key) for key in saved["shapes"]} == {(4, 5, False), (5, 6, True)}
    ir = json.loads(raw)
    cast = next(n for n in ir["nodes"] if n["kind"] == 45 and n["type_id"] == 6)
    cast["flags"] ^= 512
    try:
        frontend.check(json.dumps(ir).encode(), None, projections={"casts": (conversion, {})})
    except ValueError as exc:
        if "wrong cast type or policy" not in str(exc):
            raise
    else:
        raise AssertionError("wrapping cast treated as checked")

    # A u32 source requires a different extension from an i32 source.
    wrong = saved["shapes"]
    wrong[wrong.index([4, 5, False])][0] = 8
    try:
        conversion.audit(wrong, receipt.parent / "Proof.bendtt")
    except ValueError as exc:
        if "wrong kernel conversion" not in str(exc):
            raise
    else:
        raise AssertionError("wrong widening certificate accepted")
    model = receipt.parent / "Conversion.bend"
    original = model.read_text()
    try:
        model.write_text(original.replace("Sign{top,k}: B.extend(top,k,bits)",
                                          "Sign{top,k}: B.fill(False{},1n+top,k,bits)"))
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=receipt.parent,
                                capture_output=True, text=True)
        if not result.returncode or "Location: extend" not in result.stdout + result.stderr:
            raise AssertionError(result)
    finally:
        model.write_text(original)
    print("Bend rejected zero extension of a signed word and the audit rejected a wrong cast policy")


def binding_checks(work):
    sys.path.insert(0, str(ROOT))
    from trusted import bindings, frontend
    sys.path.pop(0)
    source = work / "shadow.goose"
    source.write_text("""let n: i64 = 7;

fn sum(xs: const i64[:], flag: bool) -> i64 {
    var total: i64 = n;
    if flag {
        let n = n + 3;
        total += n;
    } else {
        let n = 5;
        total += n;
    }
    for i in (if flag { 1 } else { 0 })..xs.len {
        let n = xs[i];
        total += n;
    }
    return total;
}
""")
    raw = run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", source)
    report = json.loads(run(CLI, "frontend", "--source", source, "--prove-bindings", "-O2", "--json"))
    receipt = Path(report["bindings"])
    run(CLI, "replay", receipt)
    record = json.loads(receipt.read_bytes())
    ir = json.loads(raw)
    nodes = ir["nodes"]
    # Independent expectations by source line. The RHS of the first
    # shadowing initializer still refers to the global.
    def token(i):
        return ir["tokens"][nodes[i]["token"]]

    names = {token(use)["line"]: (use, decl, shape) for use, _, decl, shape in record["uses"]
             if token(use)["text"] == "n"}
    assert {line: token(decl)["line"] for line, (_, decl, _) in names.items()} == {
        4: 1, 6: 1, 7: 6, 10: 9, 14: 13}
    for line, substitute in [(6, 7), (7, 4), (7, 10), (14, 7)]:
        ir = json.loads(raw)
        ir["nodes"][names[line][0]]["symbol"] = nodes[names[substitute][1]]["symbol"]
        try:
            frontend.check(json.dumps(ir).encode(), None, projections={"bindings": (bindings, {})})
        except ValueError as exc:
            if "wrong lexical binding" not in str(exc):
                raise
        else:
            raise AssertionError("incorrect variable binding accepted")

    # Redirect a valid local lookup to the visible but shadowed global.
    shapes = record["shapes"]
    i = names[7][2]
    shapes[i][2] = len(shapes[i][1]) - 1
    try:
        bindings.audit(shapes, receipt.parent / "Proof.bendtt")
    except ValueError as exc:
        if "wrong kernel binding" not in str(exc):
            raise
    else:
        raise AssertionError("incorrect binding accepted by statement audit")
    (receipt.parent / "Shadow.bend").write_text(bindings.proofs(shapes))
    result = subprocess.run(["bend", "Shadow.bend", "--verdict"], cwd=receipt.parent,
                            capture_output=True, text=True)
    if not result.returncode or f"Location: binding{i}" not in result.stdout + result.stderr:
        raise AssertionError(result)
    print("Lexical lookup replayed and rejected use before declaration, shadowing and sibling substitutions")


def lexer_checks(work):
    sys.path.insert(0, str(ROOT))
    from trusted import lexer, syntax
    sys.path.pop(0)
    source = work / "spellings.goose"
    data = b"/* if /*..*/ */ fn test() -> f64 { return 1.5e-2; }\n"
    source.write_bytes(data)
    rows = json.loads(run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", source))["tokens"]
    lines = syntax.Source(data).lines
    assert lexer.stream(data, lines, rows)["kinds"][3] == 1

    def reject(check, error):
        try:
            check()
        except ValueError as exc:
            if error not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted {error}")

    reject(lambda: lexer.stream(data, lines, rows[1:]), "token mismatch")
    rows[0]["kind"] = 1
    reject(lambda: lexer.stream(data, lines, rows), "token mismatch")
    words = [t for _, t in syntax.tokenize((SELFHOST / "lexer.goose").read_bytes())]
    words[words.index("3005")] = "3006"
    reject(lambda: lexer.keyword_source(words), "unexpected keyword lookup")
    words[words.index("5375331")] = "5375332"
    reject(lambda: lexer.table(words), "wrong keyword metadata")
    words[words.index("175", words.index("LEX_PUNCT"))] = "47"
    reject(lambda: lexer.byte_tables(words), "wrong punctuation class")
    print("Rejected missing and mistyped tokens and changed hash, keyword and punctuation tables")


def import_checks(work):
    sys.path.insert(0, str(ROOT))
    from trusted import frontend, modules
    sys.path.pop(0)
    folder = work / "imports"
    folder.mkdir()
    source = folder / "entry.goose"
    source.write_text("import a; import b; /* import ignored; */ fn root() -> i32 { return 1; }")
    for name in ("a", "b"):
        (folder / f"{name}.goose").write_text(f"import shared; fn {name}() -> i32 {{ return 2; }}")
    (folder / "shared.goose").write_text("import std; fn shared() -> i32 { return 3; }")
    raw = run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", source)
    report = json.loads(run(CLI, "frontend", "--source", source, "--prove-modules", "--json"))
    saved = json.loads(Path(report["modules"]).read_bytes())
    assert saved["order"] == [3, 2, 1, 4, 0] and saved["shapes"] == [[], [0], [1], [1], [2, 3]]
    run(CLI, "replay", report["modules"])

    def reject(ir, message):
        try:
            frontend.check(json.dumps(ir).encode(), None, projections={"modules": (modules, {})})
        except ValueError as exc:
            if message not in str(exc):
                raise
        else:
            raise AssertionError(f"accepted {message}")

    ir = json.loads(raw)
    first, second = [n for n in ir["nodes"] if n["kind"] == 1][:2]
    first["aux"] = first["integer"] = first["token"] = second["token"]
    reject(ir, "wrong import row")
    ir = json.loads(raw)
    ir["nodes"][0]["first"] = second["id"]
    reject(ir, "wrong import count")
    (folder / "std.goose").write_text("fn local() -> i32 { return 4; }")
    reject(json.loads(raw), "wrong module resolution")
    print("Shared imports, redirection, omission and local shadowing checked")


def frontend_checks(work):
    import default_calls
    default_calls.check(work, GOOSEW)
    import depth_queries
    depth_queries.check(work, GOOSEW)
    import frame_calls
    frame_calls.check()
    import float_bits
    float_bits.shapes(work, GOOSEW)
    sys.path.insert(0, str(ROOT))
    from trusted import frontend
    sys.path.pop(0)
    source = work / "interfaces.goose"
    source.write_text("""struct Leaf { ok: bool, code: i32 }
struct State { rows: Leaf[:], flags: i64 }
fn good(s: const State&, i: i64) -> bool { return s.rows[i].ok; }
fn evil(s: const State&, i: i64) -> bool { return !s.rows[i].ok; }
fn check(s: const State&, i: i64) -> bool { return good(s, i); }
fn copy(s: const State&, i: i64) -> Leaf { return s.rows[i]; }
""")
    raw = run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", source)
    report = json.loads(run(CLI, "frontend", "--source", source, "--prove-layouts", "--prove-abi", "--prove-reads", "-O0", "--json"))
    if (report["checks"]["functions"] != 4 or report["checks"]["fields"] != 4
            or report["checks"]["layout_proofs"] != 2):
        raise AssertionError(report)
    reads = Path(report["reads"])
    run(CLI, "replay", reads)
    # A same-width type substitution, a different field identity and a
    # shifted member remain plausible to a byte-only proof.
    original = reads.read_bytes()
    try:
        for i in [2, 3, 4]:
            record = json.loads(original)
            field = record["paths"][0]["steps"][-2]
            assert field[0] == "Member"
            field[i] = 6 if i == 2 else field[i] + 1
            reads.write_text(json.dumps(record))
            failed = subprocess.run([CLI, "replay", reads], capture_output=True, text=True)
            if not failed.returncode or "projection receipt differs in paths" not in failed.stderr:
                raise AssertionError(failed)
    finally:
        reads.write_bytes(original)
    from trusted import access
    shapes = json.loads(original)["shapes"]
    shapes[0][1][1] += 1
    try:
        access.audit(shapes, reads.parent / "Proof.bendtt")
    except ValueError as exc:
        if "wrong offset, stride or width" not in str(exc):
            raise
    else:
        raise AssertionError("incorrect kernel array stride accepted")
    abi = Path(report["abi"])
    instances = json.loads(abi.read_bytes())["instances"]
    roots = [r for group in instances.values() for r in group]
    if sorted(map(str, roots)) != sorted(report["wasm"]["functions"]) or len(instances) != 2:
        raise AssertionError("incomplete or duplicated ABI proof mapping")
    # The record-returning function needs one more argument than the
    # three Boolean functions. Remove just that hidden output pointer.
    code = (abi.parent / "Verify.bend").read_text()
    wrong = code.replace("[A.WI32{},A.WI64{},A.WI32{}]", "[A.WI32{},A.WI64{}]")
    (abi.parent / "Missing.bend").write_text(wrong)
    result = subprocess.run(["bend", "Missing.bend", "--verdict"], cwd=abi.parent, capture_output=True, text=True)
    if not result.returncode or "Location: signature" not in result.stdout + result.stderr:
        raise AssertionError(result)
    folder = Path(report["layouts"]).parent
    layouts = json.loads((folder / "layouts.json").read_bytes())["records"]
    leaf = next(r for r in layouts if r["name"] == "Leaf")
    # Make the second field overlap the Boolean. Ask Bend directly,
    # independently of the Python checker that also checks offsets.
    leaf["fields"][1]["offset"] = 0
    (folder / "Overlap.bend").write_text(frontend.layout_proofs(layouts))
    result = subprocess.run(["bend", "Overlap.bend", "--verdict"], cwd=folder, capture_output=True, text=True)
    if not result.returncode or f"Location: layout{leaf['root']}" not in result.stdout + result.stderr:
        raise AssertionError(result)
    # Swapping the widths gives a valid packing of the same size, but
    # its proof cannot be substituted for the actual field sequence.
    leaf["fields"][0]["width"] = 4
    leaf["fields"][1].update(offset=4, width=1)
    try:
        frontend.audit_layout_proofs(layouts, folder / "Proof.bendtt")
    except ValueError as error:
        if "kernel record differs" not in str(error):
            raise
    else:
        raise AssertionError("wrong layout instance accepted")
    ir = json.loads(raw)
    nodes = ir["nodes"]
    def named(kind, name):
        return next(n for n in nodes if n["kind"] == kind and ir["tokens"][n["token"]]["text"] == name)

    def rejected(message, *changes):
        originals = [(target, key, target[key]) for target, key, _ in changes]
        for target, key, wrong in changes:
            target[key] = wrong
        try:
            frontend.check(json.dumps(ir).encode(), None)
        except ValueError as error:
            if message not in str(error):
                raise
        else:
            raise AssertionError(f"accepted {message}")
        finally:
            for target, key, original in originals:
                target[key] = original

    rejected("field offset mismatch", (named(6, "code"), "integer", 4))
    rejected("wrong type constructor", (ir["types"][named(4, "s")["type_id"]], "flags", 0))
    rejected("unmatched declaration", (named(3, "good"), "next", named(3, "check")["id"]))
    rejected("symbol mismatch", (ir["symbols"][named(4, "s")["symbol"]], "owner", named(3, "evil")["id"]))
    rejected("field does not belong", (named(21, "ok"), "symbol", named(6, "code")["id"]))
    rejected("wrong indexing types", (named(22, "["), "type_id", 5))
    rejected("incorrect parameter use", (named(17, "s"), "symbol", nodes[named(3, "evil")["first"]]["symbol"]))
    # Keep both symbol links consistent and preserve the entire signature.
    # Only the independently read spelling distinguishes the two targets.
    call = named(20, "good")
    other = named(3, "evil")["symbol"]
    rejected("wrong named call destination", (call, "symbol", other), (nodes[call["left"]], "symbol", other))
    rejected("call argument count", (nodes[call["first"]], "next", -1))
    # Both modules validate in an engine. The different i32 and i64
    # arguments only disagree once we compare them to the source IR.
    scalar = work / "scalar.goose"
    binary = work / "scalar.wasm"
    scalar.write_text("export fn identity(x: i32) -> i32 { return x; }\n")
    run(GOOSEW, "--library", "-O2", scalar, "-o", binary)
    scalar.write_text("export fn identity(x: i64) -> i64 { return x; }\n")
    raw = run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", scalar)
    try:
        frontend.check(raw, None, wasm=binary.read_bytes(), optimization=2)
    except ValueError as error:
        if "Wasm signature mismatch" not in str(error):
            raise
    else:
        raise AssertionError("different Wasm parameter and result widths accepted")
    # Both signatures agree here. Only the call shows the other function.
    text = """recursive fn up(n: i64) -> i64 { if n > 9 { return n; } return 1 + up(n + 1); }
recursive fn down(n: i64) -> i64 { if n < 1 { return n; } return 1 + down(n - 1); }
export fn move(n: i64) -> i64 { return up(n); }
"""
    scalar.write_text(text.replace("return up(n)", "return down(n)"))
    run(GOOSEW, "--library", "-O2", scalar, "-o", binary)
    raw = run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", scalar)
    checked = frontend.check(raw, None, wasm=binary.read_bytes(), optimization=2)["checks"]
    if checked["linked_bodies"] != 3 or checked["linked_calls"] != 3:
        raise AssertionError(checked)
    scalar.write_text(text)
    raw = run(GOOSEW, "--library", "-O2", "--check", "--dump-ir", scalar)
    try:
        frontend.check(raw, None, wasm=binary.read_bytes(), optimization=2)
    except ValueError as error:
        if "move at line 3 calls down at line 2, which its source cannot reach" not in str(error):
            raise
    else:
        raise AssertionError("call of another function accepted")
    print("Frontend rejected incorrect declarations, layouts, references, indexing, calls and Wasm widths")


def tree_checks(work):
    scope = work / "tree"
    scope.mkdir()
    example = ROOT / "examples/select"
    module = scope / "helper.goose"
    # Keep the lexical import in the checked tree even when the file is
    # shared with another checkout. The target still supplies its bytes.
    module.symlink_to(example / "select.goose")
    source = scope / "entry.goose"
    source.write_text("""import helper;
fn pending(x: bool) -> bool { !x }
fn triple(x: bool) -> bool, bool, bool { return x, x, x; }
""")
    plan = work / "tree.json"
    plan.write_text(json.dumps([{"function": "select", "proofs": str(example), "module": module.name}]))
    survey = json.loads(run(CLI, "survey", source, "--tree", scope, "--json", "-O2"))
    if (survey["projected"] != 2 or len(survey["functions"]) != 3 or
            [x["function"] for x in survey["functions"] if "rejection" in x] != ["triple"]):
        raise AssertionError(f"unreliable projection survey: {survey}")
    command = [CLI, "batch", source, plan, "--coverage", scope, "--wasm", "-O2"]
    failed = subprocess.run([*command, "--complete"], capture_output=True, text=True)
    if not failed.returncode or "2 missing" not in failed.stderr:
        raise AssertionError(f"incomplete tree accepted: {failed}")
    path = Path(run(*command).decode().splitlines()[-1])
    record = json.loads(path.read_text())
    if (record["ir_sha256"] != survey["ir_sha256"] or str(module) not in record["sources_sha256"] or
            [s["module"] for s in record["functions"]] != [str(module)] or
            [s["function"] for s in record["unproved"]] != ["pending", "triple"]):
        raise AssertionError("incorrect coverage of an imported function")
    live = run(CLI, "frontend", "--source", source, "--tree", scope, "--wasm", "--json")
    archived = run(CLI, "frontend", "--receipt", path, "--wasm", "--json")
    if json.loads(live) != json.loads(archived) or json.loads(live)["checks"]["functions"] != 3:
        raise AssertionError("frontend checks excluded unproved declarations")
    run(CLI, "replay", path)
    scope.rename(work / "hidden-tree")
    run(CLI, "replay", path, "--kernel-only")
    record["unproved"].pop()
    path.write_text(json.dumps(record))
    failed = subprocess.run([CLI, "replay", path, "--kernel-only"], capture_output=True, text=True)
    if not failed.returncode or "module receipt / unproved mismatch" not in failed.stderr:
        raise AssertionError(f"an unproved declaration was hidden: {failed}")
    print("Cross-module coverage and standalone replay include all unproved declarations")


def changed_bindings(work, folder):
    case = work / "altered_abi"
    shutil.copytree(folder, case)
    receipt = case / "receipt.json"
    record = json.loads(receipt.read_text())
    record["wasm"]["function_index"] += 1
    receipt.write_text(json.dumps(record))
    changed = subprocess.run([CLI, "replay", receipt, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "saved function boundary or ABI mismatch" not in changed.stderr:
        raise AssertionError(f"unbound function index: {changed}")

    # range_ok observes only the length, so even a proof of execution
    # with a constant pointer passes the type checker. The ABI still
    # requires the incoming pointer to occupy the right part of the word.
    record["wasm"]["function_index"] -= 1
    target = case / "Target.bend"
    target.write_text(target.read_text().replace("W.Packed{ptr0, p0", "W.Packed{0n, p0", 1))
    run("bend", "Verify.bend", "-o", "Proof.bendtt", cwd=case)
    for file in ("Target.bend", "Proof.bendtt"):
        record["artifacts_sha256"][file] = hashlib.sha256((case / file).read_bytes()).hexdigest()
    receipt.write_text(json.dumps(record))
    changed = subprocess.run([CLI, "replay", receipt, "--kernel-only"],
                             capture_output=True, text=True)
    if not changed.returncode or "unexpected Target.inputs argument binding" not in changed.stderr:
        raise AssertionError(f"unbound packed address: {changed}")
    print("Standalone replay rejected an incorrect function index and a discarded slice pointer")


def changed_wasm(work, folder):
    case = work / "altered_wasm"
    shutil.copytree(folder, case)
    receipt = case / "receipt.json"
    record = json.loads(receipt.read_text())
    path = case / "Module.wasm"
    data = bytearray(path.read_bytes())
    meta = record["wasm"]
    start, end = meta["instruction_offset"], meta["end_offset"]
    # Change the last i64.le_u into i64.lt_u. This remains a valid module.
    i = data.rindex(0x58, start, end)
    data[i] = 0x54
    path.write_bytes(data)
    record["artifacts_sha256"][path.name] = hashlib.sha256(data).hexdigest()
    receipt.write_text(json.dumps(record))
    result = subprocess.run([CLI, "replay", receipt, "--kernel-only"],
                            capture_output=True, text=True)
    if not result.returncode or "differ from the BendTT encoding theorem" not in result.stderr:
        raise AssertionError(f"unbound machine code: {result}")

    # Even a new proof of encoding the changed instruction sequence must
    # fail the separate semantic equality between Wasm and Goose.
    path = case / "Target.bend"
    text = path.read_text()
    text = "W.Lt64{}".join(text.rsplit("W.Le64{}", 1))
    text = "84n".join(text.rsplit("88n", 1))
    path.write_text(text)
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "execution" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected backend proof result: {result}")
    print("Both changed Wasm bytes and a correctly re-encoded wrong body were rejected")


def changed_call(work, folder):
    case = work / "altered_call"
    shutil.copytree(folder, case)
    receipt = case / "receipt.json"
    record = json.loads(receipt.read_text())
    callee, = record["wasm"]["callees"]
    path = case / "Module.wasm"
    data = bytearray(path.read_bytes())
    i = data.rindex(0x58, callee["instruction_offset"], callee["end_offset"])
    data[i] = 0x54
    path.write_bytes(data)
    record["artifacts_sha256"][path.name] = hashlib.sha256(data).hexdigest()
    receipt.write_text(json.dumps(record))
    result = subprocess.run([CLI, "replay", receipt, "--kernel-only"],
                            capture_output=True, text=True)
    if not result.returncode or "differ from the BendTT encoding theorem" not in result.stderr:
        raise AssertionError("changed callee escaped the saved encoding proof")

    # A different frame body leaves both instruction encodings intact.
    # The call-graph proof must still detect the substitution.
    path = case / "Target.bend"
    text = path.read_text()
    index = callee["function_index"]
    digits = f"W.Groups{{{index % 128}n, {index // 128}n}}"
    call = f"W.Call{{{digits}, 3n, callee{index}()"
    path.write_text(text.replace(call, f"W.Call{{{digits}, 3n, W.End{{}}", 1))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "linkage" not in result.stdout + result.stderr:
        raise AssertionError(f"unbound Wasm call: {result}")
    print("Changes to a helper's instruction bytes and the call binding were rejected")


def word_readers(work):
    helpers = batch(LIBRARY, ROOT / "examples/helpers.json")
    for folder in helpers.values():
        record = json.loads((folder / "receipt.json").read_text())
        if not record["contracts"]["entry"] or "satisfiable" not in record["checks"]:
            raise AssertionError("unchecked or vacuous field requirement")
        run("node", ROOT / "tests/wasm.mjs", folder)
    folders = batch(LIBRARY, ROOT / "examples/words.json")
    for folder in folders.values():
        record = json.loads((folder / "receipt.json").read_text())
        if record["contracts"]["entry"] is not None or "calls" not in record["checks"]:
            raise AssertionError("the public read must establish every private field requirement")
        run("node", ROOT / "tests/wasm.mjs", folder)
    wrong = work / "wrong_field.json"
    rules = json.loads((ROOT / "examples/binary/helpers/u16le.json").read_text())
    rules[0]["requires"][1][1] = 3
    wrong.write_text(json.dumps(rules))
    verify(LIBRARY, "read_u16le", ROOT / "examples/binary/u16le", "--params", "const u8[:],i64",
           "--contracts", wrong, failure="Location: Safety.calls")
    cursors = batch(LIBRARY, ROOT / "examples/cursors.json")
    for folder in cursors.values():
        record = json.loads((folder / "receipt.json").read_text())
        if "calls" not in record["checks"]:
            raise AssertionError("cursor receipt missing the advance precondition proof")
        run("node", ROOT / "tests/wasm.mjs", folder)
    run(CLI, "replay", cursors["read_i16be", "Reader&"] / "receipt.json")
    print(f"{len(folders)} offset and {len(cursors)} cursor reads matched DataView and expected memory")

    # Mutate both the quoted operand and the corresponding instruction
    # bytes. The encoding theorem still holds, the execution theorem fails.
    case = work / "shift"
    shutil.copytree(folders["read_u16le", "const u8[:],i64"], case)
    path = case / "Target.bend"
    text = path.read_text()
    for before, after in (("W.Const64{8n}", "W.Const64{7n}"),
                          ("66n, 8n, 167n", "66n, 7n, 167n")):
        if text.count(before) != 1:
            raise AssertionError("unexpected word reader layout")
        text = text.replace(before, after)
    path.write_text(text)
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "execution" not in result.stdout + result.stderr:
        raise AssertionError("changed Wasm shift escaped the execution check")

    source = LIBRARY.read_text()
    path = work / "wrong_word.goose"
    for before, after, reason in [
        ("as u16 << 8", "as u16 << 7", "half-width shift"),
        ("return u16le(data, at)", "return u16be(data, at)", "SOME PROOFS FAIL"),
        ("!range_ok(data, at, 2)", "!range_ok(data, at, 1)", "SOME PROOFS FAIL"),
        ("data[at + 1] as u16", "data[at] as u16", "SOME PROOFS FAIL"),
    ]:
        if before not in source:
            raise AssertionError("binary word fixture has changed")
        path.write_text(source.replace(before, after, 1))
        verify(path, "read_u16le", ROOT / "examples/binary/u16le", "--params", "const u8[:],i64",
               failure=reason)
    # A two-byte read must advance by two even when its result fits in
    # one byte. Returning the right number alone is insufficient.
    path.write_text(source.replace("advance(r, ok, 2)", "advance(r, ok, 1)", 1))
    verify(path, "read_u16le", ROOT / "examples/binary/cursor", "--params", "Reader&",
           failure="SOME PROOFS FAIL")
    print("Wrong shifts, byte order, width guard and byte offset were rejected")


def changed_writer_code(work, folder):
    case = work / "wrong_store"
    shutil.copytree(folder, case)
    path = case / "Target.bend"
    original = path.read_text()
    # Validly re-encode a different metadata field, stale arena cursor,
    # and a back edge in the compiler-supplied forwarding helper.
    for old, new, encoded, changed in [
        ("W.Store32{4n}", "W.Store32{0n}", "54n, 2n, 4n", "54n, 2n, 0n"),
        ("W.Get{7n},\n    W.Step{W.Store32{0n}", "W.Get{6n},\n    W.Step{W.Store32{0n}",
         "32n, 5n, 32n, 7n, 54n", "32n, 5n, 32n, 6n, 54n"),
        ("W.BrIf{2n}", "W.BrIf{0n}", "13n, 2n", "13n, 0n"),
    ]:
        if original.count(old) != 1 or original.count(encoded) != 1:
            raise AssertionError("write_u8 layout changed")
        path.write_text(original.replace(old, new).replace(encoded, changed))
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                                capture_output=True, text=True)
        if not result.returncode or "Location: execution" not in result.stdout + result.stderr:
            raise AssertionError(f"unexpected writer proof result: {result}")
    print("Wrong length address, stale arena cursor and looping forwarding helper were rejected")


def writers(work):
    folders = batch(LIBRARY, ROOT / "examples/write.json")
    for folder in folders.values():
        record = json.loads((folder / "receipt.json").read_text())
        if "absolute_store" not in record["checks"]:
            raise AssertionError("payload store missing a linear memory proof")
        run("node", ROOT / "tests/wasm.mjs", folder)
    print(f"{len(folders)} compiled writers matched DataView and their complete memory post-state")
    run(CLI, "replay", folders["write_u8"] / "receipt.json")
    changed_writer_code(work, folders["write_u8"])


def bounded_counters(work):
    # Nine increments leave the tenth guard check available to return.
    # In the next case the right shift needs a tenth increment, and
    # in the last case the guard would stay true forever.
    path = work / "count.goose"
    template = """fn count() -> i64 {
    var length = 255;
    var rest: u64 = 256;
    while rest != 0 { length++; rest >>= 1; }
    return length;
}
"""
    proofs = work / "count"
    proofs.mkdir()
    (proofs / "LAWS.bend").write_text("""import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law nine:
  {Model.run() == S.word(264n) : S.Value}
""")
    (proofs / "PROOF.bend").write_text("""import Base
import ./LAWS.bend as L

def L.nine():
  {==}
""")
    path.write_text(template)
    verify(path, "count", proofs)
    for changed in (template.replace("256", "512"), template.replace(">>= 1", ">>= 0")):
        path.write_text(changed)
        verify(path, "count", proofs, failure="SOME PROOFS FAIL")
    print("Nine increments passed. Exhaustion and a nonterminating counter loop were rejected.")


def bounded_writers(work):
    # The tenth iteration terminates normally. A one-bit change needs
    # one more iteration, and a reversed guard exits after the first.
    path = work / "bounded.goose"
    template = """fn bounded(out: u8[>..]&, b: u8) {
    var count: u64 = 512;
    loop {
        out.push(b);
        count = count >> 1;
        if count == 0 { return; }
    }
}
"""
    proofs = work / "bounded"
    proofs.mkdir()
    (proofs / "LAWS.bend").write_text("""import Base
import ./Semantics.bend as S
import ./Model.bend as Model

law ten:
  for +xs: List<&2,Nat>
  for +b: Nat
  {Model.run(xs,b) == S.Good{S.Buffer{xs,[b,b,b,b,b,b,b,b,b,b]}} : S.Value}
""")
    (proofs / "PROOF.bend").write_text("""import Base
import ./LAWS.bend as L

def L.ten(xs,b):
  {==}
""")
    path.write_text(template)
    folder = verify(path, "bounded", proofs)
    run(CLI, "replay", folder / "receipt.json", "--kernel-only")
    for changed in [template.replace("512", "1024"), template.replace("==", "!="),
                    template.replace(">> 1", ">> 2")]:
        path.write_text(changed)
        verify(path, "bounded", proofs, failure="SOME PROOFS FAIL")
    print("Ten writer iterations passed. Exhaustion, reversed exit and wrong shift were rejected.")


def composed_writers(work):
    # A length delivered by a mutable slice passes through a call before
    # the splice. A mask of 511 can make the checked byte conversion
    # fail even though the last operation accepts a slice of any size.
    path = work / "frame.goose"
    template = """fn tag(out: u8[>..]&, value: i64) { out.push((value & 255) as u8); }
fn raw(out: u8[>..]&, data: u8[:]) { out.append(data); }
fn frame(out: u8[>..]&, data: u8[:]) {
    tag(out, data.len);
    raw(out, data);
}
"""
    proofs = work / "frame"
    proofs.mkdir()
    (proofs / "LAWS.bend").write_text("""import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Model.bend as Model

law frame:
  for +xs: List<&2,Nat>
  for +data: List<&2,Nat>
  {Model.run(xs,data) == S.Good{S.Buffer{xs,B.low(8n,S.count(data)) <> data}} : S.Value}
""")
    (proofs / "PROOF.bend").write_text("""import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Parts.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.frame(xs,data):
  +data = data
  P.correct(P.Then{P.Byte{S.count(data)},P.Return{P.Raw{data}}},xs,Nil{})

def Safety.total(xs,data):
  +xs = xs
  +data = data
  (S.Buffer{xs,B.low(8n,S.count(data)) <> data},L.frame(xs,data))
""")
    path.write_text(template)
    folder = verify(path, "frame", proofs, "--library")
    record = json.loads((folder / "receipt.json").read_text())
    if "--library" not in record["flags"] or "wasm" in record:
        raise AssertionError("incorrect source library scope")
    run(CLI, "replay", folder / "receipt.json", "--require-current")
    for changed in [template.replace("255", "511"), template.replace("data.len", "0")]:
        path.write_text(changed)
        verify(path, "frame", proofs, "--library", failure="SOME PROOFS FAIL")
    print("Chained writer calls replayed. A failing cast and a dropped length were rejected.")


def checked_casts(work):
    case = work / "narrowing"
    case.mkdir()
    for module in ("Goose", "Bits", "Semantics", "Bounds", "Signed", "Residue", "Refine"):
        shutil.copyfile(ROOT / "src" / f"{module}.bend", case / f"{module}.bend")
    shutil.copyfile(ROOT / "tests/narrowing.bend", case / "narrowing.bend")
    run("bend", "narrowing.bend", "--verdict", cwd=case)
    # A ninth bit can reach a checked u8 conversion. Prematurely
    # truncating it would make both functions seem total.
    path = work / "casts.goose"
    path.write_text("""fn checked(x: u64) -> u8 { return (x & 511) as u8; }
fn wrapping(x: u64) -> u8 { return (x & 511) as! u8; }
""")
    verify(path, "wrapping", "--auto")
    verify(path, "checked", "--auto", failure="L.defined")
    print("A ninth bit ruled out unconditional success of a checked u8 conversion")


def changed_writes(work):
    path = work / "changed_writes.goose"
    source = LIBRARY.read_text()
    low = "out.push(v as! u8);"
    high = "out.push((v >> 8) as! u8);"
    pair = low + "\n    " + high
    for before, after in [
        (high, "out.push((v >> 7) as! u8);"),
        (pair, high + "\n    " + low),
        (pair, low),
    ]:
        if before not in source:
            raise AssertionError("writer fixture has changed")
        path.write_text(source.replace(before, after, 1))
        verify(path, "write_u16le", ROOT / "examples/binary/write", failure="SOME PROOFS FAIL")
    wrong = "write_u16le(out, (v >> 16) as! u16);"
    path.write_text(source.replace(wrong, "write_u16le(out, v as! u16);", 1))
    verify(path, "write_u32le", ROOT / "examples/binary/write", failure="SOME PROOFS FAIL")
    print("Wrong shifts, byte order, missing pushes and duplicate halves were rejected")


def float_readers(work):
    readers = batch(LIBRARY, ROOT / "examples/floats.json")
    for folder in readers.values():
        run("node", ROOT / "tests/wasm.mjs", folder)
    print(f"{len(readers)} float readers preserved every tested bit including signaling NaN payloads")

    # The source-level assumption attaches to the exact external name
    # and signature. A different external function cannot inherit it.
    path = work / "wrong_external.goose"
    path.write_text(LIBRARY.read_text().replace("gs_f32_from_bits", "other_bit_reader", 1))
    verify(path, "read_f32le", ROOT / "examples/binary/offset", "--params", "const u8[:],i64",
           failure="unsupported external call")


def signed_reader():
    for level in ("-O0", "-O2"):
        folder = verify(LIBRARY, "read_i8", ROOT / "examples/read_i8", "--params", "const u8[:],i64",
                        "--wasm", level)
        meta = json.loads((folder / "receipt.json").read_text())["wasm"]
        expected = ["range_ok", "read_u8"] if level == "-O0" else ["range_ok"]
        if [f["name"] for f in meta["callees"]] != expected:
            raise AssertionError(f"unexpected call graph in {level} reader")
        run("node", ROOT / "tests/wasm.mjs", folder)
    print("All 256 signed byte patterns passed before and after inlining")


def changed_loop(work, folder):
    case = work / "stuck_loop"
    shutil.copytree(folder, case)
    path = case / "Target.bend"
    text = path.read_text()
    # br_if 0 jumps to the loop header with the same counter on a NUL
    # byte. br_if 1 exits. The modified loop is still valid Wasm.
    code = "W.Eq32{},\n    W.Step{W.BrIf{1n}"
    encoded = "65n, 0n, 70n, 13n, 1n"
    if text.count(code) != 1 or text.count(encoded) != 1:
        raise AssertionError("name loop exit changed")
    path.write_text(text.replace(code, code.replace("1n", "0n"))
                    .replace(encoded, encoded.replace("1n", "0n")))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "Target.execution" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected loop proof result: {result}")
    print("A re-encoded back edge in place of a loop exit failed execution equivalence")


def changed_pointer(work, folder):
    case = work / "wrong_origin"
    shutil.copytree(folder, case)
    path = case / "Target.bend"
    text = path.read_text()
    # Use size as the pointer displacement while retaining the correct
    # length, flag and byte encoding for the new instruction stream.
    code = "W.Get{5n},\n    W.Step{W.Wrap64{}"
    encoded = "32n, 5n, 167n, 106n"
    if text.count(code) != 1 or text.count(encoded) != 1:
        raise AssertionError("slice address calculation changed")
    path.write_text(text.replace(code, code.replace("5n", "2n"))
                    .replace(encoded, encoded.replace("5n", "2n")))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "Target.execution" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected pointer proof result: {result}")
    print("A re-encoded slice with the wrong starting address failed execution equivalence")


def changed_frame(work, folder):
    case = work / "wrong_child"
    shutil.copytree(folder, case)
    path = case / "Target.bend"
    original = path.read_text()
    # Corrupt the second field without changing the parent update. Then
    # preserve the correct output but omit restoration of the frame.
    for old, new, encoded, changed in [
        ("W.StoreNext64{}", "W.Store64{}", "55n, 3n, 8n", "55n, 3n, 0n"),
        ("W.WriteFrame{}", "W.Drop{}", "36n, 0n", "26n"),
    ]:
        if old not in original or encoded not in original:
            raise AssertionError("subreader frame changed")
        text = new.join(original.rsplit(old, 1))
        path.write_text(changed.join(text.rsplit(encoded, 1)))
        result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                                capture_output=True, text=True)
        if not result.returncode or "Target.execution" not in result.stdout + result.stderr:
            raise AssertionError(f"unexpected scratch proof result: {result}")
    print("An uninitialized child field and a leaked frame both failed execution equivalence")


def changed_store(work, folder):
    case = work / "wrong_increment"
    shutil.copytree(folder, case)
    path = case / "Target.bend"
    text = path.read_text()
    # Keep both the byte read and success flag intact. Re-encode only
    # the constant consumed by i64.add before writing the cursor field.
    before = "66n, 1n, 124n"
    if text.count(before) != 1:
        raise AssertionError("cursor addition no longer inlined as expected")
    text = "W.Const64{2n}".join(text.rsplit("W.Const64{1n}", 1))
    path.write_text(text.replace(before, "66n, 2n, 124n"))
    result = subprocess.run(["bend", "Verify.bend", "--verdict"], cwd=case,
                            capture_output=True, text=True)
    if not result.returncode or "Target.execution" not in result.stdout + result.stderr:
        raise AssertionError(f"unexpected cursor proof result: {result}")
    print("A re-encoded store of the wrong cursor position failed execution equivalence")


def check_jobs():
    jobs = int(os.environ.get("CI_CHECK_JOBS", "1"))
    if not 1 <= jobs <= 4:
        raise ValueError("CI_CHECK_JOBS must be between 1 and 4")
    return jobs


def changed_selection(work):
    select = work / "select"
    shutil.copytree(ROOT / "examples/select", select)
    mistranslation(work, verify(select / "select.goose", "select", select))
    selection = verify(select / "select.goose", "select", select, "--wasm", "-O0")
    run("node", ROOT / "tests/wasm.mjs", selection)
    replay_checks(work, selection, select / "select.goose")


def overlapping(work, checks):
    """Run independent checks side by side, and name each one that fails.

    A check comes with its arguments. Everywhere in them, `work` becomes a
    folder of its own. Only CI overlaps checks. Each one then has its own
    process and one proof worker, so it shares neither files nor patched state.
    """
    from tools import workers
    jobs = check_jobs()

    def run_check(item):
        fn, *args = item
        name = f"{fn.__module__}_{fn.__name__}"
        folder = work / name
        folder.mkdir()
        if jobs > 1:
            os.environ["GOOXEDO_JOBS"] = "1"
        try:
            with phase("core", case=f"core_checks:{name}"):
                fn(*(folder if arg is work else arg for arg in args))
        except Exception:
            traceback.print_exc()
            raise

    if jobs == 1:
        for item in checks:
            run_check(item)
        return
    for _ in workers.settled(workers.ordered(workers.attempt(run_check, Exception), checks, jobs), AssertionError):
        pass


def core_checks(work):
    import wasm_immediates
    import wasm_control
    import wasm_rules
    import layout_flags
    import receiver_queries
    import layout_choices
    import layout_updates
    import table_roles
    import marked_walk
    import table_budgets
    import fall_through
    import record_positions
    import record_values
    import step_rows
    import inner_records
    import two_writers
    import live_rows
    import reach
    import built_records
    import packed_words
    import record_transfer
    import scan_flags
    import hash_type
    import pair_writes
    import record_answers
    import root_writer
    import condition_effects
    import defaults
    import binary
    import forged_operands
    import linkage
    import private_loops
    import field_order
    import query_order
    import fixed_writers
    import conditional_pair
    import loop_writers
    import loop_turns
    overlapping(work, [
        (wasm_immediates.check, work),
        (wasm_control.check, work),
        (wasm_rules.check, work),
        (forged_operands.check, work),
        (linkage.check, work, GOOSEW),
        (field_order.check,),
        (query_order.check, SELFHOST),
        (binary.check, work, GOOSEW),
        (private_loops.verify,),
        (changed_selection, work),
        (returning_branches, work),
        (module_flags, work),
        (law_files, work),
        (draft_checks, work),
        (output_law, work),
        (checkpoints, work),
        (automatic_checks, work),
        (automatic_table, work),
        (dependent_queries, work),
        (compact_masks, work),
        (fixed_writers.check_constants, work),
        (conditional_pair.check, work),
        (layout_flags.verify,),
        (receiver_queries.verify,),
        (layout_choices.verify,),
        (layout_updates.verify,),
        (table_roles.verify,),
        (marked_walk.verify,),
        (table_budgets.verify, GOOSEW),
        (record_transfer.verify, work, GOOSEW),
        (scan_flags.examples,),
        (condition_effects.verify,),
        (scan_flags.unsupported, work, GOOSEW),
        (fall_through.verify,),
        (fall_through.refused, work, GOOSEW),
        (loop_writers.verify,),
        (loop_writers.swaps,),
        (loop_writers.beside,),
        (loop_writers.refused, work, GOOSEW),
        (loop_turns.verify,),
        (loop_turns.check_readers, work, GOOSEW),
        (loop_turns.machine, work),
        (record_positions.verify,),
        (record_positions.positions, work, GOOSEW),
        (record_values.verify,),
        (step_rows.verify,),
        (reach.check,),
        (inner_records.verify,),
        (inner_records.refused, work, GOOSEW),
        (two_writers.verify,),
        (two_writers.refused, work, GOOSEW),
        (live_rows.verify,),
        (live_rows.check_readers, work, GOOSEW),
        (live_rows.machine, work),
        (record_values.unsupported, work, GOOSEW),
        (record_values.conditions, work),
        (built_records.copies,),
        (built_records.verify,),
        (built_records.unsupported, work, GOOSEW),
        (built_records.wrong_answers, work),
        (packed_words.check, GOOSEW),
        (hash_type.embedded,),
        (pair_writes.verify,),
        (record_answers.verify, work, GOOSEW),
        (root_writer.names, work, GOOSEW),
        (root_writer.continued, work),
        (defaults.verify,),
    ])


ARITHMETIC_CHECKS = (decimal_writer, unsigned_division, signed_products, decimal_digits, signed_division,
                     bitmap_scans, local_updates, word_operators, narrow_integers, float_comparisons, signed_index, signed_math,
                     automatic_conditions)


def arithmetic_check(name, work):
    # Overlapping checks share the runner. Give each batch one proof worker.
    os.environ["GOOXEDO_JOBS"] = "1"
    with phase("arithmetic", case=f"arithmetic_checks:{name}"):
        check = globals()[name]
        check() if check in (word_operators, narrow_integers) else check(work)


def arithmetic_checks(work):
    # Only CI overlaps these. Each check gets its own process and directory,
    # so it shares neither files nor patched state. Any failure propagates.
    jobs = check_jobs()
    if jobs == 1:
        for check in ARITHMETIC_CHECKS:
            with phase("arithmetic", case=f"arithmetic_checks:{check.__name__}"):
                check() if check in (word_operators, narrow_integers) else check(work)
        return
    from concurrent.futures import ProcessPoolExecutor
    from multiprocessing import get_context
    # Fork keeps the configured compiler paths. No threads run at this point.
    with ProcessPoolExecutor(max_workers=jobs, mp_context=get_context("fork")) as pool:
        pending = []
        for check in ARITHMETIC_CHECKS:
            folder = work / check.__name__
            folder.mkdir()
            pending.append(pool.submit(arithmetic_check, check.__name__, folder))
        for result in pending:
            result.result()


def frontend_suite(work):
    import bodies
    overlapping(work, [(fn, work) for fn in (module_checks, gate_checks, frontend_checks, import_checks, lexer_checks,
                                             binding_checks, cast_checks, tree_checks)] + [(bodies.main,)])


def library_checks(work):
    readers = batch(LIBRARY, ROOT / "examples/read.json")
    folder = readers["range_ok"]
    reader, cursor = readers["read_u8", "const u8[:],i64"], readers["read_u8", "Reader&"]
    for init in (readers["reader"], verify(LIBRARY, "reader", ROOT / "examples/reader_init", "--wasm", "-O0")):
        run("node", ROOT / "tests/wasm.mjs", init)
        receipt = json.loads((init / "receipt.json").read_bytes())
        outputs = [s for s in receipt["assumptions"] if s.startswith("The extra output address")]
        obligation = "The extra output address denotes a writable 16-byte cursor disjoint from all inputs."
        assert outputs == ([obligation] if receipt["wasm"]["result_abi"] == "indirect" else [])
    borrow, consume = readers["read_bytes", "const u8[:],i64,i64"], readers["read_bytes", "Reader&,i64"]
    field, name_cursor = readers["read_name", "const u8[:],i64,i64"], readers["read_name", "Reader&,i64"]
    run(CLI, "replay", name_cursor / "receipt.json")
    children = (readers["subreader"], verify(LIBRARY, "subreader", ROOT / "examples/subreader", "--wasm", "-O0"))
    changed_frame(work, children[0])
    compare(work, folder, reader, cursor, readers["advance"], readers["skip"], children,
            {"read_bytes": (borrow, consume), "read_name": (field, name_cursor)})
    contract_checks(work, readers["advance"], cursor)
    cursor_summaries(work)
    changed_bindings(work, folder)
    changed_wasm(work, folder)
    changed_call(work, reader)
    changed_store(work, cursor)
    changed_pointer(work, borrow)
    changed_loop(work, field)
    signed_reader()
    word_readers(work)
    float_readers(work)


def writer_checks(work):
    import after_walk
    import text_literals
    import number_list
    import array_push
    import cached_search
    import procedures
    import procedure_attacks
    import record_writers
    import procedure_sources
    import step_sources
    import scalar_outputs
    import entry_conditions
    import module_variables
    import slice_names
    import emission_stack
    import record_output
    import resolve_component
    import nested_calls
    import nested_entry
    import nested_scans
    import each_condition
    import loop_sources
    import partial_proofs
    import reported
    import loop_limits
    import known_calls
    import loop_attacks
    import loop_calls
    import local_lists
    import fixed_rows
    import word_loops
    import daemon_sock
    import prep_event
    import list_links
    import byte_cursor
    overlapping(work, [
        (writers, work),
        (after_walk.fixture, GOOSEW),
        (text_literals.fixture, GOOSEW),
        (number_list.fixture, GOOSEW),
        (array_push.fixture, GOOSEW),
        (cached_search.check, GOOSEW),
        (procedures.sources, GOOSEW),
        (procedures.bodies,),
        (procedure_attacks.verify,),
        (record_writers.check,),
        (procedure_sources.check, GOOSEW),
        (step_sources.check, GOOSEW),
        (scalar_outputs.models, GOOSEW),
        (entry_conditions.check, GOOSEW),
        (module_variables.check, GOOSEW),
        (slice_names.check, GOOSEW),
        (emission_stack.verify,),
        (record_output.shapes, GOOSEW),
        (resolve_component.fixture, GOOSEW),
        (nested_calls.fixture, GOOSEW),
        (nested_entry.fixture,),
        (nested_scans.fixture, GOOSEW),
        (each_condition.verify,),
        (loop_sources.verify, GOOSEW),
        (partial_proofs.check, work),
        (reported.check, work / "reported", GOOSEW),
        (loop_limits.fixture, GOOSEW),
        (known_calls.check, work),
        (loop_attacks.verify,),
        (loop_calls.verify, GOOSEW),
        (local_lists.fixture, GOOSEW),
        (fixed_rows.fixture, GOOSEW),
        (word_loops.readers, GOOSEW),
        (daemon_sock.readers, GOOSEW),
        (prep_event.readers, GOOSEW),
        (checked_casts, work),
        (list_links.fixture, work),
        (bounded_writers, work),
        (composed_writers, work),
        (bounded_counters, work),
        (changed_writes, work),
        (byte_cursor.tail_calls, GOOSEW, work),
        (record_calls, work),
        (shared_records, work),
        (record_updates, work),
        (growth_laws, work),
        (division_laws, work),
    ])


def row_push(work):
    subprocess.run([sys.executable, ROOT / "tests/row_push.py", GOOSEW, SELFHOST], check=True)


def agreed_parts(requests, compiler=None):
    from tools import ci_agreed
    return ci_agreed.partition(requests, compiler if compiler is not None else {})


def agreed(work, index):
    """Prove the compiler functions of examples/agreed.json, whose code gives every answer
    that the source reaches within its loop limits. Nothing says when there is one. The
    theorems about those of examples/reported.json also leave out each input that leads to
    an error report."""
    from tools import ci_agreed
    requests = json.loads((ROOT / "examples/agreed.json").read_text())
    reported = json.loads((ROOT / "examples/reported.json").read_text())
    compiler = {request["function"]: request for request in json.loads(COMPILER_PLAN.read_text())}
    mine = agreed_parts([*requests, *reported], compiler)[index]
    requests, reported = ([r for r in plan if r["function"] in mine] for plan in (requests, reported))
    # Some of them use the own proof of a function that they call, which can be another one of
    # them. Prove those beside them, so that the two can be compared.
    own = {request["function"]: request for request in [*requests, *reported]}
    called = ci_agreed.callees(own.values(), compiler)
    linked = [request for name, request in own.items() if "known" in request or name in called] + [
        {k: str(ROOT / "examples" / v) if k in ("proofs", "contracts") else v for k, v in compiler[name].items()}
        for name in sorted(called - own.keys())]
    folders = {}
    for part in ([request for name, request in own.items() if "known" not in request and name not in called], linked):
        if not part:
            continue
        plan = work / "agreed.json"
        plan.write_text(json.dumps(part))
        folders |= batch(SELFHOST / "main.goose", plan, options=["--check-known"])
    for name, folder in folders.items():
        if json.loads((folder / "receipt.json").read_text()).get("partial") is not (True if name in own else None):
            raise AssertionError(f"{name}: a full and a partial proof took each other's place")
        receipt = json.loads((folder / "receipt.json").read_text())
        if receipt["wasm"].get("static_views") and not any("static bytes retain" in x for x in receipt["assumptions"]):
            raise AssertionError(f"{name}: the receipt doesn't say that the static bytes keep their values")
        if name in own:
            run("node", ROOT / "tests/wasm.mjs", folder)
    for request in reported:
        if json.loads((folders[request["function"]] / "receipt.json").read_text())["assumes"] != request["assumes"].split(","):
            raise AssertionError(f"{request['function']}: the receipt doesn't name its error reports")
    print(len(requests), "more compiler functions give every answer that their source reaches within its loop limits")
    print(len(reported), "more do so for inputs without an error report")


def agreed_1(work):
    agreed(work, 0)


def agreed_2(work):
    agreed(work, 1)


def agreed_3(work):
    agreed(work, 2)


def wasm_functions(work):
    import wasm_functions as functions
    functions.check(work, SELFHOST)


def final_checks(work):
    space = verify(LIBRARY.with_name("std.goose"), "is_space", ROOT / "examples/space", "--wasm", "-O2")
    run("node", ROOT / "tests/wasm.mjs", space)
    print("is_space passed all 256 byte inputs in the proven Wasm body")
    rejection_checks(work)
    partial_contract(work)


STANDARD_CHECKS = (core_checks, arithmetic_checks, frontend_suite, library_checks, writer_checks)
SELFHOST_CHECKS = (compiler_reads, row_push, growth, interner, moved_loads, wasm_functions,
                   agreed_1, agreed_2, agreed_3)


if __name__ == "__main__":
    configure(sys.argv[1], sys.argv[2] if len(sys.argv) > 2 else ROOT.parent / "goose-to-wasm/selfhost")
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        for check in STANDARD_CHECKS:
            check(work)
        if SELFHOST.is_dir():
            for check in SELFHOST_CHECKS:
                check(work)
            compiler_examples(work)
        else:
            print("No selfhost checkout, skipping compiler examples")
        final_checks(work)
