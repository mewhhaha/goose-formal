"""Requote changed growth loops so that encoding still agrees with execution's input."""
from copy import deepcopy
import json
from pathlib import Path
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from changes import execution_probe
from trusted import capture, kernel, wasm
from trusted.layout import Reader
from trusted.modulecheck import member

SCALARS = {
    "gp_grow_u8": 1, "gp_grow_opt_u8": 1,
    "gp_grow_opt_i32": 4, "gp_grow_cc_names": 4,
    "gp_grow_opt_proofs": 8, "gp_grow_cg_symbol_ids": 8, "gp_grow_check_scope_column": 8,
}


RECORDS = {
    "gp_grow_tokens": 32, "gp_grow_nodes": 64,
    "gp_grow_parse_idents": 20, "gp_grow_parse_imports": 21,
    "gp_grow_opt_fact_deltas": 16, "gp_grow_opt_body_results": 17,
    "gp_grow_cg_scan_results": 76, "gp_grow_cg_scan_patches": 8,
    "gp_grow_cg_body_results": 122, "gp_grow_cg_calls": 40,
    "gp_grow_cg_reqs": 17, "gp_grow_cg_fixups": 18,
    "gp_grow_cc_results": 33, "gp_grow_cc_edges": 40,
}
FIELD_RECORDS = {"opt_fact": 16}
NAMES = {**SCALARS, **RECORDS, **FIELD_RECORDS}


def record_mutations(width, body, field=False):
    # Requote each change with its actual instruction bytes. The encoding
    # law must still hold, and execution must fail on the modified program.
    if field:
        yield "57450d01", "58450d01"  # unsigned index
        yield "57450d01", "53450d01"  # stop at equality
        for prefix in ("0340", "450d01"):  # each read of the owner's reference
            start = prefix + "200041f80010fd1741"
            yield start + "0a6a", start + "0b6a"
        # Announce the length before advancing the allocation cursor.
        cursor, length = "20062008360200", "20032005360204"
        yield cursor + length, length + cursor
    else:
        yield "53450d01", "54450d01"  # unsigned comparison
    yield "20032400", "20022400"  # keep the frame unallocated
    yield "200224000b", "200324000b"  # fail to restore global 0
    yield "20062008360200", "20062007360200"  # stale pool cursor
    yield "20032005360204", "20032005360200"  # write the base instead of length
    yield "1a0c000b0b", "1a0c010b0b"  # leave after one push

    # Change the first field, including the nested helper demand record.
    for prefix in ("20022204210542", "20022204210541", "200222042205210641"):
        key = bytes.fromhex(prefix)
        if key in body:
            value = body[body.index(key) + len(key)]
            assert value in (0, 127)
            yield prefix + f"{value:02x}", prefix + ("00" if value else "7f" if prefix.endswith("42") else "01")
            break
    else:
        raise AssertionError("no packed field store")

    def immediate(size):
        return f"{size:02x}" if size < 64 else f"{128 + size:02x}00"

    if width == 8 and bytes.fromhex("290000370000") in body:
        yield "290000370000", "4107fc0a0000"  # replace the unaligned pair with a short copy
    else:
        suffix = "fc0a00002006"
        wrong = width + 1 if width == 64 else width - 1
        yield "41" + immediate(width) + suffix, "41" + immediate(wrong) + suffix


def mutations(width):
    yield "53450d01", "54450d01"  # unsigned comparison
    yield "53450d01", "53450d00"  # back edge instead of exit
    yield "1a0c000b0b", "1a0c010b0b"  # stop after one push
    yield f"42{width:02x}2108", "42022108"  # wrong stride
    if width == 8:
        # The i64 fill uses a different local, shifting the i32 temporaries.
        yield "420021072002", "420121072002"  # fill with one
        yield "2007370300", "2007370308"  # store beyond the reserved slot
        yield "20042006360200", "20042005360200"  # stale cursor
        yield "20022003360204", "20022003360200"  # overwrite base
    else:
        yield "410021032002", "410121032002"
        yield "20052007360200", "20052006360200"
        yield "20022004360204", "20022004360200"
        # Swap i32.store and i32.store8 without changing the stack types.
        if width == 1:
            yield "20033a0000", "2003360200"
        else:
            yield "2003360200", "20033a0000"
            yield "2003360200", "2003360204"


def changed_source(folder):
    rows = json.loads((folder / "CheckedRows.json").read_bytes())
    ir = {key: {n["id"]: n for n in rows[key]} for key in capture.TABLES}
    ir["pointer_bytes"] = rows["pointer_bytes"]

    def rejected(changed, reason):
        try:
            capture.capture_root(changed, rows["root"])
        except ValueError as exc:
            assert reason in str(exc), exc
        else:
            raise AssertionError(f"expected rejection for {reason}")

    guard, = [n for n in rows["nodes"] if n["kind"] == 19]
    bound = ir["nodes"][guard["right"]]
    changes = [(bound, "symbol", -1, "wrong growth parameter")]
    if guard["integer"] == 41:
        dest, = [n for n in rows["nodes"] if n["kind"] == 21 and n["next"] != -1]
        member = ir["nodes"][dest["symbol"]]
        pointer = ir["types"][member["type_id"]]
        changes.extend([(guard, "aux", 9, "wrong growth guard"),
                        (ir["tokens"][guard["token"]], "text", "<", "wrong growth guard"),
                        (dest, "symbol", -1, "wrong growth field"),
                        (pointer, "flags", 4, "expected exclusive array field"),
                        (member, "integer", member["integer"] + 1, "inconsistent checked field layout")])
    else:
        changes.append((guard, "integer", 40, "wrong growth guard"))
    parts = [n for n in rows["nodes"] if n["kind"] == 48]
    if parts:
        field = ir["nodes"][parts[0]["symbol"]]
        changes.extend([(field, "integer", field["integer"] + 1, "wrong packed field order"),
                        (parts[0], "symbol", -1, "wrong packed field order")])
        default = next((p for p in parts if p["flags"] & (1 << 24)), None)
        if default:
            child = ir["nodes"][default["right"]]
            changes.append((child, "token", guard["token"], "wrong packed field default"))
    else:
        zero, = [n for n in rows["nodes"] if n["kind"] == 12]
        # Only signed literals have an earlier spelling check. Keep the
        # original value-only edit for u8 as well as i32 and i64.
        push = "expected one scalar zero push"
        stale = "signed integer differs from its token" if zero["type_id"] in (4, 5) else push
        changes.extend([(zero, "integer", 1, stale),
                        (zero, "type_id", 5 if zero["type_id"] != 5 else 6, push)])

        # A coherent 1 must reach the scalar-zero requirement for all widths.
        changed = deepcopy(ir)
        changed["nodes"][zero["id"]]["integer"] = 1
        changed["tokens"][zero["token"]]["text"] = "1"
        rejected(changed, push)
    for node, key, wrong, reason in changes:
        changed = deepcopy(ir)
        group, = (k for k in capture.TABLES if ir[k].get(node["id"]) is node)
        changed[group][node["id"]][key] = wrong
        rejected(changed, reason)


def changed_field(folder):
    evidence = json.loads((folder / "capture.json").read_bytes())
    writer = evidence["functions"][0]["writer"]
    assert kernel.audit_growth_field(evidence, writer) == 10
    for key in ("bytes", "offset", "name"):
        changed = deepcopy(writer)
        changed["growth_field"][key] = "other" if key == "name" else changed["growth_field"][key] + 1
        try:
            kernel.audit_growth_field(evidence, changed)
        except ValueError as exc:
            assert "invalid growth field" in str(exc), exc
        else:
            raise AssertionError(f"accepted wrong growth field {key}")


def reject_replay(path, receipt, reason):
    path.write_text(json.dumps(receipt))
    verdict = subprocess.run([ROOT / "gooxedo", "replay", path, "--kernel-only"],
                             capture_output=True, text=True)
    if not verdict.returncode or reason not in verdict.stderr:
        raise AssertionError(verdict.stderr[-500:])


def changed_scope(receipt, captured, path):
    """Keep the proof, checked rows and target. Change only what the caller sees."""
    audit = runpy.run_path(str(ROOT / "gooxedo"))["audit_growth_scope"]
    audit(receipt, captured)
    original = receipt["assumptions"]

    def rejected(key, value):
        try:
            audit({**receipt, key: value}, captured)
        except ValueError as exc:
            assert f"growth {key} mismatch" in str(exc), exc
        else:
            raise AssertionError(f"accepted changed growth {key}")

    rejected("excluded", [line for line in receipt["excluded"] if line != "callers"])
    rejected("assumptions", [])
    for before, after in (("offset 10", "offset 11"), ("global 11 is zero", "global 11 may be nonzero"),
                          ("disjoint 48-byte", "disjoint 16-byte")):
        changed = [line.replace(before, after) for line in original]
        assert changed != original
        rejected("assumptions", changed)

    # Exercise the replay entry point with a strict limit in the reservation.
    strict = [line.replace("signed(request) + 1", "signed(request)") for line in original]
    assert strict != original
    reject_replay(path, {**receipt, "assumptions": strict}, "growth assumptions mismatch")
    reject_replay(path, {**receipt, "format": 4}, "field growth requires a format 8 receipt")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    field = name in FIELD_RECORDS
    record = name in RECORDS or field
    assert name in NAMES and ("grow_record" if record else "grow_zero") in receipt["claims"]
    assert {"translation", "preservation", "total", "execution", "compiled", "certified"} <= receipt["checks"].keys()
    captured = capture.replay_rows(folder)
    changed_source(folder)
    if field:
        changed_field(folder)
    subprocess.run(["node", ROOT / "tests/wasm.mjs", folder], check=True)

    target = receipt["wasm"]
    width = NAMES[name]
    assert target["growth_stride"] == width
    module = (folder / "Module.wasm").read_bytes()
    start, end = target["instruction_offset"], target["end_offset"]
    body = module[start:end]
    arities = dict(target["calls"])

    def quote(data):
        return wasm.Body.read(Reader(data), arities.get, [], wasm.Static(set(), set())).declaration(None)

    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        short = "grow_through.bend" if field else "grow_record.bend" if record else "grow32.bend"
        shutil.copyfile(ROOT / "tests" / short, case / "Short.bend")
        subprocess.run(["bend", "Short.bend", "--verdict"], check=True, cwd=case)
        path = case / "receipt.json"
        if field:
            changed_scope(receipt, captured, path)
        target["growth_stride"] = 4 if width == 1 else 1
        reason = "invalid packed growth reservation" if record else "invalid scalar growth reservation"
        reject_replay(path, receipt, reason)

        source = (case / "Target.bend").read_text()
        original = quote(body)
        assert source.count(original) == 1
        cases = list(record_mutations(width, body, field) if record else mutations(width))
        changes = []
        for before, after in cases:
            old, new = bytes.fromhex(before), bytes.fromhex(after)
            assert len(old) == len(new) and body.count(old) == 1
            changed = body.replace(old, new)
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=module[:start] + changed + module[end:], check=True)
            changes.append((source.replace(original, quote(changed)), after))
        execution_probe(folder, case, "one")(changes)
        print(f"{name} rejected a changed reservation and {len(cases)} changed loop bodies.")


if __name__ == "__main__":
    path = Path(sys.argv[1])
    roots = {f["function"]: f["root"] for f in json.loads(path.read_bytes())["functions"]}
    selected = set(roots) & NAMES.keys()
    assert selected and all(not selected.intersection(group) or group.keys() <= selected for group in (SCALARS, RECORDS))
    for name in sorted(selected):
        check(member(path.parent, roots[name]).parent)
