"""Check a function that writes a row directly or through a hash probe."""
import copy
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from receiver_queries import compare
from receiver_tables import constructor, program_files
from trusted import capture, contracts, kernel

ROOT = Path(__file__).resolve().parents[1]
SOURCE = """struct Row { key: i64 = -1, flags: u32 = 0, calls: i32 = 0 }
struct Set { rows: Row[:], slots: i32[:], used: i64 = 0, full: bool = false }

fn put(c: Set&, key: i64, flags: u32, calls: i32) {
    var i = key & (c.slots.len - 1);
    while c.slots[i] >= 0 {
        let at = c.slots[i];
        if c.rows[at].key == key { c.rows[at].flags |= flags; return; }
        i = (i + 1) & (c.slots.len - 1);
    }
    c.slots[i] = c.used as i32;
    c.rows[c.used] = Row { key: key, flags: flags, calls: calls };
    c.used++;
}
fn no_return(c: Set&, key: i64, flags: u32) {
    var i = key & (c.slots.len - 1);
    while c.slots[i] >= 0 {
        let at = c.slots[i];
        if c.rows[at].key == key { c.rows[at].flags |= flags; }
        i = (i + 1) & (c.slots.len - 1);
    }
    c.slots[i] = c.used as i32;
    c.used++;
}
fn write_on_miss(c: Set&, key: i64) {
    var i = key & (c.slots.len - 1);
    while c.slots[i] >= 0 {
        c.used++;
        if c.rows[c.slots[i]].key == key { c.full = true; return; }
        i = (i + 1) & (c.slots.len - 1);
    }
    c.slots[i] = c.used as i32;
}
fn write_first(c: Set&, key: i64) {
    c.used++;
    var i = key & (c.slots.len - 1);
    while c.slots[i] >= 0 {
        if c.rows[c.slots[i]].key == key { c.full = true; return; }
        i = (i + 1) & (c.slots.len - 1);
    }
    c.slots[i] = c.used as i32;
}
fn other_cursor(c: Set&, key: i64) {
    var i = key & (c.slots.len - 1);
    while c.slots[key] >= 0 {
        if c.rows[c.slots[i]].key == key { c.full = true; return; }
        i = (i + 1) & (c.slots.len - 1);
    }
    c.slots[i] = c.used as i32;
}
fn two_probes(c: Set&, key: i64) {
    var i = key & (c.slots.len - 1);
    while c.slots[i] >= 0 {
        if c.rows[c.slots[i]].key == key { c.full = true; return; }
        i = (i + 1) & (c.slots.len - 1);
    }
    var j = i;
    while c.slots[j] >= 0 {
        if c.rows[c.slots[j]].key == key { c.full = true; return; }
        j = (j + 1) & (c.slots.len - 1);
    }
    c.slots[j] = c.used as i32;
}
fn two_rows(c: Set&, key: i64, flags: u32, calls: i32) {
    c.rows[c.used] = Row { key: key, flags: flags, calls: calls };
    c.rows[c.used + 1] = Row { key: key, flags: flags, calls: calls };
    c.used++;
}
"""
UNSUPPORTED = {
    "no_return": "expected a returning match",
    "write_on_miss": "expected one probe of the record",
    "other_cursor": "expected a test of the row at the cursor",
    "two_probes": "expected one probe of the record",
    "two_rows": "expected a constructed row for an exclusive slice",
}


def unsupported(compiler):
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "probe.goose"
        source.write_text(SOURCE)
        ir = json.loads(subprocess.check_output([compiler, "--library", "-O2", "--check", "--dump-ir", source]))
        roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3 and n["origin"] < 0}
        entry = capture.capture_root(ir, roots["put"]).evidence["functions"][0]
        assert entry["stores"] == [0] and set(entry["probe"]) == {"loop", "cursor"}, entry
        # A store before the probe is an ordinary step. The probe reads its result.
        first = "".join(capture.capture_root(ir, roots["write_first"]).definitions)
        assert "G.Block{G.Let{0n, G.Update{0n, 2n," in first and first.index("G.Update{0n, 2n,") < first.index("G.Walk{0n, 1n,"), first
        for name, why in UNSUPPORTED.items():
            try:
                capture.capture_root(ir, roots[name])
            except ValueError as exc:
                assert why in str(exc), (name, exc)
            else:
                raise AssertionError(f"accepted {name}")
    print("Rejected", len(UNSUPPORTED), "probes and row stores of another form")


def source_changes(folder):
    ir, root, body = checked_rows(folder)
    nodes = ir["nodes"]

    def chain(first):
        while first in nodes:
            yield nodes[first]
            first = nodes[first]["next"]

    direct, mask, slot, loop, full, link, item, count = chain(nodes[nodes[root]["right"]]["first"])
    join, add, leave = chain(nodes[direct["right"]]["first"])
    index, match, move = chain(nodes[loop["right"]]["first"])
    found = list(chain(nodes[match["right"]]["first"]))
    mark, stop = chain(nodes[full["right"]]["first"])
    start, step = nodes[slot["right"]], nodes[move["right"]]
    folded, test = nodes[start["left"]], nodes[loop["left"]]
    facts, entries = (nodes[nodes[a["left"]]["left"]] for a in (join, found[0]))
    cast = nodes[link["right"]]
    parts = list(chain(nodes[item["right"]]["first"]))
    reject_ir(ir, root, [
        # The two sums and the two flag updates.
        (join, "integer", 26), (add, "integer", 27), (found[0], "integer", 36), (found[1], "integer", 32),
        (nodes[add["left"]], "symbol", nodes[join["left"]]["symbol"]),
        (nodes[facts["left"]], "symbol", nodes[entries["left"]]["symbol"]),
        (nodes[facts["right"]], "coerced_type", 4), (nodes[join["right"]], "type_id", 4),
        # The order of the statements.
        (direct, "next", loop["id"]), (slot, "next", full["id"]), (add, "next", -1),
        (found[1], "next", -1), (match, "next", -1), (leave, "symbol", loop["id"] + 1), (stop, "kind", 34),
        # The probe.
        (start, "integer", 48), (folded, "integer", 49), (nodes[folded["right"]], "integer", 43), (step, "integer", 50),
        (nodes[step["left"]], "integer", 22), (test, "integer", 41), (nodes[test["left"]], "right", index["right"]),
        (nodes[move["left"]], "symbol", mask["symbol"]), (slot, "type_id", 4), (index, "type_id", 5), (loop, "third", full["right"]),
        # The insertion.
        (nodes[full["left"]], "integer", 38), (nodes[mark["left"]], "symbol", nodes[count["left"]]["symbol"]),
        (cast, "type_id", 5), (nodes[cast["left"]], "symbol", nodes[mark["left"]]["symbol"]),
        (parts[1], "right", parts[2]["right"]),
        (parts[0], "next", parts[2]["id"]), (parts[0], "symbol", parts[1]["symbol"]), (count, "integer", 35),
    ])


def changed_evidence(folder, receipt):
    """The evidence names the probe, the constructed row and the written record."""
    signature = receipt["signature"]
    with tempfile.TemporaryDirectory() as work:
        case = Path(shutil.copytree(folder, Path(work) / "proof"))
        path = case / "capture.json"
        evidence = json.loads(path.read_bytes())

        def audit(fields, output):
            changed = copy.deepcopy(evidence)
            function = changed["functions"][0]
            for key, value in fields.items():
                function.pop(key) if value is None else function.__setitem__(key, value)
            path.write_text(json.dumps(changed))
            kernel.audit(case, receipt["wasm"], output, receipt["function"], receipt.get("contracts"))

        audit({}, signature)
        root = evidence["functions"][0]
        cases = [({name: wrong}, signature) for name in ("probe", "row_constructor") for wrong in
                 [None, {}, True, {**root[name], "extra": 0}, *({**root[name], key: value + 1} for key, value in root[name].items())]]
        cases += [({"walk": wrong}, signature) for wrong in (None, [0, 5], [0, 3], [1, 6])]
        for wrong in ([], [1], [0, 1], None):
            output = {**signature, "stores": wrong}
            if wrong is None:
                del output["stores"]
            cases += [({"stores": wrong}, signature), ({"stores": wrong}, output), ({}, output)]
        for fields, output in cases:
            try:
                audit(fields, output)
            except (ValueError, KeyError, TypeError):
                pass
            else:
                raise AssertionError(f"accepted {fields} {output['stores'] if 'stores' in output else None}")
    print("Rejected", len(cases), "changed descriptions of the probe and its stores")


def conditions(folder):
    """The proof names one exact condition. Any other one must fail the audit."""
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    evidence = checked_rows(folder)[2].evidence
    parse = lambda: contracts.parse_contracts(json.dumps(rules).encode(), evidence)
    parse().audit(proof, kernel.contract_nat, kernel.constructor)
    entry, = (r for r in rules if r["function"] == "opt_collect_fact")
    probe = entry["requires"][3]
    assert probe[0] == "probe" and len(probe) == 8
    slots, entries = ["field", "c", "slots"], ["field", "c", "entries"]
    start, free, found = probe[5:]
    changed = [
        (5, start[1], "a start outside the slots"), (5, ["i64.and", "symbol", start[2]], "another hash"),
        (4, ["i64.add", "symbol", 1], "another key"), (6, True, "no condition on the new row"),
        (6, free[1], "only full entries"), (6, free[2], "only a free entry"),
        (7, True, "no condition on the sum"), (7, ["defined", ["i32.add", ["cell", entries, "$slot", "calls"], "calls"]], "the slot as a row"),
    ]
    for k, wrong, label in changed:
        old, probe[k] = probe[k], wrong
        try:
            parse().audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "definition in BendTT" in str(exc), (label, str(exc))
        else:
            raise AssertionError(f"accepted {label}")
        probe[k] = old
    invalid = [(1, entries, "i32 slot table"), (1, "symbol", "i32 slot table"), (2, ["field", "c", "used"], "i32 slot table"),
               (3, "calls", "i64 column"), (4, "calls", "i64 column"), (5, "calls", "i64 column"),
               (6, ["field", "c", "used"], "two Boolean conditions"), (7, "symbol", "two Boolean conditions"),
               (6, ["defined", ["i32.add", ["cell", entries, "$entry", "calls"], "calls"]], "unknown parameter"),
               (5, "$slot", "unknown parameter")]
    for k, wrong, reason in invalid:
        old, probe[k] = probe[k], wrong
        try:
            parse()
        except ValueError as exc:
            assert reason in str(exc), (k, wrong, str(exc))
        else:
            raise AssertionError(f"accepted argument {k} as {wrong}")
        probe[k] = old
    print("Rejected", len(changed) + len(invalid), "changes to the probe condition")


def entries(folder):
    """Evaluate the condition where the probe ends, runs out of slots or leaves a table."""
    # A length that is no power of two leaves some slots unread. A symbol
    # that only has room there is never placed.
    expected = {**dict.fromkeys(["listed", "first", "after", "around", "full", "known", "unread", "uneven"], True),
                "unlisted": False, "past": False,
                "endless": None, "outside": None, "skipped": None, "overflow": None}
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        program_files(folder, case)
        shutil.copyfile(ROOT / "tests/ProbeEntry.bend", case / "ProbeEntry.bend")
        subprocess.run(["bend", "ProbeEntry.bend", "-o", "Entry.bendtt"], cwd=case, check=True)
        text = (case / "Entry.bendtt").read_text()
    sys.setrecursionlimit(max(sys.getrecursionlimit(), 20_000))
    for name, answer in expected.items():
        book = ClosedBook(text)
        book.fuel = 10_000_000
        result = book.quote(book.invoke(name, ()))
        if answer is None:
            assert constructor(result) == "Fault", name
        else:
            bit, = result.args
            assert constructor(bit.args[0]) == str(answer), name
    print("Evaluated the probe condition on", len(expected), "tables")


def models(folder):
    """Change only the model. The translation law must notice each error."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(shutil.copytree(folder, Path(work) / "proof"))
        compare(path)
        model = path / "Model.bend"
        original = model.read_text()
        for label, old, new in [
            ("hash with another shift", "S.word(11n)", "S.word(12n)"),
            ("hash with or", "S.BitXor{64n}", "S.BitOr{64n}"),
            ("stop at entry 0", "S.binary(S.SignedGe32{}, S.Exact{}", "S.binary(S.SignedGt32{}, S.Exact{}"),
            ("lose the overflow mark", "S.bit(True{})", "S.bit(False{})"),
        ]:
            assert original.count(old) == 1, label
            model.write_text(original.replace(old, new))
            run = subprocess.run(["bend", "Compare.bend", "--verdict"], cwd=path, capture_output=True, text=True)
            assert run.returncode and "SOME PROOFS FAIL" in run.stdout + run.stderr, (label, run)
    print("Bend rejected a wrong hash, a wrong end and a lost mark")


def programs(folder, receipt):
    reject_wasm(folder, receipt, [
        ("and instead of or for a fact", "2002722106", "2002712106"),
        ("subtract the calls of a fact", "20036a21062005410410fd1720063602000c01", "20036b21062005410410fd1720063602000c01"),
        ("add the calls to the flags", "41046a410410fd172205", "41006a410410fd172205"),
        ("a mask one too small", "42017d2109", "42027d2109"),
        ("hash with another shift", "420b8785", "420a8785"),
        ("hash with or", "420b8785", "420b8784"),
    ], "FactRowMachine.open", isolated=True)
    reject_wasm(folder, receipt, [
        ("take entry 0 for a free slot", "4100480d01", "4101480d01"),
        ("stop at another symbol", "2001520d00", "2001510d00"),
        ("exclusive or for an entry", "2002722107", "2002732107"),
        ("add the calls to the flags of an entry", "410c6a410410fd172205", "41086a410410fd172205"),
        ("skip a slot", "42017c200983210a", "42027c200983210a"),
    ], "FactRowVisit.advance", isolated=True)
    reject_wasm(folder, receipt, [
        ("insert into full entries", "422088520d00200041e50010fd1741e400", "422088510d00200041e50010fd1741e400"),
        ("clear the overflow mark", "410121062005", "410021062005"),
        ("swap flags and calls", "200221082007", "200321082007"),
        ("count twice", "42017c2109", "42027c2109"),
        ("copy only a part of the row", "4110fc0a0000", "410cfc0a0000"),
    ], "FactRowRun.stop", isolated=True)


def check(folder, compiler):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    subprocess.run(["node", ROOT / "tests/collect_fact.mjs", folder], check=True)
    source_changes(folder)
    changed_evidence(folder, receipt)
    conditions(folder)
    entries(folder)
    models(folder)
    programs(folder, receipt)
    unsupported(compiler)
