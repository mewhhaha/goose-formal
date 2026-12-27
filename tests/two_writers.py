"""Prove, run and change functions that write several records."""
import copy
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_ir, reject_wasm
from trusted import capture, kernel
from trusted.layout import audit_layout

FOLDER = ROOT / "examples/two_writers"
# The place of each written record among the records, then the number of fields before it and where its bytes start.
JOINED = {"link": [(0, 0, 0), (1, 3, 40)], "enter": [(0, 0, 0), (1, 3, 24)], "trade": [(0, 0, 0), (2, 3, 40), (3, 6, 64)],
          "called": [(0, 0, 0), (1, 3, 40)],
          "attach": [(0, 0, 0), (1, 3, 40)], "append_first": [(0, 0, 0), (1, 3, 40)], "seek": [(0, 0, 0), (1, 3, 40)],
          "pass_on": [(0, 0, 0), (1, 3, 24), (2, 5, 56)], "tally": [(0, 0, 0), (1, 3, 40)], "enlist": [(0, 0, 0), (1, 3, 24)],
          "add_line": [(0, 0, 0), (1, 3, 40)], "add_first": [(0, 0, 0), (1, 2, 12)], "add_second": [(0, 0, 0), (1, 2, 12)]}
WASM = {
    "called": [
        ("read the wrong count before the first save", "200129031021062000", "200129030821062000"),
        ("lose the original count", "200721042009240b", "200621042009240b"),
        ("write an earlier value in the final save", "2008200437030020062105", "2008200637030020062105"),
        ("return the original count", "200521030c000b20030b", "200421030c000b20030b")],
    "link": [
        ("store the first number as the last one", "2009210a2003200a3703000c01", "2009210a2003200a3703080c01"),
        ("store the last number in the other record", "2001210320032009370308", "2000210320032009370308"),
        ("link another row", "2009200a42", "200a200a42"),
        ("copy a part of the row", "4111fc0a0000", "4110fc0a0000")],
    "enter": [
        ("clear the flag", "4101210720062007", "4100210720062007"),
        ("test the last number", "20002903102004", "20002903082004"),
        ("read the count of the wrong record", "2001290300210520062005", "2000290300210520062005"),
        ("store the count in the first field", "20062005370310", "20062005370300")],
    "trade": [
        ("test the flag of the wrong record", "20012d0008", "20002d0008"),
        ("take a row of the other array", "200341086a220628021445047e", "2000410c6a220628021445047e"),
        ("exchange two numbers of the last record", "20052007370310", "20052007370308")],
    "attach": [
        ("store the place as the last one", "20042105200920053703002001", "20042105200920053703082001"),
        ("call the second function with the first record", "370300200121092004210502400240", "370300200021092004210502400240"),
        ("let the second function store an equal number", "2903082005590d00", "2903082005550d00"),
        ("count two instead of one", "29031042017c", "29031042027c")],
    "append_first": [
        ("store the answer in the other field", "2008200337030020012108", "2008200337030820012108"),
        ("read the first number of the wrong record", "200129030021032008", "200029030021032008"),
        ("count two rows", "29030042017c", "29030042027c")],
    "pass_on": [
        ("subtract the last number", "2001220929030020002903087c", "2001220929030020002903087d"),
        ("start with the wrong record", "2001210920002903002105", "2001210920012903002105"),
        ("change the wrong record in the call", "200b2004370300200a2109", "200b2004370308200a2109")],
    "seek": [
        ("stop at another key", "290308200251450d00", "290308200252450d00"),
        ("skip a row", "200542017c21050c00", "200542027c21050c00"),
        ("store the place as the first number", "20052104200a2004370308", "20052104200a2004370300")],
    "tally": [
        ("store the number as the first one", "200320043703082000", "200320043703002000"),
        ("lend the wrong record", "200020021012", "200120021012"),
        ("store the count as the last number", "21032000290300210420032004370300", "21032000290300210420032004370308")],
    "enlist": [
        ("lend the wrong record", "200120021012", "200020021012"),
        ("read the first number of the wrong record", "200129030021042003", "200029030021042003"),
        ("store the count as the last number", "200320043703000b0b", "200320043703080b0b")],
    "add_line": [
        ("count two lines", "200342017c", "200342027c"),
        ("store the line in the other record", "20002106200620033703", "20012106200620033703"),
        ("clear the flag", "410121072006", "410021072006"),
        ("write another text", "42d288808010", "42d188808010")],
    "add_first": [
        ("add to the other text", "2000280208210620022104230b", "2001280208210620022104230b"),
        ("read a byte of the other text", "2002200128020822", "2002200028020822"),
        ("write a comma", "2108412d2109", "2108412c2109")],
    "add_second": [
        ("add to the other text", "2001280208210620022104230b", "2000280208210620022104230b"),
        ("read a byte of the other text", "2002200028020822", "2002200128020822"),
        ("write a comma", "2108412d2109", "2108412c2109")],
}
# The address of an earlier record and the offset that the machine gives to a field of a later one.
CROSSED = {
    "called": ("200129031021062000", "200029033821062000"),
    "link": ("2001210320032009370308", "2000210320032009370330"),
    "enter": ("20062005370310", "20012005370330"),
    "trade": ("20012d0008", "20002d0048"),
    "attach": ("20012109200421052009200537030020012109", "20002109200421052009200537032820012109"),
    "append_first": ("200129030021032008", "200029032821032008"),
    "pass_on": ("2001220929030020002903087c", "2000220929031820002903087c"),
    "seek": ("2001210a20052104200a2004370308", "2000210a20052104200a2004370330"),
    "tally": ("200121032000290300210420032004370300", "200021032000290300210420032004370328"),
    "enlist": ("2001290300210420032004", "2000290318210420032004"),
    "add_line": ("200129030021032001", "200029032821032001"),
    "add_first": ("20012106200620033703000b0b", "200021062006200337030c0b0b"),
    "add_second": ("20012106200620033703000b0b", "200021062006200337030c0b0b"),
}
REFUSED = """
struct Row { next: i64, key: i64, on: bool }
struct Ends { first: i64, last: i64, count: i64 }
root struct Book { count: i64, open: bool, rows: Row[>..] }
root struct Log { last: i64, bytes: u8[>..] }
fn note(e: Ends&, v: i64) { if v > e.last { e.last = v; } e.count = v; }
fn fine(b: Book&, e: Ends&, i: i64) { b.rows[i].next = e.last; if b.open { e.last = i; } b.count = i; }
fn alike(a: Book&, b: Book&, i: i64) { a.rows[i].next = b.count; if b.open { b.count = i; } a.count = i; }
fn beside(a: Book&, b: const Book&, e: Ends&, i: i64) { a.rows[i].next = b.count; if b.open { e.count = i; } a.count = i; }
fn called(b: Book&, e: Ends&, i: i64) { b.rows[i].next = e.last; if b.open { note(e, i); } b.count = i; }
fn bytes(b: Book&, g: Log&, i: i64) { b.rows[i].next = g.last; g.bytes.push(i as! u8); g.bytes.push(7); b.count = i; }
fn turns(b: Book&, e: Ends&, i: i64) { for k in 0..b.rows.len { if k > i { e.last = k; } b.rows[k].next = i; } }
fn peek(e: Ends&, f: const Ends&) { e.last = f.first; }
fn lent(b: Book&, e: Ends&) { b.count = 1; peek(e, e); }
fn add(n: i64, e: Ends&) { e.last = n; }
fn later(b: Book&, e: Ends&) { b.count = 1; add(b.count, e); }
fn pick(n: i64, e: Ends&, f: const Ends&) { if n > 0 { e.last = f.first; } }
fn twice(b: Book&, e: Ends&) { b.count = 1; pick(b.count, e, e); }
fn held(b: Book&, e: Ends&, i: i64) { let r: const Row& = b.rows[i]; b.rows[i].next = e.last; e.last = r.next; b.count = i; }
"""
WHY = {"fine": None, "alike": "records of different types", "beside": "records of different types",
       "called": None, "later": None, "twice": "", "bytes": "", "turns": "", "lent": "",
       "held": "borrowed from a table that changes"}


def reject(label, action):
    try:
        action()
    except (ValueError, KeyError):
        return
    raise AssertionError(f"accepted {label}")


def check_arguments(ir, root, captured):
    """Both the saved result and the tail call write the second argument."""
    nodes = ir["nodes"]
    save, = [nodes[f["root"]] for f in captured.evidence["functions"] if f["function"] == "save"]
    book = nodes[nodes[root]["first"]]
    other = nodes[book["next"]]
    changes = []
    calls = [node for node in nodes.values() if node["kind"] == 20 and node["symbol"] == save["symbol"]]
    assert len(calls) == 2
    for call in calls:
        value = nodes[call["first"]]
        owner = nodes[value["next"]]
        assert owner["symbol"] == book["symbol"] and owner["next"] == -1
        changes.extend([(call, "first", owner["id"]), (value, "next", -1),
                        (owner, "symbol", other["symbol"]), (owner, "type_id", other["type_id"])])
    reject_ir(ir, root, changes)


def forged(folder, receipt):
    """The replay check places the fields of every written record itself."""
    name, records = receipt["function"], [i for i, _, _ in JOINED[receipt["function"]]]
    archived, signature = json.loads((folder / "capture.json").read_bytes()), receipt["signature"]
    text = (folder / "Proof.bendtt").read_text()
    entry = archived["functions"][0]
    assert capture.joined_records(entry) == records
    assert [(i, capture.ordinal_shift(entry, i), capture.offset_base(entry, i)) for i in records] == JOINED[name]
    assert kernel.joined_records(entry) == JOINED[name]

    def audit(change=lambda emission, target: None, text=text):
        cap, sig, target = (copy.deepcopy(x) for x in (archived, signature, receipt["wasm"]))
        for source in (cap["functions"][0], sig):
            change(source["emission"], target)
        kernel.audit_inputs(text, sig, cap, name, target)

    audit()
    if name == "called":
        # At -O2 both calls to save are inlined. Each preserves the
        # forwarding list, even though no runtime resolver is needed.
        target = receipt["wasm"]
        assert target["empty_channels"] and not target["calls"]
        assert [c["fields"] for c in entry["emission"]["calls"]] == [[4, 5], [0], [4, 5], [0]]
        module = (folder / "Module.wasm").read_bytes()
        functions = {target["function_index"]: ({"ReadAliases", "RestoreAliases"}, [])}
        kernel.audit_profile(module, target, functions, signature)
        reject("missing forwarding assumption", lambda: kernel.audit_profile(
            module, {**target, "empty_channels": False}, functions, signature))
    others = {"a record less": records[:-1], "another order": records[::-1], "a record twice": [*records, records[-1]],
              "no list": 1, "a missing record": [*records, 9], "one that is only read": sorted({*records, *range(records[-1] + 2)})}
    for label, listed in others.items():
        reject(label, lambda: audit(lambda emission, target: emission.update(joined=listed)))
    reject("no joined records", lambda: audit(lambda emission, target: emission.pop("joined")))
    reject("a call of another kind", lambda: audit(
        lambda emission, target: emission.update(calls=[{"function": 1, "kind": "events" if "code" in emission else "bytes"}])))
    reject("a call of a missing function", lambda: audit(
        lambda emission, target: emission.update(calls=[{"function": 9, "kind": "whole", "fields": []}])))
    reject("a changed field of another record", lambda: audit(
        lambda emission, target: emission.update(stores=[k + 1 for k in emission["stores"]])))
    texts = []
    if "code" in entry["emission"]:
        # The text lies in one record, and only it is open for more bytes. The last number belongs to no field.
        fields = sum(len(r["fields"]) for r in map(capture.projected_records(entry).__getitem__, records))
        texts = [k for k in range(fields + 1) if k != entry["emission"]["code"]]
        for at in texts:
            reject("another field as the open text", lambda: audit(lambda emission, target: emission.update(code=at)))
        reject("no open text", lambda: audit(lambda emission, target: emission.pop("code")))
    if entry["emission"]["rows"]:
        # The room for a new row belongs to one array of one record.
        reject("room in another record", lambda: audit(
            lambda emission, target: target["procedure"].update(rows=[[at + 1, n] for at, n in target["procedure"]["rows"]])))
    # The terms of the input: where a later record starts, and what its own local holds.
    later = JOINED[name][-1][2]
    place = f"(.Wasm_3a_Record, (x{{}}, ({kernel.nat(later, 8191)}, ("
    # A lemma of the proof can hold such a term too, and only the kernel reads that.
    begin = text.index("\nTarget_3a_inputs :")
    end = text.index("\n\n", begin)
    starts = [m for i in range(40) for m in re.finditer(re.escape(place.format(i)), text) if begin < m.start() < end]
    assert starts, "the last written record starts behind the others"
    wrong = kernel.nat(later + 8, 8191)
    for m in starts:
        moved = m[0].replace(kernel.nat(later, 8191), wrong)
        reject("a later record at another place", lambda: audit(text=text[:m.start()] + moved + text[m.end():]))
    # The statement about the code names how many fields each record has.
    def sizes(change):
        listed = [n + change for n in capture.joined_sizes(entry)]
        return f"run__joined{'__looped' if entry.get('loops') else ''} +{kernel.vector(kernel.nat(n, 8191) for n in listed)}"
    assert sizes(0) in text
    with tempfile.TemporaryDirectory() as work:
        case = Path(work) / "proof"
        shutil.copytree(folder, case)
        check = lambda: kernel.audit(case, receipt["wasm"], signature, name, receipt.get("contracts"),
                                     partial=receipt.get("partial", False))
        check()
        (case / "Proof.bendtt").write_text(text.replace(sizes(0), sizes(1)))
        reject("another number of fields", check)
    print(name, "rejected", len(others) + 5 + len(starts) + bool(entry["emission"]["rows"]) + len(texts) + bool(texts), "other places of its written records")


def crossed(folder, receipt):
    """In the machine's list the next record follows. The code must not use that."""
    data, target = (folder / "Module.wasm").read_bytes(), receipt["wasm"]
    functions = json.loads((folder / "capture.json").read_bytes())["functions"]
    start, end = target["instruction_offset"], target["end_offset"]
    old, new = map(bytes.fromhex, CROSSED[receipt["function"]])
    assert data[start:end].count(old) == 1
    audit_layout(data, target, functions)
    try:
        audit_layout(data[:start] + data[start:end].replace(old, new) + data[end:], target, functions)
    except ValueError as error:
        assert "a load or a store leaves its record" in str(error), error
    else:
        raise AssertionError("accepted an address behind the end of a record")


def refused(work, compiler):
    """Both readers refuse what the machine does not run beside several written records."""
    path = work / "refused.goose"
    path.write_text(REFUSED)
    ir = json.loads(subprocess.check_output([compiler, "--library", "--check", "--dump-ir", path]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name, why in WHY.items():
        second = subprocess.run([ROOT / "gooxedo", "model", "--library", path, name], capture_output=True)
        try:
            capture.capture_root(ir, roots[name])
            error = None
        except ValueError as refusal:
            error = str(refusal)
        assert (error is None) == (why is None) == (second.returncode == 0), (name, error, second.stderr)
        assert why is None or why in error, (name, error)
    print("Refused", sum(why is not None for why in WHY.values()), "functions that write several records")


def verify():
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", FOLDER / "pairs.goose", FOLDER / "plan.json", "--wasm", "-O2"], text=True)
    # The program's main function has no proof, so there is no list of the whole module.
    receipts = [Path(line) for line in output.splitlines() if line.endswith("receipt.json")]
    assert len(receipts) == len(WASM)
    for path in receipts:
        folder = path.parent
        subprocess.run([ROOT / "gooxedo", "replay", path, "--require-current"], check=True)
        receipt = json.loads((folder / "receipt.json").read_bytes())
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        checked = checked_rows(folder)
        if receipt["function"] == "called":
            check_arguments(*checked)
        forged(folder, receipt)
        crossed(folder, receipt)
        reject_wasm(folder, receipt, WASM[receipt["function"]], "runs*" if receipt["function"] == "seek" else "ran")


if __name__ == "__main__":
    verify()
    with tempfile.TemporaryDirectory() as temporary:
        refused(Path(temporary), os.environ["GOOSEW"])
