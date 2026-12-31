"""Prove, run and change functions that use the name of a row while its table changes."""
import copy
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from changes import checked_rows, reject_wasm
from tools import extractor
from trusted import capture, kernel

FOLDER = ROOT / "examples/live_rows"
WASM = {
    "follow": [
        ("take the key from before the call", "200729030020027c", "200029030820027c"),
        ("add the link", "200729030020027c", "200729030820027c"),
        ("return the key", "200729030821030c00", "200729030021030c00"),
        ("store the key of the other row as its link", "2005210420092004370300", "2005210420092004370308")],
    "share": [
        ("test the flag of the other row", "20072d0014450d00", "20082d0014450d00"),
        ("store the number as the link", "200821092003210520092005370300", "200821092003210520092005370308"),
        ("compare the key of the other row", "2007290300200351", "2008290300200351"),
        ("take the link of the first row", "2008290308210520092005370308", "2007290308210520092005370308"),
        ("return the link", "200729030021040c00", "200729030821040c00")],
    "record": [
        ("copy the key of the next row", "20052903022103", "200529030a2103"),
        ("copy a byte of the key as the flag", "20052d0001", "20052d0002"),
        ("add the flag as the tag", "200a20073a0008", "200a20053a0008"),
        ("clear the link of the row", "20052003370302", "20052003370303")],
    "retag": [
        ("go on where the tag is the same", "20062c00002004470d00", "20062c00002004460d00"),
        ("test the tag as a flag", "20062d0001450d00", "20062d0000450d00"),
        ("store the flag as the tag", "200620043a0000", "200620053a0000"),
        ("store the flag over the tag", "200420053a0001", "200420053a0000")],
    "retag_both": [
        ("change the first row twice", "2000200220044100100d", "2000200120044100100d"),
        ("turn the second row on", "2000200220044100100d", "2000200220044101100d"),
        ("store the last index as the count", "20042005370308", "20042005370300")],
}
# A part can borrow a row, read it or add rows to another table. A kept
# address leads to the row again only while the table still has that row.
MACHINE = """import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

def row(+i: Nat) -> W.Slot:
  W.Existing{i,W.RowData{16n,W.SliceAt{8n,W.Column{0n,0n,W.Word{},W.Unknown{}}}},0n}
def table(rows: List<&2,List<&2,Nat>>) -> W.Slot:
  W.Cell{8n,W.Header{40n,W.Rows{100n,16n,W.SliceAt{8n,W.Column{0n,0n,W.Word{},W.Unknown{}}},rows}},W.Unknown{}}
def locals(+i: Nat) -> W.Locals:
  W.SetAt{2n,W.Lasting{row(i)},W.BaseLocals{}}
def take(+i: Nat, rows: List<&2,List<&2,Nat>>) -> W.Flow:
  W.held_borrow(W.Get{2n},W.EmptyStack{},locals(i),W.Editing{W.Saved{},table(rows)},0n,0n)
def held(+i: Nat, rows: List<&2,List<&2,Nat>>) -> W.Locals:
  W.SetAt{2n,W.Lasting{W.Existing{i,W.RowData{16n,W.SliceAt{8n,W.Rows{100n,16n,W.Column{0n,0n,W.Word{},W.Unknown{}},rows}}},0n}},W.BaseLocals{}}
def shown(+i: Nat, +growing: Nat) -> W.Locals:
  W.shown_locals(W.Growing{growing},locals(i),W.Cell{8n,W.Inline{W.Rows{100n,16n,W.Column{0n,0n,W.Word{},W.Unknown{}},[[5n],[6n]]}},W.Unknown{}})
def pushed(+ls: W.Locals) -> W.Flow:
  W.held_seeing(W.Get{2n},W.EmptyStack{},ls,W.Plain{W.Saved{}},0n,0n)

def there() -> {take(1n,[[5n],[6n]]) == W.Fork{True{},W.Run{locals(1n),W.Push{row(1n),W.EmptyStack{}},W.Editing{W.Saved{},table([[5n],[6n]])}},W.Trap{}} : W.Flow}:
  {==}
def path0() -> {take(1n,[[5n]]) == W.Fork{False{},W.Run{locals(1n),W.Push{row(1n),W.EmptyStack{}},W.Editing{W.Saved{},table([[5n]])}},W.Trap{}} : W.Flow}:
  {==}
def path1() -> {W.retained_locals(W.SetAt{2n,row(1n),W.BaseLocals{}},W.Unknown{},W.Unknown{}) == locals(1n) : W.Locals}:
  {==}
def path2() -> {W.opened_locals(W.SetAt{2n,row(1n),locals(1n)},W.Unknown{},W.Unknown{}) == W.SetAt{2n,W.Unknown{},W.SetAt{2n,W.Unknown{},W.BaseLocals{}}} : W.Locals}:
  {==}
def path3() -> {W.settled_round(0n,3n,False{},locals(1n)) == W.SetAt{2n,W.Unknown{},W.SetAt{1n,W.Unknown{},W.SetAt{0n,W.Unknown{},W.BaseLocals{}}}} : W.Locals}:
  {==}
def path4() -> {W.held_borrow(W.Load64{},W.Push{W.Lasting{row(1n)},W.EmptyStack{}},W.BaseLocals{},W.Editing{W.Saved{},table([[5n],[6n]])},0n,0n) == W.Trap{} : W.Flow}:
  {==}
def path5() -> {shown(1n,48n) == held(1n,[[5n],[6n]]) : W.Locals}:
  {==}
def path6() -> {shown(1n,8n) == locals(1n) : W.Locals}:
  {==}
def path7() -> {W.retained_locals(held(1n,[[5n],[6n]]),W.Unknown{},W.Unknown{}) == locals(1n) : W.Locals}:
  {==}
# A round that copies a row to the frame can store it over the copy of the round before.
def copy() -> W.Slot:
  W.Record{16n,0n,W.Held{W.Cell{0n,W.Long{5n},W.Unknown{}}}}
def rounds(plan: W.Plan) -> W.Locals:
  W.settled_round(0n,3n,W.holds_again(plan),W.SetAt{2n,copy(),W.BaseLocals{}})
def below(plan: W.Plan) -> List<&2,W.Route>:
  W.copies_gone(W.holds_again(plan),[W.Route{W.End{},W.Arrived{},W.Push{copy(),W.EmptyStack{}}}])
def copies() -> W.Plan:
  W.Keep{1n,W.Within{W.Switch{W.Holding{},W.Arrived{}},W.Arrived{}}}
def reads() -> W.Plan:
  W.Keep{1n,W.Within{W.Switch{W.Cells{},W.Arrived{}},W.Arrived{}}}
def round0() -> {rounds(copies()) == W.SetAt{2n,W.Frame{0n},W.SetAt{1n,W.Unknown{},W.SetAt{0n,W.Unknown{},W.BaseLocals{}}}} : W.Locals}:
  {==}
def beyond() -> {W.written_again(W.Record{16n,16n,W.Held{W.Unknown{}}}) == W.Unknown{} : W.Slot}:
  {==}
def round1() -> {rounds(reads()) == W.SetAt{2n,copy(),W.SetAt{1n,W.Unknown{},W.SetAt{0n,W.Unknown{},W.BaseLocals{}}}} : W.Locals}:
  {==}
def round2() -> {below(copies()) == [W.Route{W.End{},W.Arrived{},W.Push{W.Unknown{},W.EmptyStack{}}}] : List<&2,W.Route>}:
  {==}

# A retained row address and a rebound header change how a part opens,
# but neither saves a frame copy from a later write at the same address.
def retained() -> W.Plan:
  W.Retain{W.Holding{},W.Arrived{}}
def rebound() -> W.Plan:
  W.Rebind{W.Holding{},1n,8n,W.Arrived{}}
def round3() -> {rounds(retained()) == rounds(copies()) : W.Locals}: {==}
def round4() -> {rounds(rebound()) == rounds(copies()) : W.Locals}: {==}
def under(+v: W.Slot) -> List<&2,W.Route>:
  [W.Answer{W.End{},W.Arrived{},W.Push{W.Long{7n},W.Push{v,W.EmptyStack{}}}},
   W.Route{W.End{},W.Arrived{},W.Push{v,W.EmptyStack{}}}]
def operands(plan: W.Plan) -> List<&2,W.Route>:
  W.copies_gone(W.holds_again(plan),under(copy()))
def round5() -> {operands(retained()) == under(W.Unknown{}) : List<&2,W.Route>}: {==}
def round6() -> {operands(rebound()) == under(W.Unknown{}) : List<&2,W.Route>}: {==}
def round7() -> {operands(reads()) == under(copy()) : List<&2,W.Route>}: {==}
# A call can precede a write by the caller. A copy made only by the
# callee belongs to a different frame.
def calls(rest: W.Plan) -> W.Plan:
  W.LendEvents{Nil{},0n,W.LendSaved{Nil{},0n,W.LendLocal{0n,W.LendChoice{rest}}}}
def round8() -> {W.holds_again(calls(retained())) == True{} : Bool}: {==}
def round9() -> {W.holds_again(W.LendWhole{Nil{},Nil{},Nil{},0n,copies(),reads()}) == False{} : Bool}: {==}

def loaded(+ls: W.Locals, there: Bool, address: Nat, key: Nat) -> W.Flow:
  W.Fork{there,W.Run{ls,W.Push{W.Record{address,0n,W.RowData{16n,W.Cell{0n,W.Long{key},W.Unknown{}}}},W.EmptyStack{}},W.Plain{W.Saved{}}},W.Trap{}}
def path8() -> {pushed(held(1n,[[5n],[6n]])) == loaded(held(1n,[[5n],[6n]]),True{},116n,6n) : W.Flow}:
  {==}
def path9() -> {pushed(held(2n,[[5n],[6n]])) == loaded(held(2n,[[5n],[6n]]),False{},132n,0n) : W.Flow}:
  {==}
def read(+i: Nat) -> W.Locals:
  W.shown_locals(W.Reading{},locals(i),W.Cell{8n,W.Header{40n,W.Rows{100n,16n,W.Column{0n,0n,W.Word{},W.Unknown{}},[[5n],[6n]]}},W.Unknown{}})
def path10() -> {read(1n) == held(1n,[[5n],[6n]]) : W.Locals}:
  {==}
def path11() -> {W.shown_locals(W.Holding{},locals(1n),W.Unknown{}) == locals(1n) : W.Locals}:
  {==}
# The address of a row of a record that the function only reads.
def beside() -> W.Slot:
  W.Record{116n,0n,W.ReadOnly{W.RowData{16n,W.Cell{0n,W.Long{6n},W.Unknown{}}}}}
def address(state: W.State) -> W.Slot:
  W.match_address(state,100n,16n,W.ReadOnly{W.Column{0n,0n,W.Word{},W.Unknown{}}},[[5n],[6n]],1n)
def beside0() -> {address(W.Plain{W.Saved{}}) == beside() : W.Slot}:
  {==}
def beside1() -> {address(W.Editing{W.Saved{},W.Unknown{}}) == beside() : W.Slot}:
  {==}
def beside2() -> {W.opened_locals(W.SetAt{2n,beside(),W.BaseLocals{}},W.Unknown{},W.Unknown{}) == W.SetAt{2n,beside(),W.BaseLocals{}} : W.Locals}:
  {==}
def beside3() -> {W.held_ordinary(W.Store64{},W.Push{W.Long{7n},W.Push{beside(),W.EmptyStack{}}},W.BaseLocals{},W.Editing{W.Saved{},W.Unknown{}},0n,0n) == W.Trap{} : W.Flow}:
  {==}
def beside4() -> {W.whole_slot(beside(),W.Unknown{}) == W.Unknown{} : W.Slot}:
  {==}
def beside5() -> {W.transfer(beside(),W.Copying{W.Saved{},16n,W.Unknown{}},16n,W.Frame{0n},W.BaseLocals{},W.EmptyStack{}) == W.Fork{True{},W.Run{W.BaseLocals{},W.EmptyStack{},W.Copying{W.Saved{},16n,W.Cell{0n,W.Long{6n},W.Unknown{}}}},W.Trap{}} : W.Flow}:
  {==}
def beside6() -> {W.given_record(beside(),[0n],[0n]) == S.Fault{} : S.Value}: {==}
def beside7() -> {W.stacked_slot(beside()) == beside() : W.Slot}: {==}
def beside8() -> {W.stacked_slot(copy()) == W.Unknown{} : W.Slot}: {==}
"""
# A flag is read as zero or one, so no store puts another byte into a new row's column of flags.
BYTES = """import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

def start(width: W.Width) -> W.State:
  W.row_state(W.growing_field(W.Inline{W.Rows{0n,9n,W.Reserved{W.Column{0n,0n,W.Word{},W.Column{8n,1n,width,W.Unknown{}}}},Nil{}}}),32n)
def store(+i: W.Instr, +v: W.Slot, +at: W.Slot, f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: W.advance_step(i,W.Push{v,W.Push{at,W.EmptyStack{}}},ls,st,0n,10n)
    case W.Fork{True{},yes,_}: store(i,v,at,yes)
    case _: W.Trap{}
def cells(f: W.Flow) -> List<&2,S.Cell>:
  match f:
    case W.Run{_,_,W.Writing{_,_,_,_,_,_,W.Area{_,_,W.Building{_,_,_,_,_,xs,_,_}}}}: xs
    case W.Fork{True{},yes,_}: cells(yes)
    case _: Nil{}
def begin(width: W.Width) -> W.Flow: W.Run{W.BaseLocals{},W.EmptyStack{},start(width)}
def direct(width: W.Width, v: W.Slot) -> List<&2,S.Cell>:
  cells(store(W.StoreField{False{},W.Groups{8n,0n}},v,W.Frontier{0n,9n},store(W.Store64{},W.Long{7n},W.Frontier{0n,9n},begin(width))))
def framed(width: W.Width, v: W.Slot) -> List<&2,S.Cell>:
  cells(store(W.StoreByte{},v,W.Frame{8n},store(W.Store64{},W.Long{7n},W.Frame{0n},begin(width))))

def path0() -> {direct(W.Boolean{},W.Signed8{2n}) == Nil{} : List<&2,S.Cell>}: {==}
def path1() -> {direct(W.Boolean{},W.Flag{True{}}) == [S.Scalar{1n},S.Scalar{7n}] : List<&2,S.Cell>}: {==}
def path2() -> {direct(W.Byte{},W.Signed8{2n}) == [S.Scalar{2n},S.Scalar{7n}] : List<&2,S.Cell>}: {==}
def path3() -> {framed(W.Boolean{},W.Signed8{2n}) == Nil{} : List<&2,S.Cell>}: {==}
def path4() -> {framed(W.Boolean{},W.Small{2n}) == Nil{} : List<&2,S.Cell>}: {==}
def path5() -> {framed(W.Boolean{},W.Offset{2n}) == Nil{} : List<&2,S.Cell>}: {==}
def path6() -> {framed(W.Boolean{},W.Flag{True{}}) == [S.Scalar{1n},S.Scalar{7n}] : List<&2,S.Cell>}: {==}
def path7() -> {framed(W.Byte{},W.Small{2n}) == [S.Scalar{2n},S.Scalar{7n}] : List<&2,S.Cell>}: {==}
def path8() -> {framed(W.Byte{},W.Signed8{2n}) == [S.Scalar{2n},S.Scalar{7n}] : List<&2,S.Cell>}: {==}

def change(width: W.Width, +at: Nat) -> W.Slot:
  W.slice_change(W.Signed8{200n},1n,at,3n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,width,W.Unknown{}}})
def path9() -> {change(W.Byte{},8n) == W.Changed{3n,1n,200n} : W.Slot}: {==}
def path10() -> {change(W.Boolean{},8n) == W.Unknown{} : W.Slot}: {==}
def path11() -> {change(W.Byte{},0n) == W.Unknown{} : W.Slot}: {==}
def path12() -> {change(W.Byte{},9n) == W.Unknown{} : W.Slot}: {==}
def path13() -> {W.taken_slot(W.AsByte{},W.Small{127n}) == S.i8(127n) : S.Value}: {==}
def path14() -> {W.taken_slot(W.AsByte{},W.Small{128n}) == S.Fault{} : S.Value}: {==}
def path15() -> {W.taken_slot(W.AsByte{},W.Signed8{128n}) == S.i8(128n) : S.Value}: {==}
"""
READ = """
struct Row { key: i64, next: i64 }
root struct Book { count: i64, last: i64, rows: Row[>..], notes: i64[>..] }
struct Ends { first: i64, last: i64 }
fn set(b: Book&, i: i64) { b.rows[i].key = 1; }
fn put(r: Row&) { r.key = 1; }
fn wipe(b: Book&) { b.rows.clear(); b.count = 1; }
fn add(b: Book&, i: i64) { b.rows.push(Row { key: i, next: i }); b.count = i; }
fn stored(b: Book&, i: i64) { let r: const Row& = b.rows[i]; b.rows[i].key = 2; b.count = r.key; }
fn called(b: Book&, i: i64) { let r: const Row& = b.rows[i]; set(b, i); b.count = r.key; }
fn grown(b: Book&, i: i64) { let r: const Row& = b.rows[i]; b.rows.push(Row { key: i, next: i }); b.count = r.key; }
fn through(b: Book&, i: i64) { let r: Row& = b.rows[i]; r.key = 2; r.next = r.key; b.count = r.next; }
fn cleared(b: Book&, i: i64) { let r: const Row& = b.rows[i]; b.rows.clear(); b.count = r.key; }
fn wiped(b: Book&, i: i64) { let r: Row& = b.rows[i]; wipe(b); b.last = r.key; }
fn taken(b: Book&, i: i64) { let r: Row& = b.rows[i]; b.rows.clear(); b.last = r.key; }
fn longer(b: Book&, i: i64) { let r: Row& = b.rows[i]; add(b, i); r.key = b.rows.len; b.last = r.key; }
fn moved(b: Book&, i: i64) { let i2 = b.rows[i].next; let r: const Row& = b.rows[i2]; b.rows[i].next = 0; b.count = r.key; }
fn copied(b: Book&, i: i64) { let r: const Row& = b.rows[i]; b.rows.push(r); b.count = r.key; }
fn lent(b: Book&, i: i64) { let r: Row& = b.rows[i]; b.count = 1; put(r); b.last = r.key; }
fn again(b: Book&, n: i64) { let r: Row& = b.rows[n]; for i in 0..b.notes.len { r.key = b.notes[i]; } b.count = r.key; }
fn each(b: Book&) {
    for i in 0..b.rows.len {
        let r: const Row& = b.rows[i];
        b.rows[0].key = 3;
        b.count = r.key;
    }
}
fn dropped(b: Book&) {
    for i in 0..b.rows.len {
        let r: const Row& = b.rows[i];
        b.rows[0].key = 3;
        b.count = r.key;
    }
    b.rows.clear();
}
"""
# What each function's readings hold: the reads that go to the table again, or None where both readers refuse it.
READS = {"stored": 1, "called": 1, "grown": None, "through": 2, "cleared": None, "wiped": None, "taken": None,
         "longer": 1, "moved": 1, "copied": None, "lent": None, "again": None, "each": 1, "dropped": None}


def refuse(label, action):
    try:
        action()
    except (ValueError, KeyError):
        return
    raise AssertionError(f"accepted {label}")


def forged(folder, receipt):
    """The audit finds what is stored through a name by itself."""
    archived, signature = json.loads((folder / "capture.json").read_bytes()), receipt["signature"]
    text = (folder / "Proof.bendtt").read_text()

    def audit(change=lambda emission: None):
        cap, sig, target = (copy.deepcopy(x) for x in (archived, signature, receipt["wasm"]))
        for source in (cap["functions"][0], sig):
            change(source["emission"])
        kernel.audit_inputs(text, sig, cap, receipt["function"], target)

    audit()
    listed = signature["emission"]["revises"]
    for wrong in ([], [at + 1 for at in listed], [*listed, listed[-1] + 1]):
        refuse(f"the changed tables {wrong}", lambda: audit(lambda emission: emission.update(revises=wrong)))
    print(receipt["function"], "rejected 3 other lists of changed tables")


def check_readers(work, compiler):
    """Both readers send each read of a name to the table as it is then, or refuse the function."""
    path = work / "live.goose"
    path.write_text(READ)
    ir = json.loads(subprocess.check_output([compiler, "--library", "--check", "--dump-ir", path]))
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name, reads in READS.items():
        second = subprocess.run([ROOT / "gooxedo", "model", "--library", path, name], capture_output=True)
        try:
            tree = capture.capture_root(ir, roots[name]).modules()["Capture.bend"]
        except ValueError:
            tree = None
        assert (tree is None) == (reads is None) == (second.returncode != 0), (name, second.stderr)
        # The name holds the index of the row, and local 2 or a later one keeps it.
        found = tree and sum(tree.count(f"G.Column{{G.Member{{0n, 2n}}, G.Pair{{G.Name{{{at}n}}, ") for at in range(2, 9))
        assert found == reads, (name, found, tree)
        if name == "each":
            check_scan(work, tree, second.stdout)
    print("Read", sum(x is not None for x in READS.values()), "functions with a live row and refused", list(READS.values()).count(None))
    check_signed_bytes(work, compiler)


def check_signed_bytes(work, compiler):
    """A signed byte can be named at module scope or given to a call as a literal."""
    path = work / "limits.goose"
    path.write_text("""let LIMIT: i8 = 127;
root struct Frame { n: i64 }
fn compare(r: Frame&, x: i8) { if x == LIMIT { r.n = 1; } }
fn literal(r: Frame&) { compare(r, 127); }
""")
    data = subprocess.check_output([compiler, "--library", "--check", "--dump-ir", path])
    ir = json.loads(data)
    roots = {ir["tokens"][n["token"]]["text"]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    literals = [n for n in ir["nodes"] if n["kind"] == 12 and n["type_id"] == 2 and n["integer"] == 127]
    cases = (("compare", "G.Constant{0n, 127n}"), ("literal", "G.Integer{127n}"))
    for (name, value), node in zip(cases, literals, strict=True):
        root = roots[name]
        tree = capture.project_root(ir, root, steps=True)
        assert "G.WrapI8{" + value + "}" in "\n".join(tree.definitions)
        args = [name, "=" + str(root)]
        model = subprocess.check_output([*extractor.command(len(data)), *args], input=data)
        # The caller includes the callee's constant as well as the literal it passes.
        assert model.count(b"S.wrap_i8(S.word(127n))") == (2 if name == "literal" else 1)

        # Keep the token and the checked value in agreement while exceeding the signed limit.
        bad = copy.deepcopy(ir)
        bad["nodes"][node["id"]]["integer"] = 128
        bad["tokens"][node["token"]]["text"] = "128"
        refuse(f"128 as an i8 in {name}", lambda: capture.project_root(bad, root, steps=True))
        changed = json.dumps(bad, separators=(",", ":")).encode()
        run = subprocess.run([*extractor.command(len(changed)), *args], input=changed, capture_output=True)
        assert run.returncode and b"unsupported expression" in run.stderr, (name, run.stderr)


def check_scan(work, tree, model):
    """The first read sees the store. A later iteration uses its own index."""
    folder = work / "live-scan"
    folder.mkdir()
    for lib in (ROOT / "src").glob("*.bend"):
        (folder / lib.name).symlink_to(lib)
    (folder / "Capture.bend").write_text(tree)
    (folder / "Model.bend").write_bytes(model)
    (folder / "Read.bend").write_text("""import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

def scan(rows: List<&2,List<&2,Nat>>) -> S.Value:
  S.member(G.eval(C.tree(),C.inputs(0n,rows),S.Exact{}),0n)

def first() -> {scan([[9n]]) == S.word(3n) : S.Value}: {==}
def second() -> {scan([[9n],[8n]]) == S.word(8n) : S.Value}: {==}
def first_model() -> {S.member(M.run(0n,[[9n]]),0n) == S.word(3n) : S.Value}: {==}
def second_model() -> {S.member(M.run(0n,[[9n],[8n]]),0n) == S.word(8n) : S.Value}: {==}
""")
    subprocess.run(["bend", "Read.bend", "--verdict"], check=True, cwd=folder)


def machine(work):
    """The machine takes a kept address only behind a check of its index, and forgets it in a loop."""
    folder = work / "live"
    folder.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copy(path, folder)
    source = folder / "Live.bend"
    changed = [
        ("path0", "path0() -> {take(1n,[[5n]]) == W.Fork{False{}", "path0() -> {take(1n,[[5n]]) == W.Fork{True{}"),
        ("path3", "W.settled_round(0n,3n,False{},locals(1n)) == W.SetAt{2n,W.Unknown{},W.SetAt{1n,W.Unknown{},W.SetAt{0n,W.Unknown{},W.BaseLocals{}}}}", "W.settled_round(0n,3n,False{},locals(1n)) == locals(1n)"),
        ("path6", "shown(1n,8n) == locals(1n)", "shown(1n,8n) == held(1n,[[5n],[6n]])"),
        ("path9", "held(2n,[[5n],[6n]]),False{}", "held(2n,[[5n],[6n]]),True{}"),
        ("round0", "rounds(copies()) == W.SetAt{2n,W.Frame{0n}", "rounds(copies()) == W.SetAt{2n,copy()"),
        ("round4", "rounds(rebound()) == rounds(copies())", "rounds(rebound()) == rounds(reads())"),
        ("round5", "operands(retained()) == under(W.Unknown{})", "operands(retained()) == under(copy())"),
        ("round6", "operands(rebound()) == under(W.Unknown{})", "operands(rebound()) == under(copy())"),
        ("path11", "W.shown_locals(W.Holding{},locals(1n),W.Unknown{}) == locals(1n)", "W.shown_locals(W.Holding{},locals(1n),W.Unknown{}) == held(1n,[[5n],[6n]])"),
        ("beside3", "beside(),W.EmptyStack{}}},W.BaseLocals{},W.Editing{W.Saved{},W.Unknown{}},0n,0n) == W.Trap{}", "beside(),W.EmptyStack{}}},W.BaseLocals{},W.Editing{W.Saved{},W.Unknown{}},0n,0n) == W.Run{W.BaseLocals{},W.EmptyStack{},W.Editing{W.Saved{},W.Unknown{}}}"),
        ("round2", "W.Push{W.Unknown{},W.EmptyStack{}}}] : List", "W.Push{copy(),W.EmptyStack{}}}] : List"),
    ]
    for law, old, new in [("", "", ""), *changed]:
        assert not old or MACHINE.count(old) == 1, old
        source.write_text(MACHINE.replace(old, new, 1) if old else MACHINE)
        run = subprocess.run(["bend", source.name, "--verdict"], capture_output=True, text=True, cwd=folder)
        if bool(old) == (run.returncode == 0) or old and f"Location: {law}\n" not in run.stdout + run.stderr:
            raise AssertionError((run.stdout + run.stderr)[-900:])
    source.write_text(BYTES)
    subprocess.run(["bend", source.name, "--verdict"], check=True, cwd=folder)
    print("The machine checks the index of a kept address again, and no loop keeps one")


def verify():
    output = subprocess.check_output(
        [ROOT / "gooxedo", "batch", FOLDER / "rows.goose", FOLDER / "plan.json", "--wasm", "-O2"], text=True)
    receipts = [Path(line) for line in output.splitlines() if line.endswith("receipt.json")]
    assert len(receipts) == len(WASM)
    for path in receipts:
        folder = path.parent
        subprocess.run([ROOT / "gooxedo", "replay", path, "--require-current"], check=True)
        receipt = json.loads(path.read_bytes())
        # The plan keeps the address of a row for a later part.
        kept = "W.Retain{W.Borrowing{}" in (folder / "Target.bend").read_text()
        assert kept == (not receipt["function"].startswith("retag"))
        subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
        checked_rows(folder)
        forged(folder, receipt)
        reject_wasm(folder, receipt, WASM[receipt["function"]], "ran")


if __name__ == "__main__":
    verify()
    with tempfile.TemporaryDirectory() as temporary:
        check_readers(Path(temporary), os.environ["GOOSEW"])
        machine(Path(temporary))
