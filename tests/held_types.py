"""Check the direct answers and the two inlined walks under their original limits."""
import json
import sys

from changes import reject_body_uses, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cells
from proof_terms import wrap
from step_entries import outcome


def holding(kind, *, element=-1, first=-1, storage=0):
    row = [0]*28
    row[0], row[1], row[4], row[11] = (x % (1 << 64) for x in (kind, element, first, storage))
    return row


def field(ty, following=-1):
    row = [0]*14
    row[6], row[10] = following % (1 << 32), ty % (1 << 32)
    return row


def examples():
    # A missing type is a normal negative answer. Positive out-of-bounds indices trap.
    for ty in (-1, -(1 << 63)):
        yield ([], [], [], ty), True, False
    for ty in (0, 9, (1 << 63)-1):
        yield ([], [], [], ty), False, None
    ordinary, view = holding(1), holding(6)
    for k, expected in ((ordinary, False), (view, True), (holding(7, storage=-1), True),
                         (holding(7), False), (holding(7, storage=8), False)):
        for answer in ([], [1], [2]):
            yield ([], [k], answer, 0), True, expected
    yield ([], [ordinary], [2], 1), False, None
    # An immediate answer needs no walk over unrelated ill-shaped rows.
    bad = holding(5, element=20)
    yield ([], [view, bad], [1], 0), True, True
    array = holding(5, element=1)
    for tag in (0, 1, 2, 3, 4, 6, 7):
        yield ([], [array, view], [tag], 0), True, tag & 3 in (0, 2)
        yield ([], [array, ordinary], [tag], 0), True, tag & 3 == 2
    yield ([], [array, view], [], 0), True, True
    yield ([], [holding(5)], [], 0), True, False
    yield ([], [bad], [], 0), False, None
    yield ([], [bad], [2], 0), False, True
    for kind in (8, 9, 13):
        product = holding(kind, first=0)
        yield ([], [holding(kind)], [], 0), True, False
        yield ([field(1)], [product, view], [], 0), True, True
        yield ([field(1)], [product, ordinary], [], 0), True, False
        yield ([field(1, 1), field(2)], [product, ordinary, view], [], 0), True, True
        yield ([field(0)], [product], [], 0), True, False
        yield ([field(1)], [product], [], 0), False, None


def bit(x):
    return wrap("Semantics_3a_Fault") if x is None else wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(x))))


def results(book):
    limit = sys.getrecursionlimit()
    fuel, size = book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, ((nodes, types, memo, ty), allowed, expected) in enumerate(examples(), 1):
            args = cells(*nodes), cells(*types), cells(*([v] for v in memo)), ty % (1 << 64)
            for entry, result, check in (("Requires_3a_entry", allowed, False),
                                         ("Capture_3a_tree", expected, False),
                                         ("Capture_3a_tree", expected if allowed else ..., True)):
                if result is ...:
                    continue
                book.fuel, book.nodes = fuel, size
                answer = outcome(book, args, entry, guard=check)
                assert answer == book.quote(bit(result)), (i, entry, check, answer.pretty(), result)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size
    print("Checked", i, "entries, answers and calls for life_holds")


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "life_holds"
    assert "partial" not in receipt and {"total", "satisfiable", "execution"} <= receipt["checks"].keys()
    assert not receipt.get("known")
    reject_body_uses(folder, 28)
    results(ClosedBook((folder / "Proof.bendtt").read_text()))
    edits = [
        ("discard type zero", "2001420059", "2001420055"),
        ("accept absent types", "410021020c01", "410121020c01"),
        ("recognize arrays as slices", "4206520d00", "4205520d00"),
        ("reject an immediate slice", "41012102", "41002102"),
        ("omit the reference check", "4207520d00", "4206520d00"),
        ("compare the reference storage unsigned", "5321020c01", "5421020c01"),
        ("skip the array walk", "4205510d00", "4204510d00"),
        ("skip the struct walk", "4208510d00200a", "4203510d00200a"),
        ("skip the enum walk", "4209510d00200a", "4202510d00200a"),
        ("skip the tuple walk", "420d520d010b2303", "4201520d010b2303"),
        ("look up the first missing answer", "53450d00", "57450d00"),
        ("lose the positive memo bit", "2903004203", "2903004201"),
        ("reverse the memo status", "201c4202", "201c4201"),
        ("change the nested slice test", "4206510d00", "4205510d00"),
        ("change the nested reference test", "4207520d01", "4204520d01"),
        ("change the nested array test", "4205520d00", "4201520d00"),
        ("skip nested tuple fields", "420d520d010b2015", "4202520d010b2015"),
        ("let an ordinary scalar hold a reference", "24034100", "24034101"),
    ]
    reject_wasm(folder, receipt, edits, goal="BACKEND.scheduled")


def flag_examples():
    # The flag byte can decide the answer before the type or any reply is read.
    for ty in (-1, -(1 << 63)):
        for ready in (False, True):
            yield [], ty, ready, [2], True, True, False
    for byte in (0, 1, 2, 3, 4, 5, 253, 254, 255):
        hit = bool(byte & 2)
        yield [], 0, True, [byte], not hit, True, hit
        yield [holding(1)], 0, False, [byte], not hit, True, not hit
    yield [], 1, True, [0, 2], False, True, True
    yield [], 1, True, [2, 0], True, True, False
    # Fall back on an exact-length boundary, an empty table or an unprepared cache.
    for reply in (False, True):
        for ready in (False, True):
            yield [holding(1)], 0, ready, [], reply, True, reply
            yield [holding(1), holding(6)], 1, ready, [2], reply, True, reply
            yield [], 0, ready, [], reply, False, reply
            yield [], (1 << 63) - 1, ready, [0], reply, False, reply
            yield [holding(5, element=2)], 0, ready, [], reply, False, reply
            yield [holding(5, element=1), holding(6)], 0, ready, [], reply, True, reply
    # A cached positive answer needs no valid walk. The same row on a miss needs one.
    invalid = [holding(5, element=12)]
    yield invalid, 0, True, [2], False, True, True
    yield invalid, 0, False, [2], True, False, True


def flag_results(book):
    from loop_cases import seq

    def atom(key, *args):
        return wrap("Semantics_3a_" + key, *args)

    empty = atom("EmptyRecord")
    limit = sys.getrecursionlimit()
    fuel, size = book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for i, (types, ty, ready, flags, reply, allowed, expected) in enumerate(flag_examples(), 1):
            rows, key = cells(*types), ty % (1 << 64)
            record = atom("Field", 4, atom("Table", cells()),
                          atom("Field", 5, atom("Table", rows), atom("Field", 21, atom("Table", cells()), empty)))
            ask = atom("Pair", record, atom("Pair", atom("Word", key), empty))
            answer = atom("Bit", wrap(str(reply)))
            answers = atom("Pair", atom("Pair", ask, answer), empty)
            args = cells(), rows, cells(), wrap(str(ready)), seq(flags), key, answers
            for entry, result, check in (("Requires_3a_entry", allowed, False),
                                         ("Capture_3a_tree", expected, False),
                                         ("Capture_3a_tree", expected if allowed else None, True)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, entry, guard=check)
                assert got == book.quote(bit(result)), (i, entry, check, got.pretty(), result)
    finally:
        sys.setrecursionlimit(limit)
        book.fuel, book.nodes = fuel, size
    print("Checked", i, "entries, flag bytes, replies and guarded calls for life_tf_holds")


def binding(caller, own, target, needs):
    from copy import deepcopy
    from trusted import capture, known

    functions = caller["functions"]
    entry, = (f for f in functions if "known" in f)
    known.compare_known(caller, entry, own, target, needs)
    assert capture.read_through(functions) and not capture.only_reads(functions)
    assert known.supports_work_list(own) and known.needs_work_list(own["functions"], target)
    assert known.needs_work_list(functions, {"callees": [{"known": needs}]})
    assert not known.needs_work_list(functions, None)
    for key in ("work_list", "channels", "stack"):
        changed = dict(needs)
        if key == "work_list":
            changed.pop(key)
        else:
            changed[key] = False if key == "channels" else 0
        try:
            known.compare_known(caller, entry, own, target, changed)
        except ValueError as error:
            assert "space that it needs" in str(error), error
        else:
            raise AssertionError(f"lost {key} at a work-list call")

    for alteration in ("wrong list", "two lists", "public list", "writer", "by value", "unknown", "outputs"):
        changed = deepcopy(own)
        root = changed["functions"][0]
        helper, = (f for f in changed["functions"] if "work_list" in f)
        if alteration == "wrong list":
            helper["work_list"]["element"] = 4
        elif alteration == "two lists":
            root["work_list"] = dict(helper["work_list"])
        elif alteration == "public list":
            root["work_list"] = helper.pop("work_list")
        elif alteration == "writer":
            helper["stores"] = [0]
        elif alteration == "by value":
            root["projected"]["element"] = root["projected"]["id"]
        elif alteration == "unknown":
            helper["other"] = True
        else:
            changed["output_globals"] = [1]
        assert not known.supports_work_list(changed), alteration
    for changes in ({"written": 411}, {"flags": [1]}, {"shape": "S.Number{}"}):
        altered = {**entry, "known": {**entry["known"], **changes}}
        assert not capture.read_through([functions[0], altered]), changes
    for changes in ({"results": [5]}, {"reference": 1}, {"stores": [0]}, {"work_list": {}}):
        assert not capture.read_through([functions[0], {**entry, **changes}]), changes
    print("Checked the private work list, its caller and 17 changes to their binding")


def check_flags(folder):
    from changes import checked_rows
    from trusted import capture

    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert receipt["function"] == "life_tf_holds" and receipt["known"] == ["+life_holds"]
    assert "partial" not in receipt and {"total", "satisfiable", "calls", "execution"} <= receipt["checks"].keys()
    assert any("every push finds room" in a for a in receipt["assumptions"])
    needs, = (c["known"] for c in receipt["wasm"]["callees"] if "known" in c)
    ir, _, caller = checked_rows(folder)
    entry, = (f for f in caller.evidence["functions"] if "known" in f)
    own = capture.capture_root(ir, entry["root"], general=True)
    assert own.evidence["function"] == "life_holds"
    # Check the binding in isolation with the stack and channel requirements
    # of this callee. The module check compares its actual compiled receipt.
    binding(caller.evidence, own.evidence, {"scratch_bytes": 48, "empty_channels": True}, needs)
    reject_body_uses(folder, 17)
    flag_results(ClosedBook((folder / "Proof.bendtt").read_text()))
    edits = [
        ("reject type zero", "590d004100", "550d004100"),
        ("return before checking prepared nodes", "0d004100", "0d014100"),
        ("accept a negative type", "41002103", "41012103"),
        ("read an adjacent preparation flag", "41f8136a", "41f9136a"),
        ("test the first row for availability", "20022001", "20062001"),
        ("accept a type at the flag count", "53054100", "57054100"),
        ("read flags when the table is not ready", "41000b45", "41010b45"),
        ("skip the fallback call", "0d002001", "0d012001"),
        ("omit the last bounds check at equality", "5a0440419a06", "560440419a06"),
        ("use the packed table offset in place of the type", "2002a76a", "2006a76a"),
        ("move backwards in the byte table", "a76a4101", "a76b4101"),
        ("read the reference flag instead of the hold flag", "2d00004102", "2d00004101"),
        ("force the hold flag", "7141ff01", "7241ff01"),
        ("drop the hold flag when narrowing the byte", "41ff0171", "41fd0171"),
        ("compare the selected bit with two", "4100472103", "4102472103"),
        ("invert the flag result", "4721030c01", "4621030c01"),
        ("fall through to the fallback after a hit", "0c010b2000", "0c000b2000"),
        ("call the fallback with a different type", "200210c708", "200610c708"),
        ("discard the answer on a miss", "21030c00", "21040c00"),
        ("return the saved stack pointer", "24012003", "24012004"),
    ]
    reject_wasm(folder, receipt, edits)
