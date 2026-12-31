"""Check the intermediate calls and complete node table of operation builders."""
import json
import sys

from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


MASK = (1 << 64) - 1
LOW = (1 << 32) - 1
BLOCK, BOOL, RETURN = 11, 15, 33


def atom(name, *args):
    return wrap("Semantics_3a_" + name, *args)


def pair(x, y):
    return atom("Pair", x, y)


def word(x):
    return atom("Word", x & MASK)


EMPTY = atom("EmptyRecord")


def record(rows):
    return atom("Field", 4, atom("Table", table(*rows)), EMPTY)


def reply(rows, x, y, result, rest=EMPTY):
    question = pair(record(rows), pair(word(x), pair(word(y), EMPTY)))
    return pair(pair(question, result), rest)


def node(kind, token=0, first=-1, last=-1, following=-1):
    return (0, 0, kind, token & LOW, first & LOW, last & LOW, following & LOW, *([LOW] * 7))


def returns():
    # The value may be absent, one node, or a chain whose last node
    # differs from its head. Exercise both ways to attach to the block.
    for token in (0, -1, -(1 << 31), (1 << 31) - 1):
        for value in (-1, 1, 2):
            for existing in (False, True):
                old = 3 if existing else -1
                before = [node(BLOCK, first=old, last=old), node(BOOL), node(BOOL, following=1), node(BOOL)]
                pushed = before + [node(RETURN, token)]
                linked = before + [node(RETURN, token, value, 1 if value >= 0 else -1)]
                final = linked.copy()
                final[0] = node(BLOCK, first=old if existing else 4, last=4)
                if existing:
                    final[3] = node(BOOL, following=4)
                created = reply(before, RETURN, token, pair(word(4), record(pushed)))
                attached = reply(linked, 0, 4, record(final))
                answers = reply(pushed, 4, value, record(linked), attached)
                yield (table(*before), 0, value & MASK, token & MASK, created, answers), final

    # A bad first chain or the tail of the block can be detected only
    # by checking the right version of the table.
    for token, value, following, tail in (
        (1 << 31, 1, -1, -1), (-(1 << 31) - 1, 1, -1, -1),
        (0, 3, -1, -1), (0, 1, 3, -1), (0, 1, 1, -1),
        (0, 1, -1, 3), (0, 1, -1, 2),
    ):
        before = [node(BLOCK, last=tail), node(BOOL, following=following)]
        pushed = before + [node(RETURN, token)]
        linked = before + [node(RETURN, token, value, value)]
        created = reply(before, RETURN, token, pair(word(2), record(pushed)))
        answers = reply(pushed, 2, value, record(linked))
        yield (table(*before), 0, value & MASK, token & MASK, created, answers), None

    # These are arbitrary answers of the right shape. Only the links
    # after the first attachment decide the second call's precondition.
    for stale, live in ((-1, 2), (2, -1), (-1, 3), (3, -1)):
        before = [node(BLOCK), node(BOOL)]
        pushed = before + [node(RETURN, following=stale)]
        linked = before + [node(RETURN, first=1, last=1, following=live)]
        final = [node(BLOCK, first=2, last=2), *linked[1:]]
        created = reply(before, RETURN, 0, pair(word(2), record(pushed)))
        attached = reply(linked, 0, 2, record(final))
        answers = reply(pushed, 2, 1, record(linked), attached)
        yield (table(*before), 0, 1, 0, created, answers), final if live < 0 else None


def rejecting():
    # The first three creations feed the next one. Give every call the
    # table it actually sees, including the two fields set between calls.
    def build(token=0, condition=1, old=-1, bad=None, stale=None, body=0):
        initial = [node(BLOCK, first=old, last=old), node(BOOL), node(BOOL)]
        rows, calls, attachments = initial.copy(), [], []

        def push(kind):
            index = len(rows)
            before = rows.copy()
            rows.append(node(kind, token))
            if index == 6:
                # The outgoing link of the result or the branch may change
                # before its own turn to be attached.
                if stale is not None:
                    place, link = stale
                    rows[place] = changed(rows[place], 6, link)
                if bad and bad[0] == 5:
                    rows[5] = changed(rows[5], 6, bad[1])
            calls.append((before, kind, token, pair(word(index), record(rows))))
            return index

        def attach(parent, child):
            before = rows.copy()
            if 0 <= parent < len(rows):
                last = rows[parent][5]
                if last == LOW:
                    rows[parent] = changed(rows[parent], 4, child)
                elif last < len(rows):
                    rows[last] = changed(rows[last], 6, child)
                rows[parent] = changed(rows[parent], 5, child)
            upcoming = {5: 6, 6: 3}.get(child)
            if upcoming is not None:
                rows[upcoming] = changed(rows[upcoming], 6, bad[1] if bad and bad[0] == upcoming else -1)
            attachments.append((before, parent, child, record(rows)))

        branch = push(27)
        rows[branch] = changed(rows[branch], 7, condition)
        rejected = push(BLOCK)
        rows[branch] = changed(rows[branch], 8, rejected)
        value, result = push(BOOL), push(RETURN)
        attach(result, value)
        attach(rejected, result)
        attach(body, branch)
        created, linked = EMPTY, EMPTY
        for line in reversed(calls):
            created = reply(*line, created)
        for line in reversed(attachments):
            linked = reply(*line, linked)
        args = (table(*initial), body & MASK, condition & MASK, token & MASK, created, linked)
        return args, rows

    for token in (0, -1, -(1 << 31), (1 << 31) - 1):
        for condition in (1, -1, -(1 << 31), (1 << 31) - 1):
            for old in (-1, 2):
                yield build(token, condition, old)

    # A cycle or absent row in the previous table must neither mask
    # nor invent an error in the reply that supplies the next call.
    for index in (3, 5, 6):
        for link in (index, 7):
            if index != 5:
                yield build(stale=(index, link))
            yield build(bad=(index, link))[0], None
    for bad in (1 << 31, -(1 << 31) - 1):
        yield build(token=bad)[0], None
        yield build(condition=bad)[0], None
    for bad in (-1, 7):
        yield build(body=bad)[0], None
    for tail in (3, 7):
        yield build(old=tail)[0], None


def changed(row, column, value):
    return (*row[:column], value & LOW, *row[column + 1:])


def arms():
    def build(token=1, bind=2, shared=False, right=-1, *, flags=0, missing=False,
              binding=3, drop=None, following=-1):
        pushed, rows = [], []

        def push(kind, arg, index, **kwargs):
            before = rows.copy()
            if not (missing and kind == 48):
                rows.append(node(kind, arg, **kwargs))
                if kind == 48:
                    rows[-1] = changed(rows[-1], 1, flags)
            if kind == drop:
                rows.clear()
            pushed.append((before, kind, arg, pair(word(index), record(rows))))

        push(32, token, 0)
        push(52, token, 1)
        if rows:
            rows[0] = changed(rows[0], 7, 1)
        push(17, token, 2, following=following)
        before = rows.copy()
        if len(rows) >= 2:
            rows[1] = node(52, token, first=2, last=2)
        if drop == "attachment":
            rows.clear()
        linked = reply(before, 1, 2, record(rows))
        if bind >= 0:
            push(48, bind, binding)
            if shared and len(rows) > 3:
                rows[3] = changed(rows[3], 1, flags | 32)
            if len(rows) > 1:
                rows[1] = changed(rows[1], 7, binding)
        if rows:
            rows[0] = changed(rows[0], 8, right)
        created = EMPTY
        for line in reversed(pushed):
            created = reply(*line, created)
        args = (table(), token & MASK, bind & MASK, wrap(str(shared)), right & MASK, created, linked)
        return args, pair(word(0), record(rows))

    for token in (-1, 0, (1 << 31) - 1):
        for bind in (-(1 << 63), -1, 0, (1 << 31) - 1):
            for shared in (False, True):
                yield build(token, bind, shared, -(1 << 31), flags=9)
    for flags in (0, 32, 63):
        yield build(shared=True, flags=flags)
    # The binding is only dereferenced when the reference flag is set.
    yield build(shared=False, missing=True)
    for kwargs in (
        {"token": 1 << 31}, {"bind": 1 << 31}, {"binding": 1 << 31},
        {"right": -(1 << 31) - 1}, {"right": 1 << 31},
        {"shared": True, "missing": True}, {"drop": 52}, {"drop": 48},
        {"drop": "attachment", "bind": -1}, {"following": 2}, {"following": 3},
    ):
        yield build(**kwargs)[0], None


def examples(book, name):
    cases = {"operation_return": returns, "operation_reject_if": rejecting,
             "operation_variant_arm": arms}[name]
    limit, fuel, size = sys.getrecursionlimit(), book.fuel, book.nodes
    try:
        sys.setrecursionlimit(max(limit, 20000))
        for count, (args, expected) in enumerate(cases(), 1):
            book.fuel, book.nodes = fuel, size
            guard = outcome(book, args, "Requires_3a_entry")
            good = book.quote(atom("Good", atom("Bit", wrap("True"))))
            assert (guard == good) == (expected is not None), (count, guard.pretty())
            if expected is not None:
                book.fuel, book.nodes = fuel, size
                answer = outcome(book, args, "Capture_3a_tree")
                result = expected if name == "operation_variant_arm" else record(expected)
                assert answer == book.quote(atom("Good", result)), (count, answer.brief())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", count, "entries and complete node tables for", name)


def check_source(folder):
    ir, root, original = checked_rows(folder)
    assert original.modules()["Capture.bend"] == (folder / "Capture.bend").read_text()
    nodes = ir["nodes"]
    edits = []

    def call(item):
        assert item["kind"] == 20
        edits.extend((part, "symbol", -1) for part in (item, nodes[item["left"]]))
        arg = item["first"]
        while arg >= 0:
            current = nodes[arg]
            if current["kind"] == 20:
                call(current)
            elif current["kind"] == 15:
                edits.append((current, "type_id", -1))
            else:
                edits.append((current, "symbol", -1))
            arg = current["next"]

    def block(body):
        assert body["kind"] == 11
        at = body["first"]
        while at >= 0:
            step = nodes[at]
            at = step["next"]
            if step["kind"] == 10:
                call(nodes[step["right"]])
            elif step["kind"] == 36:
                member, value = nodes[step["left"]], nodes[step["right"]]
                assert member["kind"] == 21
                index = nodes[member["left"]]
                assert index["kind"] == 22
                source = nodes[value["left"]] if value["kind"] == 45 else value
                edits.extend((item, "symbol", -1) for item in (member, nodes[index["right"]], source))
            elif step["kind"] == 27:
                test = nodes[step["left"]]
                identifier = test if test["kind"] == 17 else nodes[test["left"]]
                edits.append((identifier, "symbol", -1))
                block(nodes[step["right"]])
            elif step["kind"] == 33:
                edits.append((nodes[step["first"]], "symbol", -1))
            else:
                call(step)

    block(nodes[nodes[root]["right"]])
    reject_ir(ir, root, edits, known=dict(original.order))

def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert sorted(receipt["known"]) == ["append_child", "new_node"] and "partial" not in receipt
    assert {"calls", "execution", "total", "satisfiable"} <= receipt["checks"].keys()
    inlined = {"operation_return": set(), "operation_reject_if": {"operation_bool", "operation_return"},
               "operation_variant_arm": {"operation_ident"}}[name]
    assert {rule["function"] for rule in receipt["contracts"]["calls"]} == set(receipt["known"]) | inlined
    check_source(folder)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    changes = {
        "operation_return": [
            ("construct a block", "200042212003", "2000420b2003"),
            ("supply the body as the token", "4221200310a8", "4221200110a8"),
            ("attach the value to the outer block", "2004200210a9", "2001200210a9"),
            ("attach the token as a child", "2004200210a9", "2004200310a9"),
            ("make the return its own parent", "2001200410a9", "2004200410a9"),
            ("attach the value twice", "2001200410a9", "2001200210a9"),
        ],
        "operation_reject_if": [
            ("make a return instead of an if", "2000421b200310", "20004221200310"),
            ("read the body instead of the condition", "2002a72109", "2001a72109"),
            ("place the condition in the right field", "41246a410410fd", "41286a410410fd"),
            ("create another condition instead of a block", "2000420b200310", "2000421b200310"),
            ("use the branch as its own right child", "2005a72109", "2004a72109"),
            ("return true", "41002003108a08", "41012003108a08"),
            ("use the body as the returned value", "20082007200610a9", "20082007200110a9"),
            ("attach the return to the branch", "20082005200710a9", "20082004200710a9"),
            ("attach the inner block to the body", "20002001200410a9", "20002001200510a9"),
        ],
        "operation_variant_arm": [
            ("make a pattern instead of an arm", "4220200110a801", "4234200110a801"),
            ("make a binding instead of a pattern", "4234200110a801", "4230200110a801"),
            ("put the arm in its own left slot", "2008a7210c", "2007a7210c"),
            ("attach to the arm", "200020082000210b", "200020072000210b"),
            ("check the wrong sign", "20024200530d00", "20024200590d00"),
            ("use the variant token for a binding", "4230200210a801", "4230200110a801"),
            ("set the reference flag unconditionally", "200a450d00", "4101450d00"),
            ("set the wrong flag", "290300422084", "290300421084"),
            ("put the arm in the binding slot", "2006a7210b", "2007a7210b"),
            ("use the token as the right child", "2004a7210b", "2001a7210b"),
            ("return the pattern", "200721050c00", "200821050c00"),
        ],
    }[name]
    # The long rejection builder first joins its pieces to the original body.
    goal = "BACKEND.same" if name == "operation_reject_if" else "BACKEND.ran"
    reject_wasm(folder, receipt, changes, goal=goal)
