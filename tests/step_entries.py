"""Check entry conditions and exact source outcomes in the exported proof."""
from closed_terms import ClosedBook
from proof_terms import wrap


MINUS_ONE = (1 << 64) - 1
MAX_COUNT = (1 << 63) - 1


def rows(*items):
    result = wrap("Nil")
    for item in reversed(items):
        result = wrap("Con", item, result)
    return result


def cases(name):
    if name == "check_note_literal_use":
        # Stop on the first or the last match, or scan the whole table
        # when only one field at a time agrees. Both fields are i64.
        table = rows(rows(3, 5), rows(MINUS_ONE, MAX_COUNT), rows(3, 7))
        yield (rows(), 0, MINUS_ONE), True, True
        for symbol, ty in ((3, 5), (3, 7), (MINUS_ONE, MAX_COUNT), (3, MAX_COUNT),
                           (MINUS_ONE, 7), (MAX_COUNT, MINUS_ONE)):
            yield (table, symbol, ty), True, True
    elif name == "life_fp_map_clear":
        keys = rows(rows(17), rows(23))
        bad = (1 << 32) - 1
        # A nonpositive count skips the loop. A repeat is a valid second store.
        yield (rows(), rows(), 0, MAX_COUNT), True, True
        yield (rows(), rows(rows(bad)), MINUS_ONE, 7), True, True
        for touched in ((0,), (1,), (1, 0), (0, 0)):
            yield (keys, rows(*(rows(i) for i in touched)), len(touched), 0), True, True
        # Only the used prefix has to name valid keys.
        for invalid in (2, bad, 1 << 31):
            touched = rows(rows(0), rows(invalid))
            yield (keys, touched, 1, MINUS_ONE), True, True
            yield (keys, touched, 2, 1), False, False
        # The predicate itself faults when the prefix exceeds the touched table.
        yield (keys, rows(), 1, 7), None, False
        yield (keys, rows(rows(1)), MAX_COUNT, 7), None, False
    elif name == "cg_abort_helper":
        table = rows(rows(3, 5), rows(3, 7), rows(4, 5))
        yield (rows(), MAX_COUNT, 0, 0), True, True
        yield (rows(), MINUS_ONE, 0, 0), False, True
        # A match at either end or a miss exactly at the signed limit.
        for address, length in ((3, 5), (4, 5), (4, 7)):
            yield (table, MAX_COUNT - 3, address, length), True, True
        # A match can still fit even when the next insertion would not.
        yield (table, MAX_COUNT - 2, 4, 5), False, True
        yield (table, MAX_COUNT - 2, 4, 7), False, False
        yield (table, MAX_COUNT, 3, 7), False, False
    elif name == "opt_watch_dependency":
        head = rows(rows(0))
        watch = rows(rows(3, MINUS_ONE))
        # A new head, a repeated summary and a distinct summary.
        yield (rows(rows(MINUS_ONE)), rows(), 0, 3), True, True
        yield (head, watch, 0, 3), True, True
        yield (head, watch, 0, 4), True, True
        # A missing head row or an out-of-range nonnegative link.
        yield (head, watch, 1, 3), False, False
        yield (head, watch, MINUS_ONE, 3), False, False
        yield (rows(rows(1)), watch, 0, 3), False, False
    elif name == "check_push_type_chain":
        yield (rows(), MINUS_ONE, 0), True, True
        yield (rows(rows(1, MINUS_ONE)), 0, 2), True, True
    else:
        # TypeBinding and CheckInterval have three and five scalar
        # arguments respectively, followed by a flag.
        fields = 3 if name == "check_binding_push" else 5
        table = rows(rows(*([0] * (fields + 1))))
        value = (*range(fields), wrap("True"))
        yield (rows(), 0, MINUS_ONE, 0, *value), True, True
        yield (table, 0, 0, MAX_COUNT - 1, *value), True, True
        yield (table, 0, 0, MAX_COUNT, *value), False, False
        # The new row exists by the time the source writes the link.
        # A self-link can succeed but isn't a link to a previous row.
        yield (table, 0, 1, 1, *value), False, True
        yield (table, 0, 2, 1, *value), False, False


def outcome(book, args, function):
    env = book.invoke("Capture_3a_inputs", args)
    expr = book.invoke(function, ())
    return book.quote(book.invoke("Goose_3a_eval", (expr, env, wrap("Semantics_3a_Exact"))))


def adaptation(book):
    # Columns 0, 9 and 11 hold the type kind, array kind and length storage.
    def array(kind, storage):
        return rows(5, *([0] * 8), kind, 0, storage)

    types = rows(*([rows()] * 13), array(1, 4), array(1, 8), array(3, 4))
    for table, natural, destination, elements, dynamic, answer in (
        (rows(), 13, 14, True, False, False),
        (types, MINUS_ONE, 14, True, False, False),
        (types, 13, 16, True, False, False),
        (types, 13, 13, False, False, False),
        (types, 13, 13, True, False, True),
        (types, 13, 14, False, False, True),
        (types, 13, 15, False, False, True),
        (types, 13, 15, True, True, False),
    ):
        args = table, destination, wrap(str(elements)), natural, wrap(str(dynamic))
        value = outcome(book, args, "Capture_3a_tree")
        assert value.pretty() == f"S.Good{{S.Bit{{{answer}{{}}}}}}", (natural, destination, value)


def check(name, folder):
    book = ClosedBook((folder / "Proof.bendtt").read_text())
    if name == "cg_value_array_adaptation":
        return adaptation(book)
    for args, allowed, answers in cases(name):
        condition = outcome(book, args, "Requires_3a_entry")
        expected = "S.Fault{}" if allowed is None else f"S.Good{{S.Bit{{{allowed}{{}}}}}}"
        assert condition.pretty() == expected, (name, args, condition)
        value = outcome(book, args, "Capture_3a_tree")
        assert value.name == (".Semantics_3a_Good" if answers else ".Semantics_3a_Fault"), (name, args, value)
