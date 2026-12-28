"""Check signed query results and their entry conditions, including refusals and faults."""
import sys

from proof_terms import wrap


def seq(xs):
    items = wrap("Nil")
    for x in reversed(xs):
        items = wrap("Con", x, items)
    return items


def cells(*rows):
    return seq([seq(row) for row in rows])


def cases(book, examples):
    limit = sys.getrecursionlimit()
    fuel, nodes = book.fuel, book.nodes
    fault = wrap("Semantics_3a_Fault")
    try:
        sys.setrecursionlimit(max(limit, 20_000))
        for i, (args, entry, answer) in enumerate(examples(), 1):
            required = fault if entry is None else wrap("Semantics_3a_Good", wrap("Semantics_3a_Bit", wrap(str(entry))))
            if answer is None:
                value = fault
            elif answer == "absent":
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Limit", wrap("True"), 0))
            else:
                value = wrap("Semantics_3a_Good", wrap("Semantics_3a_Word", answer % (1 << 64)))
            for name, expected in (("Requires_3a_entry", required), ("Capture_3a_tree", value)):
                book.fuel, book.nodes = fuel, nodes
                env = book.invoke("Capture_3a_inputs", args)
                got = book.quote(book.invoke("Goose_3a_eval", (book.invoke(name, ()), env, wrap("Semantics_3a_Exact"))))
                want = book.quote(expected)
                assert got == want, (i, name, got.pretty(), want.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, examples.__name__, "against the entry condition and the captured result")
