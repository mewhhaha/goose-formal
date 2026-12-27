"""Read-only queries that call themselves, with proofs that the tool generates."""
import json
from pathlib import Path
import subprocess
import tempfile

from branch_walks import check_examples
from changes import checked_rows, reject_ir, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from trusted import contracts, kernel

ROOT = Path(__file__).resolve().parents[1]

NONE = "Z.weight(31n)"


def node(kind, left=None, right=None, integer=0, flags=0, first=None, last=None, next=None, third=None, type=None, symbol=None,
         token=0, aux=None):
    """A row with the columns that these queries read."""
    links = (NONE if i is None else f"{i}n" for i in (first, last, next, left, right, third, type, symbol))
    flags = flags if isinstance(flags, str) else f"{flags}n"
    return f"[{integer}n,{flags},{kind}n,{token}n,{','.join(links)}{f',0n,{aux}n' if aux is not None else ''}]"


def rows(*items):
    return "[" + ",".join(items) + "]"


FUNCTION, BLOCK, INTEGER, NULL, NAME, UNARY, CALL, MEMBER, INDEX, ARRAY, FILL, IF = 3, 11, 12, 16, 17, 18, 20, 21, 22, 24, 25, 27
MATCH, ARM, RETURN, CONTINUE, ASSIGN, EMPTY, DEFER, YIELD = 31, 32, 33, 35, 36, 47, 59, 62
REFERENCE, TAIL, DEFAULT = 49, 64, "Z.weight(24n)"
# A reference, an optional one and a slice.
TYPES = "[[7n,0n,0n,0n,0n,0n],[7n,0n,0n,0n,0n,2n],[6n,0n,0n,0n,0n,0n]]"
FAULT = "S.Fault{}"
PATHS = rows(node(NAME), node(MEMBER, 0), node(UNARY, 1, integer=23), node(UNARY, 1), node(MEMBER), node(MEMBER, 9), node(9))
CYCLE = rows(node(MEMBER, 1), node(MEMBER, 0))
CASES = {
    "cc_loop_path": [
        *((f"{PATHS},{i}n", True, answer) for i, answer in enumerate((True, True, True, False, False))),
        (f"{PATHS},5n", False, "S.Fault{}"), (f"{PATHS},6n", True, False), (f"{PATHS},7n", False, "S.Fault{}"),
        (f"{CYCLE},0n", False, "S.Fault{}"),
        # The link of a plain unary operator is not followed.
        (rows(node(UNARY, 0)) + ",0n", True, False),
    ],
    "cg_replayable": [
        *((f"{PATHS},{i}n", True, answer) for i, answer in enumerate((True, True, True, True, True))),
        (f"{PATHS},5n", False, "S.Fault{}"), (f"{PATHS},6n", True, False), (f"{CYCLE},1n", False, "S.Fault{}"),
        (rows(node(NAME), node(9), node(INDEX, 0, 0), node(INDEX, 0, 1)) + ",2n", True, True),
        (rows(node(NAME), node(9), node(INDEX, 0, 0), node(INDEX, 0, 1)) + ",3n", True, False),
        # The condition asks for both links, although the first one decides.
        (rows(node(9), node(INDEX, 0, 5)) + ",1n", False, False),
    ],
}


def loops(nodes, answers, types=False):
    """The answer for each listed row, or a pair with the value of the condition."""
    extra = f",{TYPES}" if types else ""
    return [(f"{rows(*nodes)}{extra},{i}n", *(a if isinstance(a, tuple) else (True, a))) for i, a in answers.items()]


def symbol(flags, index):
    return f"[0n,0n,0n,0n,0n,{flags}n,0n,0n,0n,{index}n]"


def record(kind, element=None, declaration=None, flags=0, linear=0):
    """A type with the columns that type_holds_linear reads."""
    element, declaration = ("Z.weight(63n)" if i is None else f"{i}n" for i in (element, declaration))
    return f"[{kind}n,{element},0n,{declaration},0n,{flags}n,{','.join(['0n'] * 13)},{linear}n]"


FLOW = rows(
    node(NAME), node(RETURN), node(BLOCK, last=1), node(BLOCK, last=1, flags="Z.weight(25n)"), node(IF, right=1, third=2),
    node(IF, right=1, third=0), node(CALL, symbol=1), node(CALL, symbol=0), node(CALL), node(BLOCK, last=99),
    node(FUNCTION, flags="Z.weight(36n)"), node(NAME, flags="Z.weight(36n)"), node(IF, right=0, third=99))
CALLED = rows(symbol(0, 4), symbol(64, 5))
KINDS = rows(record(7), record(8, linear=1), record(5, element=1), record(7, flags=8), record(8, declaration=1),
             record(8, declaration=0), record(5), record(5, element=99), record(5, element=8), record(8, declaration=99))
DECLARED = rows(node(NAME), node(NAME, type=1))
# These have no loop. The first one reads locals from its row, and the
# second one starts from any number and tests it against the rows itself.
CASES |= {
    "opt_diverges": [(f"{FLOW},{CALLED},{i}n", allowed, answer) for i, allowed, answer in [
        (0, True, False), (1, True, True), (2, True, True), (3, True, False), (4, True, True), (5, True, False),
        (6, True, True), (7, True, False), (8, True, False), (9, False, FAULT), (10, True, False), (11, True, True),
        (12, False, False)]],
    "type_holds_linear": [(f"{DECLARED},{KINDS},{i}n", allowed, answer) for i, allowed, answer in [
        (0, True, False), (1, True, True), (2, True, True), (3, True, True), (4, True, True), (5, True, False),
        (6, True, False), (7, False, False), (8, False, FAULT), (9, True, False), (10, False, False)]],
}


def shape(kind, element=None, count=0, declaration=None, flags=0, array=0, storage=0, length=None, pool=None, index=None):
    """A type with the columns that the comparisons of two types read."""
    element, declaration, length, pool, index = (
        "Z.weight(63n)" if i is None else f"{i}n" for i in (element, declaration, length, pool, index))
    return (f"[{kind}n,{element},{count}n,{declaration},0n,{flags}n,0n,0n,0n,{array}n,{storage}n,{length},0n,{pool},{index}]")


def variable(owner, type=2, flags=0):
    """A symbol with the columns that cg_private_place reads."""
    return f"[0n,{'Z.weight(63n)' if type is None else f'{type}n'},0n,0n,0n,{flags}n,0n,{owner}n]"


EQUAL = rows(
    shape(3, count=32), shape(3, count=32), shape(3, count=64), shape(3, count=32, flags=1), shape(7, 0), shape(7, 1), shape(7, 2),
    shape(5, 0, count=4, array=1), shape(5, 1, count=4, array=1), shape(5, 1, count=5, array=1), shape(8, declaration=1),
    shape(8, declaration=1), shape(8, declaration=2), shape(7, 13), shape(6, 99), shape(6, 0), shape(7, 0, flags=2), shape(2), shape(2))
SAME = rows(
    shape(9, declaration=1), shape(9, declaration=2), shape(9, declaration=1), shape(8, declaration=5, pool=0),
    shape(8, declaration=5), shape(8, declaration=5), shape(8, declaration=6), shape(3, count=32), shape(3, count=32),
    shape(3, count=64), shape(3, count=16, storage=1), shape(5, 7), shape(5, 9), shape(5, 8), shape(5, 7, array=1),
    shape(8, declaration=5, pool=99), shape(8, declaration=5, pool=6), shape(5, 99))
PRIVATE = rows(
    node(NAME, symbol=0), node(NAME, symbol=1), node(NAME, symbol=2), node(NAME, symbol=3), node(NAME, symbol=4), node(NAME),
    node(MEMBER, 0), node(INDEX, 6), node(MEMBER, 0, type=0), node(MEMBER, 1), node(NAME, symbol=9), node(MEMBER, 99),
    node(CALL), node(NAME, symbol=0, type=9), node(NAME, symbol=5))
VARIABLES = rows(variable(3), variable(4), variable(3, flags=2), variable(3, type=0), variable(3, type=None), variable(3, flags=128))
# These pass more than one number. Two of them compare two rows, with a
# depth that ends the comparison after 64 levels.
CASES |= {
    "model_top_const_eq": [(f"{EQUAL},{a},{b}n,{depth}n", allowed, answer) for a, b, depth, allowed, answer in [
        ("0n", 1, 0, True, True), ("0n", 2, 0, True, False), ("0n", 3, 0, True, False), ("4n", 5, 0, True, True),
        ("4n", 6, 0, True, False), ("7n", 8, 0, True, True), ("7n", 9, 0, True, False), ("10n", 11, 0, True, True),
        ("10n", 12, 0, True, False), ("4n", 16, 0, True, False), ("17n", 18, 0, True, True), ("4n", 5, 63, True, True),
        ("4n", 5, 64, True, False), ("0n", 1, 65, True, False), ("Z.weight(63n)", 1, 0, True, False),
        ("13n", 13, 0, False, True), ("13n", 4, 0, False, False), ("14n", 15, 0, False, FAULT), ("0n", 99, 0, False, FAULT)]],
    "model_may_same_type": [(f"{SAME},{a}n,{b}n,{depth}n", allowed, answer) for a, b, depth, allowed, answer in [
        (0, 2, 0, True, True), (0, 1, 0, True, False), (0, 3, 0, True, True), (0, 4, 0, True, False), (3, 4, 0, True, False),
        (4, 5, 0, True, True), (4, 6, 0, True, False), (7, 8, 0, True, True), (7, 9, 0, True, False), (7, 10, 0, True, True),
        (7, 4, 0, True, False), (11, 13, 0, True, True), (11, 12, 0, True, False), (11, 14, 0, True, False),
        (11, 13, 64, True, False), (16, 4, 0, True, True), (15, 4, 0, False, FAULT), (11, 17, 0, False, FAULT)]],
    "cg_private_place": [(f"{PRIVATE},{TYPES},{VARIABLES},3n,{i}n", allowed, answer) for i, allowed, answer in [
        (0, True, True), (1, True, False), (2, True, False), (3, True, False), (4, True, True), (5, True, False),
        (6, True, True), (7, True, True), (8, True, False), (9, True, False), (10, True, False), (11, False, FAULT),
        (12, True, False), (13, True, True), (14, True, False)]] + [(f"{CYCLE},{TYPES},{VARIABLES},3n,0n", False, FAULT)],
}


# In each of these a child comes before its next one, and a row 99 does
# not exist. A condition asks for all links that a visit could follow.
CASES |= {
    "check_empty_tree": loops([
        node(ARRAY), node(ARRAY, first=0), node(ARRAY, flags=DEFAULT, type=2), node(ARRAY, flags=DEFAULT, type=0),
        node(MATCH, first=5), node(ARM, right=0, next=6), node(ARM, right=3),
        node(MATCH, first=8), node(ARM, right=0, next=9), node(ARM, right=1),
        node(BLOCK, flags=TAIL, last=0), node(IF, right=0, third=3), node(IF, right=0), node(MATCH),
    ], {0: True, 1: False, 2: False, 3: True, 4: True, 7: False, 10: True, 11: True, 12: False, 13: False}, types=True)
    + loops([
        node(MATCH, first=99), node(ARRAY, first=0), node(MATCH, first=3), node(ARM, right=1, next=99),
        node(ARRAY, flags=DEFAULT, type=9), node(MATCH, first=6), node(ARM, right=5),
    ], {0: (False, FAULT), 2: (False, False), 4: (False, FAULT), 5: (False, FAULT)}, types=True),
    "check_branch_array_literal": loops([
        node(ARRAY), node(FILL), node(ARRAY, flags=DEFAULT, type=2), node(NAME),
        node(MATCH, first=5), node(ARM, right=3, next=6), node(ARM, right=0), node(MATCH, first=8), node(ARM, right=3),
        node(IF, right=3, third=1), node(BLOCK, flags=TAIL, last=1), node(MATCH, first=12), node(ARM, right=0, next=99),
        node(MATCH, first=99),
    ], {0: True, 1: True, 2: False, 3: False, 4: True, 7: False, 9: True, 10: True,
        11: (False, True), 13: (False, FAULT)}, types=True),
    "check_proven_nonnull": loops([
        node(NAME, type=0), node(NAME, type=1), node(NULL, type=0), node(UNARY, 1, integer=REFERENCE),
        node(UNARY, 5, integer=REFERENCE), node(NAME, type=2), node(MATCH, first=7), node(ARM, right=0, next=8),
        node(ARM, right=4), node(MATCH), node(MATCH, first=11), node(ARM, right=1), node(IF, right=0, third=4),
        node(UNARY, 14, integer=REFERENCE), node(NAME, type=9), node(MATCH, first=99),
    ], {0: True, 1: False, 2: False, 3: False, 4: True, 5: False, 6: True, 9: False, 10: False, 12: True,
        13: (False, FAULT), 15: (False, FAULT)}, types=True),
    "cg_index_effects": loops([
        node(NAME), node(CALL), node(ARRAY, first=3), node(NAME, next=4), node(NAME, 1),
        node(INDEX, 0, 0, third=6), node(INTEGER), node(ARRAY, first=8), node(NAME, next=0),
        node(CALL, 99), node(ARRAY, first=99),
    ], {0: False, 1: True, 2: True, 3: False, 5: False, 7: False, 9: (False, True), 10: (False, FAULT)}),
    "cc_has_yield": loops([
        node(NAME), node(YIELD), node(BLOCK, first=3), node(NAME, next=4), node(UNARY, 1), node(CALL, third=1),
        node(ARRAY, third=1), node(FUNCTION, first=1), node(BLOCK, first=99), node(BLOCK, first=10), node(NAME, next=0),
    ], {0: False, 1: True, 2: True, 3: False, 5: False, 6: True, 7: False, 8: (False, FAULT), 9: False}),
    "opt_has_defer": loops([
        node(NAME), node(DEFER), node(BLOCK, first=3), node(EMPTY, next=4), node(IF, third=1), node(CONTINUE, 1),
        node(FUNCTION, right=1), node(IF, 0, 0, third=0), node(BLOCK, first=99), node(BLOCK, 1), node(BLOCK, right=1),
    ], {0: False, 1: True, 2: True, 3: False, 5: False, 6: False, 7: False, 8: (False, FAULT), 9: True, 10: True}),
}
# These pass a depth, answer true after 24 levels and loop over children.
MENTIONED = rows(symbol(0, 0), symbol(2, 0))
BUILTINS = rows(symbol(64, 0), symbol(64, 39), symbol(64, 1), symbol(0, 3))
MENTIONS = rows(
    node(INTEGER), node(NAME, symbol=0), node(NAME, symbol=1), node(NAME, symbol=9), node(BLOCK, first=5),
    node(BLOCK, 0, next=6), node(BLOCK, 1), node(BLOCK, first=8), node(BLOCK, next=2), node(BLOCK, third=2),
    node(BLOCK, first=99), node(BLOCK, 2, first=99), node(NAME))
HOLDS = rows(
    node(NAME), node(CALL, symbol=0), node(CALL, symbol=2), node(CALL, symbol=3), node(CALL), node(CALL, symbol=9),
    node(CALL, first=7, symbol=1), node(NAME, next=8), node(MEMBER, 0), node(CALL, first=10, symbol=0), node(NAME, next=2),
    node(BLOCK, first=12), node(NAME, next=13), node(BLOCK, first=14), node(ASSIGN), node(BLOCK, 0, 7, 0, first=7),
    node(CALL, first=99, symbol=0), node(BLOCK, first=99))
CASES |= {
    "cg_heap_expr_mentions_global": [(f"{MENTIONS},{MENTIONED},{i},{depth}n", allowed, answer) for i, depth, allowed, answer in [
        ("0n", 0, True, False), ("1n", 0, True, False), ("2n", 0, True, True), ("3n", 0, True, False), ("4n", 0, True, False),
        ("7n", 0, True, True), ("9n", 0, True, True), ("12n", 0, True, False), ("0n", 24, True, False), ("0n", 25, True, True),
        ("4n", 22, True, False), ("4n", 23, True, True), ("Z.weight(63n)", 0, True, True), ("10n", 0, False, FAULT),
        ("11n", 0, False, True), ("99n", 0, False, FAULT)]],
    "cg_heap_expr_has_call_or_mut": [(f"{HOLDS},{BUILTINS},{i},{depth}n", allowed, answer) for i, depth, allowed, answer in [
        ("0n", 0, True, False), ("1n", 0, True, False), ("2n", 0, True, True), ("3n", 0, True, True), ("4n", 0, True, True),
        ("6n", 0, True, False), ("9n", 0, True, True), ("11n", 0, True, True), ("14n", 0, True, True), ("15n", 0, True, False),
        ("0n", 24, True, False), ("0n", 25, True, True), ("6n", 22, True, False), ("6n", 23, True, True),
        ("Z.weight(63n)", 0, True, True), ("5n", 0, False, FAULT), ("16n", 0, False, FAULT), ("17n", 0, False, FAULT)]],
}


def described(kind, element=None, count=1, declaration=None, first=None, array=0, storage=0, size=8, length=None, tail=None,
              flags=0, index=0):
    """A type with the columns that the queries over its fields read."""
    element, declaration, first, size, length, tail, index = (
        "Z.weight(63n)" if i is None else f"{i}n" for i in (element, declaration, first, size, length, tail, index))
    return (f"[{kind}n,{element},{count}n,{declaration},{first},{flags}n,0n,{size},0n,{array}n,{storage}n,{length},0n,0n,{index},0n,{tail}]")


PAD, KEPT = "Z.weight(19n)", "Z.weight(43n)"
# The fields come first, each list before its declaration. Row 9 of the
# types has a field without a row, and the last one is a growing array of
# itself, which these queries do not follow.
FIELDS = rows(
    node(10, type=1, next=1), node(10, flags=PAD, next=2), node(10, type=2), node(5, first=0),
    node(10, type=1, next=5), node(10, type=1, right=0), node(5, first=4), node(5, first=4, flags=KEPT),
    node(10, type=99), node(5, first=8), node(10, type=0), node(5, first=10), node(10, type=4), node(5, first=12))
FIELD_TYPES = rows(
    described(7, length=0), described(3), described(2), described(8, declaration=3, first=0), described(8, declaration=6, first=4),
    described(5, element=3), described(5, element=4), described(5, element=4, array=3), described(8, declaration=7, first=4),
    described(8, declaration=9, first=8), described(8, declaration=11, first=10), described(9, declaration=13, first=12),
    described(8), described(3, storage=1), described(6), described(5, element=99), described(5), described(3, size=None),
    described(5, element=18, array=3))
# A struct that is its own field, one whose list of fields never ends and
# one with a declaration that is not there.
BROKEN = [(f"{fields},{rows(described(8, declaration=declaration, first=0), described(7))},0n", False, FAULT) for fields, declaration in (
    (rows(node(10, type=0), node(5, first=0)), 1), (rows(node(10, type=1, next=0), node(5, first=0)), 1), (rows(node(10, type=1)), 99))]


def typed(answers, depths=None):
    """The answer for each listed type, or a pair with the value of the condition."""
    return [(f"{FIELDS},{FIELD_TYPES},{i}n" + (f",{depths}n" if depths is not None else ""),
             *(a if isinstance(a, tuple) else (True, a))) for i, a in answers.items()]


# These follow the fields of a type to other types.
# The two possible field lists of a struct need not agree. One leads
# to a reference, the other to a plain integer.
BYTE_FIELDS = rows(node(10, type=0), node(10, type=1), node(5, first=0), node(5, first=1), node(10, type=99, flags=PAD))
BYTE_TYPES = rows(described(7), described(3), described(8, first=0, declaration=3), described(8, first=1, declaration=2),
                  described(8, first=0), described(13, first=0, declaration=3), described(8, first=4))
ZERO_TYPES = rows(described(7), described(7, flags=2), described(3, index=None), described(3, index=0),
                  described(8, first=0, declaration=3), described(9, first=1, declaration=2), described(13, first=0, declaration=3),
                  described(8, first=99), described(13, first=4), described(5, element=99, array=3), described(5, element=0))
CASES |= {
    "model_zero_is_value": [
        (f"{BYTE_FIELDS},{ZERO_TYPES},{i}n,0n", True, answer)
        for i, answer in enumerate((False, True, True, False, True, False, False, True, True, True, False))
    ] + [
        (f"{BYTE_FIELDS},{ZERO_TYPES},10n,63n", True, False),
        (f"{BYTE_FIELDS},{ZERO_TYPES},10n,64n", True, True),
        (f"{BYTE_FIELDS},{ZERO_TYPES},0n,64n", True, False),
        (f"{BYTE_FIELDS},{ZERO_TYPES},0n,65n", True, True),
        (f"{BYTE_FIELDS},{ZERO_TYPES},0n,Z.mask(64n)", True, False),
        (f"{BYTE_FIELDS},{ZERO_TYPES},99n,65n", False, True),
        (f"{BYTE_FIELDS},{ZERO_TYPES},99n,64n", False, FAULT),
        (f"{rows(node(10, type=1, next=0))},{rows(described(13, first=0), described(2))},0n,0n", False, FAULT),
        (f"{BROKEN[0][0]},0n", False, FAULT), (f"{BROKEN[2][0]},0n", False, FAULT),
    ],
    "cg_from_bytes_needs_check": typed({
        0: True, 1: False, 2: True, 3: True, 4: False, 5: True, 6: False, 9: (False, False), 11: True,
        12: False, 14: False, 15: (False, False), 16: False, 18: (False, FAULT), 99: (False, False)})
    + [(f"{BYTE_FIELDS},{BYTE_TYPES},{i}n", True, answer) for i, answer in enumerate((True, False, False, True, True, True, False))]
    + [BROKEN[0], (BROKEN[1][0], False, True), BROKEN[2]],
    "cg_snapshot_field": typed({
        0: False, 1: True, 2: True, 3: True, 4: True, 5: True, 7: False, 8: False, 9: (False, FAULT), 11: False, 13: False,
        14: True, 15: (False, FAULT), 16: False, 17: False, 18: False, 99: (False, FAULT)}) + BROKEN,
    "cg_heap_type_has_ref_or_slice": typed({
        0: True, 1: False, 3: False, 4: False, 6: False, 9: (False, False), 11: False, 12: False, 14: True,
        15: (False, False), 16: False, 99: (False, False)}, 0) + typed({1: True, 14: True}, 12) + typed({3: True, 1: False}, 11),
    "life_has_generics": typed({
        0: True, 1: False, 3: False, 4: False, 5: False, 7: False, 9: (False, FAULT), 10: True, 11: False,
        12: False, 14: True, 15: (False, FAULT), 16: True, 18: False, 99: (False, FAULT)}, 0)
    + typed({0: True, 10: False, 14: True, 18: False}, 16) + typed({0: False, 9: False, 14: False}, 17)
    + [(f"[],{rows(described(kind))},0n,16n", True, True) for kind in (0, 11, 12)]
    + [
        # The negative index guard takes precedence over the cutoff.
        ("[],[],Z.mask(64n),17n", True, True),
        (f"[],{rows(described(3))},0n,Z.mask(64n)", False, False),
        (f"[],{rows(described(7, element=0))},0n,0n", True, False),
        # A declaration wins for a struct or enum. Only a tuple reads first directly.
        (f"{BYTE_FIELDS},{BYTE_TYPES},2n,0n", True, False),
        (f"{BYTE_FIELDS},{BYTE_TYPES},3n,0n", True, True),
        (f"{BYTE_FIELDS},{BYTE_TYPES},4n,0n", True, False),
        (f"{BYTE_FIELDS},{BYTE_TYPES},5n,0n", True, True),
        (f"{rows(node(10, type=1, flags=PAD))},{rows(described(13, first=0), described(11))},0n,0n", True, False),
        # A sibling cycle is not a recursive call and has no depth cutoff.
        (f"{rows(node(10, type=1, next=0))},{rows(described(13, first=0), described(3))},0n,0n", False, FAULT),
    ],
    "cg_heap_type_can_grow": typed({
        0: False, 1: False, 3: False, 4: False, 5: False, 7: True, 9: (False, False),
        11: False, 12: False, 14: False, 15: (False, False), 16: False, 18: True, 99: (False, False)}, 0)
    + typed({1: True, 9: True, 14: True}, 12) + typed({1: False, 3: True, 14: False}, 11)
    + [
        # A reference or slice can visit the same row until depth 12.
        (f"[],{rows(described(kind, element=0))},0n,0n", True, True) for kind in (6, 7)
    ] + [
        # The depth limit cannot pay for another turn of a sibling loop.
        (f"{rows(node(10, type=1, next=0))},{rows(described(8, first=0), described(3))},0n,0n", False, FAULT),
        (f"{rows(node(10, type=1, next=0))},{rows(described(8, first=0), described(3))},0n,12n", True, True),
        (f"{rows(node(10, type=1, flags=PAD))},{rows(described(8, first=0), described(10))},0n,0n", True, False),
        (f"[],{rows(described(8, first=99))},0n,11n", False, FAULT),
        (f"[],{rows(described(8, first=99))},0n,12n", True, True),
        (f"[],{rows(described(3))},0n,Z.mask(64n)", False, False),
    ],
    "cg_may_contain_owner": typed({0: False, 11: False, 12: False, 13: False, 14: True, 15: (False, True), 16: True}, 0)
    + typed({13: False}, 8) + typed({13: True}, 9),
    "cg_field_defaults": typed({
        0: False, 3: False, 4: True, 5: False, 6: True, 7: False, 8: True, 9: (False, FAULT), 11: True,
        12: False, 15: (False, FAULT), 16: (False, FAULT), 18: False, 99: (False, FAULT)}) + BROKEN[:2],
    "type_has_field_defaults": typed({
        0: False, 3: False, 4: True, 5: False, 6: True, 7: False, 8: True, 9: (False, FAULT), 11: True, 12: False,
        15: (False, FAULT), 18: False, 99: (False, FAULT)}) + BROKEN,
}
# Each call of these keeps its row in a stack frame.
WHILE, CONST_IF, RANGE, MINUS = 28, 60, 46, 22
TAILS = [
    node(NAME), node(NAME), node(BLOCK, last=0, flags=TAIL), node(BLOCK, last=0), node(IF, right=0, third=1),
    node(MATCH, first=6), node(ARM, right=1, next=7), node(ARM, right=0), node(MATCH, first=9), node(NAME, right=0),
    node(MATCH, first=11), node(ARM, right=1, next=99), node(MATCH, first=99), node(BLOCK, last=5, flags=TAIL)]
SIGNS = rows(node(10, type=0, next=1), node(10, type=1), node(10, flags=PAD, type=1, next=3), node(10, type=0), node(10, type=99))
SIGNED = rows(
    described(3), described(3, flags=1), described(5, element=1), described(8, first=0), described(8, first=2), described(8, first=4),
    described(5), described(7, element=1), described(5, element=3))
CASES |= {
    "check_pattern_literal": loops([
        node(INTEGER), node(NAME), node(UNARY, 0, integer=MINUS), node(UNARY, 1, integer=MINUS), node(UNARY, 0, integer=23),
        node(RANGE, 0, 2), node(RANGE, 1, 0), node(RANGE, 0, 99), node(UNARY, 99, integer=MINUS), node(UNARY, 99), node(RANGE),
        node(RANGE, 5, 5),
    ], {0: True, 1: False, 2: True, 3: False, 4: False, 5: True, 6: False, 7: (False, FAULT), 8: (False, FAULT),
        9: (False, False), 10: (False, FAULT), 11: True, 99: (False, FAULT)}),
    "check_tail_contains": [(f"{rows(*TAILS)},{i},{target}n", allowed, answer) for i, target, allowed, answer in [
        ("2n", 0, True, True), ("2n", 1, True, False), ("3n", 0, True, False), ("3n", 3, True, True), ("4n", 1, True, True),
        ("4n", 0, True, True), ("4n", 2, True, False), ("5n", 0, True, True), ("5n", 2, True, False), ("8n", 0, True, False),
        ("10n", 1, False, True), ("10n", 0, False, FAULT), ("12n", 0, False, FAULT), ("13n", 0, True, True),
        ("Z.weight(63n)", 0, True, False)]],
    "check_obvious_void_body": loops([
        node(NAME), node(EMPTY), node(BLOCK, last=1, flags=TAIL), node(BLOCK, last=0), node(BLOCK, last=0, flags=TAIL),
        node(BLOCK, flags=TAIL), node(IF, right=1), node(IF, right=1, third=0), node(IF, right=0), node(MATCH, first=10),
        node(ARM, right=1, next=11), node(ARM, right=2), node(MATCH, first=13), node(ARM, right=0, next=10), node(MATCH),
        node(RETURN), node(RETURN, first=0), node(MATCH, first=99),
    ], {0: False, 1: True, 2: True, 3: True, 4: False, 5: True, 6: True, 7: False, 8: False, 9: True, 12: False, 14: True,
        15: True, 16: False, 17: (False, FAULT)}),
    "check_valueless_tail": loops([
        node(NAME), node(WHILE), node(IF, right=0), node(IF, right=0, third=0), node(IF, right=1, third=0), node(BLOCK),
        node(BLOCK, last=0, flags=TAIL), node(MATCH, first=8), node(ARM, right=0, next=9), node(ARM, right=1),
        node(MATCH, first=11), node(CONST_IF, right=1), node(MATCH, first=13), node(NAME, right=1), node(CONST_IF, right=0, third=1),
        node(CONST_IF, right=0), node(MATCH, first=99),
    ], {0: False, 1: True, 2: True, 3: False, 4: True, 5: True, 6: False, 7: True, 10: True, 12: False, 14: True, 15: False,
        16: (False, FAULT)}),
    "operation_unsigned_leaf": [(f"{SIGNS},{SIGNED},{i}n", *(a if isinstance(a, tuple) else (True, a))) for i, a in {
        0: False, 1: True, 2: True, 3: True, 4: False, 5: (False, FAULT), 6: (False, FAULT), 7: False, 8: True,
        99: (False, FAULT)}.items()],
}


def number(n):
    return f"S.Good{{S.Word{{{n}n}}}}"


# These answer a number: a column of a row, the row itself or -1.
MINUS_ONE = "S.Good{S.Limit{True{}, 0n}}"
EMBED = rows(
    node(14, token=79, left=99), node(45, 0), node(UNARY, 1, integer=23), node(10, right=2),
    node(NAME, symbol=0), node(NAME, symbol=1), node(NAME, symbol=2), node(NAME, symbol=3),
    node(NAME, symbol=99), node(UNARY, 99, integer=22), node(45, 99), node(NAME, symbol=4), node(45, 12))
# Symbol.node at column 2 and Symbol.flags at column 5.
EMBED_SYMBOLS = rows(*(f"[0n,0n,{i}n,0n,0n,{flags}n]" for i, flags in [(3, 2), (3, 10), (3, 0), (0, 2), (99, 2)]))
ENDS = [node(INTEGER, token=5), node(NAME, integer=40, token=6, aux=2), node(NAME, integer=41, token=7, aux=1), node(RANGE, 0, 1, token=8),
        node(RANGE, 1, 3), node(UNARY, 0, token=9), node(RANGE, 5, 5), node(RANGE, 99, 0), node(RANGE), node(UNARY, 99, token=11)]
TAIL_NODES = rows(*(node(10, type=i) for i in (1, 4, 99, None, 0, 11)))
RESIZABLE = rows(
    described(8, tail=0), described(5, array=3), described(5, array=4), described(5), described(8), described(8, tail=1),
    described(8, tail=2), described(8, tail=3), described(8, tail=99), described(8, tail=4), described(3), described(8, tail=5))
CASES |= {
    "source_embed_literal": [(f"{EMBED},{EMBED_SYMBOLS},{i}n,{depth}n", allowed, answer) for i, depth, allowed, answer in [
        (0, 128, True, number(79)), (0, 129, True, MINUS_ONE), (1, 128, True, MINUS_ONE),
        (2, 126, True, number(79)), (4, 125, True, number(79)), (4, 126, True, MINUS_ONE),
        (5, 0, True, MINUS_ONE), (6, 0, True, MINUS_ONE), (7, 0, True, MINUS_ONE), (8, 0, False, FAULT),
        (9, 0, True, MINUS_ONE), (10, 0, False, FAULT), (11, 0, False, FAULT), (12, 128, False, MINUS_ONE)]]
    + [(f"{EMBED},{EMBED_SYMBOLS},0n,Z.weight(63n)", False, number(79))],
    "check_pattern_first": loops(ENDS, {
        **{i: number(n) for i, n in enumerate((5, 40, 7, 5, 40, 9, 9))}, 7: (False, FAULT), 8: (False, FAULT), 9: number(11), 99: (False, FAULT)})
    + [(f"{rows(*ENDS)},Z.weight(63n)", False, FAULT)],
    "check_pattern_last": loops(ENDS, {
        **{i: number(n) for i, n in enumerate((5, 6, 7, 6, 6, 5, 5, 5))}, 8: (False, FAULT), 9: (False, FAULT), 99: (False, FAULT)}),
    "model_resizable_array_in": [(f"{TAIL_NODES},{RESIZABLE},{i},{depth}", allowed, answer) for i, depth, allowed, answer in [
        ("0n", "0n", True, number(1)), ("1n", "0n", True, number(1)), ("2n", "0n", True, number(2)), ("3n", "0n", True, MINUS_ONE),
        ("4n", "0n", True, MINUS_ONE), ("5n", "0n", True, MINUS_ONE), ("6n", "0n", False, FAULT), ("7n", "0n", True, MINUS_ONE),
        ("8n", "0n", False, FAULT), ("9n", "0n", True, number(1)), ("10n", "0n", True, MINUS_ONE), ("11n", "0n", False, MINUS_ONE),
        ("Z.weight(63n)", "0n", True, MINUS_ONE), ("0n", "63n", True, number(1)), ("0n", "64n", True, MINUS_ONE),
        ("1n", "64n", True, number(1)), ("1n", "65n", True, MINUS_ONE), ("0n", "Z.weight(63n)", False, number(1))]],
}
CHANGES = {
    "model_zero_is_value": [
        ("depth cutoff", "42c00057", "42c10057"),
        ("optional reference", "420283420052", "420483420052"),
        ("index type", "41f0006a4108", "41e8006a4108"),
        ("tuple cursor", "420d520d00", "4208520d00"),
        ("padding flag", "4280802083", "4280801083"),
    ],
    "cg_from_bytes_needs_check": [
        ("declaration guard", "4208520d00", "420d520d00"),
        ("first field of declaration", "41c00010fd1741186a", "41c00010fd1741206a"),
        ("default field", "1741206a4108", "1741186a4108"),
        ("padding flag", "4280802083", "4280801083"),
    ],
    "source_embed_literal": [
        ("partial symbol copy", "41f000fc0a", "41e800fc0a"),
        ("declaration beyond frame", "41b0016a210a", "41b8016a210a"),
        ("stale right field", "200a41c00010fd1741286a", "200641c00010fd1741286a"),
        ("global flag", "420283420051", "420483420051"),
        ("depth cutoff", "42800157", "42810157"),
    ],
    "model_top_const_eq": [("array kind", "420552", "420c52"), ("reference kind", "420752", "420c52"), ("flag kind", "420251", "420351")],
    "model_may_same_type": [
        ("array kind", "420552", "420c52"), ("record kind", "420852", "420c52"), ("next depth", "42017c", "42027c"),
    ],
    "cg_private_place": [("member kind", "421551", "421451"), ("name kind", "421152", "421052"), ("symbol flags", "42820183", "42800183")],
    "opt_diverges": [
        ("right branch", "1741286a4104", "1741246a4104"), ("builtin", "420451", "420651"), ("break kind", "422251", "422451"),
    ],
    "type_holds_linear": [
        ("record kind", "420852", "420952"), ("array kind", "420552", "420652"),
        ("answer for a linear record", "410121020c03", "410021020c03"),
    ],
    "cc_loop_path": [
        ("followed column", "1741246a", "1741286a"), ("operator", "4217520d01", "4218520d01"),
        ("answer at a name", "410121020c010b0240", "410021020c010b0240"),
    ],
    "cg_replayable": [
        ("second child", "1741286a", "1741246a"), ("integer kind", "420c520d01", "420d520d01"),
        ("answer below zero", "0d00410121020c010b2000", "0d00410021020c010b2000"),
    ],
    "check_empty_tree": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410021020c04", "410121020c04"),
        ("match kind", "421f52", "422052"),
    ],
    "check_branch_array_literal": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c04", "410021020c04"),
        ("fill kind", "421952", "421a52"),
    ],
    "check_proven_nonnull": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410021020c04", "410121020c04"),
        ("reference operator", "423152", "423252"),
    ],
    "cg_index_effects": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c03", "410021020c03"),
        ("last effect kind", "420a52", "420952"),
    ],
    "cc_has_yield": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c03", "410021020c03"),
        ("call kind", "421451", "421551"),
    ],
    "opt_has_defer": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("answer below the loop", "410121020c03", "410021020c03"),
        ("defer kind", "423b52", "423c52"),
    ],
    "cg_heap_expr_mentions_global": [
        ("next child", "1741206a4104", "1741246a4104"),
        ("limit of the depth", "421857", "421957"),
        ("next depth", "2005ac200242017c", "2005ac200242027c"),
    ],
    "cg_heap_expr_has_call_or_mut": [
        ("next argument", "1741206a410410fd17410410fd1728020021070c", "1741246a410410fd17410410fd1728020021070c"),
        ("limit of the depth", "421857", "421957"),
        ("last builtin", "422752", "422852"),
    ],
    "cg_snapshot_field": [
        ("next field", "1741206a4104", "1741246a4104"), ("padding", "42808020", "42808040"),
        ("answer after the fields", "0b0b410121020c01", "0b0b410021020c01"),
    ],
    "cg_heap_type_has_ref_or_slice": [
        ("limit of the depth", "02420c53", "02420d53"), ("padding", "42808020", "42808040"),
        ("next variant", "1741206a410410fd17410410fd17280200ac21070c000b0b410021030c010b200541",
         "1741246a410410fd17410410fd17280200ac21070c000b0b410021030c010b200541"),
    ],
    "life_has_generics": [
        ("depth cutoff", "2002421057", "2002420f57"),
        ("generic type", "420b510d00", "420a510d00"),
        ("tuple cursor", "420d520d00", "420c520d00"),
        ("next field", "1741206a4104", "1741246a4104"),
        ("padding flag", "4280802083", "4280801083"),
    ],
    "cg_heap_type_can_grow": [
        ("depth cutoff", "2002420c53", "2002420d53"),
        ("reference edge", "4207510d00", "4208510d00"),
        ("grow-shrink array", "4204520d010b4101", "4205520d010b4101"),
        ("padding flag", "4280802083", "4280801083"),
    ],
    "cg_may_contain_owner": [
        ("limit of the depth", "420855047f", "420955047f"), ("padding", "42808020", "42808040"),
        ("answer after the fields", "410021030c010b410121", "410121030c010b410121"),
    ],
    "cg_field_defaults": [
        ("next field", "1741206a4104", "1741246a4104"), ("padding", "42808020", "42808040"),
        ("answer after the fields", "0b0b410021020c00", "0b0b410121020c00"),
    ],
    "type_has_field_defaults": [
        ("next field", "1741206a4104", "1741246a4104"), ("padding", "42808020", "42808040"),
        ("answer after the fields", "0b0b410021020c00", "0b0b410121020c00"),
    ],
    "check_pattern_literal": [
        ("range kind", "422e52", "422f52"), ("second end", "1741286a", "1741246a"), ("a frame that stays", "20032400", "20042400"),
    ],
    "check_pattern_first": [
        ("range kind", "422e52", "422f52"), ("answer at a name", "17413c6a", "1741386a"), ("a frame that stays", "20042400", "20052400"),
    ],
    "check_pattern_last": [
        ("range kind", "422e52", "422f52"), ("second end", "1741286a", "1741246a"), ("a frame that stays", "20042400", "20052400"),
    ],
    "model_resizable_array_in": [
        ("array kind", "420552", "420c52"), ("next depth", "42017c", "42027c"), ("last answer", "427f21030c000b", "427e21030c000b"),
    ],
    "check_tail_contains": [
        ("next arm", "1741206a4104", "1741246a4104"), ("arm kind", "422051", "422151"), ("a frame that stays", "20042400", "20052400"),
    ],
    "check_obvious_void_body": [
        ("next arm", "1741206a4104", "1741246a4104"), ("empty kind", "422f51", "422e51"), ("a frame that stays", "20032400", "20042400"),
    ],
    "check_valueless_tail": [
        ("next arm", "1741206a4104", "1741246a4104"), ("arm kind", "422051", "422151"), ("a frame that stays", "20032400", "20042400"),
    ],
    "operation_unsigned_leaf": [
        ("next field", "1741206a4104", "1741246a4104"), ("array kind", "420552", "420652"), ("a frame that stays", "20032400", "20042400"),
    ],
}


def depth_contract(folder, last=11):
    """The proof must use the selected depth and both tables exactly as stated."""
    _, _, captured = checked_rows(folder)
    rules = json.loads((folder / "contracts.json").read_bytes())
    proof = (folder / "Proof.bendtt").read_text()
    path = rules[0]["requires"][1]
    assert path[0] == "visits" and path[3:5] == ["depth", last]
    for index, wrong in [(3, 0), (4, last - 1), (4, last + 1)]:
        old, path[index] = path[index], wrong
        request = contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        path[index] = old
        try:
            request.audit(proof, kernel.contract_nat, kernel.constructor)
        except ValueError as exc:
            assert "in BendTT" in str(exc), exc
        else:
            raise AssertionError(f"accepted a changed depth {wrong}")
    for index, wrong in [(3, path[2]), (3, 1), (4, True), (4, -1), (6, [path[1], path[5]]), (6, [])]:
        old, path[index] = path[index], wrong
        try:
            contracts.parse_contracts(json.dumps(rules).encode(), captured.evidence)
        except ValueError:
            pass
        else:
            raise AssertionError(f"accepted an invalid two-table path {wrong}")
        path[index] = old
    print("Rejected three changed depths and six invalid two-table paths")


def cyclic_fields(goosew, *, zero=False):
    """Project the links of a real checked struct containing a reference to itself."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "cell.goose"
        path.write_text("struct Cell { next: Cell&, key: i64, }\nexport fn head(c: Cell&) -> i64 { return c.next.key; }\n")
        ir = json.loads(subprocess.check_output([goosew, "--library", "-O2", "--check", "--dump-ir", path]))
    cell, = (t for t in ir["types"] if t["kind"] == 8)
    ref = ir["types"][ir["nodes"][cell["first"]]["type_id"]]
    assert ref["kind"] == 7 and ref["element"] == cell["id"]
    link = lambda i: i if i >= 0 else None
    nodes = rows(*(node(n["kind"], flags=PAD if n["flags"] & (1 << 19) else 0,
                        first=link(n["first"]), next=link(n["next"]), type=link(n["type_id"])) for n in ir["nodes"]))
    types = rows(*(described(t["kind"], element=link(t["element"]), first=link(t["first"]), array=t["array_kind"],
                             declaration=link(t["declaration"]), flags=t["flags"] & 2)
                   for t in ir["types"]))
    # The first field is a non-optional reference, so zero is not a value
    # and the query never reads the index type of the second field.
    assert cell["declaration"] >= 0 and not ref["flags"] & 2
    return f"{nodes},{types},{cell['id']}n,0n", True, not zero


def word(value, bits=32):
    if value > 8191:
        high = value.bit_length() - 1
        return f"Nat.add({word(value - (1 << high), bits)},Z.weight({high}n))"
    return f"Z.mask({bits}n)" if value == -1 else f"{value}n"


def checked_fields(goosew):
    """A checked struct whose first field needs a check after a byte copy."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "fields.goose"
        path.write_text("struct Payload { bits: bool, number: i64, }\nexport fn has_bits(x: Payload&) -> bool { return x.bits; }\n")
        ir = json.loads(subprocess.check_output([goosew, "--library", "-O2", "--check", "--dump-ir", path]))
    payload, = (t for t in ir["types"] if t["kind"] == 8)
    assert payload["declaration"] >= 0 and payload["first"] == ir["nodes"][payload["declaration"]]["first"] >= 0
    nodes = rows(*(rows("0n", word(n["flags"], 64), "0n", "0n", word(n["first"]), "0n", word(n["next"]),
                        "0n", "0n", "0n", word(n["type_id"])) for n in ir["nodes"]))
    types = rows(*(rows(word(t["kind"], 64), word(t["element"], 64), "0n", word(t["declaration"], 64),
                        word(t["first"], 64)) for t in ir["types"]))
    return f"{nodes},{types},{payload['id']}n", True, True


def embedded_path(goosew):
    """Project the actual checked argument of the example in docs/contracts.md."""
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "path.goose"
        path.with_name("payload.txt").write_text("embedded data")
        path.write_text('let path = "payload.txt";\nlet data = embed_file(path);\nexport fn length() -> i64 { return data.len; }\n')
        ir = json.loads(subprocess.check_output([goosew, "--library", "-O2", "--check", "--dump-ir", path]))
    argument, = (n["id"] for n in ir["nodes"] if n["kind"] == NAME and n["symbol"] >= 0
                 and ir["tokens"][n["token"]]["text"] == "path")
    literal, = (t["id"] for t in ir["tokens"] if t["text"] == '"payload.txt"')

    nodes = rows(*(rows(word(n["integer"], 64), "0n", word(n["kind"]), word(n["token"]), "0n", "0n", "0n",
                        word(n["left"]), word(n["right"]), "0n", "0n", word(n["symbol"])) for n in ir["nodes"]))
    symbols = rows(*(rows("0n", "0n", word(s["node"], 64), "0n", "0n", word(s["flags"], 64)) for s in ir["symbols"]))
    return f"{nodes},{symbols},{argument}n,0n", True, number(literal)


def frame_copies(folder):
    """A later copy exposes only its own projected columns, even after overlap."""
    book = ClosedBook((folder / "Proof.bendtt").read_text())

    def wasm(name, *args):
        return wrap("Wasm_3a_" + name, *args)

    old = wasm("Cell", 0, wasm("Long", 11), wasm("Cell", 8, wasm("Long", 22), wasm("Unknown")))
    row = wasm("RowData", 16, wasm("Cell", 8, wasm("Long", 33), wasm("Unknown")))

    def load(at, base=8, width=16, top=24):
        copy = book.invoke("Wasm_3a_transfer", (wasm("Record", 123, 0, row), wasm("Copying", wasm("Saved"), top, old),
                                               width, wasm("Frame", base), wasm("BaseLocals"), wasm("EmptyStack")))
        return book.quote(book.invoke("Tables_3a_from__copy", (wasm("Word"), at, 0, copy)))

    found = load(16)
    assert found.name == ".Wasm_3a_Run" and found.args[1].pretty() == "W.Push{W.Long{33n}, W.EmptyStack{}}", found
    for result in (load(0), load(8), load(16, width=8), load(16, top=23), load(9, base=1)):
        assert result.pretty() == "W.Trap{}", result
    print("Checked the shifted field and refused stale, partial, oversized and misaligned reads")


def capture_checks(folder):
    """The nested calls keep the receiver, the guard its test and a loop its shape."""
    ir, root, _ = checked_rows(folder)
    nodes = ir["nodes"]
    fn = nodes[root]
    first = nodes[nodes[fn["right"]]["first"]]
    guard = nodes[first["left"]] if first["kind"] == 27 else None
    number = nodes[nodes[fn["first"]]["next"]]["symbol"]
    calls = [n for n in nodes.values() if n["kind"] == 20 and n["symbol"] == fn["symbol"]
             and nodes[n["first"]]["symbol"] == nodes[fn["first"]]["symbol"]]
    receiver, link = nodes[calls[0]["first"]], nodes[nodes[calls[0]["first"]]["next"]]
    changes = [*([(guard, "integer", 40)] if guard else []), (receiver, "symbol", number), (link, "type_id", 1)]
    for loop in [n for n in nodes.values() if n["kind"] == 28]:
        step = early = nodes[nodes[loop["right"]]["first"]]
        while early["kind"] == 10:
            early = nodes[early["next"]]
        while step["next"] >= 0:
            step = nodes[step["next"]]
        changes += [(loop, "third", loop["left"]), (early, "third", early["right"]), (step, "integer", 37),
                    (nodes[step["left"]], "symbol", number)]
        for choice in (n for n in nodes.values() if n["kind"] == 27 and n["next"] == loop["id"]):
            # Every alternative must assign just the cursor, including
            # the tuple case when the declaration guard fails.
            while choice:
                change = nodes[nodes[choice["right"]]["first"]]
                changes += [(choice, "third", choice["right"]), (choice, "token", loop["token"]),
                            (change, "integer", 37), (change, "next", change["left"]),
                            (nodes[change["left"]], "symbol", number), (nodes[choice["left"]], "type_id", 5)]
                choice = nodes.get(choice["third"])
    reject_ir(ir, root, changes)


def arity_checks(folder, record):
    """The kernel audit rejects a call or a signature with another number of arguments."""
    module = (folder / "Module.wasm").read_bytes()
    proof = (folder / "Proof.bendtt").read_text()
    fn = json.loads((folder / "capture.json").read_bytes())["functions"][0]
    target, deep = record["wasm"], fn["deep"]
    kernel.audit_links(proof, module, target, deep=deep)
    count, own = len(target["parameters"]), target["function_index"]
    direct = next(line for line in proof.splitlines() if line.startswith("Target_3a_direct : "))
    calls = [[i, n + (i == own)] for i, n in target["calls"]]
    for name, text, changed in [
            ("one parameter less", proof, {**target, "parameters": target["parameters"][:-1]}),
            ("one parameter more", proof, {**target, "parameters": [*target["parameters"], "i64"]}),
            ("a call with one more argument", proof, {**target, "calls": calls}),
            ("no direct call", proof.replace(direct, direct.replace(f"+{kernel.nat(count)}", f"+{kernel.nat(count + 1)}")
                                             if count > 3 else ""), target)]:
        try:
            kernel.audit_links(text, module, changed, deep=deep)
        except ValueError:
            continue
        raise AssertionError(f"accepted {name}")
    print("Rejected 4 other argument counts")


def missing_route(record, name, second=False, at=-1, start=False):
    """A condition that leaves out a link the query follows, or its tests on the start, gets no proof."""
    conditions = json.loads((ROOT / f"examples/{name}.json").read_text())
    requires = conditions[0]["requires"]
    ends = requires[1] if requires[0] == "&&" else requires
    at_routes = 5 if ends[0] == "visits" else 3
    routes = ends[at_routes + 1][1] if second else ends[at_routes]
    if start:
        conditions[0]["requires"] = ends
    elif len(routes) > 1:
        routes.pop(at)
    else:
        # The only route keeps its links, but starts at rows of no kind.
        assert routes[0][0][:2] == ["==", "kind"]
        routes[0][0][2] = 99
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "conditions.json"
        path.write_text(json.dumps(conditions))
        result = subprocess.run([ROOT / "gooxedo", "verify", record["source"], record["function"], "--module", record["module"],
                                 "--auto", "--wasm", "-O2", "--contracts", path], capture_output=True, text=True)
    # Without the test on the depth, the generator does not start.
    refusal = "and `signed>= 0` for the depth" if start and conditions[0]["params"].count("i64") == 2 else (
        "Safety.total: found no proof that the condition excludes a fault")
    assert result.returncode and refusal in result.stderr, result.stderr
    print("Refused a condition without", "a test on the start" if start else "one of the links")


def check(folder, goosew):
    record = json.loads((folder / "receipt.json").read_bytes())
    name = record["function"]
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    capture_checks(folder)
    arity_checks(folder, record)
    if name == "source_embed_literal":
        frame_copies(folder)
    conditions = {"cg_replayable": ["codegen/recursive/replayable"], "cc_has_yield": ["codegen/recursive/has-yield"],
                  "cg_heap_type_can_grow": ["codegen/recursive/heap-type-growth", False, 1],
                  "life_has_generics": ["checker/recursive/has-generics", False, 1],
                  "source_embed_literal": ["paths/embed-literal"],
                  "cg_from_bytes_needs_check": ["codegen/recursive/from-bytes", False, 1],
                  "model_zero_is_value": ["codegen/recursive/zero-value", False, 1],
                  "opt_diverges": ["optimizer/recursive/diverges"], "model_top_const_eq": ["codegen/recursive/top-const-eq"],
                  # The next field, the first row of an enum and the declaration of a type.
                  "cg_field_defaults": ["codegen/recursive/field-defaults", True, 0],
                  "type_has_field_defaults": ["codegen/recursive/declared-defaults"],
                  "cg_snapshot_field": ["codegen/recursive/snapshot-field", False, 0],
                  "check_pattern_literal": ["checker/recursive/pattern-literal"],
                  "check_pattern_first": ["checker/recursive/pattern-first"],
                  "check_pattern_last": ["checker/recursive/pattern-last"],
                  "model_resizable_array_in": ["checker/recursive/resizable-array"],
                  "check_valueless_tail": ["checker/recursive/valueless-tail"],
                  "check_tail_contains": ["checker/recursive/tail-contains"],
                  "check_obvious_void_body": ["checker/recursive/obvious-void-body"],
                  "operation_unsigned_leaf": ["checker/recursive/unsigned-leaf", True]}
    if name in conditions:
        missing_route(record, *conditions[name])
    if name in ("check_pattern_first", "model_resizable_array_in", "source_embed_literal"):
        missing_route(record, *conditions[name], start=True)
    if name == "source_embed_literal":
        check_examples(folder, [*CASES[name], embedded_path(goosew)], model=True)
    elif name == "life_has_generics":
        depth_contract(folder, 16)
        check_examples(folder, CASES[name], model=True, predicate=True)
    elif name == "cg_heap_type_can_grow":
        depth_contract(folder)
        check_examples(folder, [*CASES[name], cyclic_fields(goosew)], model=True, predicate=True)
    elif name == "cg_from_bytes_needs_check":
        check_examples(folder, [*CASES[name], checked_fields(goosew)], model=True, predicate=True)
    elif name == "model_zero_is_value":
        check_examples(folder, [*CASES[name], cyclic_fields(goosew, zero=True)], model=True, predicate=True)
    else:
        check_examples(folder, CASES[name])
    reject_wasm(folder, record, CHANGES[name], goal="inner_level")
