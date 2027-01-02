"""Propose proofs for table queries and signed arithmetic by splitting open branch tests.

Each helper abstracts a single comparison (or flag) simultaneously in the
remaining goals. Its cases are justified by conversion or by smaller helpers.
BendTT still checks totality, call conditions, the requested result and
target agreement against the actual interpreters.
"""

import json
import re
import shutil
import sys
import tempfile
from functools import reduce
from itertools import product
from pathlib import Path
from threading import Lock

import proof_answers
import proof_builders
import proof_callees
import proof_digits
import proof_search
import proof_sharing
from proof_export import exported
from proof_stages import BlockRuns, Named, Sections, Stages
from proof_terms import FUNCTION, Book, Neutral, Outgrown, Term, Unsupported, expanded_mask, natural, rebuilt, variables, wrap
from trusted.capture import holds_variables, joined_sizes, projected_records, spare_room, vector_probe, walk_parameter
from trusted.contracts import shape_term


_reduction_lock = Lock()


# A recursive rank tests a whole traversal. When a known function requires
# that rank, its caller can split on the same Boolean instead of expanding
# the traversal, whose recursion is checked by the function's own proof.
RANK_TESTS = {
    "ranked-frame": "Semantics_3a_frame__allowed",
    "ranked-region": "Semantics_3a_region__allowed",
    "ranked-tail": "Semantics_3a_tail",
    "ranked-storage": "Semantics_3a_storage",
    "ranked-layout": "Semantics_3a_layout",
    "ranked-image": "Semantics_3a_image",
}


def rank_tests(condition):
    if isinstance(condition, list):
        if condition and isinstance(condition[0], str) and condition[0] in RANK_TESTS:
            yield RANK_TESTS[condition[0]]
        else:
            for part in condition:
                yield from rank_tests(part)


def terms(t, *, continuations=False):
    """The distinct subterms, skipping the scopes of waiting continuations by default.

    Terms share their arguments, so this visits each one once.
    """
    seen, waiting = set(), [t]
    while waiting:
        t = waiting.pop()
        if t in seen:
            continue
        seen.add(t)
        yield t
        if t.name != "#" and (continuations or t.name != FUNCTION):
            waiting.extend(reversed(t.args))


def replace(t, pivot, value):
    return rebuilt(t, stop=lambda part: value if part is pivot or part.digest == pivot.digest and part == pivot else None)


def closed_bits(t):
    """The bits of a literal as a number and a width, or None."""
    if t.name == "Bits_3a_truncate" and t.args[0].name == "#":
        n = t.args[0].args[0]
        bits = closed_bits(t.args[1])
        return bits and (bits[0] & (1 << n) - 1, n)
    if t.name == "Bits_3a_endpoint" and t.args[0].name == ".True" and t.args[1].name == "#" and t.args[1].args[0] <= 64:
        return (1 << 64) - (1 << t.args[1].args[0]), 64
    return None


def closed_value(t):
    """The bits of a literal or of an operation on literals, as a number and a width, or None."""
    if t.name == "Bits_3a_expand" and t.args[1].name == "#":
        value, shift, groups = 0, 0, t.args[0]
        while groups.name == ".Con" and groups.args[0].name == "#":
            value |= groups.args[0].args[0] << shift
            shift, groups = shift + 7, groups.args[1]
        width = t.args[1].args[0]
        return (value & (1 << width) - 1, width) if groups.name == ".Nil" else None
    if t.name == "Bits_3a_digits" and all(a.name == "#" for a in t.args):
        width, value = (a.args[0] for a in t.args)
        return value & (1 << width) - 1, width
    if t.name in ("Bits_3a_intersect", "Bits_3a_union"):
        parts = [closed_value(a) for a in t.args]
        if None in parts or parts[0][1] != parts[1][1]:
            return None
        (a, width), (b, _) = parts
        return a & b if t.name == "Bits_3a_intersect" else a | b, width
    if t.name == "Bits_3a_endpoint" and t.args[0].name == ".False" and t.args[1].name == "#" and t.args[1].args[0] < 64:
        return (1 << t.args[1].args[0]) - 1, 64
    if t.name == "Bits_3a_truncate" and t.args[0].name == "#" and (known := closed_value(t.args[1])):
        width = min(t.args[0].args[0], known[1])
        return known[0] & (1 << width) - 1, width
    return closed_bits(t)


def closed_test(t):
    """The outcome of a test of literals, or None."""
    if t.name == "Signed_3a_high" and t.args[0].name == "#" and (number := folded(t.args[1])).name == "#" and number.args[0] < 256:
        return (number.args[0] >> t.args[0].args[0]) > 0
    if t.name == "Signed_3a_high" and t.args[0].name == "#" and t.args[1].name == "Bits_3a_value":
        known = closed_value(t.args[1].args[0])
        # The kernel writes out the number.
        return (known[0] >> t.args[0].args[0]) > 0 if known and known[0] < 256 else None
    if t.name == "Bits_3a_fits__above" and t.args[0].name == "#" and (known := closed_value(t.args[1])) and known[1] == 64:
        return not known[0] >> 63 or (known[0] >> t.args[0].args[0]) == (1 << 64 - t.args[0].args[0]) - 1
    if (t.name == "Bits_3a_fits__below" and t.args[0].name == t.args[1].name == "#" and (known := closed_value(t.args[2]))
            and t.args[0].args[0] < known[1]):
        return bool(known[0] >> t.args[0].args[0] & 1) or not known[0] >> t.args[1].args[0]
    return None


def constant_bits(value, width):
    """A closed bit list in the compact spelling that compiled constants use."""
    groups = Term(".Nil")
    for shift in reversed(range(0, width, 7)):
        groups = Term(".Con", (Term("#", (value >> shift & 127,)), groups))
    return Term("Bits_3a_expand", (groups, Term("#", (width,))))


def full_width(t):
    """Drop a truncation to a width that a literal already has.

    Source and machine then test a parameter against the same term. Both
    sides are closed, so the kernel sees them as equal.
    """
    # Later calls reuse the answers to earlier ones in several fields.
    # Normalize each distinct part once, including below continuations.
    return rebuilt(t, change=at_width)


def at_width(t):
    if not t.args:
        return t
    if t.name == "Bits_3a_truncate" and t.args[1].name == "Bits_3a_expand" and t.args[0] == t.args[1].args[1]:
        return t.args[1]
    # The machine joins two words with the same function under another name.
    if t.name == "Bits_3a_disjoin" and t.args[0] == Term("#", (64,)):
        t = Term("Bits_3a_word__or", t.args)
    if t.name == "Bits_3a_word__or" and all(a.name == "#" and a.args[0] < 256 for a in t.args):
        return Term("#", (t.args[1].args[0] | t.args[2].args[0],))
    if t.name == "Bits_3a_truncate" and (bits := closed_bits(t)):
        value, width = bits
        return constant_bits(value, width)
    if t.name == "Wasm_3a_same__literal" and all(known := [closed_value(a) for a in t.args]):
        return Term(f".{known[0] == known[1]}")
    if (t.name == "Signed_3a_high" and t.args[0].name == t.args[1].name == "#"
            and t.args[1].args[0] < 1 << min(t.args[0].args[0], 8)):
        return Term(".False")
    if (t.name == "Bits_3a_low" and t.args[0].name == t.args[1].name == "#"
            and t.args[1].args[0] < 1 << min(t.args[0].args[0], 8)):
        return t.args[1]
    return t


def subtracted(t):
    """Finish the differences of small literals. The kernel computes them again."""
    if not t.args or t.name == "#":
        return t
    t = Term(t.name, tuple(map(subtracted, t.args)))
    if t.name == "Semantics_3a_difference" and all(a.name == "#" for a in t.args) and t.args[2].args[0] <= t.args[1].args[0] < 256:
        return Term("#", (t.args[1].args[0] - t.args[2].args[0],))
    return t


def folded(t):
    """Finish the bit arithmetic of small literals as well."""
    if not t.args or t.name == "#":
        return t
    t = subtracted(Term(t.name, tuple(map(folded, t.args))))
    if t.name == "Bits_3a_high" and all(a.name == "#" for a in t.args) and t.args[1].args[0] < 256:
        return Term("#", (t.args[1].args[0] >> t.args[0].args[0],))
    if t.name == "Bits_3a_masked" and all(a.name == "#" for a in t.args) and t.args[0].args[0] >= 8 and t.args[1].args[0] < 256:
        return Term("#", (t.args[1].args[0] & t.args[2].args[0],))
    if t.name == "Bits_3a_fill" and t.args[0].name == ".False":
        return t.args[3]
    return t


# Operations on the bits of a number.
ARITHMETIC = ("Bits_3a_low", "Bits_3a_word__or", "Bits_3a_masked", "Bits_3a_fill", "Bits_3a_high")


def abstract(prefix):
    return Term("$" + prefix)


def stored_field(term):
    """The table, row, column and value of a store that still computes its value."""
    if term.name != "Semantics_3a_apply:revise" or term.args[0].name != ".Semantics_3a_Good":
        return None
    table, = term.args[0].args
    place = term.args[1]
    if table.name != ".Semantics_3a_Table" or place.name != "Semantics_3a_apply:pair":
        return None
    row, cell = place.args
    if cell.name != "Semantics_3a_apply:pair":
        return None
    words = []
    for value in (row, cell.args[0]):
        if value.name != ".Semantics_3a_Good" or value.args[0].name != ".Semantics_3a_Word":
            return None
        words.append(value.args[0].args[0])
    return (table.args[0], *words, cell.args[1])


# Tables after a store. The second one holds a constant such as -1.
STORES = ("Semantics_3a_replaced", "Semantics_3a_replaced__by")


def kept_field(term):
    """The value of a field that the last store to its table did not replace."""
    if term.name != "Semantics_3a_cell" or term.args[0].name != "Semantics_3a_row__at":
        return None
    (table, row), column = term.args[0].args, term.args[1]
    if table.name not in STORES:
        return None
    rows, changed, field, value = table.args
    if field.name != "#" or column.name != "#" or field == column:
        return None
    before = Term("Semantics_3a_cell", (Term("Semantics_3a_row__at", (rows, row)), column))
    lemma = "E.field_by" if table.name.endswith("__by") else "E.field"
    return before, lemma, (rows, changed, field, value, row, column)


def narrow_or(term):
    """The arguments of the lemma for the low bits of two words that are joined at a larger width."""
    if term.name != "Bits_3a_low" or term.args[1].name != "Bits_3a_value" or term.args[1].args[0].name != "Bits_3a_union":
        return None
    width, parts = term.args[0], term.args[1].args[0].args
    if any(x.name != "Bits_3a_digits" for x in parts) or parts[0].args[0] != parts[1].args[0]:
        return None
    whole = parts[0].args[0]
    if width.name != "#" or whole.name != "#" or whole.args[0] <= width.args[0]:
        return None
    return width, Term("#", (whole.args[0] - width.args[0],)), *(x.args[1] for x in parts)


def kept_length(table):
    """The arguments of the law that a table keeps its length, and the proof for the stores before the last one."""
    stores = [table.args]
    while stores[-1][0].name == table.name == "Semantics_3a_replaced":
        stores.append(stores[-1][0].args)
    if len(stores) == 1:
        return table.args, None
    first = Term("Semantics_3a_rows", stores[-1][:1])
    same = f"E.length({', '.join(x.pretty() for x in stores.pop())})"
    for args in reversed(stores[1:]):
        same = f"E.still({', '.join(x.pretty() for x in (*args, first))}, {same})"
    return (*table.args, first), same


def assigned_bit(data):
    """Keep an assignment bit as one word instead of duplicating the remaining path."""
    def word(n):
        return Term(".Semantics_3a_Good", (Term(".Semantics_3a_Word", (n,)),))

    one, zero = Term("#", (1,)), Term("#", (0,))
    encoded = word(one), word(zero)
    for t in (t for arg in data for t in terms(arg)):
        if t.name != "Semantics_3a_choose" or t.args[1:] != encoded:
            continue
        test = t.args[0]
        if test.name == ".Semantics_3a_Good" and test.args[0].name == ".Semantics_3a_Bit":
            value = test.args[0].args[0]
            result = word(Term("Bool.pick", (Term("Nat"), value, one, zero)))
            return t, result, value


def row_edit(book, term):
    """An equal form of a store or of a table after it, and the lemma with its arguments.

    A replaced field keeps the length of its table. The bound check of the
    store comes first, so an absent row still faults.
    """
    if term.name == "Semantics_3a_set__row":
        args, lemma = term.args, "E.checked"
        value = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Table", (Term("Semantics_3a_replaced", args),)),))
    elif term.name == "Semantics_3a_set__constant":
        args, lemma = term.args, "E.constant"
        value = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Table", (Term("Semantics_3a_replaced__by", args),)),))
    elif args := stored_field(term):
        lemma, value = "E.stored", book.quote(book.invoke("RowEdit_3a_written", args))
    elif term.name == "Semantics_3a_rows" and term.args[0].name in STORES:
        args, same = kept_length(term.args[0])
        if same:
            return args[-1], "E.still", args, (same,)
        lemma = "E.length_by" if term.args[0].name.endswith("__by") else "E.length"
        return Term("Semantics_3a_rows", args[:1]), lemma, args, ()
    elif (term.name == "Bits_3a_low" and term.args[1].name == "Semantics_3a_sum"
            and term.args[0] == term.args[1].args[0]):
        return term.args[1], "E.narrow_sum", term.args[1].args, ()
    elif args := narrow_or(term):
        return Term("Bits_3a_disjoin", (args[0], *args[2:])), "E.narrow_or", args, ()
    elif kept := kept_field(term):
        return *kept, ("{==}",)
    elif term.name == "Nat.cmp" and term.args[0] == term.args[1] and term.args[0].name in ("Semantics_3a_rows", "Bits_3a_low"):
        return Term(".EQ"), "E.level", term.args[:1], ()
    elif (term.name == "Nat.cmp" and all(t.name == "Semantics_3a_rows" for t in term.args)
            and term.args[1].args[0].name == "Semantics_3a_extend__cells" and term.args[1].args[0].args[0] == term.args[0].args[0]):
        return Term(".LT"), "E.newest", term.args[1].args[0].args, ()
    else:
        return None
    inside = Term("Nat.cmp", (args[1], Term("Semantics_3a_rows", args[:1])))
    return Term("Semantics_3a_within", (Term("Cmp.is__lt", (inside,)), value)), lemma, args, ()


class Repeated(Exception):
    """A decision is needed again below the branch that made it."""


def differing(*data):
    """The smallest part that differs, for the message."""
    if len(data) != 2:
        return data
    left, right = data
    while left.name == right.name != "#" and len(left.args) == len(right.args):
        parts = [(a, b) for a, b in zip(left.args, right.args) if a != b]
        if len(parts) != 1 or type(parts[0][0]) is not Term or type(parts[0][1]) is not Term:
            break
        (left, right), = parts
    return left, right


def free_names(term):
    """The free variables in a branch, leaving lambda arguments local."""
    if term.name.startswith("$"):
        return {term.name[1:]}
    if term.name == "#":
        return set()
    if term.name == FUNCTION:
        name, body = term.args
        return free_names(body) - {name.name[1:]}
    return set().union(*(free_names(x) for x in term.args))


class Facts(dict):
    """What a path has settled. It notes which facts each open lemma reads."""

    def __init__(self):
        super().__init__()
        self.read = []

    def __getitem__(self, pivot):
        if self.read:
            self.read[-1].add(pivot)
        return super().__getitem__(pivot)

    def open(self, everything):
        self.read.append(set(self) if everything else set())

    def needed(self):
        """The facts that the open lemma has read so far, in the order of the path."""
        return {pivot: fact for pivot, fact in self.items() if pivot in self.read[-1]}

    def close(self):
        """The facts that the closed lemma needs. The lemma around it needs them too."""
        needed = self.needed()
        self.read.pop()
        if self.read:
            self.read[-1].update(needed)
        return needed


class Search:
    def __init__(self, book, params, prefix, predicate=False, remember=False, *, share_records=False,
                 probe=False, flag_stores=False, share_updates=False, share_stages=False, question_flags=None):
        self.question_flags = question_flags or {}
        self.probe = probe
        self.flag_stores = flag_stores
        # A chain of ranked calls repeats the previous answers inside
        # the tests and both continuations of every later call.
        self.share_facts = probe or share_updates
        self.compact = self.share_facts or flag_stores or share_stages or (
            prefix in ("total", "calls") and len(book.opaque.intersection(RANK_TESTS.values())) > 1)
        self.path = []
        self.share_records = share_records or share_stages
        self.continuations = set() if share_stages else None
        # A store can bring back a test that the path has already
        # decided. Such a test keeps the evidence of its outcome.
        self.remember = remember
        self.text_test = self.compiled_text = False
        # Whether a number that equals a literal settles later tests of it.
        self.literals = False
        # Whether the number of bits of a number settles later tests of it.
        self.sizes = False
        self.repeated = set()
        self.decided = {}
        self.facts = Facts()
        self.signs = False
        self.used_guards = set()
        self.predicate = predicate
        self.size = 0
        self.book = book
        self.params = params
        self.prefix = prefix
        self.helpers = []
        self.memo = {}
        self.reduced = {}
        self.active = set()
        self.uses = {}
        self.shared = {}
        self.definitions = []
        self.holes = {}
        # Whether two sides that are written differently are the same for the kernel.
        self.same = lambda left, right: False

    def count(self, term):
        """Detect shared subtrees. Count children once per distinct parent."""
        if term.name == "#" or not term.args:
            return
        if term in self.uses:
            self.uses[term] = 2
            return
        self.uses[term] = 1
        for child in term.args:
            self.count(child)

    def abbreviate(self, term):
        if term not in self.shared:
            self.shared[term] = self.abbreviated(term)
        return self.shared[term]

    def text_runner(self, term):
        """Use public wrappers for the open loop of a byte comparison."""
        # Bend specializes these runners by their higher-order arguments.
        # Check which specialization the wrapper actually calls instead
        # of relying on the numbers in the generated names.
        if term.name.startswith("Wasm_3a_dispatch__by."):
            name = "Wasm_3a_limited__in"
            code, flow, modulus, limit, inner, budget = term.args
            if limit != inner:
                raise Unsupported("a byte comparison with different loop limits")
            args = code, flow, modulus, limit, budget
            positions = 0, 1, 2, 3, 3, 4
        elif term.name.startswith("Wasm_3a_rounds__by."):
            name = "Wasm_3a_rounds"
            args = term.args
            positions = 0, 1, 2, 3
        else:
            return term
        probes = tuple(abstract(f"x{i}") for i in range(len(args)))
        actual = self.book.quote(self.book.invoke(name, probes))
        if actual != Term(term.name, tuple(probes[i] for i in positions)):
            raise Unsupported("an unknown runner in a byte comparison")
        return Term(name, args)

    def abbreviated(self, term):
        # Only share expressions with a known type and no local branch
        # variables. The kernel unfolds each definition at its use sites.
        if not term.args or term.name == "#":
            return term
        # Both forms of strict binding pass the result to a continuation
        # of this type. A later conditional store repeats its entire body.
        if self.continuations is not None and term.name in ("Semantics_3a_stage", "Semantics_3a_bind"):
            self.continuations.add(term.args[-1])
        if self.compiled_text:
            term = self.text_runner(term)
        compact = Term(term.name, tuple(self.abbreviate(x) for x in term.args))
        # The question of each later call repeats the bytes of all calls before it.
        answer = term.name in ("Semantics_3a_answer__bytes", "Semantics_3a_answer__rows")
        # A resize followed by a row store repeats the intermediate record
        # in different branches, even if a single branch uses it once.
        record = self.share_records and term.name == ".Semantics_3a_Good" and term.args[0].name == ".Semantics_3a_Field"
        # For probes and ranked call chains, share even the first occurrence.
        if not self.compact and self.uses.get(term) != 2 and not (answer or record):
            return compact
        result = {
            "Semantics_3a_cell": "Nat",
            "Bits_3a_extend": "Nat",
            "Nat.cmp": "Cmp",
            "Cmp.is__eq": "Bool",
            "Cmp.is__ne": "Bool",
            "Signed_3a_compare": "Cmp",
            "Signed_3a_compare32": "Cmp",
            ".Semantics_3a_Good": "S.Value",
            "Semantics_3a_apply:column": "S.Value",
            "Semantics_3a_choose": "S.Value",
            "Semantics_3a_within": "S.Value",
            "Semantics_3a_binary": "S.Value",
            "Semantics_3a_binary__with": "S.Value",
            "Semantics_3a_seq": "S.Value",
            "Semantics_3a_answer__bytes": "List<&2,Nat>",
            "Semantics_3a_answer__rows": "List<&2,List<&2,Nat>>",
        }.get(term.name)
        if self.compiled_text:
            result = {
                "Wasm_3a_leave": "W.Flow",
                "Wasm_3a_observe": "S.Value",
                "Wasm_3a_scheduled": "W.Flow",
                "Wasm_3a_limited__in": "W.Flow",
                "Wasm_3a_rounds": "W.Flow",
                "Nat.sub": "Nat",
                "Nat.add": "Nat",
                "Semantics_3a_resume": "S.Value",
            }.get(term.name, result)
        if self.share_records:
            result = {
                ".Wasm_3a_SetAt": "W.Locals",
                ".Wasm_3a_Fork": "W.Flow",
                ".Wasm_3a_Run": "W.Flow",
                ".Wasm_3a_Entry": "W.Slot",
                ".Wasm_3a_Cell": "W.Slot",
                ".Wasm_3a_Place": "W.Places",
            }.get(term.name, result)
        if result is None and self.compact:
            result = {
                **dict.fromkeys(RANK_TESTS.values(), "Bool"),
                "Semantics_3a_recall": "S.Atom",
                "Goose_3a_execute": "S.Value",
                "Goose_3a_walk": "G.Expr",
                ".Goose_3a_Bind": "G.Env",
                "Semantics_3a_stage": "S.Value",
                "Semantics_3a_widen32": "S.Value",
                "Semantics_3a_right": "S.Value",
                "Semantics_3a_calculate__at": "S.Value",
                ".Semantics_3a_Field": "S.Atom",
                "Bits_3a_masked": "Nat",
                "Semantics_3a_sum": "Nat",
                "Semantics_3a_difference": "Nat",
                "Semantics_3a_checked": "S.Value",
                "Semantics_3a_safe": "Bool",
                "Semantics_3a_apply:pair": "S.Value",
                "Semantics_3a_row__at": "List<&2,Nat>",
                "RowEdit_3a_met": "S.Value",
                # A guard on a newly built node can need the same table
                # at several successive points in a series of calls.
                "Bool.and": "Bool",
                "Semantics_3a_same__rows": "Bool",
                "Semantics_3a_answer__number": "Nat",
                "Semantics_3a_chain": "S.Value",
                "Semantics_3a_update": "S.Value",
                ".Semantics_3a_Pair": "S.Atom",
                "Semantics_3a_set__row": "S.Value",
                "Semantics_3a_member": "S.Value",
                "Semantics_3a_acyclic": "Bool",
            }.get(term.name)
        if result is None and self.continuations is not None:
            if term.name == FUNCTION and term in self.continuations:
                result = "@+v: S.Value -> S.Value"
            elif term.name in ("Semantics_3a_apply:index", "Semantics_3a_bind", "Semantics_3a_invert"):
                result = "S.Value"
        if result is None:
            return compact
        text = compact.pretty()
        if len(text) < (78 if self.compact else 70):
            return compact
        names = free_names(compact) if self.compact else {a[1:] for a in variables(compact)}
        types = {**self.params, **self.holes} if answer or self.compact else self.params
        if not names.issubset(types):
            return compact
        args = [p for p in types if p in names]
        if "_" in names:
            text = replace(compact, abstract("_"), abstract("hole")).pretty()
        params = ", ".join(f"+{'hole' if p == '_' else p}: {types[p]}" for p in args)
        # A stage may mention every table in the record. Avoid a new
        # definition when its binders and one use already cost more than
        # repeating the body.
        if self.continuations is not None and len(text) < len(params) + sum(len(k) + 2 for k in args):
            return compact
        name = f"{self.prefix}Expr{len(self.definitions)}"
        definition = f"def {name}({params}) -> {result}:\n  {text}"
        self.definitions.append(definition)
        self.size += len(definition)
        return Term(name, tuple(map(abstract, args)))

    def render(self, term, **holes):
        """The text of a term. A hole stands for a part that a proof step replaces, given with its type."""
        self.holes = holes
        return self.abbreviate(term).pretty()

    def spell(self, term):
        """The text of a test. Only the answers of writers make it long."""
        answered = any(t.name == "Semantics_3a_answer__bytes" for t in terms(term))
        return self.render(term) if answered or self.compact else term.pretty()

    def simplify(self, t):
        if t not in self.reduced:
            result = t
            while True:
                reduced = self.book.quote(self.book.unquote(result))
                result = full_width(reduced)
                # A literal that lost its truncation can settle another test.
                if result == reduced:
                    break
            self.reduced[t] = result
        return self.reduced[t]

    def specialize(self, term, pivot, value):
        """Keep a known call's argument independent of the branch on that flag.

        A local branch need not specialize the last bit of an argument
        record. Holding it fixed keeps the questions of all later reads
        identical on both arms. Applying the lemma to the original flag
        restores the actual branch and the actual argument together.
        """
        if pivot not in self.question_flags:
            return replace(term, pivot, value)
        argument = self.question_flags[pivot]

        def keep(part):
            if part == argument:
                return part
            if part == pivot:
                return value

        return rebuilt(term, stop=keep)

    def pivot(self, data):
        # A Boolean comparison can guard many later reads. Splitting on
        # its result once avoids redoing the same paths for both pairs
        # that make it true. In postconditions and Wasm the corresponding
        # test can use the complementary comparison or an if-expression.
        # A constant divisor rules out overflow independently of the
        # dividend. Resolve that guard before comparing the quotient
        # on one side while the other side still waits on the guard.
        if self.probe and len(data) == 1 and data[0].name == "Semantics_3a_choose" and data[0].args[0].name == "RowEdit_3a_met":
            # The probe can stay symbolic once the answer is known.
            try:
                return self.pivot((data[0].args[1],))
            except Unsupported:
                pass
        if "unsigned" in self.used_guards:
            for t in terms(data[1]):
                if (t.name == "Bool.and" and t.args[1] == Term(".False")
                        and t.args[0].name == "Semantics_3a_negative__equal"):
                    return t.args[0], "Bool", ["True", "False"]
        if self.prefix in ("total", "calls"):
            for arg in data:
                for t in terms(arg):
                    if t.name == "Bool.pick" and t.args[0] == Term("Bool"):
                        return t, "Bool", ["True", "False"]
        if self.sizes and (closed := next((t for x in data for t in terms(x) if closed_test(t) is not None), None)):
            return closed, "Bool", ["True", "False"]
        flag, chosen = None, self.deciding_flags(data) if self.sizes else ()
        for arg in data:
            for t in terms(arg):
                if t.name in ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32"):
                    if answer := self.earlier_answer(data, t):
                        return answer, "Bool", ["True", "False"]
                    # A flag that goes to a callee and is settled later would leave this test about another call.
                    if asked := next((f for f in terms(t) if f in chosen and self.params.get(f.name[1:]) == "Bool"), None):
                        return asked, "Bool", ["True", "False"]
                    return t, "Cmp", ["LT", "EQ", "GT"]
                if t.name in self.book.opaque and t.name in RANK_TESTS.values():
                    if self.compact and (answer := self.earlier_answer(data, t)):
                        return answer, "Bool", ["True", "False"]
                    return t, "Bool", ["True", "False"]
                if t.name in (
                    "Bits_3a_test",
                    "Bits_3a_matches",
                    "Bits_3a_unsigned__below",
                    "Signed_3a_high",
                    "Signed_3a_fits",
                    "Semantics_3a_acyclic",
                    "Semantics_3a_frame__allowed",
                    "Semantics_3a_region__allowed",
                    "Semantics_3a_safe",
                    "Semantics_3a_product__fits",
                    "Semantics_3a_product__fits__at",
                    "Semantics_3a_negative__equal",
                    "Semantics_3a_bound__safe",
                ):
                    return t, "Bool", ["True", "False"]
                if t.name.startswith("$") and self.params.get(t.name[1:]) == "Bool":
                    if t in self.question_flags and t in self.decided:
                        continue
                    if not self.sizes or t in chosen:
                        return t, "Bool", ["True", "False"]
                    flag = flag or t
        # The condition of a recursive callee is one test of a whole walk, and an
        # answer of a callee with its own proof can be true or false.
        for arg in data:
            for t in terms(arg):
                if t.name in ("Semantics_3a_toured", "Semantics_3a_walked", "Semantics_3a_answer__bit"):
                    return t, "Bool", ["True", "False"]
        if flag:
            return flag, "Bool", ["True", "False"]
        raise Unsupported(
            "could not prove the remaining branch " + str([x.pretty()[:225] for x in differing(*data)])
            + "".join(f"\n  after {step}" for step in self.path)
        )

    @staticmethod
    def deciding_flags(data):
        """The flags that a value depends on. One that is only stored needs no cases once everything beside it agrees."""
        good, bit = ".Semantics_3a_Good", ".Semantics_3a_Bit"
        return {flag for x in data for t in terms(x) if t.name != "#" and t.name != bit and not t.name.startswith("answer")
                for child in t.args for flag in (child.args if t.name == good and child.name == bit else (child,))}

    @staticmethod
    def earlier_answer(data, test):
        """The first open answer of a called function whose changed record the test reads.

        The path often ends with that answer, so the test belongs behind it.
        """
        records = {t.args[0] for t in terms(test) if t.name == "Semantics_3a_right__part"}
        if not records:
            return None
        answers = {t.args[0].args[0]: t for x in data for t in terms(x)
                   if t.name == "Semantics_3a_answer__bit" and t.args[0].name == "Semantics_3a_left__part" and t.args[0].args[0] in records}
        # The call that no other one of them comes before.
        return next((t for call, t in answers.items() if not any(other != call and other in terms(call) for other in answers)), None)

    def written_flag(self, data):
        if self.flag_stores and (encoded := assigned_bit(data)):
            self.used_guards.add("written-flag")
            before, after, value = encoded
            return before, after, f"written_flag({self.spell(value)})"

    def compared_flags(self, data):
        if self.prefix != "post":
            return None
        # The contract spells a Boolean equality as an if-expression.
        # Case-analyse the two actual operands together so either polarity
        # in the body can be compared to that independent definition.
        for arg in data:
            for t in terms(arg):
                if t.name != "Bool.pick" or t.args[0] != Term("Bool"):
                    continue
                _, a, yes, no = t.args
                b, other = (yes, no) if yes.name.startswith("$") else (no, yes)
                if (a != b and other == Term("Bool.not", (b,))
                        and all(x.name.startswith("$") and self.params[x.name[1:]] == "Bool" for x in (a, b))):
                    return a, b
        return None

    def flag_cases(self, data, pair):
        # The function arguments already bind the two flags.
        names = [x.name[1:] for x in pair]
        body = []
        goal = self.statement([self.render(x) for x in data])
        for a, b in product((".True", ".False"), repeat=2):
            branch = tuple(self.simplify(replace(replace(x, pair[0], Term(a)), pair[1], Term(b))) for x in data)
            proof = self.prove(*branch)
            body.append(f"    case {a[1:]}{{}} {b[1:]}{{}}:\n      {proof}")
        _, args = self.header(data)
        binding = [*(a for a in args if a not in names), *names]
        params = ", ".join([*(f"+{a}: {self.params[a]}" for a in binding), *self.known()])
        fn = self.prefix + str(len(self.helpers))
        self.helpers.append(
            f"def {fn}({params}) ->\n  {goal}:\n  match {' '.join(names)}:\n" + "\n".join(body)
        )
        return fn, binding, []

    def bounds(self, data, pivot):
        # The lower comparison can take place before sign extension.
        # Require the *same* widened index in the upper and row checks.
        if pivot.name not in ("Signed_3a_compare", "Signed_3a_compare32"):
            return None
        index, zero = pivot.args
        if zero != Term("#", (0,)):
            return None
        wide = pivot.name.endswith("32")
        key = Term("Bits_3a_extend", (Term("#", (31,)), Term("#", (32,)), index)) if wide else index
        seen = dict.fromkeys(t for x in data for t in terms(x))
        for upper in seen:
            if upper.name != "Signed_3a_compare" or upper.args[0] != key:
                continue
            size = upper.args[1]
            inside = Term("Cmp.is__lt", (Term("Nat.cmp", (key, size)),))
            if inside in seen:
                lemma = "D.covered" if wide else "H.covered"
                self.used_guards.add(lemma)
                return (inside, pivot, upper), f"{lemma}({index.pretty()}, {size.pretty()})"
        return None

    def linked_zero(self, data, pivot):
        # A caller checks an i32 before passing it to a callee that
        # checks the widened i64. Independent splits admit inconsistent
        # signs, including an impossible out-of-range table access.
        zero = Term("#", (0,))
        if pivot.name not in ("Signed_3a_compare", "Signed_3a_compare32") or pivot.args[1] != zero:
            return None
        field = pivot.args[0]
        sign = Term("Signed_3a_high", (Term("#", (63,)), field))
        if self.signs and pivot.name == "Signed_3a_compare":
            # Settle the sign itself, which decides both tests.
            if SIGN not in self.definitions:
                self.definitions.append(SIGN)
            after = Term("Bool.pick", (Term("Cmp"), sign, Term(".LT"), Term("Nat.cmp", (field, zero))))
            return pivot, after, f"signOf({field.pretty()})"
        widths = (Term("#", (31,)), Term("#", (32,)))
        if pivot.name == "Signed_3a_compare":
            if field.name != "Bits_3a_extend" or field.args[:2] != widths:
                return None
            field = field.args[2]
        narrow = Term("Signed_3a_compare32", (field, zero))
        wide = Term("Signed_3a_compare", (Term("Bits_3a_extend", (*widths, field)), zero))
        other = wide if pivot == narrow else narrow
        lemma = f"D.zero({field.pretty()})"
        if other in self.decided:
            # The path has already settled the test at the other width.
            self.used_guards.add("D.zero")
            if pivot == narrow:
                lemma = f"Equal.sym(Cmp, {wide.pretty()}, {narrow.pretty()}, {lemma})"
            return pivot, other, lemma
        if any(other == t for x in data for t in terms(x)):
            self.used_guards.add("D.zero")
            return wide, narrow, lemma
        return None

    def byte_read(self, data):
        # Expose the size test before splitting a guard that might use
        # the same index. The load itself never asserts that it succeeds.
        for expression in data:
            for term in terms(expression):
                if term.name not in ("Semantics_3a_fetch", "Wasm_3a_byte"):
                    continue
                self.used_guards.add("byte")
                xs, index = term.args
                cell = Term("Semantics_3a_cell", (xs, index))
                args = f"{xs.pretty()}, {index.pretty()}"
                if term.name == "Wasm_3a_byte":
                    return term, cell, f"Y.value({args})"
                size = Term("Semantics_3a_count", (xs,))
                test = Term("Cmp.is__lt", (Term("Nat.cmp", (index, size)),))
                good = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Word", (cell,)),))
                return term, Term("Semantics_3a_within", (test, good)), f"Y.checked({args})"
        return None

    def inside(self, table, row):
        """Evidence that the path has found this row, also after stores to the table."""
        stores = []
        while table.name in STORES:
            stores.append(table)
            table = table.args[0]
        found = Term("Nat.cmp", (row, Term("Semantics_3a_rows", (table,))))
        if self.decided.get(found) != "LT":
            return None
        self.keep(found)
        proof = self.facts[found][0]
        for store in reversed(stores):
            lemma = "E.remains_by" if store.name.endswith("__by") else "E.remains"
            proof = f"{lemma}({', '.join(x.pretty() for x in (*store.args, row))}, {proof})"
        return proof

    def found_row(self, data):
        """A store to a row that is there needs no check of its own."""
        for t in dict.fromkeys(t for x in data for t in terms(x)) if self.remember else ():
            if t.name == "Semantics_3a_set__row" and (inside := self.inside(*t.args[:2])):
                self.used_guards.add("edit")
                after = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Table", (Term("Semantics_3a_replaced", t.args),)),))
                return t, after, f"E.present({', '.join(x.pretty() for x in t.args)}, {inside})"
        return None

    def row_edit(self, data):
        if edit := self.found_row(data):
            return edit
        for expression in data:
            for term in terms(expression):
                if edit := row_edit(self.book, term):
                    after, lemma, args, facts = edit
                    self.used_guards.add("edit")
                    return term, after, f"{lemma}({', '.join([*(x.pretty() for x in args), *facts])})"
        return None

    def sign_flip(self, data):
        """The source flips a sign with the literal 2^63 and the machine with -2^63."""
        seen = dict.fromkeys(t for x in data for t in terms(x)) if self.remember else ()
        for t in seen:
            if t.name != "Bits_3a_xor__negative" or t.args[1] != Term("#", (63,)):
                continue
            literal = Term("Semantics_3a_seeded", (Term("#", (64,)), expanded_mask(1 << 63), t.args[0]))
            if literal in seen:
                self.used_guards.add("literal")
                return literal, t, f"Literal.signed_flip({t.args[0].pretty()})"
        return None

    def open_test(self, data):
        """The flag that a choice still waits for."""
        for t in dict.fromkeys(t for x in data for t in terms(x)):
            if t.name == proof_callees.CHOOSE and (test := proof_callees.test_of(t)) is not None:
                while test.name == "Bool.not":
                    test, = test.args
                return test if "." in test.name or "_3a_" in test.name else None
        return None

    def appended_end(self, data):
        """The cursor behind a byte that was just appended is the end of the bytes."""
        for t in dict.fromkeys(t for x in data for t in terms(x)):
            if t.name != "Nat.cmp" or t.args[1].name != "Semantics_3a_count" or t.args[1].args[0].name != proof_callees.APPEND:
                continue
            xs, w = t.args[1].args[0].args
            if t.args[0] == Term("Nat.add", (Term("Semantics_3a_count", (xs,)), Term("#", (1,)))):
                self.used_guards.add("appended")
                return t, Term(".EQ"), f"Equal.sym(Cmp, {t.pretty()}, EQ{{}}, Appended.end({xs.pretty()}, {w.pretty()}))"
        return None

    def joined_bytes(self, data, *, other=()):
        """Two parts of literal bytes that one side wrote apart."""
        join = "Semantics_3a_concat"
        for t in dict.fromkeys(t for x in data for t in terms(x)):
            if t.name == join and t.args[0].name == join and all(map(proof_callees.literal, (t.args[0].args[1], t.args[1]))):
                (xs, first), second = t.args[0].args, t.args[1]
                parts = [*proof_callees.elements(first), *proof_callees.elements(second)]
                after = Term(join, (xs, proof_callees.listed(parts)))
                if other and not any(after in terms(x) for x in other):
                    continue
                self.used_guards.add("bytes")
                lemma = f"Parts.assoc({self.spell(xs)}, {first.pretty()}, {second.pretty()})"
                return t, after, f"Equal.sym(List<&2, Nat>, {self.spell(t)}, {self.spell(after)}, {lemma})"
        if other:
            return None
        for x in data:
            # The last byte of a longer part goes into a part of its own first.
            _, steps = proof_callees.separate(x)
            if steps:
                xs, z, zs, w = steps[0][1].args
                self.used_guards.update(("bytes", "constant"))
                t = Term(join, (xs, Term(".Con", (z, Term(proof_callees.APPEND, (zs, w))))))
                after = Term(join, (Term(join, (xs, Term(".Con", (z, zs)))), proof_callees.listed([w])))
                return t, after, f"Equal.sym(List<&2, Nat>, {t.pretty()}, {after.pretty()}, {steps[0][1].pretty()})"
        return None

    def covered(self, data, bindings, args, tests, valid):
        # Give each case evidence that a passing signed interval test
        # forces a successful unsigned read. Only two branches are empty.
        def specialize(values):
            result = data
            for key, value in zip(tests, values):
                result = tuple(replace(x, key, value) for x in result)
            return result

        goal = self.statement(
            [self.render(x) for x in specialize(map(abstract, ("inside", "lo", "hi")))]
        )
        cases = []
        orders = ("LT", "EQ", "GT")
        for bit, lo, hi in product(("True", "False"), orders, orders):
            cs = [Term("." + tag) for tag in (bit, lo, hi)]
            branch = tuple(map(self.simplify, specialize(cs)))
            if bit == "False" and lo != "LT" and hi == "LT":
                impossible = self.statement([self.render(x) for x in branch])
                result = f"Empty.absurd({impossible},valid)"
            else:
                result = self.prove(*branch)
            pattern = " ".join(c.pretty() for c in cs)
            cases.append(f"    case {pattern}:\n      {result}")
        name = self.prefix + str(len(self.helpers))
        self.helpers.append(
            f"def {name}({bindings}+inside: Bool, +lo: Cmp, +hi: Cmp, valid: H.Covered(inside,lo,hi)) ->\n"
            f"  {goal}:\n  match inside lo hi:\n" + "\n".join(cases)
        )
        return name, args, [*(t.pretty() for t in tests), valid]

    def statement(self, goal):
        left = goal[0]
        if len(goal) == 2:
            return f"{{{left} == {goal[1]} : S.Value}}"
        if self.predicate:
            return f"(&a:Bool -> {{S.predicate({left}) == Some{{a}} : Maybe<&2,Bool>}})"
        return f"(&a:S.Atom -> {{{left} == S.Good{{a}} : S.Value}})"

    def product_limit(self, actual, desired):
        # The optimizer's sign split is a complete implementation of
        # mul-safe. Propose the arithmetic theorem only for that result,
        # with these exact low-word arguments. Bend checks conversion
        # against the whole body including the four divisions.
        if self.prefix != "post" or not any(t.name == "Semantics_3a_endpoint__quotient"
                                             for t in terms(actual)):
            return None
        if desired.name != ".Semantics_3a_Good" or desired.args[0].name != ".Semantics_3a_Bit":
            return None
        test = desired.args[0].args[0]
        if test.name != "Semantics_3a_product__fits":
            return None
        if not all(t.name == "Bits_3a_low" and t.args[0] == Term("#", (64,)) for t in test.args):
            return None
        self.used_guards.add("product-limit")
        return "Mul.correct(" + ", ".join(t.args[1].pretty() for t in test.args) + ")"

    def decimal(self, data):
        # The digit bound depends on both comparisons. A branch split on
        # the add or cast in isolation invents an impossible fault case.
        # Propose one theorem about the entire guarded expression, including
        # the zero fallback. Bend still checks the exact expression on both
        # sides, the machine guard order and the actual byte conversion.
        if self.prefix not in ("total", "post", "part") or self.predicate:
            return None
        source = data[1] if self.prefix == "part" else data[0]
        if source.name != "Semantics_3a_choose" or source.args[0].name != "Semantics_3a_choose":
            return None
        guards = [t.args for t in terms(source.args[0]) if t.name == "Signed_3a_compare"]
        if len(guards) != 2:
            return None
        (x, lo), (y, hi) = guards
        if x != y or x.name != "Bits_3a_low" or x.args[0] != Term("#", (64,)):
            return None
        if lo.name != "#" or hi.name != "#":
            return None
        body = set(terms(source.args[1]))
        q = Term("Semantics_3a_quotient", (x, Term("#", (10,)))) in body
        r = Term("Semantics_3a_rem__signed", (x, Term("#", (10,)))) in body
        kind = {(0, 10, False, False): "Single", (10, 100, True, False): "Tens",
                (10, 100, False, True): "Units", (10, 100, True, True): "Sum"}.get(
                    (lo.args[0], hi.args[0], q, r))
        if not kind or (kind != "Sum" and Term("#", (48,)) not in body):
            return None
        if kind != "Sum" and not any(t.name in ("Semantics_3a_apply:checked__narrow", "Signed_3a_high")
                                     for t in body):
            return None
        method = {"total": "total", "post": "returns", "part": "execution"}[self.prefix]
        extra = ", m" if self.prefix == "part" else ""
        self.used_guards.add("decimal")
        return f"Digit.{method}(Digit.{kind}{{}}, {x.pretty()}{extra})"

    def returned_slice(self, value):
        """Recognize the two bounds checks around an offset and a returned length."""
        good, bit = ".Semantics_3a_Good", ".Semantics_3a_Bit"
        fault = Term(".Semantics_3a_Fault")
        for before in terms(value):
            if before.name != "Semantics_3a_choose" or before.args[1] != fault:
                continue
            guard, _, result = before.args
            if guard.name != good or guard.args[0].name != bit:
                continue
            bad = guard.args[0].args[0]
            if bad.name != "Bool.or" or not all(t.name == "Wasm_3a_greater" for t in bad.args):
                continue
            (start, stop), (end, size) = (t.args for t in bad.args)
            if stop != end or size.name != "Semantics_3a_count":
                continue
            xs = size.args[0]
            length = Term("Semantics_3a_difference", (Term("#", (64,)), stop, start))
            check = Term("Cmp.is__le", (Term("Nat.cmp", (Term("Nat.add", (start, length)), size)),))
            answer = Term(good, (Term(".Semantics_3a_View", (start, length, xs)),))
            if result != Term("Semantics_3a_choose", (Term(good, (Term(bit, (check,)),)), answer, fault)):
                continue
            whole = Term(".Semantics_3a_View", (Term("#", (0,)), size, xs))
            pair = Term(".Semantics_3a_Pair", tuple(Term(".Semantics_3a_Word", (i,)) for i in (start, stop)))
            after = self.simplify(Term("Semantics_3a_subview", (whole, pair)))
            args = ", ".join(self.render(t) for t in (xs, start, stop))
            return before, after, f"Equal.sym(S.Value, {self.render(before)}, {self.render(after)}, Sl.returned({args}))"

    def unsigned_shortcuts(self, compiled, source):
        # The optimizer uses unsigned instructions below a signed
        # lower-bound check. Keep the low branch unchanged. On the high
        # branch Bend proves the identical quotient or corrected residue.
        rewrites = []
        machine = dict.fromkeys(terms(compiled))
        operations = [t for t in machine if t.name == "Semantics_3a_unsigned__result"]
        if not operations:
            return rewrites
        original = set(terms(source))
        for before in operations:
            residue, x, divisor = before.args
            if divisor.name != "#" or not 1 <= divisor.args[0] <= 255:
                continue
            op = "rem__signed" if residue.name == ".True" else "quotient"
            signed = Term("Semantics_3a_" + op, (x, divisor))
            if signed not in original:
                continue
            bounds = [c for c in machine if c.name == "Signed_3a_compare" and c.args[0] == x
                      and c.args[1].name == "#" and c.args[1].args[0] <= 255]
            if not bounds:
                continue
            guard = min(bounds, key=lambda c: c.args[1].args[0])
            if residue.name == ".True":
                signed = Term("Semantics_3a_adjust", (signed, divisor))
            after = Term("Bool.pick", (Term("Nat"), Term("Cmp.is__lt", (guard,)), before, signed))
            lemma = (f"U.guarded({residue.pretty()}, {x.pretty()}, {divisor.args[0] - 1}n, "
                     f"{guard.args[1].pretty()}, {{==}}, {{==}})")
            rewrites.append((before, after, lemma))
        return rewrites

    def masked_counts(self, data):
        # The signed range test on (cell & 63) always succeeds. Keep
        # the count and its use by each shift visible in the proof.
        for value in data:
            for t in terms(value):
                if t.name != "Signed_3a_high" or t.args[0] != Term("#", (6,)):
                    continue
                mask = t.args[1]
                if (mask.name == "Bits_3a_masked" and mask.args[0] == Term("#", (64,))
                        and mask.args[2] == Term("#", (63,))):
                    yield t, f"Trailing.count({mask.args[1].pretty()})"

    def same_number(self, data):
        # An error report names the record it was given, and an append takes
        # a whole slice. Compare that number with itself once, for all paths.
        laws = {"Nat.cmp": ("Cmp", Term(".EQ"), "level"), "Nat.sub": ("Nat", Term("#", (0,)), "spent")}
        for t in dict.fromkeys(t for value in data for t in terms(value) if t.name in laws):
            number = t.args[0]
            if number == t.args[1] and (number.name.startswith("$") or number.name == "Semantics_3a_count"
                                        and number.args[0].name.startswith("$")):
                ty, value, law = laws[t.name]
                name = number.pretty()
                yield t, value, f"Equal.sym({ty}, {t.pretty()}, {value.pretty()}, T.{law}({name}))"

    def obligation(self, goal, *data):
        try:
            data = tuple(map(full_width, data))
            if lemma := self.decimal(data):
                return lemma
            if goal == "L.returns" and (lemma := self.product_limit(*data)):
                return lemma
            steps = []
            while found := next(self.same_number(data), None):
                before, after, lemma = found
                self.used_guards.add("same")
                motive = self.statement([self.render(replace(t, before, abstract("_"))) for t in data])
                steps.append(f"%{lemma} : {motive}")
                data = tuple(self.simplify(replace(t, before, after)) for t in data)
            while count := next(self.masked_counts(data), None):
                before, lemma = count
                self.used_guards.add("shift")
                motive = self.statement([self.render(replace(t, before, abstract("_"))) for t in data])
                steps.append(f"%{lemma} : {motive}")
                data = tuple(self.simplify(replace(t, before, Term(".False"))) for t in data)
            if goal == "Target.execution":
                while view := self.returned_slice(data[0]):
                    before, after, lemma = view
                    self.used_guards.add("view")
                    motive = self.statement([self.render(replace(t, before, abstract("_"))) for t in data])
                    steps.append(f"%{lemma} : {motive}")
                    data = tuple(self.simplify(replace(t, before, after)) for t in data)
                for before, after, lemma in self.unsigned_shortcuts(*data):
                    self.used_guards.add("unsigned")
                    motive = self.statement([self.render(replace(t, before, abstract("_"))) for t in data])
                    steps.append(f"%{lemma} : {motive}")
                    data = tuple(self.simplify(replace(t, before, after)) for t in data)
            return "\n  ".join([*steps, self.settled(data)])
        except Unsupported as error:
            raise Unsupported(f"{goal}: {error}") from error

    def settled(self, data):
        """Search again whenever a further decision has to be kept, or a sign has to be tested first."""
        before = (len(self.helpers), len(self.definitions), self.size, dict(self.memo),
                  dict(self.shared), dict(self.uses))
        while True:
            try:
                return self.prove(*data)
            except Repeated:
                pass
            except Unsupported as stop:
                if not self.signs and "after Z.high(63n" in str(stop):
                    # A subtraction asks for the sign of a number that a test compares with zero.
                    self.signs = True
                elif self.remember and not self.literals:
                    # Most proofs don't need this, so it only runs after a failure.
                    self.literals = True
                elif self.remember and not self.sizes:
                    self.sizes = True
                else:
                    raise
            helpers, definitions, self.size, memo, shared, uses = before
            del self.helpers[helpers:], self.definitions[definitions:]
            self.memo, self.shared, self.uses = dict(memo), dict(shared), dict(uses)
            self.active, self.path, self.decided, self.facts = set(), [], {}, Facts()

    def decision(self, pivot):
        """The recorded outcome of a test that the path has already made."""
        if pivot not in self.decided:
            if self.remember:
                return (self.after_push(pivot) or self.ranked(pivot) or self.literal(pivot)
                        or self.read_text_part(pivot) or self.sized(pivot))
            return None
        self.keep(pivot)
        name, ctor, _ = self.facts[pivot]
        return pivot, Term("." + ctor), name

    def keep(self, *pivots):
        """Search again with these decisions as evidence, unless they already are."""
        lost = [p for p in pivots if p not in self.facts]
        if lost:
            if self.repeated.issuperset(lost):
                raise Unsupported("a kept decision was lost")
            self.repeated.update(lost)
            raise Repeated()

    def read_back(self, data):
        """The field that the last store replaced holds the stored value."""
        for t in (t for x in data for t in terms(x)) if self.remember else ():
            if t.name != "Semantics_3a_cell" or t.args[0].name != "Semantics_3a_row__at":
                continue
            (table, row), column = t.args[0].args, t.args[1]
            if table.name != "Semantics_3a_replaced" or table.args[1:3] != (row, column):
                continue
            value, inside = table.args[3], self.inside(table.args[0], row)
            if not inside:
                continue
            self.used_guards.add("edit")
            return t, value, f"E.read_back({', '.join(x.pretty() for x in table.args)}, {inside})"
        return None

    def cleared_bits(self, data):
        """Clearing constant bits in the source is a mask in the compiled code."""
        present = {t for x in data for t in terms(x)}
        for t in (t for x in data for t in terms(x)):
            if t.name != "Bits_3a_and__not" or t.args[0] != Term("#", (64,)) or t.args[2].name != "#":
                continue
            word, mask = t.args[1], t.args[2].args[0]
            keep = constant_bits(~mask & (1 << 64) - 1, 64)
            after = Term("Bits_3a_value", (Term("Bits_3a_intersect", (
                Term("Bits_3a_digits", (t.args[0], word)), keep)),))
            if after not in present:
                continue
            return t, after, (f"Equal.sym(Nat,{t.pretty()},{after.pretty()},"
                              f"B.and_not_bits(64n,{word.pretty()},{mask}n))")
        return None

    def compiled_slice(self, data):
        """Rewrite machine checks and the bounded difference for a text comparison."""
        if not self.compiled_text:
            return None
        for term in (t for t in terms(data[0]) if t.name in ("Wasm_3a_greater", "Semantics_3a_difference", "Cmp.is__le")):
            if term.name == "Wasm_3a_greater":
                self.used_guards.add("text-code")
                test = Term("Cmp.is__le", (Term("Nat.cmp", term.args),))
                return term, Term("Bool.not", (test,)), f"PartCode.greater({', '.join(a.pretty() for a in term.args)})"
            if term.name == "Cmp.is__le":
                check = term.args[0]
                if check.name == "Nat.cmp" and check.args[0].name == "Nat.add":
                    (at, size), total = check.args[0].args, check.args[1]
                    if size.name == "Nat.sub" and size.args[1] == at:
                        end = size.args[0]
                        order = Term("Nat.cmp", (at, end))
                        upper = Term("Nat.cmp", (end, total))
                        if all(self.decided.get(x) in ("LT", "EQ") for x in (order, upper)):
                            self.keep(order, upper)
                            self.used_guards.add("text-part")
                            before = f"(%{self.facts[order][0]} : {{True{{}} == Cmp.is_le(_) : Bool}} {{==}})"
                            within = f"(%{self.facts[upper][0]} : {{True{{}} == Cmp.is_le(_) : Bool}} {{==}})"
                            proof = (f"Part.part({self.spell(at)}, {self.spell(end)}, {self.spell(size)}, {self.spell(total)}, "
                                     f"{{==}}, {before}, {within})")
                            return term, Term(".True"), f"Equal.sym(Bool, {term.pretty()}, True{{}}, {proof})"
                continue
            width, end, at = term.args
            order = Term("Nat.cmp", (at, end))
            if width == Term("#", (64,)) and self.decided.get(order) in ("LT", "EQ"):
                self.keep(order)
                self.used_guards.add("text-code")
                accepted = f"(%{self.facts[order][0]} : {{True{{}} == Cmp.is_le(_) : Bool}} {{==}})"
                return term, Term("Nat.sub", (end, at)), f"PartCode.minus({end.pretty()}, {at.pretty()}, {accepted})"
        return None

    def read_text_part(self, pivot):
        """A literal byte before the end of a checked slice belongs to the text."""
        if not self.text_test:
            return None
        if pivot.name != "Nat.cmp" or pivot.args[0].name != "Nat.add":
            return None
        (at, i), total = pivot.args[0].args, pivot.args[1]
        if i.name != "#":
            return None
        for test, outcome in self.decided.items():
            if test.name != "Nat.cmp" or outcome != "EQ":
                continue
            difference, size = test.args
            if difference.name != "Nat.sub" or difference.args[1] != at or size.name != "#" or i.args[0] >= size.args[0]:
                continue
            end = difference.args[0]
            order = Term("Nat.cmp", (at, end))
            upper = Term("Nat.cmp", (end, total))
            if not all(self.decided.get(x) in ("LT", "EQ") for x in (order, upper)):
                continue
            self.keep(order, upper, test)
            self.used_guards.update(("literal", "text-part"))

            def accepted(key):
                return f"(%{self.facts[key][0]} : {{True{{}} == Cmp.is_le(_) : Bool}} {{==}})"

            same = f"Literal.equal({self.spell(difference)}, {size.pretty()}, {self.facts[test][0]})"
            within = (f"Part.part({self.spell(at)}, {self.spell(end)}, {self.spell(size)}, {self.spell(total)}, "
                      f"{same}, {accepted(order)}, {accepted(upper)})")
            inside = f"Part.inside({self.spell(at)}, {i.pretty()}, {self.spell(size)}, {self.spell(total)}, {{==}}, {within})"
            return pivot, Term(".LT"), f"Equal.sym(Cmp, {self.spell(pivot)}, LT{{}}, {inside})"
        return None

    def literal(self, pivot):
        """A test of a number that the path has found equal to a literal."""
        if not self.literals:
            return None
        parts = set(terms(pivot))
        for test, outcome in self.decided.items():
            if test.name != "Nat.cmp" or outcome != "EQ" or test.args[1].name != "#" or test.args[0] not in parts:
                continue
            number, value = test.args
            if mask := self.low_mask(pivot, number, value):
                self.keep(test)
                self.used_guards.add("literal")
                return pivot, Term(".True"), (f"Literal.mask(~number => {mask}, {number.pretty()}, {value.pretty()}, "
                                              f"{self.facts[test][0]}, Unit{{}}, Unit{{}}, Unit{{}})")
            after = self.simplify(subtracted(replace(pivot, number, value)))
            if after.name not in (".LT", ".EQ", ".GT", ".True", ".False"):
                continue
            self.keep(test)
            self.used_guards.add("literal")
            kind = "flag" if after.name in (".True", ".False") else "order"
            use = replace(pivot, number, abstract("number")).pretty()
            return pivot, after, f"Literal.{kind}(~number => {use}, {number.pretty()}, {value.pretty()}, {self.facts[test][0]})"
        return None

    def few_bits(self, width, value):
        """The proof that a number has at most `width` bits, from its form or from a decision, or None."""
        digit = Term("Bits_3a_disjoin", value.args) if value.name == "Bits_3a_word__or" else value
        if width >= 8 and (digit := proof_digits.marked(digit)):
            return f"Unfold.digit({width}n, {digit.pretty()}, {value.pretty()}, {{==}}, {{==}})"
        if value.name == "Bits_3a_masked" and value.args[0].name == value.args[2].name == "#":
            whole, mask = value.args[0].args[0], value.args[2].args[0]
            bits = mask.bit_length()
            # The kernel writes the mask in unary.
            if mask == (1 << bits) - 1 and bits <= min(width, whole, 8):
                self.used_guards.add("literal")
                return (f"Literal.masked({bits}n, {whole - bits}n, {width - bits}n, {width}n, "
                        f"{value.args[1].pretty()}, {value.pretty()}, {{==}}, {{==}})")
        if shift := proof_digits.shifted(value):
            count, whole = shift.args[0].args[0], shift.args[1]
            fact = self.few_bits(count + width, whole)
            return fact and f"Unfold.shifted({count}n, {width}n, {count + width}n, {whole.pretty()}, {{==}}, {fact})"
        for test, outcome in self.decided.items():
            if test.name == "Nat.cmp" and test.args[0] == value and outcome in ("LT", "EQ"):
                bound = test.args[1]
                if bound.name == "#" and bound.args[0] < 1 << min(width, 16):
                    self.keep(test)
                    return (f"Unfold.inside({width}n, {value.pretty()}, {bound.pretty()}, {outcome}{{}}, {{==}}, {{==}}, "
                            f"Equal.sym(Cmp, {outcome}{{}}, {test.pretty()}, {self.facts[test][0]}))")
            if test.name == "Signed_3a_high" and test.args[1] == value and outcome == "False" and test.args[0].name == "#":
                least = test.args[0].args[0]
                if least <= width:
                    self.keep(test)
                    clear = f"Equal.sym(Bool, False{{}}, {test.pretty()}, {self.facts[test][0]})"
                    return f"Unfold.wider({least}n, {width - least}n, {width}n, {value.pretty()}, {clear}, {{==}})"
        return None

    def unfilled(self, parts):
        """A shift to the right of a number without a sign fills nothing in."""
        for t in parts:
            if t.name != "Bits_3a_fill":
                continue
            sign = t.args[0]
            # In a short encoding the upper bound also rules out a sign
            # bit. Clear it first, so that the ordinary shift rule applies.
            if sign.name == "Signed_3a_high" and sign.args[0].name == "#":
                width, value = sign.args
                if fact := self.few_bits(width.args[0], value):
                    self.used_guards.add("unfold")
                    return sign, Term(".False"), f"Unfold.clear({width.pretty()}, {value.pretty()}, {fact})"
            if sign.name == ".False":
                self.used_guards.add("unfold")
                return t, t.args[3], f"Unfold.unsigned({', '.join(x.pretty() for x in t.args[1:])})"
        return None

    def sized(self, pivot):
        """A test that the number of bits of its number settles."""
        if not self.sizes:
            return None
        if step := self.unfilled(terms(pivot)):
            return step
        if (outcome := closed_test(pivot)) is not None:
            self.used_guards.add("literal")
            return pivot, Term(f".{outcome}"), f"Literal.closed({outcome}{{}}, {pivot.pretty()}, {{==}})"
        if pivot.name == "Signed_3a_high" and pivot.args[0].name == "#":
            if fact := self.few_bits(pivot.args[0].args[0], pivot.args[1]):
                self.used_guards.add("unfold")
                return pivot, Term(".False"), f"Unfold.clear({pivot.args[0].pretty()}, {pivot.args[1].pretty()}, {fact})"
        if pivot.name == "Nat.cmp" and pivot.args[1].name == "#":
            for test, outcome in self.decided.items():
                if test.name != "Signed_3a_high" or outcome != "True" or test.args[1] != pivot.args[0] or test.args[0].name != "#":
                    continue
                width, bound = test.args[0].args[0], pivot.args[1].args[0]
                # The kernel counts up to the power of two, so it has to be small.
                if width <= 16 and bound < 1 << width:
                    self.keep(test)
                    self.used_guards.add("literal")
                    return pivot, Term(".GT"), (f"Literal.wide({pivot.args[0].pretty()}, {bound}n, {width}n, "
                                                f"{self.facts[test][0]}, {{==}})")
        return None

    def small_number(self, data):
        """A number that fits where it is cut, or that the path has found equal to a small literal."""
        if not self.sizes:
            return None
        if step := self.unfilled(t for x in data for t in terms(x)):
            return step
        parts = dict.fromkeys(t for x in data for t in terms(x) if t.name in ARITHMETIC)
        for t in parts:
            if t.name == "Bits_3a_low" and t.args[0].name == "#" and (fact := self.few_bits(t.args[0].args[0], t.args[1])):
                self.used_guards.add("unfold")
                return t, t.args[1], f"Unfold.kept({t.args[0].pretty()}, {t.args[1].pretty()}, {fact})"
        for t in parts:
            if not variables(t) and (value := folded(t)).name == "#":
                self.used_guards.add("literal")
                return t, value, f"Literal.counted({value.pretty()}, {t.pretty()}, {{==}})"
        return self.literal_number(data, parts)

    def joins_questions(self, data, number, value):
        """Whether two questions to a callee become the same one with the literal for the number."""
        questions = {t for x in data for t in terms(x) if t.name == "Semantics_3a_recall"}
        return len({self.simplify(replace(q, number, value)) for q in questions}) < len(questions)

    def literal_number(self, data, parts=(), only=("Nat.cmp", "Signed_3a_compare")):
        """A number that the path has found equal to a literal, or arithmetic with it."""
        if not self.sizes:
            return None
        for test, outcome in self.decided.items():
            if test.name not in only or outcome != "EQ" or test.args[1].name != "#":
                continue
            number, value = test.args
            if test.name != "Nat.cmp" and not self.joins_questions(data, number, value):
                continue
            for t in (*parts, *({number: None} if any(number in set(terms(x)) for x in data) else ())):
                if number not in set(terms(t)):
                    continue
                after = self.simplify(folded(self.simplify(folded(replace(t, number, value)))))
                if after.name == "#":
                    self.keep(test)
                    self.used_guards.add("literal")
                    use = replace(t, number, abstract("number")).pretty()
                    fact = self.facts[test][0]
                    if test.name != "Nat.cmp":
                        fact = f"Literal.signed({number.pretty()}, {value.pretty()}, {fact})"
                    return t, after, f"Literal.number(~number => {use}, {number.pretty()}, {value.pretty()}, {fact})"
        return None

    def low_mask(self, pivot, number, value):
        """The shift count in the overflow test of `(1 << count) - 1`, if it is below 63."""
        one, word = Term("#", (1,)), Term("#", (64,))
        if (pivot.name != "Semantics_3a_safe" or pivot.args[0].name != ".Semantics_3a_Minus"
                or pivot.args[1] != Term("#", (63,)) or pivot.args[3] != one):
            return None
        shifted = pivot.args[2]
        if shifted.name != "Bits_3a_low" or shifted.args[0] != word or shifted.args[1].name != "Bits_3a_shift":
            return None
        count, base = shifted.args[1].args
        if base != one or count.name != "Bits_3a_low" or count.args[0] != Term("#", (6,)):
            return None
        width = self.simplify(subtracted(replace(count.args[1], number, value)))
        if width.name != "#" or not 0 <= width.args[0] < 63:
            return None
        return replace(count.args[1], number, abstract("number")).pretty()

    def after_push(self, pivot):
        """Use a bound from before a push to justify indexing the resulting table."""
        if pivot.name == "Nat.cmp":
            index, size = pivot.args
        elif (pivot.name == "Semantics_3a_safe" and pivot.args[0].name == ".Semantics_3a_Minus"
              and pivot.args[1] == Term("#", (63,)) and pivot.args[3] == Term("#", (1,))):
            index, size = None, pivot.args[2]
        else:
            return None
        if size.name != "Semantics_3a_rows" or size.args[0].name != "Semantics_3a_extend__cells":
            return None
        rows, cells = size.args[0].args
        length = Term("Semantics_3a_rows", (rows,))
        if index is None:
            sign = Term("Signed_3a_high", (pivot.args[1], Term(".Succ", (length,))))
            if self.decided.get(sign) != "False":
                return None
            self.keep(sign)
            self.used_guards.add("appended")
            return pivot, Term(".True"), f"Appended.last({rows.pretty()}, {cells.pretty()}, {self.facts[sign][0]})"
        old = Term("Nat.cmp", (index, length))
        if self.decided.get(old) != "LT":
            return None
        self.keep(old)
        self.used_guards.add("edit")
        return pivot, Term(".LT"), f"E.retained({rows.pretty()}, {cells.pretty()}, {index.pretty()}, {self.facts[old][0]})"

    def ranked(self, pivot):
        """An index that passed a signed check of both ends is a row number."""
        if pivot.name != "Nat.cmp":
            return None
        index, size = pivot.args
        lower = Term("Signed_3a_compare", (index, Term("#", (0,))))
        upper = Term("Signed_3a_compare", (index, size))
        # An i32 index can have passed the lower check before it was widened.
        narrow = None
        if lower not in self.decided and index.name == "Bits_3a_extend" and index.args[:2] == (Term("#", (31,)), Term("#", (32,))):
            narrow = Term("Signed_3a_compare32", (index.args[2], Term("#", (0,))))
        if self.decided.get(narrow or lower) not in ("EQ", "GT") or self.decided.get(upper) != "LT":
            return None
        self.keep(narrow or lower, upper)
        self.used_guards.add("edit")
        first, ctor, _ = self.facts[narrow or lower]
        if narrow:
            self.used_guards.add("D.zero")
            first = (f"Equal.trans(Cmp, {ctor}{{}}, {narrow.pretty()}, {lower.pretty()}, {first}, "
                     f"D.zero({index.args[2].pretty()}))")
        return pivot, Term(".LT"), (f"E.ranked_from({ctor}{{}}, {index.pretty()}, {size.pretty()}, {{==}}, "
                                    f"{first}, {self.facts[upper][0]})")

    def known(self):
        # Use the same names for shared answers in an assumption as
        # in the test. Expanding each earlier call here can make a
        # single parameter larger than the entire remaining proof.
        return [f"+{name}: {{{ctor}{{}} == {self.render(pivot) if self.share_facts or self.compiled_text else pivot.pretty()} : {kind}}}"
                for pivot, (name, ctor, kind) in self.facts.needed().items()]

    def probe_call(self, data):
        """Apply the probe induction to the guard and the guarded call.

        Start at the initial hash. The lemma fixes both walk bodies.
        Its hypotheses compare only fields the walk uses, so dependency
        writes are allowed between the two probes.
        """
        if self.prefix != "calls" or len(data) != 2:
            return
        left, right = data
        choose = "Semantics_3a_choose"
        fault = Term(".Semantics_3a_Fault")
        stage = "Semantics_3a_stage"
        if (left.name != choose or right.name != choose or left.args[0] != right.args[0]
                or left.args[2] != fault or right.args[2] != fault):
            return
        root, call, _ = left.args
        yes = right.args[1]
        if (yes.name != ".Semantics_3a_Good" or call.name != stage or call.args[0] != Term(".True")
                or call.args[1].name != choose or call.args[1].args[1:] != (yes, fault)):
            return
        other = call.args[1].args[0]

        if root.name != stage or other.name != stage or root.args[1] != other.args[1]:
            return
        v = root.args[1]

        def find(t):
            if t.name == "Goose_3a_execute" and t.args[0].name == "Goose_3a_walk":
                return t
            if t.name != "#":
                for child in t.args:
                    if found := find(child):
                        return found

        root, other = find(root), find(other)
        if not root or not other or root.args[0].args[0] != other.args[0].args[0]:
            return
        n = root.args[0].args[0]
        # The first visit is already unfolded inside both continuations.
        envs = []
        for term, slot in ((root, 4), (other, 16)):
            x, env, policy = term.args
            if (env.name != ".Goose_3a_Bind" or policy != Term(".Semantics_3a_Exact")
                    or x.args[1] != Term("#", (slot,)) or env.args[0] != x.args[1]
                    or env.args[2].name != ".Goose_3a_Bind"):
                return
            envs.append(env.args[2].args[2])
        a, b = envs

        def key(term, env):
            body = term.args[0].args[3]
            if body.name != ".Goose_3a_Let" or body.args[2].name != ".Goose_3a_Binary":
                raise Unsupported("unexpected probe key")
            expr = body.args[2].args[2]
            return self.simplify(Term("Goose_3a_execute", (expr, env, term.args[2])))

        self.used_guards.add("probe")
        same = self.prove(key(root, a), key(other, b))
        values = [self.render(t) for t in (n, a, b, v, yes.args[0])]
        return "Probe.initial(" + ", ".join([*values, "{==}", "{==}", "{==}", same, "{==}"]) + ")"

    def prove(self, *data):
        if self.probe:
            if lemma := self.probe_call(data):
                return lemma
            if len(data) == 1 and data[0].name == "Semantics_3a_choose":
                guard, yes, no = data[0].args
                if guard.name == "RowEdit_3a_met" and yes.name == no.name == ".Semantics_3a_Good" and not self.predicate:
                    self.used_guards.add("probe")
                    values = (guard.args[0], yes.args[0], no.args[0])
                    return "Probe.selected(" + ", ".join(self.render(t) for t in values) + ")"
        # A visible Good supplies an existential witness even when its
        # payload is an arbitrary expression in the theorem parameters.
        if len(data) == 1 and data[0].name == ".Semantics_3a_Good":
            answer = data[0].args[0]
            if not self.predicate:
                return f"({self.render(answer) if self.compact else answer.pretty()},{{==}})"
            if answer.name == ".Semantics_3a_Bit":
                return f"({answer.args[0].pretty()},{{==}})"
        for needed, arguments in self.memo.get(data, ()):
            if all(self.facts.get(pivot) and self.facts.get(pivot)[1:] == kept for pivot, kept in needed.items()):
                return arguments([self.facts[pivot][0] for pivot in needed])
        if len(data) == 2 and (data[0] == data[1] or self.same(*data)):
            return "{==}"
        if data in self.active or len(self.active) > (128 if self.remember else 32) or len(self.memo) > (3000 if self.remember else 160):
            raise Unsupported("branch budget exhausted")
        self.active.add(data)
        for t in data:
            self.count(t)
        # A lemma takes the facts that its proof reads, so that paths which differ in other facts share it.
        self.facts.open(everything=not self.remember)
        try:
            name, args, tail = self.lemma(data)
        finally:
            needed = {pivot: self.facts.get(pivot)[1:] for pivot in self.facts.close()}
        self.size += len(self.helpers[-1])
        if self.size > (6_000_000 if self.remember else 800_000):
            raise Unsupported("proof generation limit reached")
        self.active.remove(data)

        def arguments(facts):
            return name + "(" + ", ".join([*args, *facts, *tail]) + ")"

        self.memo.setdefault(data, []).append((needed, arguments))
        return arguments([self.facts[pivot][0] for pivot in needed])

    def header(self, data):
        """The parameters of a lemma: numbers and tables, then what the path has settled."""
        needed = self.facts.needed()
        scope = {a[1:] for x in (*data, *needed) for a in variables(x)}
        args = [k for k in self.params if k in scope]
        binders = ", ".join([*(f"+{k}: {self.params[k]}" for k in args), *self.known()])
        return binders and binders + ", ", args

    def lemma(self, data):
        """Add the proof of a goal, and give its name and its arguments before and after the facts."""
        coverage = None
        flags = self.compared_flags(data)
        aligned = (self.compiled_slice(data) or self.written_flag(data) or self.byte_read(data) or self.row_edit(data) or self.read_back(data)
                   or self.cleared_bits(data) or self.sign_flip(data) or self.appended_end(data))
        # Equal numbers in the questions to a callee make them the same question.
        aligned = aligned or self.literal_number(data, only=("Signed_3a_compare",))
        if not flags and not aligned:
            # Finish what the path already settles on either side first, so
            # that later splits don't repeat those steps in every branch.
            pivot = next((t for x in data for t in terms(x)
                          if t in self.decided and t not in self.question_flags), None) if self.remember else None
            try:
                pivot, kind, cases = (pivot, None, ()) if pivot else self.pivot(data[::-1] if self.compiled_text else data)
            except Unsupported:
                # The sides can differ in how they group bytes, or wait for a test of another form.
                pivot, aligned = None, self.small_number(data) or self.joined_bytes(data)
                if not aligned:
                    pivot, kind, cases = self.open_test(data), "Bool", ["True", "False"]
                    if pivot is None:
                        raise
            if pivot and pivot.name.startswith("$") and self.sizes:
                aligned = self.small_number(data) or self.joined_bytes(data)
            # A length test can see the same literal bytes appended in
            # two steps in the body and in one step in the entry guard.
            # Prove associativity early only when the goal actually
            # contains both ways to group these bytes.
            if pivot and pivot.name == "Nat.cmp" and pivot.args[1].name == "Semantics_3a_count":
                data_bytes = pivot.args[1].args[0]
                if (data_bytes.name == "Semantics_3a_concat"
                        and data_bytes.args[0].name == "Semantics_3a_concat"
                        and proof_callees.literal(data_bytes.args[0].args[1])
                        and proof_callees.literal(data_bytes.args[1])):
                    # The other grouping can already have been tested
                    # and removed from both sides of this branch.
                    related = (*data, *self.decided) if self.share_facts else data
                    aligned = self.joined_bytes((data_bytes,), other=related)
            # A test that still holds a choice takes another form once the choice is made.
            choice = next((t.args[1] for t in terms(pivot) if t.name == "Bool.pick" and self.params.get(t.args[1].name[1:]) == "Bool"),
                          None) if pivot and self.remember else None
            if choice and pivot not in self.decided:
                pivot, kind, cases = choice, "Bool", ["True", "False"]
            aligned = aligned or self.decision(pivot)
            if not aligned:
                # A stored row is found by the bare comparison, which ranked() settles.
                coverage = self.bounds(data, pivot) if self.prefix != "part" and not self.remember else None
                aligned = self.linked_zero(data, pivot) if not coverage else None
        if flags:
            return self.flag_cases(data, flags)
        elif coverage:
            binders, args = self.header(data)
            return self.covered(data, binders, args, *coverage)
        elif aligned:
            goal, steps, rest = self.statement([self.render(x) for x in data]), [], data
            while aligned:
                before, after, lemma = aligned
                hole = {"_": "List<&2,Nat>"} if before.name == "Semantics_3a_concat" else {}
                if self.continuations is not None:
                    # The motive may need to share the same continuation
                    # with a comparison or safety test abstracted out.
                    if before.name in ("Nat.cmp", "Signed_3a_compare", "Signed_3a_compare32"):
                        hole = {"_": "Cmp"}
                    elif before.name in ("Semantics_3a_safe", "Signed_3a_high"):
                        hole = {"_": "Bool"}
                # A row count can recur inside every condition of the next
                # flag store. Share these terms across the rewrite as well.
                if self.flag_stores and before.name == "Semantics_3a_rows":
                    hole = {"_": "Nat"}
                motive = self.statement([self.render(replace(x, before, abstract("_")), **hole) for x in rest])
                steps.append(f"  %{lemma} : {motive}\n")
                rest = tuple(self.simplify(replace(x, before, after)) for x in rest)
                # Stores that follow each other don't need a goal of their own in between.
                aligned = self.found_row(rest) if self.remember and lemma.startswith("E.present(") else None
            proof = self.prove(*rest)
            binders, args = self.header(data)
            name = self.prefix + str(len(self.helpers))
            self.helpers.append(
                f"def {name}({binders.removesuffix(', ')}) ->\n  {goal}:\n{''.join(steps)}  {proof}"
            )
            return name, args, []
        else:
            goal = [self.render(self.specialize(x, pivot, abstract("decision")), decision=kind) for x in data]
            body = []
            kept = pivot in self.repeated
            fact = f"f{len(self.facts)}"
            # No number is below zero, so this case needs no search.
            floor = pivot.name == "Nat.cmp" and pivot.args[1] == Term("#", (0,))
            if floor:
                if BELOW_ZERO not in self.definitions:
                    self.definitions.append(BELOW_ZERO)
                below = [self.render(replace(x, pivot, Term(".LT"))) for x in data]
                body.append(f"    case LT{{}}:\n      belowZero({self.statement(below)}, {self.spell(pivot.args[0])}, {fact})")
                cases = [c for c in cases if c != "LT"]
            for ctor in cases:
                specialized = tuple(
                    self.simplify(self.specialize(x, pivot, Term("." + ctor))) for x in data
                )
                self.path.append(f"{pivot.brief()[:160]} = {ctor}")
                self.decided[pivot] = ctor
                if kept:
                    self.facts[pivot] = fact, ctor, kind
                proof = self.prove(*specialized)
                self.facts.pop(pivot, None)
                del self.decided[pivot]
                self.path.pop()
                body.append(f"    case {ctor}{{}}:\n      {proof}")
            binders, args = self.header(data)
            name = self.prefix + str(len(self.helpers))
            evidence = f", +{fact}: {{decision == {self.spell(pivot)} : {kind}}}" if kept or floor else ""
            self.helpers.append(
                f"def {name}({binders}decision: {kind}{evidence}) ->\n  {self.statement(goal)}:\n  match decision:\n"
                + "\n".join(body)
            )
            return name, args, [self.spell(pivot), *(["{==}"] if kept or floor else [])]


WRITTEN_FLAG = """def written_flag(+b: Bool) ->
  {S.word(Bool.pick(Nat,b,1n,0n)) == S.choose(S.bit(b),S.word(1n),S.word(0n)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}"""


SIGN = """def signs(+below: Bool, +x: Nat) -> {Bool.pick(Cmp,below,LT{},Nat.cmp(x,0n)) == Z.order(below,False{},x,0n) : Cmp}:
  match below:
    case True{}: {==}
    case False{}: {==}

def signOf(+x: Nat) -> {Bool.pick(Cmp,Z.high(63n,x),LT{},Nat.cmp(x,0n)) == Z.compare(x,0n) : Cmp}:
  signs(Z.high(63n,x),x)"""
BELOW_ZERO = """def Above(order: Cmp) -> Type:
  match order:
    case LT{}: Empty
    case EQ{}: Unit
    case GT{}: Unit

def above(x: Nat) -> Above(Nat.cmp(x,0n)):
  match x:
    case 0n: Unit{}
    case 1n+n: Unit{}

def belowZero(-T: Type, +x: Nat, +order: {LT{} == Nat.cmp(x,0n) : Cmp}) -> T:
  Empty.absurd(T,%Equal.sym(Cmp,LT{},Nat.cmp(x,0n),order) : Above(_) above(x))"""


IMPORTS = """import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Capture.bend as C
"""


def pushes_after_edits(capture):
    """A straight-line run revising several tables beside a push."""
    root = capture.evidence["functions"][0]
    # Split W.run only. Larger layouts use W.run_steady, and reports
    # and constructed results have their own observations.
    return bool(capture.projected and not capture.results and not capture.emission and capture.report is None
                and not capture.built and not root.get("idle_loops")
                and capture.keyed and len(capture.keyed) <= 4 and root.get("pushes")
                and len(set(capture.keyed).difference(root["pushes"])) > 1)


def prints(capture):
    return bool(capture.projected and capture.writer and capture.known)


def writes_record(capture):
    """An update of single fields and existing rows of one record, without loops or pushes."""
    root = capture.evidence["functions"][0]
    return prints(capture) or bool(capture.projected
                and (capture.receiver is not None if capture.results else capture.keyed is not None)
                and not root.get("idle_loops") and not root.get("pushes") and not capture.emission) or (
                    edits_table(capture) or stepwise(capture))


def edits_table(capture):
    """A function without a result, loops or pushes that changes the rows or the length of one table."""
    root = capture.evidence["functions"][0]
    return bool(capture.projected and not capture.results and not capture.writer and not capture.emission and not capture.link
                and (capture.revision is not None and len(capture.fields) == 1 or capture.resized and capture.lists is None)
                and "G.Clear{" not in "".join(capture.definitions) and not root.get("pushes") and not root.get("idle_loops")
                and walk_parameter(root) is None and len(capture.records) == 1)


def stepwise(capture):
    """A function that was read one statement at a time, with the callees that write its record."""
    return bool(capture.emission and capture.emission.get("procedure"))


def compares_slice(capture):
    """Inline a frozen byte comparison that reads from a second, variable slice."""
    return any(f["function"] == "same_bytes" and "slice_id" in f and "frozen_slice_id" in f
               for f in capture.evidence["functions"] if not f.get("known"))


def copies_flags(capture):
    """A row copies several Boolean fields before the same record is revised."""
    return (any("G.Revise{" in body for body in capture.definitions)
            and sum(body.count("G.RowCell{G.If{") for body in capture.definitions) > 1)


def fits_table(emission):
    """A stepwise procedure that can give a table another length."""
    return bool(emission and emission.get("procedure") and emission.get("steps") and emission.get("fits"))


def eligible(capture, contracts):
    """Keep the specialized arithmetic lemmas for simple guarded reads."""
    if capture.report is not None:
        return not (contracts and contracts.calls and not contracts.entry)
    if capture.built:
        return not (contracts and contracts.calls) or "local" in capture.built and bool(contracts.entry)
    if writes_record(capture):
        return True
    root = capture.evidence["functions"][0]
    if capture.projected and capture.keyed is not None and not capture.results and root.get("pushes") and not (
            root.get("idle_loops") or capture.emission):
        return True
    # Two fields packed into one word, as in a hash.
    if capture.projected and not capture.tables and any("S.Join{" in d for d in capture.definitions):
        return True
    if (
        not (capture.tables or capture.arithmetic
             or any("G.CheckedSigned{6n," in d or "G.Ctz64{" in d for d in capture.definitions))
        or not capture.results
        or capture.product
        or capture.reference
        or 12 in capture.parameters
        or (contracts and contracts.calls and not contracts.entry)
    ):
        return False
    # Cleared bits need the two spellings that cleared_bits() joins.
    if any("S.AndNot64{" in d for d in capture.definitions):
        return True
    # The simple rules expect the words of a table that the record holds itself.
    if any("through" in field and "reference" not in field
           for record in projected_records(capture.evidence["functions"][0]) for field in record["observed"]):
        return True
    # A signed widening after a table lookup must stay inside the
    # successful branch. The simple row lemma assumes an unchanged word.
    # Returning an i32 column as i64 inserts a widening without a cast node.
    if any("G.Return{G.Widen32{G.Column{" in body for body in capture.definitions):
        return True
    types = {n["id"]: n["type_id"] for n in capture.evidence["nodes"]}
    if any(n["kind"] == 45 and n["type_id"] == 5 and types.get(n["left"]) == 4
           for n in capture.evidence["nodes"]):
        return True
    if not proof_search.indexed(capture):
        return True
    root = capture.definitions[-1].split("G.Block{", 1)[1]
    # A single argument does not imply a single row. The same helper
    # may be called on the parent and signed child identifiers.
    linked = contracts and contracts.calls and re.search(r"G.Let\{\d+n, G.Widen32\{G.Member\{", root)
    return contracts and contracts.entry and (root.startswith("G.Let{") or bool(linked))


def inspect(bend, run, source, modules, expected):
    return Book(printed(bend, run, source, modules, expected))


def printed(bend, run, source, modules, expected, *, share_numbers=False):
    """Ask the ordinary elaborator for the computational terms only."""
    with tempfile.TemporaryDirectory() as temp:
        dest = Path(temp)
        for name in ("Goose", "Semantics", "Bits", "Signed", "Contracts", "Wasm", "RowEdit", "NarrowSum",
                     "Arithmetic", "Bounds", "Complement", "Groups", "Leb", "Guard", "Mask", "Refine", "Residue", "Shift",
                     "Slices", "ListLinks", "Token", "ProcedureRun"):
            shutil.copyfile(source / f"{name}.bend", dest / f"{name}.bend")
        (dest / "Capture.bend").write_text(modules["Capture.bend"])
        imports = IMPORTS + "import ./RowEdit.bend as RowEdit\n"
        if "Model.bend" in modules:
            (dest / "Model.bend").write_bytes(modules["Model.bend"])
            imports += "import ./Model.bend as M\n"
        if "Requires.bend" in modules:
            (dest / "Requires.bend").write_text(modules["Requires.bend"])
            imports += "import ./Requires.bend as Requires\n"
        if "Target.bend" in modules:
            # Drop encoding laws and unrecovered proof holes. Use only
            # the emitted instruction bodies and the argument layout.
            # Keep the finite leaves of nested queries and the executable
            # fragments of split encodings, without any byte proofs.
            code = re.findall(
                r"^def (?:(?:code|callee\d+)(?:_(?:first|second|part\d+|rest\d+))?|return\d+|inputs|plan)"
                r"\(.*\n(?:  .*\n)+",
                modules["Target.bend"],
                re.MULTILINE,
            )
            program = (
                "import Base\nimport ./Wasm.bend as W\nimport ./Semantics.bend as S\n\n"
                + "\n".join(code)
            )
            # Every occurrence of a module offset otherwise becomes another
            # unary numeral, even in this temporary program for the search.
            if share_numbers:
                program = named_numbers(program, None)
            (dest / "Target.bend").write_text(program)
            imports += "import ./Target.bend as Target\nimport ./ProcedureRun.bend as ProcedureRun\n"
        if expected is not None:
            imports += f"\ndef expected() -> G.Expr:\n  {expected}\n"
        (dest / "Inspect.bend").write_text(imports)
        return exported(bend, run, dest)


def named_numbers(script, last="def ran(", *, keep_through=None, minimum=None):
    """Give each larger number a name. BendTT writes a number in unary at every place where it occurs.

    The lemmas from `last` on keep their numbers. Their statements name the runner
    with the arguments of Target.bend, and the kernel sees that two runs are
    the same without running them only when the arguments are spelled alike.
    With a bound on those arguments the larger internal offsets can keep
    their names all the way through the final lemma. For smaller repeated
    literals the caller can lower the naming threshold with `minimum`.
    """
    found = {}

    def name(match):
        if minimum is not None and int(match[1]) < minimum:
            return match[0]
        found[int(match[1])] = f"k{match[1]}"
        return f"k{match[1]}()"

    lines = script.split("\n")
    start = next(i for i, line in enumerate(lines) if line.startswith("def "))
    end = len(lines) if last is None else next(i for i, line in enumerate(lines) if line.startswith(last))
    literal = r"\b(\d{2,})n\b(?!\+)" if minimum is None else r"\b(\d+)n\b(?!\+)"
    body = re.sub(literal, name, "\n".join(lines[start:end]))
    tail = lines[end:]
    if keep_through is not None:
        tail = [re.sub(literal, lambda m: m[0] if int(m[1]) <= keep_through else name(m), "\n".join(tail))]
    numbers = [f"def k{n}() -> Nat:\n  {n}n\n" for n in sorted(found)]
    return "\n".join([*lines[:start], *numbers, body, *tail])


# The modules with the lemmas of each kind of step.
LEMMAS = {
    "text-part": "import ./TextPart.bend as Part\n",
    "text-code": "import ./TextPartCode.bend as PartCode\n",
    "same": "import ./Tables.bend as T\n",
    "shift": "import ./Trailing.bend as Trailing\n",
    "decimal": "import ./DecimalGuard.bend as Digit\n",
    "unsigned": "import ./Unsigned.bend as U\n",
    "D.zero": "import ./LinkedGuard.bend as D\n",
    "byte": "import ./QueryByte.bend as Y\n",
    "unfold": "import ./Unfolding.bend as Unfold\n",
    "literal": "import ./KnownNumber.bend as Literal\n",
    "edit": "import ./RowEdit.bend as E\n",
    "appended": "import ./Appended.bend as Appended\n",
    "bytes": "import ./Parts.bend as Parts\n",
    "view": "import ./ReturnedSlice.bend as Sl\n",
    "constant": "import ./ConstantCall.bend as Constant\n",
}


def lemmas_of(guards):
    return "".join(line for guard, line in LEMMAS.items() if guard in guards)


# Replacing the result of a nested run inside W.land_whole avoids running
# the callee once for each field the caller needs. A block plan cannot be
# the Arrived plan of a separately proved call.
LENT = """def lent(+depth: Nat, +fuel: Nat, +r: Nat, +fields: W.Slot, +keys: List<&2,Nat>, +m: Nat, +limit: Nat,
         +want: List<&2,Nat>, +inner: List<&2,Nat>, +free: List<&2,Nat>, +k: Nat,
         +inside: W.Plan, +next: W.Plan, +after: W.Plan, +fn: W.Code, +input: W.Locals,
         +s: W.Stack, +ls: W.Locals, +top: Nat, +room: Nat, +code: W.Code, +plan: W.Plan, +rest: List<&2,W.Route>,
         +to: S.Value, +n: Nat, size: {n == Nat.add(W.code_size(fn),W.plan_size(W.Within{inside,next})) : Nat},
         run: {W.procedure_run(depth,n,W.Walk{W.Resting{W.EmptyStack{},input,0n,k},fn,W.Within{inside,next},Nil{}},
                      r,W.borrowed_fields(fields,want,free),inner,m,Nat.sub(limit,top)) == to : S.Value}) ->
  {W.procedure_run(1n+depth,1n+fuel,W.Walk{W.Starting{W.LendWhole{want,inner,free,k,W.Within{inside,next},after},
                    fn,input,s,ls,top,room},code,plan,rest},r,fields,keys,m,limit) ==
   W.procedure_run(1n+depth,fuel,W.Walk{W.Back{W.land_whole(to,fields,want,free,s),ls,top,room},code,plan,rest},
                    r,fields,keys,m,limit) : S.Value}:
  %P.spelled(depth,fn,input,m,W.Within{inside,next},inner,k,Nat.sub(limit,top),r,W.borrowed_fields(fields,want,free),
             n,fn,input,W.Within{inside,next},to,size,{==},{==},{==},run) :
    {W.procedure_run(1n+depth,1n+fuel,W.Walk{W.Starting{W.LendWhole{want,inner,free,k,W.Within{inside,next},after},
                    fn,input,s,ls,top,room},code,plan,rest},r,fields,keys,m,limit) ==
     W.procedure_run(1n+depth,fuel,W.Walk{W.Back{W.land_whole(_,fields,want,free,s),ls,top,room},code,plan,rest},
                    r,fields,keys,m,limit) : S.Value}
  {==}"""


class ClearSections(Sections):
    """Keep the plan's stretches between table clears, sharing their repeated calls and records."""

    def boundary(self, state, plan):
        # Switching to the next table refreshes every local address. Start
        # with the last update proved, so it needn't run again at each one.
        if state.name == ".Wasm_3a_Resting":
            return plan.name in (".Wasm_3a_Switch", ".Wasm_3a_LendWhole")
        # A turn that gives the callee its record gets a proof of its own.
        return state.name in (".Wasm_3a_Starting", ".Wasm_3a_Back")

    def turn_proof(self, at, walk, frame, following):
        state = walk.args[0]
        if state.name != ".Wasm_3a_Starting" or state.args[0].name != ".Wasm_3a_LendWhole":
            return super().turn_proof(at, walk, frame, following)
        call, body, inputs, stack, locals_, top, room = state.args
        want, inner, free, spare, plan, after = call.args
        if plan.name != ".Wasm_3a_Within":
            return super().turn_proof(at, walk, frame, following)
        depth, record, fields, keys, m, limit = frame
        if depth.name != "#" or depth.args[0] == 0:
            raise Unsupported("a call needs another level of the procedure")
        if LENT not in self.helpers:
            self.helpers.append(LENT)

        # The callee starts above this frame with just its borrowed cells.
        remaining = Term("#", (depth.args[0] - 1,))
        lent = Term("Wasm_3a_borrowed__fields", (fields, want, free))
        written = (remaining, record, lent, inner, m, Term("Nat.sub", (limit, top)))
        child_frame = tuple(self.book.quote(self.book.unquote(term)) for term in written)
        first = Term(".Wasm_3a_Resting", (Term(".Wasm_3a_EmptyStack"), inputs, Term("#", (0,)), spare))
        child = Term(".Wasm_3a_Walk", (first, body, plan, Term(".Nil")))
        size = Term("Nat.add", (Term("Wasm_3a_code__size", (body,)), Term("Wasm_3a_plan__size", (plan,))))
        turns = self.book.quote(self.book.unquote(size)).args[0]
        here = self.count
        proof, result = self.prove(turns, child, child_frame)

        # Relate the first section to the literal call with variable fuel.
        # The kernel can then check their inputs without running the callee.
        count = self.fuel(turns)
        run = lambda n: self.run(n, self.spell(child), written).pretty()
        named = lambda n: self.standing(here, n, child, child_frame).pretty()
        total = f"Nat.add(W.code_size({self.named(body).pretty()}),W.plan_size({plan.pretty()}))"
        self.helpers += [
            f"def size{here}() -> {{{count.pretty()} == {total} : Nat}}:\n  {{==}}",
            f"def opens{here}({self.binders}, +n: Nat) ->\n  {{{run(Term('$n'))} ==\n    {named(Term('$n'))} : S.Value}}:\n  {{==}}",
            f"def child{here}({self.binders}) ->\n  {{{run(count)} == {result.pretty()} : S.Value}}:\n"
            f"  Equal.trans(S.Value,{run(count)},\n    {named(count)},\n    {result.pretty()},\n"
            f"    opens{here}({self.args},{count.pretty()}),{proof})"]
        parts = (remaining, Term("$fuel"), record, fields, keys, m, limit, want, inner, free, spare,
                 *plan.args, after, self.named(body), inputs, stack, locals_, top, room, *self.spell(walk).args[1:], result, count)
        # Expose both ends of the parent step with *variable* fuel too.
        # Converting the first walk after supplying one turn would run
        # the child before the proof of that run can be applied.
        (back, place), = following
        n, fuel = Term("$n"), Term("$fuel")
        raw = self.spell(walk)
        landing = Term("Wasm_3a_land__whole", (result, fields, want, free, stack))
        landed = Term(".Wasm_3a_Back", (landing, locals_, top, room))
        resume = Term(".Wasm_3a_Walk", (landed, *raw.args[1:]))
        end = lambda left: self.standing(place, left, back.args[2], (back.args[0], *back.args[3:])).pretty()
        start = lambda left: self.run(left, raw, frame).pretty()
        self.helpers += [
            f"def calling{here}({self.binders}, +n: Nat) ->\n  {{{start(n)} ==\n"
            f"    {self.standing(at, n, walk, frame).pretty()} : S.Value}}:\n  {{==}}",
            f"def resumed{here}({self.binders}, +n: Nat) ->\n  {{{self.run(n, resume, frame).pretty()} ==\n"
            f"    {end(n)} : S.Value}}:\n  {{==}}"]
        return (f"%calling{here}({self.args},1n+fuel) : {{_ == {end(fuel)} : S.Value}}\n"
                f"  %resumed{here}({self.args},fuel) : {{{start(Term('.Succ', (fuel,)))} == _ : S.Value}}\n"
                f"  lent({', '.join(t.pretty() for t in parts)},size{here}(),child{here}({self.args}))")

    def shorten(self, code):
        for node in terms(code):
            if node.name == ".Wasm_3a_Call":
                self.named(node.args[2])
        return code

    def walk_body(self, shape):
        # A local can hold an address into any field. Each such address
        # carries the same updated record, with all its table pointers.
        for node in terms(shape):
            if node.name == ".Wasm_3a_Record":
                fields = node.args[2]
                return f"+cells = {fields.pretty()}\n  {replace(shape, fields, Term('$cells')).pretty()}"
        return shape.pretty()


# The staged source proof has already produced this exact record. A
# successful evaluation keeps its value at every modulus (Refine.returned).
PRESERVED = """def preserved(+tree: G.Expr, +env: G.Env, +m: Nat, +a: S.Atom,
              p: {S.Good{a} == G.eval(tree,env,S.Exact{}) : S.Value}) ->
  {S.Good{a} == G.eval(tree,env,S.Modulo{m}) : S.Value}:
  Equal.sym(S.Value, G.eval(tree,env,S.Modulo{m}), S.Good{a},
    R.returned(tree,env,m,a,Equal.sym(S.Value,S.Good{a},G.eval(tree,env,S.Exact{}),p)))"""


def execution(book, capture, wasm, target, *, compact=False, share_updates=False, inline_row=False, stride=1):
    """Compare the compiled body with the source on every path."""
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = list(params)
    # Execution is unconditional. Even on excluded rows, both
    # machines must agree, including agreement on a fault.
    reporter = wasm.get("report")
    images = [f"image{i}" for i, _ in enumerate(wasm.get("static_views", []))] if reporter is not None else []
    views = [f"ptr{i}" for i, t in enumerate(capture.parameters) if t == 12] if reporter is not None or stepwise(capture) else []
    vs = [*names, *views, *capture.record_pointers, *capture.table_pointers, *images, *(["dest"] if capture.built else [])]
    if stated := re.search(r"^def inputs\((.*)\) -> W\.Locals:$", target or "", re.M):
        # The goal also names the address of every slice, wherever it stands.
        vs = re.findall(r"(\w+): ", stated[1])
    if wide_clear(capture) and "W.Between{" not in target:
        return cleared(book, capture, wasm, params, vs)
    ps = [*vs, "m"]
    pushing = pushes_after_edits(capture)
    inline_test = compares_slice(capture)
    machine = Search(book, {**dict.fromkeys(ps, "Nat"), **params}, "part", capture.predicate,
                     remember=writes_record(capture) or pushing or inline_test, share_stages=pushing,
                     share_records=compact and not share_updates,
                     probe=vector_probe(capture.evidence),
                     flag_stores=stepwise(capture) and copies_flags(capture), share_updates=share_updates)
    machine.text_test = machine.compiled_text = inline_test
    machine.compact |= inline_test
    modulus = abstract("m")
    locals_ = book.invoke("Target_3a_inputs", tuple(map(abstract, vs)))
    code = book.invoke("Target_3a_code", ())
    if proof_callees.applies(capture, wasm) and not inline_row:
        return called(book, capture, wasm, target, machine, names, vs)
    blocks = BlockRuns.split(book, code, locals_, modulus) if pushing else None
    # The unjoined target's result is precisely the value at the end of
    # the staged walk. A joined procedure still needs split_records.
    reuse = (compact and capture.emission.get("pushes")
             and not joined_sizes(capture.evidence["functions"][0]))
    if reuse:
        run = opened(book, capture, vs)
    elif stepwise(capture):
        compiled, run = started(book, capture, wasm, vs, sections=compact)
    elif edits_table(capture) and capture.resized:
        compiled = book.invoke("Wasm_3a_run__resizes", (code, locals_, modulus))
    elif edits_table(capture):
        rows = book.invoke("Wasm_3a_run__edits", (code, locals_, modulus, abstract("p0")))
        compiled = book.invoke("Semantics_3a_put", (natural(capture.revision), rows, book.invoke("Semantics_3a_blank", ())))
    elif blocks is not None:
        compiled = blocks.value
    elif prints(capture):
        compiled = book.invoke("Wasm_3a_print__run", (code, locals_, modulus, natural(capture.writer["position"])))
    elif reporter is None:
        # A function with a result can also return its updated record.
        runner = ("Wasm_3a_run__built" if capture.built else
                  "Wasm_3a_run__answer" if capture.receiver is not None and capture.results else "Wasm_3a_run")
        compiled = book.invoke(runner, (code, locals_, modulus))
    else:
        index = book.unquote(Term("#", (reporter,)))
        runner = "Wasm_3a_run__text__report" if "local_text" in capture.evidence["functions"][0] else "Wasm_3a_run__reported"
        compiled = book.invoke(runner, (code, locals_, modulus, index))
    env = book.invoke("Capture_3a_inputs", tuple(map(abstract, names)))
    tree = book.invoke("Capture_3a_tree", ())
    source_value = book.invoke("Goose_3a_eval", (tree, env, wrap("Semantics_3a_Modulo", modulus)))
    source_value = book.quote(source_value)
    # After a branch between a writer and a direct push, a single
    # comparison can share each intermediate buffer on both sides.
    # Splitting the run at every call would repeat the branch tree.
    if stepwise(capture) and not share_updates and proof_answers.applies(source_value):
        return answered(book, capture, wasm, machine, vs, source_value)
    stages = None
    if compact:
        stages = Sections(book, machine.params, machine if reuse else None, share_leaves=share_updates)
        stages.stride = stride
    if reuse:
        def term(result):
            return machine.obligation("Target.execution", stages.expand(result), source_value)
    else:
        term = machine.obligation("Target.execution", book.quote(compiled), source_value)
    if stepwise(capture):
        sides = None
        if "W.Between{" in target:
            # Both arms of a condition go on with the same code, so the kernel follows each program in a lemma of its own.
            sides = [machine.render(full_width(side)) for side in (book.quote(compiled), source_value)]
        try:
            helpers, term = joined(book, capture, wasm, vs, machine.params, term, *run, stages=stages, sides=sides)
        except Unsupported:
            # A test in a called function decides which code runs next. The
            # goal is split at each test, so the run is followed in one go.
            if run[-1] is None or clears_many(capture) or compact:
                raise
            helpers, term = joined(book, capture, wasm, vs, machine.params, term, *run[:-1], None, sides=sides)
        machine.helpers.extend(helpers)
    duplicate = "".join(f"  +{n} = {n}\n" for n in ps)
    start = IMPORTS + "import ./Wasm.bend as W\nimport ./Target.bend as Target\n"
    if blocks is not None:
        term = blocks.join(machine, vs, names, full_width, term)
        start += "import ./CodeSplit.bend as A\nimport ./SelectedFlow.bend as F\n"
    if stepwise(capture):
        start += "import ./ProcedureRun.bend as P\n"
    start += lemmas_of(machine.used_guards)
    if "written-flag" in machine.used_guards:
        start += "\n" + WRITTEN_FLAG
    script = "\n\n".join([start, *machine.definitions, *machine.helpers,
                          f"def Target.execution({', '.join(ps)}):\n{duplicate}  {term}"]) + "\n"
    if compact:
        return named_numbers(script, "def begins(")
    if pushing:
        return named_numbers(script, "def Target.execution(")
    return named_numbers(script) if stepwise(capture) and clears_many(capture) else script


def cleared(book, capture, wasm, params, names):
    """Prove a straight-line run from its sections, without first running the entire body."""
    ps = [*names, "m"]
    types = {**dict.fromkeys(ps, "Nat"), **params}
    machine = Search(book, types, "part", share_records=True)
    stages = ClearSections(book, types, machine)
    run = opened(book, capture, names)

    def preserved(result):
        actual = stages.expand(result)
        if actual.name != ".Semantics_3a_Good":
            raise Unsupported("a staged clear needs the resulting record")
        args = ", ".join(params)
        return f"preserved(C.tree(), C.inputs({args}), m, {actual.args[0].pretty()}, User.evaluation({args}))"

    helpers, term = joined(book, capture, wasm, names, types, preserved, *run, stages=stages)
    start = (IMPORTS + "import ./Wasm.bend as W\nimport ./Target.bend as Target\nimport ./ProcedureRun.bend as P\n"
             "import ./Refine.bend as R\nimport ./PROOF.bend as User\n")
    duplicate = "".join(f"  +{n} = {n}\n" for n in ps)
    script = "\n\n".join([start, *machine.definitions, PRESERVED, *helpers,
                          f"def Target.execution({', '.join(ps)}):\n{duplicate}  {term}"]) + "\n"
    how = wasm["procedure"]
    largest = max(*run[0], how["depth"], how["stack"], wasm["spare_bytes"])
    return named_numbers(script, "def begins(", keep_through=largest)


def agreement(book, capture, target, wasm):
    """Prove that the model, the captured tree and the code agree, without the inputs that have an answer."""
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = ", ".join(params)
    script, same = [IMPORTS + "import ./Model.bend as M\nimport ./LAWS.bend as L\n"], "{==}"
    if writes_record(capture):
        book.sequential = True
        book.fuel, book.nodes = 10 * book.fuel, 10 * book.nodes
    if clears_many(capture):
        env = book.invoke("Capture_3a_inputs", tuple(map(abstract, params)))
        actual = book.invoke("Goose_3a_eval", (book.invoke("Capture_3a_tree", ()), env, wrap("Semantics_3a_Exact")))
        script += translated(book, params, book.quote(actual), nesting=wide_clear(capture))
        same = f"translation({names})"
    repeat = "".join(f"  +{n} = {n}\n" for n in params)
    script.append(f"def L.defined({names}):\n{repeat}  {same}")
    return "\n\n".join(script) + "\n", execution(
        book, capture, wasm, target, compact=revises_many(capture) and not wasm["procedure"]["depth"]) if target else None


def keep_entry_tests(book, contracts, *, ranks=None):
    """Leave a shared recursive check intact when caller and callee use the same test."""
    # A probe enters the slot table only on the fallback path.
    # Keep its power-of-two and vacancy tests together.
    if any(isinstance(rule["requires"], list) and rule["requires"][:1] == ["linear-table"]
           for rule in contracts.scope["calls"]):
        book.opaque.add("Semantics_3a_ready")
    for rule in contracts.scope["calls"]:
        tests = rank_tests(rule["requires"])
        book.opaque.update(term for term in tests if ranks is None or term in ranks)


def argument_flags(guard):
    """Terminal Boolean fields of known calls' argument records."""
    return {t.args[0].args[0]: t for t in terms(guard)
            if t.name == ".Semantics_3a_Pair" and t.args[1] == Term(".Semantics_3a_EmptyRecord")
            and t.args[0].name == ".Semantics_3a_Bit" and t.args[0].args[0].name.startswith("$")}


def slice_translation(book, params, actual):
    """Relate a nested byte walk in the model to the captured iteration."""
    # Each successful length test fixes the iteration count to the size
    # of a literal. Compare both programs even on the rejecting paths,
    # since translation has no entry assumption.
    model = book.quote(book.invoke("Model_3a_run", tuple(map(abstract, params))))
    if model.name != "Semantics_3a_predicate":
        raise Unsupported("expected a predicate over a byte comparison")
    value, = model.args
    matches = Search(book, params, "equiv", remember=True)
    matches.text_test = matches.compact = True
    result = matches.obligation("translation", value, book.quote(actual))
    left = matches.render(value)
    args = ", ".join(params)
    binders = ", ".join(f"+{name}: {kind}" for name, kind in params.items())
    right = f"G.eval(C.tree(),C.inputs({args}),S.Exact{{}})"
    theorem = f"""def translation({binders}) ->
  {{M.run({args}) == S.predicate({right}) : Maybe<&2,Bool>}}:
  %equal_results({args}) : {{M.run({args}) == S.predicate(_) : Maybe<&2,Bool>}}
  {{==}}"""
    same = f"""def equal_results({binders}) ->
  {{{left} == {right} : S.Value}}:
  {result}"""
    return [*matches.definitions, *matches.helpers, same, theorem], matches.used_guards


def proof(book, capture, contracts, expected, target, supplied_laws=False, wasm=None, *, staged_draft=False):
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = list(params)
    entry = contracts and contracts.entry
    requires = json.dumps(contracts.scope["entry"]["requires"]) if entry else ""
    inline_row = '"after-row-push"' in requires
    # When a caller inlines an event append between known calls, the
    # next key needs both the exact row and the updated byte prefix.
    # Prove these effects together in the staged writer comparison.
    if target and proof_callees.applies(capture, wasm) and entry and expected is None and not inline_row:
        return writer(book, capture, contracts, target, params, supplied_laws, wasm)
    args = ", ".join(names)
    imports = (
        IMPORTS
        + """import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./Assume.bend as U
"""
    )
    if any(
        "G.Boundary{False{}, 63n}" in body and "S.BitAnd{64n}" in body
        for body in capture.definitions
    ):
        imports += "import ./Mask.bend as Mask\n"
    if entry:
        imports += "import ./Requires.bend as Requires\nimport ./Query.bend as Q\n"
    if clears_many(capture):
        imports += "import ./Model.bend as M\n"
    binders = ", ".join(names + (["allowed"] if entry else []))
    repeat = "".join(f"  +{n} = {n}\n" for n in names)
    pushing = pushes_after_edits(capture)
    remember = writes_record(capture) or pushing or staged_draft
    if remember:
        # Every store is computed again on each path below it.
        book.sequential = True
        book.fuel, book.nodes = 10 * book.fuel, 10 * book.nodes
    env = book.invoke("Capture_3a_inputs", tuple(map(abstract, names)))
    tree = book.invoke("Capture_3a_tree", ())
    exact = wrap("Semantics_3a_Exact")

    def evaluate(body, policy=exact):
        return book.invoke("Goose_3a_eval", (body, env, policy))

    actual = evaluate(tree)
    if entry:
        if capture.known:
            keep_entry_tests(book, contracts)
        guard = evaluate(book.invoke("Requires_3a_entry", ()))
        repeat += f"  +env = C.inputs({args})\n"

    def guarded(result, other):
        if not entry:
            return book.quote(result)
        return book.quote(book.invoke("Semantics_3a_choose", (guard, result, other)))

    condition = "G.eval(Requires.entry(),env,S.Exact{})"
    observed = "G.eval(C.tree(),env,S.Exact{})"
    outside = (
        book.invoke("Semantics_3a_bit", (wrap("False"),))
        if capture.predicate
        else book.invoke("Semantics_3a_word", (wrap("Zero"),))
    )
    stores = '"after-i32-store"' in requires
    sample = proof_builders.example(capture) if stores and capture.known else None
    probe = vector_probe(capture.evidence) or sample is not None
    # An undo row copies the old flags before stores of the new ones.
    # Splitting on every encoding repeats the bounds and call proofs.
    flag_stores = remember and copies_flags(capture)
    # Several branches can pass the same bytes through a long series
    # of calls even without a literal push. Share the buffer in both
    # proofs. The execution proof also needs to split the chain.
    pushes = requires.count('"after-push"')
    many_calls = stepwise(capture) and not stores and not pushes and requires.count('"after"') >= 8
    share_updates = many_calls or (stepwise(capture) and pushes > 0)
    # With several pushes, the machine comparison also repeats the
    # prefix across branches that emit different constants.
    repeated = share_updates and pushes > 1
    # Four or more calls interleaved with these pushes can copy the
    # accumulated buffer at each subsequent use. Prove the entry once
    # per binding and check the compiled run one section at a time.
    staged_updates = repeated and requires.count('"after"') >= 4
    # On a long conditional writer, specializing a mode flag inside the
    # callee's question duplicates the prefix at every subsequent call.
    flags = argument_flags(book.quote(guard)) if staged_updates and requires.count('"after"') >= 32 else {}
    share_stages = pushing or staged_draft
    inline_test = compares_slice(capture)
    total = Search(book, params, "total", capture.predicate, remember or inline_test, probe=probe,
                   flag_stores=flag_stores, share_updates=share_updates, share_stages=share_stages,
                   question_flags=flags)
    total.text_test = inline_test
    total.compact |= inline_test
    partial = stores or '"defined"' in requires
    direct = stores and capture.known and not capture.predicate and book.quote(actual).name == ".Semantics_3a_Good"
    if direct:
        # A series of calls that return a table has a result even before
        # using the entry. Their individual preconditions are proved below.
        goal = book.quote(actual)
    elif partial:
        # A checked operation or a store in the condition can lack a value.
        met = book.invoke("RowEdit_3a_met", (guard,))
        goal = book.quote(book.invoke("Semantics_3a_choose", (met, actual, outside)))
        total.used_guards.add("edit")
    else:
        goal = guarded(actual, outside)
    result = total.obligation("Safety.total", goal)
    # The caller and its guarded calls need the same long sequence of
    # updates. Relate its reduced guard to the actual entry just once.
    entry_steps = []
    common = {}
    if staged_updates or many_calls or (sample is not None and capture.evidence["function"] == "operation_reject_if"):
        reduced = total.render(book.quote(guard))
        if flags:
            # Give each repeated entry expression one name across all
            # three proofs. Locals of a split belong to that split alone.
            common = {term: name for term, name in total.shared.items()
                      if name.name.startswith("totalExpr") and free_names(name) <= params.keys()}
        entry_steps = proof_builders.guarded_builder(book, params, reduced, common)
        total.used_guards.add("unfold")
        repeat += (f"  allowed = Equal.trans(S.Value,{reduced},{condition},S.bit(True{{}}),\n"
                   f"    Equal.sym(S.Value,{condition},{reduced},entered_builder({args})),allowed)\n")
        condition = reduced
    if entry and not direct:
        method = "predicate" if capture.predicate else "value"
        lemma = f"E.allowed_{method}" if partial else f"U.{method}"
        result = f"{lemma}({condition},{observed},allowed,\n    {result})"
    if inline_test and capture.traversal and capture.predicate:
        imports += "import ./Model.bend as M\n"
        same, required = slice_translation(book, params, actual)
        total.used_guards.update(required)
        entry_steps.extend(same)
        # The totality witness is for the tree. Rewrite the goal from
        # the model to the tree before consuming that witness.
        run = f"S.predicate(G.eval(C.tree(),C.inputs({args}),S.Exact{{}}))"
        result = (f"%Equal.sym(Maybe<&2,Bool>,M.run({args}),{run},translation({args})) :\n"
                  f"    (&a:Bool -> {{_ == Some{{a}} : Maybe<&2,Bool>}})\n"
                  f"  {result}")
    script = [
        imports,
        *total.definitions,
        *entry_steps,
        *total.helpers,
        proof_search.totality(binders, f"{repeat}  {result}", supplied_laws),
    ]
    if clears_many(capture):
        script += translated(book, params, book.quote(actual), nesting=wide_clear(capture))
    if entry:
        if sample is not None:
            script[0] += "import ./Edges.bend as Edge\nimport ./SignedGroups.bend as Sign\n"
            share = Search(book, {"absent": "Nat"}, "sample", probe=True)
            script.append(proof_builders.witness(book, sample, params, share))
        else:
            script.append(proof_search.witness(capture, names, contracts.scope["entry"]["requires"], fitting(book, capture)))
    guards = set(total.used_guards)
    if contracts and contracts.calls:
        # Compare the instrumented tree to the original under exactly
        # the same entry guard. Totality excludes two matching faults.
        script[0] += "import ./Contracts.bend as K\n"
        rules = book.invoke("Requires_3a_rules", ())
        enforced = evaluate(book.invoke("Contracts_3a_enforce", (tree, rules)))
        check = Search(book, params, "calls", remember=remember, probe=probe,
                       flag_stores=flag_stores, share_updates=share_updates, share_stages=share_stages,
                       question_flags=flags)
        check.shared.update(common)
        fault = wrap("Semantics_3a_Fault")
        term = check.obligation("Safety.calls", guarded(enforced, fault), guarded(actual, fault))
        guarded_tree = "G.eval(K.enforce(C.tree(),Requires.rules()),env,S.Exact{})"
        body = f"U.equal({condition},{guarded_tree},{observed},allowed,\n    {term})"
        guards.update(check.used_guards)
        script.extend([*check.definitions, *check.helpers, f"def Safety.calls({binders}):\n{repeat}  {body}"])
    if expected is not None:
        desired = evaluate(book.invoke("expected", ()))
        post = Search(book, params, "post", capture.predicate, remember)
        fault = wrap("Semantics_3a_Fault")
        term = post.obligation("L.returns", guarded(actual, fault), guarded(desired, fault))
        if entry:
            method = "same_bit" if capture.predicate else "equal"
            term = f"U.{method}({condition},{observed},G.eval(L.expected(),env,S.Exact{{}}),allowed,\n    {term})"
        elif capture.predicate:
            term = f"same({observed},G.eval(L.expected(),env,S.Exact{{}}),{term})"
            repeat += f"  +env = C.inputs({args})\n"
            script.append("""def same(+x: S.Value,+y: S.Value, proof: {x == y : S.Value}) ->
  {S.predicate(x) == S.predicate(y) : Maybe<&2,Bool>}:
  %proof : {S.predicate(x) == S.predicate(_) : Maybe<&2,Bool>}
  {==}""")
        guards.update(post.used_guards)
        script.extend(
            [*post.definitions, *post.helpers, f"def L.returns({binders}):\n{repeat}  {term}"]
        )
    if guards:
        script[0] += "import ./Guard.bend as H\n"
    if "same" in guards:
        script[0] += "import ./Tables.bend as T\n"
    if "decimal" in guards:
        script[0] += "import ./DecimalGuard.bend as Digit\n"
    if "probe" in guards:
        script[0] += "import ./ProbePath.bend as Probe\n"
    if "product-limit" in guards:
        script[0] += "import ./MulLimit.bend as Mul\n"
    if "text-part" in guards:
        script[0] += "import ./TextPart.bend as Part\n"
    if "literal" in guards:
        script[0] += "import ./KnownNumber.bend as Literal\n"
    if "unfold" in guards:
        script[0] += "import ./Unfolding.bend as Unfold\n"
    if "shift" in guards:
        script[0] += "import ./Trailing.bend as Trailing\n"
    if "D.covered" in guards or "D.zero" in guards:
        script[0] += "import ./LinkedGuard.bend as D\n"
    if "byte" in guards:
        script[0] += "import ./QueryByte.bend as Y\n"
    if "edit" in guards:
        script[0] += "import ./RowEdit.bend as E\n"
    if "bytes" in guards:
        script[0] += "import ./Parts.bend as Parts\n"
    if "appended" in guards:
        script[0] += "import ./Appended.bend as Appended\n"
    if "constant" in guards:
        script[0] += "import ./ConstantCall.bend as Constant\n"
    if "written-flag" in guards:
        script.insert(1, WRITTEN_FLAG)
    if target and not remember:
        # A query has proved its source obligations. Comparing both
        # interpreters evaluates the source again under modular arithmetic.
        # Give this phase one more reduction budget. Writers already have ten.
        book.allow()
    # Replaying a whole row update for each later flag test exhausts
    # the kernel's reduction budget. Check the flat procedure in stages.
    staged_flags = flag_stores and revises_many(capture) and target and not wasm["procedure"]["depth"]
    # Building a record and revising the result of a nested push would
    # repeat both rows at every subsequent field access. Keep the
    # intermediate frame and the two appends in separate lemmas.
    nested_push = (stepwise(capture) and capture.results and target and wasm["procedure"]["depth"]
                   and len(capture.emission.get("pushes", ())) > 1 and capture.emission.get("revises"))
    # Evaluating all the calls at once expands the buffer once per
    # use in every arm. Group up to 32 turns in a lemma to share the
    # intermediate answers without repeating the code at each call.
    staged = staged_updates or staged_flags or nested_push or many_calls
    backend = execution(book, capture, wasm, target, compact=bool(staged),
                        share_updates=repeated or many_calls, inline_row=inline_row,
                        stride=32 if many_calls else 1) if target else None
    # The searches share one file, and more than one of them can need BELOW_ZERO.
    source = "\n\n".join(dict.fromkeys(script)) + "\n"
    source = named_numbers(source, None) if pushing else source
    return proof_sharing.shared(source), proof_sharing.shared(backend) if backend else backend


def naturals(numbers):
    return reduce(lambda rest, n: wrap("Con", natural(n), rest), reversed(numbers), wrap("Nil"))


def opened(book, capture, names):
    """The written record in front of a procedure's run, and the order of its fields."""
    keys = [f["ordinal"] for f in capture.written_fields]
    place = capture.record_positions[capture.written] if len(capture.records) > 1 else 0
    # The record of the module variables is in no local, and other records then stand one place lower.
    place = None if capture.records[capture.written].get("variables") else place - bool(holds_variables(capture.evidence["functions"][0]))
    locals_ = book.invoke("Target_3a_inputs", tuple(map(abstract, names)))
    base = book.quote(book.invoke("Wasm_3a_module__record", (locals_,)) if place is None else
                      book.invoke("Wasm_3a_get", (locals_, natural(place))))
    if base.name != ".Wasm_3a_Record" or base.args[2].name != ".Wasm_3a_Cell":
        raise Unsupported("expected the written record among the parameters")
    record, _, fields = base.args
    program = [book.invoke("Target_3a_" + name, ()) for name in ("code", "plan")]
    order = naturals(keys)
    return keys, place, record, fields, (program, locals_, order)


def wide_clear(capture):
    """Long sequences of clears and scalar stores on the module's record.

    Both kinds of statement leave another address into the same record.
    Beyond two dozen updates, even a few clears can carry a long trail of
    locals into every step of the execution proof.
    """
    e = capture.emission
    return bool(stepwise(capture) and e.get("clears") and len(e["clears"]) + len(e.get("stores", ())) > 24
                and not capture.known and not capture.results
                and len(capture.records) == 1 and holds_variables(capture.evidence["functions"][0])
                and not any(e.get(k) for k in ("pushes", "pops", "revises", "rows", "fits", "allocates")))


def clears_many(capture):
    return len((capture.emission or {}).get("clears", ())) > 6 or wide_clear(capture)


def revises_many(capture):
    """A procedure with so many stores to old rows that no single comparison can follow them.

    The second checker runs every store again for each later one, and for
    each test in front of them.
    """
    return stepwise(capture) and sum(body.count("G.Revise{") for body in capture.definitions) > 6


def started(book, capture, wasm, names, *, sections=False):
    """The run of a procedure below its stack check, and the arguments of the lemma that joins the two."""
    how = wasm["procedure"]
    keys, place, record, fields, parts = opened(book, capture, names)
    program, locals_, order = parts
    spare = [book.invoke("Semantics_3a_count", (abstract(f"p{i}"),)) for i in wasm.get("spare_lengths", ())]
    if wasm["spare_bytes"] or not spare:
        spare.insert(0, natural(wasm["spare_bytes"]))
    room = reduce(lambda total, part: book.invoke("Nat.add", (total, part)), spare)
    begun = book.invoke("ProcedureRun_3a_begun", (
        natural(how["depth"]), program[0], locals_, abstract("m"), program[1], order,
        room, natural(how["stack"]), book.unquote(record), book.unquote(fields)))
    # Many tables that are cleared one by one take too long in one go.
    split = sections or how["depth"] or "steps" not in capture.emission or clears_many(capture)
    if sizes := joined_sizes(capture.evidence["functions"][0]):
        begun = book.invoke("Wasm_3a_split__records", (naturals(sizes), begun))
    return begun, (keys, place, record, fields, parts if split else None)


def writer(book, capture, contracts, target, params, supplied_laws, wasm):
    """The proofs of a caller whose callees have known results."""
    book.sequential, names = True, list(params)
    book.fuel, book.nodes = 100 * book.fuel, 100 * book.nodes
    callees = proof_callees.Callees(book, capture, wasm, target)
    helpers, witness, calls = proof_callees.total(book, capture, callees, names, params, bool(contracts.calls))
    binders = ", ".join([*names, "allowed"])
    repeat = "".join(f"  +{n} = {n}\n" for n in [*names, "allowed"])
    script = [IMPORTS + "import ./Safety.bend as Safety\nimport ./LAWS.bend as L\n" + proof_callees.IMPORTS + proof_callees.TOTAL,
              *helpers, proof_search.totality(binders, f"{repeat}  {witness}", supplied_laws),
              proof_search.witness(capture, names, contracts.scope["entry"]["requires"], fitting(book, capture))]
    if calls:
        script.append(f"def Safety.calls({binders}):\n{repeat}  {calls}")
    return "\n\n".join(script) + "\n", execution(book, capture, wasm, target)


def called(book, capture, wasm, target, machine, names, slots):
    """Join the runs of a caller and of its captured body, which share the results of all callees."""
    types, book.sequential = machine.params, True
    book.fuel, book.nodes = 100 * book.fuel, 100 * book.nodes
    callees = proof_callees.Callees(book, capture, wasm, target)
    types = {n: types[n] for n in [*slots, "m"]}
    policy = Term(".Semantics_3a_Modulo", (abstract("m"),))
    before, meaning, value = proof_callees.source(book, callees, names, types, policy)
    keys, place, record, fields, parts = opened(book, capture, slots)
    stages = proof_callees.Lending(book, types, callees)
    # The end of the compiled run decides which tests are left to compare.
    source = f"G.eval(C.tree(),C.inputs({', '.join(names)}),S.Modulo{{m}})"

    value, steps = proof_callees.separate(value)
    if steps:
        binders = ", ".join(f"+{n}: {t}" for n, t in types.items())
        rewrites = "\n".join(f"  %{step.pretty()} :\n    {{{source} == {shape.pretty()} : S.Value}}" for shape, step in reversed(steps))
        before.append(f"def parts({binders}) ->\n  {{{source} ==\n   {value.pretty()} : S.Value}}:\n{rewrites}\n  {meaning}")
        meaning = f"parts({', '.join(types)})"

    def agreed(result):
        ended, step = proof_callees.shortened(result, types, before)
        if step:
            return (f"Equal.trans(S.Value,{result.pretty()},\n    {ended.pretty()},\n    {source},\n    {step},\n"
                    f"    {agreed(ended)})")
        lemmas = proof_callees.alike(book, types, result, value) if result != value else None
        if lemmas:
            before.extend(lemmas)
        same = f"alike({', '.join(types)})" if lemmas else machine.obligation("Target.execution", result, value)
        return (f"Equal.trans(S.Value,{result.pretty()},\n    {value.pretty()},\n    {source},\n    {same},\n"
                f"    Equal.sym(S.Value,{source},{value.pretty()},{meaning}))")

    helpers, term = joined(book, capture, wasm, slots, types, agreed, keys, place, record, fields, parts, stages)
    start = (IMPORTS + "import ./Wasm.bend as W\nimport ./Target.bend as Target\nimport ./ProcedureRun.bend as P\n"
             + proof_callees.IMPORTS + (proof_callees.MACHINES if callees.recorded or callees.shapes else "") + (proof_callees.SAVING if callees.saving else "") + (proof_callees.POPPED if callees.popped else "") + (proof_callees.ALONE if callees.alone else "")
             + ("import ./RowEdit.bend as E\n" if "edit" in machine.used_guards else ""))
    duplicate = "".join(f"  +{n} = {n}\n" for n in types)
    return "\n\n".join([start, *callees.helpers, *machine.definitions, *machine.helpers, *before, *helpers,
                         f"def Target.execution({', '.join(types)}):\n{duplicate}  {term}"]) + "\n"


def answered(book, capture, wasm, machine, names, value):
    """Join a run and its source with a name for the answer of every writer that has its own proof."""
    types = machine.params
    book.fuel, book.nodes = 100 * book.fuel, 100 * book.nodes
    keys, place, record, fields, parts = opened(book, capture, names)
    stages = proof_answers.Answered(book, types)
    machine.same = stages.same
    value = stages.fold(value)
    policy = Term(".Semantics_3a_Modulo", (abstract("m"),))
    before, meaning = statements(book, types, value, policy, stages.fold)
    source = f"G.eval(C.tree(),C.inputs({', '.join(n for n in types if re.fullmatch(r'p[0-9]+', n))}),S.Modulo{{m}})"

    def agreed(result):
        binders = ", ".join(f"+{n}: {t}" for n, t in types.items())
        if sizes := joined_sizes(capture.evidence["functions"][0]):
            # The machine lists the fields of all written records one after the other.
            result = Term("Wasm_3a_split__records", (book.quote(naturals(sizes)), result))
        settled = stages.agree(result, value, lambda *sides: machine.obligation("Target.execution", *sides))
        before.append(f"def matched({binders}) ->\n  {{{result.pretty()} ==\n    {value.pretty()} : S.Value}}:\n  {settled}")
        return (f"Equal.trans(S.Value,{result.pretty()},\n    {value.pretty()},\n    {source},\n"
                f"    matched({', '.join(types)}),\n    {meaning})")

    helpers, term = joined(book, capture, wasm, names, types, agreed, keys, place, record, fields, parts, stages)
    start = (IMPORTS + "import ./Wasm.bend as W\nimport ./Target.bend as Target\nimport ./ProcedureRun.bend as P\n"
             "import ./Parts.bend as Parts\n" + lemmas_of(machine.used_guards - {"bytes"}))
    duplicate = "".join(f"  +{n} = {n}\n" for n in types)
    return named_numbers("\n\n".join([
        start, *stages.answers(), *stages.lemmas, *machine.definitions, *machine.helpers, *before, *helpers,
        f"def Target.execution({', '.join(types)}):\n{duplicate}  {term}"]) + "\n", "def begins(")


def staged(book, how, types, wasm, given, args, names, record, fields, order, parts, stages=None):
    """The run through all callees, turn by turn, and the lemma that joins it to the compiled function."""
    (code, plan), locals_, m = parts[0], parts[1], abstract("m")
    fuel = book.quote(book.invoke("Nat.add", (book.invoke("Wasm_3a_code__size", (code,)), book.invoke("Wasm_3a_plan__size", (plan,))))).args[0]
    stages = stages or Stages(book, types)
    walk = Term(".Wasm_3a_Walk", (
        Term(".Wasm_3a_Resting", (Term(".Wasm_3a_EmptyStack"), book.quote(locals_), Term("#", (0,)), Term("#", (wasm["spare_bytes"],)))),
        stages.shorten(book.quote(code)), book.quote(plan), Term(".Nil")))
    frame = (Term("#", (how["depth"],)), record, fields, book.quote(parts[2]), m, Term("#", (how["stack"],)))
    proof, result = stages.prove(fuel, walk, frame)
    here = stages.spell(walk)
    binders = ", ".join(f"+{n}: {types[n]}" for n in [*names, "m"])
    head = here.args[1].pretty()
    helpers = [
        *stages.definitions(), *stages.helpers,
        f"def turns() -> {{{fuel}n == Nat.add(W.code_size(Target.code()),W.plan_size(Target.plan())) : Nat}}:\n  {{==}}",
        f"def same() -> {{{head} == Target.code() : W.Code}}:\n  {{==}}",
        f"def inputs({binders}) ->\n  {{{walk.args[0].args[1].pretty()} == Target.inputs({', '.join(names)}) : W.Locals}}:\n  {{==}}",
        f"def planned() -> {{{walk.args[2].pretty()} == Target.plan() : W.Plan}}:\n  {{==}}",
    ]
    count = f"{fuel}n"
    if isinstance(stages, Named):
        # The first turn has a name too. With the fuel as a variable the
        # kernel finds the same run behind it without running it.
        count = stages.fuel(fuel).pretty()
        first = lambda left: stages.standing(0, left, walk, frame).pretty()
        written = lambda left: stages.run(left, here, frame).pretty()
        helpers.append(f"def begins({binders}, +fuel: Nat) ->\n  {{{written(Term('$fuel'))} ==\n"
                       f"    {first(Term('$fuel'))} : S.Value}}:\n  {{==}}")
        proof = (f"Equal.trans(S.Value,{written(stages.fuel(fuel))},\n    {first(stages.fuel(fuel))},\n    {stages.reached(result).pretty()},\n"
                 f"    begins({args},{count}),{proof})")
    joined = (f"P.spelled({given},{fields.pretty()},{count},{head},{walk.args[0].args[1].pretty()},{walk.args[2].pretty()},\n"
              f"    {result.pretty()},turns(),same(),inputs({args}),planned(),\n    {proof})")
    return helpers, joined, result


# Steps between two spellings of an evaluation. With variables for the tree
# and the environment, the kernel cannot run it.
STATEMENTS = """def evaluated(+e: G.Expr, +env: G.Env, +policy: S.Policy) ->
  {G.execute(G.prepare(e,env),env,policy) == G.eval(e,env,policy) : S.Value}:
  {==}

def unblocked(+e: G.Expr, +env: G.Env, +policy: S.Policy) ->
  {G.execute(e,env,policy) == G.execute(G.Block{e},env,policy) : S.Value}:
  {==}

def passed(+value: S.Value, +atom: S.Atom) -> {value == S.seq(S.Good{atom},value) : S.Value}:
  {==}

def settled(+refresh: Bool, +slot: Nat, +rest: G.Expr, +env: G.Env, +policy: S.Policy, +atom: S.Atom, +result: S.Value,
            next: {result == G.execute(rest,G.Bind{slot,S.Good{atom},env},policy) : S.Value}) ->
  {result == S.stage(refresh,S.Good{atom},+v => G.execute(rest,G.Bind{slot,v,env},policy)) : S.Value}:
  match refresh:
    case True{}: next
    case False{}:
      %passed(G.execute(rest,G.Bind{slot,S.Good{atom},env},policy),atom) : {result == _ : S.Value}
      next

def continued(+slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, +policy: S.Policy, +atom: S.Atom, +result: S.Value,
              value: {S.Good{atom} == G.execute(x,env,policy) : S.Value},
              next: {result == G.execute(rest,G.Bind{slot,S.Good{atom},env},policy) : S.Value}) ->
  {result == G.execute(G.Let{slot,x,rest},env,policy) : S.Value}:
  %value : {result == S.stage(G.replaces(slot,x),_,+v => G.execute(rest,G.Bind{slot,v,env},policy)) : S.Value}
  settled(G.replaces(slot,x),slot,rest,env,policy,atom,result,next)"""


def let_steps(book, types, env, body, policy, fold, first, end, *, prefix="", nesting=False):
    """Prove the lets in a block, giving the intermediate records and environments names."""
    binders = ", ".join(f"+{n}: {t}" for n, t in types.items())
    args, m = ", ".join(types), policy.pretty()
    run = lambda e, scope: f"G.execute({e},{scope},{m})"
    equal = lambda x, y: f"{{{x} ==\n    {y} : S.Value}}"
    # The body of a call already has the caller's env as a parameter.
    unknown = "more" if prefix else "env"
    here = lambda i: f"{prefix}env{i}({args})" if i else first
    trees, lemmas, turns, atom = [], [], [], None
    while body.name == ".Goose_3a_Let" and env.name == ".Goose_3a_Bind":
        slot, value, rest = body.args
        execute = lambda env: fold(book.quote(book.invoke("Goose_3a_execute", tuple(map(book.unquote, (value, env, policy))))))
        state = execute(env)
        if state.name != ".Semantics_3a_Good":
            break
        # Most statements only read the newest record, whatever stands behind it.
        k, newest = len(turns), env.args[1]
        alone = execute(Term(env.name, (*env.args[:2], abstract(unknown)))) == state
        current = here(k)
        read = f"G.Bind{{{env.args[0].pretty()},{atom or newest.pretty()},{unknown}}}" if alone else current
        tail = f", {here(k - 1)}" if k else f", {env.args[2].pretty()}"
        sym, x, atom = slot.pretty(), value.pretty(), f"S.Good{{{prefix}atom{k + 1}({args})}}"
        substeps, proof = [], "{==}"
        if nesting and alone and k:
            substeps, proof = call_steps(book, k, types, env, value, policy, fold, read, atom)
            if substeps:
                # The caller names its whole environment. Rewriting the
                # name avoids comparing two runs of the nested call.
                literal = f"G.Bind{{{env.args[0].pretty()},S.Good{{atom{k}({args})}},{here(k - 1)}}}"
                substeps += [
                    f"def scope{k}({binders}) -> {{{literal} == {current} : G.Env}}:\n  {{==}}",
                    f"def called{k}({binders}, +env: G.Env) ->\n  {equal(atom, run(x, read))}:\n  {proof}"]
                proof = f"%scope{k}({args}) : {equal(atom, run(x, '_'))}\n  called{k}({args}{tail})"
                read, alone = current, False
        trees.append(f"def {prefix}tree{k}() -> G.Expr:\n  G.Let{{{sym},{x},{prefix}tree{k + 1}()}}")
        extra = f", +{unknown}: G.Env" if alone else ""
        lemmas += [
            f"def {prefix}atom{k + 1}({binders}) -> S.Atom:\n  {state.args[0].pretty()}",
            f"def {prefix}env{k + 1}({binders}) -> G.Env:\n  G.Bind{{{sym},{atom},{current}}}",
            *substeps,
            f"def {prefix}value{k}({binders}{extra}) ->\n  {equal(atom, run(x, read))}:\n  {proof}",
            f"def {prefix}turn_{k}({binders}, +result: S.Value, +rest: G.Expr,\n"
            f"    next: {equal('result', run('rest', here(k + 1)))}) ->\n"
            f"  {equal('result', run(f'G.Let{{{sym},{x},rest}}', current))}:\n"
            f"  continued({sym},{x},rest,{current},{m},{prefix}atom{k + 1}({args}),result,{prefix}value{k}({args}{tail * alone}),next)",
            f"def {prefix}unfolded{k}() -> {{G.Let{{{sym},{x},{prefix}tree{k + 1}()}} == {prefix}tree{k}() : G.Expr}}:\n  {{==}}",
            f"def {prefix}statement{k}({binders},\n"
            f"    next: {equal(end, run(f'{prefix}tree{k + 1}()', here(k + 1)))}) ->\n"
            f"  {equal(end, run(f'{prefix}tree{k}()', current))}:\n"
            f"  %{prefix}unfolded{k}() : {equal(end, run('_', current))}\n"
            f"  {prefix}turn_{k}({args}, {end}, {prefix}tree{k + 1}(), next)"]
        turns.append(f"{prefix}statement{k}")
        env, body = Term(".Goose_3a_Bind", (slot, state, env)), rest
    count = len(turns)
    trees.append(f"def {prefix}tree{count}() -> G.Expr:\n  {body.pretty()}")
    last = f"def {prefix}last({binders}) ->\n  {equal(end, run(f'{prefix}tree{count}()', here(count)))}:\n  {{==}}"
    proof = reduce(lambda rest, turn: f"{turn}({args},\n    {rest})", reversed(turns), f"{prefix}last({args})")
    return list(reversed(trees)), lemmas, last, proof


def call_steps(book, k, types, env, value, policy, fold, read, atom):
    """Apply the same construction inside a call that receives the newest record."""
    if value.name != ".Goose_3a_Share" or value.args[0].name != ".Goose_3a_Call":
        return [], "{==}"
    ident, frame = value.args[0].args
    if frame.name != ".Goose_3a_Let" or frame.args[1] != Term(".Goose_3a_Name", (env.args[0],)):
        return [], "{==}"
    slot, _, block = frame.args
    if block.name != ".Goose_3a_Block":
        return [], "{==}"
    prefix, args, sym, old = f"nested{k}_", ", ".join(types), slot.pretty(), env.args[0].pretty()
    entry = Term(env.name, (slot, env.args[1], Term(env.name, (*env.args[:2], abstract("env")))))
    first = f"G.Bind{{{sym},S.Good{{atom{k}({args})}},{read}}}"
    trees, lemmas, last, steps = let_steps(book, {**types, "env": "G.Env"}, entry, block.args[0], policy, fold,
                                         first, atom, prefix=prefix)
    call = lambda body: f"G.Share{{G.Call{{{ident.pretty()},G.Let{{{sym},G.Name{{{old}}},G.Block{{{body}}}}}}}}}"
    outer = f"G.Bind{{{old},S.Good{{cell}},env}}"
    inner = f"G.Bind{{{sym},S.Good{{cell}},{outer}}}"
    start = f"{prefix}tree0()"
    helpers = [
        *trees, *lemmas, last,
        f"def {prefix}named() -> {{{call(start)} == {value.pretty()} : G.Expr}}:\n  {{==}}",
        f"def {prefix}entered(+cell: S.Atom, +env: G.Env, +body: G.Expr, +mode: S.Policy, +result: S.Value,\n"
        f"    next: {{result == G.execute(body,{inner},mode) : S.Value}}) ->\n"
        f"  {{result == G.execute({call('body')},{outer},mode) : S.Value}}:\n"
        f"  continued({sym},G.Name{{{old}}},G.Block{{body}},{outer},mode,cell,result,{{==}},next)"]
    proof = (f"%{prefix}named() : {{{atom} == G.execute(_,{read},{policy.pretty()}) : S.Value}}\n"
             f"  {prefix}entered(atom{k}({args}),env,{start},{policy.pretty()},{atom},\n    {steps})")
    return helpers, proof


def statements(book, types, result, policy, fold=lambda x: x, *, nesting=False):
    """Evaluate the source tree one statement at a time, and compare what it leaves with a result.

    Each new record repeats the one before it, so the kernel cannot evaluate
    a long list of statements in one comparison. Every record, environment
    and rest of the tree gets a name. The kernel accepts two evaluations that
    are spelled alike without running them, so every statement is run once.
    """
    inputs = tuple(abstract(n) for n in types if re.fullmatch(r"p[0-9]+", n))
    env = book.quote(book.invoke("Capture_3a_inputs", inputs))
    tree = body = book.quote(book.invoke("Capture_3a_tree", ()))
    if body.name == ".Goose_3a_Block":
        body, = body.args
    binders, args, m = ", ".join(f"+{n}: {t}" for n, t in types.items()), ", ".join(types), policy.pretty()
    equal = lambda x, y: f"{{{x} ==\n    {y} : S.Value}}"
    first, known, end = f"env0({args})", f"C.inputs({', '.join(x.pretty() for x in inputs)})", f"reached({args})"
    lemmas = [STATEMENTS,
              f"def reached({binders}) -> S.Value:\n  {result.pretty()}",
              f"def env0({binders}) -> G.Env:\n  {env.pretty()}",
              f"def bound({binders}) ->\n  {{{first} == {known} : G.Env}}:\n  {{==}}"]
    trees, steps, last, proof = let_steps(book, types, env, body, policy, fold, first, end, nesting=nesting)
    lemmas[1:1] = trees
    lemmas += steps
    whole = "G.Block{tree0()}" if tree.name == ".Goose_3a_Block" else "tree0()"
    lemmas += [
        f"def prepared({binders}) ->\n  {{{whole} == G.prepare(C.tree(),{first}) : G.Expr}}:\n  {{==}}",
        last]
    goal = lambda x: equal(end, x)
    lemmas.append(f"def evaluation({binders}) ->\n  {goal(f'G.eval(C.tree(),{known},{m})')}:\n  " + "\n  ".join([
        f"%bound({args}) : {goal(f'G.eval(C.tree(),_,{m})')}",
        f"%evaluated(C.tree(),{first},{m}) : {goal('_')}",
        f"%prepared({args}) : {goal(f'G.execute(_,{first},{m})')}",
        *([f"%unblocked(tree0(),{first},{m}) : {goal('_')}"] if whole != "tree0()" else []),
        proof]))
    return lemmas, f"evaluation({args})"


def translated(book, params, result, *, nesting=False):
    """The proof that the model of a function with many statements is the value of its source tree."""
    names, exact = ", ".join(params), Term(".Semantics_3a_Exact")
    binders = ", ".join(f"+{n}: {t}" for n, t in params.items())
    lemmas, proof = statements(book, params, result, exact, nesting=nesting)
    source = f"G.eval(C.tree(),C.inputs({names}),S.Exact{{}})"
    return [*lemmas,
            f"def modeled({binders}) ->\n  {{reached({names}) == M.run({names}) : S.Value}}:\n  {{==}}",
            f"def translation({binders}) -> {{M.run({names}) == {source} : S.Value}}:\n"
            f"  %modeled({names}) : {{_ == {source} : S.Value}}\n  {proof}"]


def joined(book, capture, wasm, names, types, run, keys, place, record, fields, parts, stages=None, sides=None):
    """Join the stack check, the record's place and the run. Each is a lemma, so the kernel evaluates it once.

    With `sides`, the values of the compiled run and of the source, a run in one go and the evaluation are lemmas too."""
    how, args = wasm["procedure"], ", ".join([*names, "m"])
    binders = ", ".join(f"+{n}: {types[n]}" for n in [*names, "m"])
    inputs = f"Target.inputs({', '.join(names)})"
    source = f"G.eval(C.tree(),C.inputs({', '.join(n for n in types if re.fullmatch(r'p[0-9]+', n))}),S.Modulo{{m}})"
    given = (f"{how['depth']}n,Target.code(),{inputs},m,Target.plan(),[{', '.join(f'{k}n' for k in keys)}],"
             f"{spare_room(wasm)},{how['stack']}n,{record.pretty()}")
    lemma = "opened_module(" if place is None else "opened(" if len(capture.records) == 1 else f"opened_beside({place}n,"
    apart = "{}"
    if sizes := ",".join(f"{n}n" for n in joined_sizes(capture.evidence["functions"][0])):
        lemma, apart = f"opened_joined([{sizes}],{place}n,", f"W.split_records([{sizes}],{{}})"
    found = f"W.module_record({inputs})" if place is None else f"W.get({inputs},{place}n)"
    before = []
    if parts:
        # A long series of node allocations and links keeps the whole
        # preceding table alive in each call. Name the intermediate states
        # to avoid repeating the same prefix at every step.
        if stages is None and (clears_many(capture) or capture.evidence["function"] == "operation_reject_if"):
            stages = Named(book, types)
        # The callable proof names what it needs of the result.
        named = isinstance(stages, Named) and not isinstance(stages, Sections) and not callable(run)
        before, whole, result = staged(book, how, types, wasm, given, args, names, record, fields, keys, parts, stages)
        if named:
            # Clears have a straight-line evaluation. A node store can
            # fault on its index, so keep the path proof comparing the
            # bounds checks on the two sides.
            if clears_many(capture):
                lemmas, run = statements(book, types, result, Term(".Semantics_3a_Modulo", (abstract("m"),)))
                before += lemmas
            result = stages.reached(result)
        run = run(result) if callable(run) else run
        before.append(f"def agreed({binders}) ->\n  {{{apart.format(result.pretty())} ==\n    {source} : S.Value}}:\n  {run}")
        run = (f"%Equal.sym(S.Value,P.begun({given},{fields.pretty()}),\n    {result.pretty()},{whole}) :\n"
               f"    {{{apart.format('_')} == {source} : S.Value}}\n  agreed({args})" if sizes else
               f"Equal.trans(S.Value,P.begun({given},{fields.pretty()}),\n    {result.pretty()},\n    {source},\n"
               f"    {whole},\n    agreed({args}))")
    if sides and not parts:
        begun, (left, right) = apart.format(f"P.begun({given},{fields.pretty()})"), sides
        before = [f"def compiled({binders}) ->\n  {{{begun} ==\n    {left} : S.Value}}:\n  {{==}}",
                  f"def evaluated({binders}) ->\n  {{{right} ==\n    {source} : S.Value}}:\n  {{==}}",
                  f"def compared({binders}) ->\n  {{{left} ==\n    {right} : S.Value}}:\n  {run}"]
        run = (f"Equal.trans(S.Value,{begun},\n    {left},\n    {source},\n    compiled({args}),\n"
               f"    Equal.trans(S.Value,{left},\n    {right},\n    {source},\n    compared({args}),evaluated({args})))")
    helpers = [
        *before,
        f"def place({binders}) ->\n  {{{found} == W.Record{{{record.pretty()},0n,{fields.pretty()}}} : W.Slot}}:\n  {{==}}",
        f"def stack() -> {{Nat.is_le(W.stack_need(Target.code()),{how['stack']}n) == True{{}} : Bool}}:\n  {{==}}",
        f"def ran({binders}) ->\n  {{{apart.format(f'P.begun({given},{fields.pretty()})')} ==\n    {source} : S.Value}}:\n  {run}",
    ]
    return helpers, (f"P.{lemma}{given},{','.join(x.pretty() for x in fields.args)},\n    {source},"
                     f"place({args}),stack(),ran({args}))")


def closed(text):
    """Read one of the sample values below as a term."""
    if text.startswith("["):
        items = text[1:-1].split(", ")
        return reduce(lambda rest, x: Term(".Con", (closed(x), rest)), reversed(items), Term(".Nil"))
    if text[:1].isdigit():
        return Term("#", (int(text[:-1]),))
    return Term("." + text[:-2].replace("S.", "Semantics_3a_"))


def example_answer(shape):
    """One row, one byte or the number one for each part of an answer."""
    kind, *parts = shape
    name = lambda ctor, *args: Term(".Semantics_3a_" + ctor, args)
    nil, one = Term(".Nil"), Term("#", (1,))
    if kind == "S.Joint":
        return name("Pair", *map(example_answer, parts))
    if kind == "S.Part":
        return name("Field", Term("#", (parts[0],)), example_answer(parts[1]), example_answer(parts[2]))
    return {"S.Numeral": name("Word", one), "S.Truth": name("Bit", Term(".True")),
            "S.Listing": name("Table", Term(".Con", (nil, nil))),
            "S.Octets": name("Buffer", Term(".Con", (Term("#", (0,)), nil)), nil), "S.Nothing": name("EmptyRecord")}[kind]


def fitting(book, capture):
    return (lambda sample: with_answers(book, capture, sample)) if capture.known else None


def with_answers(book, capture, sample):
    """The same inputs with an answer to each call that the entry condition asks for."""
    start = len(capture.parameters) - len(capture.globals) - len(capture.known)
    shapes = {f["root"]: shape_term(f["known"]["shape"]) for f in capture.evidence["functions"] if "known" in f}
    lists = {f"answers{i}": example_answer(shapes[root]) for i, (root, _, _) in enumerate(capture.known, start)}
    inputs, found = [closed(x) for x in sample], {name: [] for name in lists}

    def answers(name, end):
        return reduce(lambda rest, pair: Term(".Semantics_3a_Pair", (pair, rest)), reversed(found[name]), end)

    budget = book.fuel, book.nodes
    try:
        for _ in range(8):
            book.fuel, book.nodes = 120_000, 700_000
            for i, name in enumerate(lists, start):
                inputs[i] = answers(name, abstract(name))
            env = Term("Capture_3a_inputs", tuple(inputs))
            value = book.quote(book.unquote(Term("Goose_3a_eval", (Term("Requires_3a_entry"), env, Term(".Semantics_3a_Exact")))))
            asked = next((t for t in terms(value) if t.name == "Semantics_3a_recall" and not variables(t.args[1])), None)
            if asked is None:
                break
            name = asked.args[0].name[1:]
            found[name].append(Term(".Semantics_3a_Pair", (asked.args[1], lists[name])))
        if value != Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (Term(".True"),)),)):
            return None
    except (Unsupported, Neutral):
        # This sample is only a suggestion. Another one can fit.
        return None
    finally:
        book.fuel, book.nodes = budget
    if not any(found.values()):
        # This sample already satisfies the guard independently of
        # every answer. No later sample needs an answer table built.
        return sample
    texts = [answers(name, Term(".Semantics_3a_EmptyRecord")).pretty() for name in lists]
    return (*sample[:start], *texts, *sample[start + len(texts):])


def propose(bend, run, source, modules, capture, contracts, expected, supplied_laws=False, wasm=None, partial=False,
            *, model=None):
    if compares_slice(capture) and capture.traversal and capture.predicate and not partial:
        if model is None:
            raise Unsupported("missing model for an inlined byte comparison")
        modules = {**modules, "Model.bend": model}
    program = printed(bend, run, source, modules, expected, share_numbers=wide_clear(capture))

    def attempt(book):
        if partial:
            return bounded(lambda: agreement(book, capture, modules.get("Target.bend"), wasm))
        return bounded(lambda: proof(book, capture, contracts, expected, modules.get("Target.bend"), supplied_laws, wasm))

    try:
        return attempt(Book(program))
    except Unsupported as error:
        # A proof without conditions can't be split up by hand, so it is worth more time and memory.
        if not partial or not outgrown(error):
            raise
    return attempt(Book(program, budget=30))


def outgrown(error):
    """Whether a search failed because it ran out of steps."""
    while error is not None and not isinstance(error, Outgrown):
        error = error.__cause__
    return error is not None


def backend(bend, run, source, modules, capture, wasm):
    """Propose the target agreement alone, beside a manual proof of the source laws."""
    book = inspect(bend, run, source, modules, None)
    sizing = fits_table(capture.emission)
    sections = sizing and not wasm["procedure"]["depth"] and not clears_many(capture)
    if sizing:
        # Use the same sequential reduction as in agreement(). The target
        # equality still covers faults outside the source entry condition.
        book.sequential = True
        # A push on one arm followed by a resize on both can require the
        # larger untrusted search budget normally used by propose's retry.
        scale = 30 if sections and capture.emission.get("pushes") else 10
        book.fuel, book.nodes = scale * book.fuel, 10 * book.nodes
    return bounded(lambda: execution(book, capture, wasm, modules.get("Target.bend"), compact=sections))


def bounded(search):
    # BendTT represents naturals and lists as nested constructor pairs, so an
    # offset of a few thousand bytes in a record takes as many frames.
    # The recursion limit is shared by all threads. Keep another search
    # from restoring it during reduction. Bend and BendTT run outside
    # this section and can check different functions concurrently.
    with _reduction_lock:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 40000))
            return search()
        except RecursionError as exc:
            raise Unsupported("branch search reached the recursion limit") from exc
        except (IndexError, KeyError, StopIteration, Neutral) as exc:
            raise Unsupported("branch search could not reduce the exported program") from exc
        finally:
            sys.setrecursionlimit(limit)
