"""Propose proofs for read-only queries with any nesting of loops.

The source tree, the model and the emitted code each repeat a loop with a
limit. Every loop stays closed until a proof opens one round of it. A goal in
which both sides wait for the same loop is an arrival at that loop. Generalising
all arrivals at a loop, until each one fits, gives the statement for an
induction on its rounds: a value that a round changes becomes a variable, and
two values that always change together share one variable. If the loop goes over
the elements of a table, the proof that it ends also keeps the relation between
its index and its remaining rounds (src/Countdown.bend). The statement about
an inner loop also mentions the rounds that the outer loop has left, and takes
the outer induction hypothesis as an argument. Bend and BendTT check every
proposal against the actual interpreters.
"""

import math
import re
import shutil
import sys
import tempfile
from functools import cache, reduce
from itertools import count, islice, product
from pathlib import Path

import proof_calls
import proof_digits
import proof_unfolding
import proof_guards
import proof_search
from proof_export import exported
from proof_paths import (STORES, WRITTEN_FLAG, _reduction_lock, assigned_bit, closed_value, constant_bits, copies_flags,
                         keep_entry_tests, named_numbers, rank_tests, replace, revises_many, row_edit, terms)
from proof_recursion import ALIASES, COMPARE, IMPORTS, PRODUCT, RUN, SHARED, Search, Text, call, substitute, unbound, var, variables
from trusted.capture import joined_sizes, query_loops
from trusted.loops import write_limits
from proof_stages import more
from proof_terms import FUNCTION, Book, Neutral, Pair, Term, Unsupported, expanded_mask, named, natural, rebuilt

# The functions that expand a loop, with the rounds that are left as the
# first argument.
EXPANDED = ("Goose_3a_descend", "Wasm_3a_rounds__left", "Goose_3a_walk", "Semantics_3a_acyclic")
MAGNITUDE = "Model_3a_initial__magnitude"
FUEL = var("n")
# From this many locals on, a proof keeps what follows a loop out of the statement about it.
LOCALS = 20
# How many parts the two sides of a loop's statement can have with each part written in full.
LONGEST = 100_000
UNLESS = "Recursion_3a_unless"
TABLE = "List<&2,List<&2,Nat>>"
# What a run keeps as it is: code, source trees and the shape and the fields of the inputs.
PIECES = {**{name: kind for name, kind in SHARED.items() if kind in ("W.Code", "W.Slot") and name.startswith(".")},
          ".Wasm_3a_Column": "W.Slot", ".Wasm_3a_Cell": "W.Slot", ".Wasm_3a_Entry": "W.Slot",
          ".Goose_3a_Let": "G.Expr", ".Goose_3a_If": "G.Expr", ".Goose_3a_Block": "G.Expr",
          **dict.fromkeys((f".Wasm_3a_{x}" for x in ("Switch", "Keep", "Within", "Between", "Turns", "LendWhole", "LendAnswer")), "W.Plan")}


# In a loop that writes numbers these are repeated in every test, so they get a name too.
WRITTEN = {".Semantics_3a_Field": "S.Atom", ".Goose_3a_Bind": "G.Env", "Semantics_3a_difference": "Nat",
           **dict.fromkeys(("Semantics_3a_apply:push", "Semantics_3a_apply:splice", "Semantics_3a_seq", "Semantics_3a_chain", "Semantics_3a_within",
                            "Semantics_3a_choose", "Semantics_3a_update", "Semantics_3a_settle", "Semantics_3a_first", "Semantics_3a_second"), "S.Value"),
           ".Goose_3a_Step": "G.Expr"}


# Traversing a linked table repeats the current environment, the checked
# lookup and the value containing the next link in many call conditions.
LINKS = {**WRITTEN, ".Semantics_3a_Pair": "S.Atom",
         **dict.fromkeys(("Goose_3a_execute", "Semantics_3a_member", ".Semantics_3a_Good",
                          "Semantics_3a_apply:column", "Semantics_3a_binary__with", "Semantics_3a_stage"), "S.Value")}


# Large literals in a fill proof are repeated as unary integers in the kernel.
FILLING = {**WRITTEN, "#": "Nat", "Bits_3a_masked": "Nat"}


# What a step replaces there, with its type.
HOLES = {"Bits_3a_fill": "Nat", "Bits_3a_low": "Nat", "Signed_3a_high": "Bool", "Wasm_3a_run": "S.Value", "Goose_3a_execute": "S.Value", "Wasm_3a_stack__use": "W.Frames",
         "Wasm_3a_placed__row": "List<&2,List<&2,Nat>>",
         "Semantics_3a_joined": "List<&2,Nat>", "Leb.encode": "List<&2,Nat>", "Nat.cmp": "Cmp", "Cmp.is__lt": "Bool", "Cmp.is__eq": "Bool"}


@cache
def is_loop(term):
    return term.name in EXPANDED or term.name.startswith("Model_3a_loop")


def loop_site(term):
    # The model names the loop. The other interpreters also pass its
    # program and frame before the state that changes each round.
    return term.name if term.name.startswith("Model") else Term(term.name, term.args[1:5])


# The variables that stand for the programs of the writers, and the names of what is known of them.
HIDDEN, KNOWN = "program", "same"
LOOPED = "Wasm_3a_looped__run"
# The arguments of such a run that hold its state.
STATE = (2, 4, 7)


# The functions that write a signed number in groups of seven bits, and where they take the number.
SIGNED_DIGITS = {"Wasm_3a_group__entry": 1, "Semantics_3a_slice__groups": 3, "Semantics_3a_immediate": 1}
# The types of the number and of the answer.
DIGIT_TYPES = {"Wasm_3a_group__entry": ("Nat", "S.Value"), "Semantics_3a_slice__groups": ("S.Value", "S.Value"),
               "Semantics_3a_immediate": ("Nat", "List<&2,Nat>")}


class LoopBook(Book):
    """Unfold a loop only if its rounds are 0 or 1n+k for a variable k."""

    # Whether to run a loop with a known number of rounds too.
    known = False
    # The compiled writers of a number's digits, by their code, and the bodies of the instruction writer in the source.
    writers = {}
    instructions = {}
    # The bodies of the writer of address constants in the source, and its compiled code.
    constants = {}
    senders = set()
    # Whether the writers of signed numbers stay as they are.
    closed = False
    shared_quotes = None
    replacing = False

    def quote(self, value):
        """Share equal syntax rebuilt by different calls to the same loop."""
        term = super().quote(value)
        if self.shared_quotes is None:
            return term
        # Quote before lookup. Forcing a suspension and charging the term
        # budget must still happen, even for an already seen result.
        return self.shared_quotes.setdefault((term.name, term.args), term)

    def waits(self, args):
        """Whether this is a run of such a writer for a number that isn't known."""
        return bool(self.writers) and self.quote(args[0]) in self.writers and proof_digits.compiled_parts(self.quote(args[1])) is not None

    def follows(self, args):
        """Whether the source waits here for a value. What follows stays as it is until then, since both arms of each test would be written out."""
        if not self.writers:
            return False
        env = self.force(args[1])
        if type(env) is not Pair or self.force(env.first) != proof_digits.BIND:
            return False
        value = self.quote(self.data(self.data(env.rest).rest).first)
        return value.name.startswith("$h") or value.name == proof_digits.GOOD and value.args[0].name.startswith("$h")

    def writes(self, args):
        """Whether this is the loop of such a writer in the source."""
        if not self.writers:
            return False
        tree = self.force(args[0])
        if type(tree) is not Pair:
            return self.quote(args[0]) in self.instructions
        if self.instructions and self.force(tree.first) == ".Goose_3a_Block" and (body := self.quote(args[0])) in self.instructions:
            return proof_digits.instruction_waits(self.quote(args[1]), self.instructions[body])
        if self.force(tree.first) != proof_digits.STEP:
            return False
        slots = proof_digits.digit_loop(self.quote(args[0]))
        value = slots and proof_digits.bound(self.quote(args[1]), proof_digits.BIND, slots[1])
        return bool(value) and not proof_digits.known(value)

    def invoke(self, fn, args):
        if fn == "Bits_3a_width":
            # The width of a 32-bit literal in a result pair is fixed by
            # expand. Leave open group lists to ordinary reduction.
            bits = self.quote(args[0])
            if bits.name == "Bits_3a_expand" and width_of(bits) == 32 and fixed_word(bits) is not None:
                return natural(32)
            # GtS64 and Sub64 check the width of Pattern before using it.
            # Expand takes its width from the list spine, even when the
            # low payload depends on the input. Bend checks the reduction.
            if MAGNITUDE in self.raw and initial_group(bits):
                return natural(64)
        if fn in EXPANDED or fn.startswith("Model_3a_loop"):
            rounds = self.quote(args[0])
            if rounds != Term("#", (0,)) and not (self.known and rounds.name == "#") and not (rounds.name == ".Succ" and rounds.args[0].name.startswith("$")):
                return self.wrap_call(fn, args)
        # Keep a staged row intact until its column widths are symbolic.
        if self.replacing and fn == "Wasm_3a_placed__row":
            return self.wrap_call(fn, args)
        # A field initialized to -1 is a boundary in the source but a
        # mask after the compiled frame copy. B.boundary(False{}, n)
        # reduces to Z.mask(n). Use the same term for the next iteration.
        if self.replacing and fn == "Bits_3a_boundary" and self.quote(args[0]) == Term(".False"):
            return self.invoke("Signed_3a_mask", args[1:])
        if fn == "Bits_3a_word__or" and self.quote(args[0]) == Term("#", (64,)):
            # The name that `joined` gives a union of 64 bits.
            fn = "Bits_3a_disjoin"
        if fn == "Wasm_3a_run" and self.waits(args) or fn == "Goose_3a_execute" and (self.follows(args) or self.writes(args)):
            return self.wrap_call(fn, args)
        if self.closed and fn in SIGNED_DIGITS and not proof_digits.written_out(self.quote(args[SIGNED_DIGITS[fn]])):
            return self.wrap_call(fn, args)
        if self.constants and (fn == proof_digits.CONSTANT and proof_digits.constant_places(self.quote(args[1])) or fn == "Goose_3a_execute" and self.sends(args)):
            return self.wrap_call(fn, args)
        if fn == "Wasm_3a_stack__use" and (body := self.first_round(self.force(args[0]))):
            return self.invoke(fn, [self.unquote(body)])
        return super().invoke(fn, args)

    def sends(self, args):
        """Whether the source writes an address constant here whose number isn't known."""
        tree = self.force(args[0])
        if type(tree) is Pair and self.force(tree.first) != ".Goose_3a_Block":
            return False
        slots = self.constants.get(self.quote(args[0]))
        return bool(slots) and proof_digits.constant_waits(self.quote(args[1]), slots)

    def first_round(self, code):
        """The body of a loop whose rounds are not written out, from the mark before them."""
        if type(code) is not Pair or self.force(code.first) != ".Wasm_3a_Loop":
            return None
        rounds = self.force(self.data(self.data(code.rest).rest).first)
        if type(rounds) is Term and rounds.name == "Wasm_3a_rounds__left" and rounds.args[0].name == ".Succ":
            return rounds.args[2]
        return None


class Types:
    """The declared types of all constructor fields and function parameters."""

    def __init__(self, sources):
        self.fields, self.params = {}, {}
        for module, text in sources.items():
            text = re.sub(r"#[^\n]*", "", text)
            local = set(re.findall(r"^type (\w+)", text, re.M))
            imports = dict((alias, name) for name, alias in re.findall(r"^import \./(\w+)\.bend as (\w+)", text, re.M))

            def full(ty):
                ty = re.sub(r"\s+", "", ty)
                ty = re.sub(r"(?<![\w.&])([A-Z]\w*)(?![\w.])", lambda m: f"{module}.{m[1]}" if m[1] in local else m[1], ty)
                return re.sub(r"\b(\w+)\.(\w+)", lambda m: f"{ALIASES.get(imports.get(m[1], m[1]), m[1])}.{m[2]}", ty)

            for body in re.findall(r"^type \w+[^\n]*:\n((?:(?:  [^\n]*)?\n)+)", text, re.M):
                for name, args in re.findall(r"(\w+)\{([^{}]*)\}", body):
                    self.fields[f".{module}_3a_{name}".replace("_", "__").replace("__3a__", "_3a_")] = self.split(args, full)
            # Inspect is the exported entry module. Its own helpers, such
            # as reached over a sequence of checks, have unqualified names.
            prefix = "" if module == "Inspect" else f"{module}_3a_"
            for name, args in re.findall(r"^def (\w+)\(((?:[^()]|\([^()]*\))*)\)", text, re.M):
                self.params[prefix + name.replace("_", "__")] = self.split(args, full)

    @staticmethod
    def split(args, full):
        found, depth, start = [], 0, 0
        for i, c in enumerate(args + ","):
            depth += c in "<({"
            depth -= c in ")}" or c == ">" and args[i - 1] != "-"
            if c == "," and depth == 0:
                if args[start:i].strip():
                    name, _, ty = args[start:i].partition(":")
                    if "~" not in name:
                        found.append(full(ty) or None)
                start = i + 1
        return found

    def arguments(self, term, ty):
        if term.name in (".Con", ".Some"):
            inner = re.fullmatch(r"(?:List|Maybe)<&2,(.*)>", ty or "")
            item = inner[1] if inner else None
            return [item, ty] if term.name == ".Con" else [item]
        if term.name == ".Succ":
            return ["Nat"]
        if term.name.startswith(RUN):
            return ["W.Code", "W.Flow", "Nat", "Nat", "Nat", "Nat"]
        known = self.fields if term.name.startswith(".") else self.params
        # A specialized application such as S.apply:pair still
        # consumes the same two arguments as the original.
        found = known.get(term.name.partition(":")[0], [])
        return found if len(found) == len(term.args) else [None] * len(term.args)


class Rounds(Text):
    """Print a run with separate budgets for each loop."""

    aliases = {**ALIASES, "Countdown": "Count", "ConstantCall": "Constant"}
    spelled = False
    saved = None
    local_inputs = False
    share_sizes = False
    prefix_limit = None
    scan_budget = None
    entry_rounds = entry_loops = None
    fixed = {**SHARED, **PIECES, **LINKS, "Semantics_3a_answer__rows": TABLE,
             "Semantics_3a_recall": "S.Atom", "Semantics_3a_rows": "Nat"}
    inline = ()
    # Whether the runs belong to a record procedure, which steps with W.held_ordinary. Set for each function.
    stepped = False
    # The names of its runs that step with W.held_seeing, as a part that only reads does.
    seeing = frozenset()
    # Local work lists use the frame and pool operations of W.listing.
    listed = False
    # Keep the byte writer's call rule when the query loop exits.
    printing = False
    # The names of the pieces that no step changes, one for each in the whole proof, or None without such names.
    # The kernel runs two programs that are the same but for the names in them.
    pieces = None
    # Whether everything else is written in full beside these names.
    whole = False
    # The text that writes them.
    apart = None
    inputs = {}
    # Further parts with a name in a loop that writes numbers, and the variables that stand for a part that changes.
    more = {}
    holes = {}
    # The bodies of the source tree's loops that have a name, with the names, or None.
    # No step before a loop runs it then, because the kernel cannot look into the name.
    closing, closed = None, "loop{}"
    share_bound = False
    initial_env = None

    def show_bindings(self, env, inputs):
        """Keep the original input name but expose every later G.Bind to Unfold.let_scope."""
        self.inline = (proof_unfolding.BIND,)
        self.initial_env = env
        self.names[env] = inputs

    def plain(self, term):
        if self.share_bound and term.name == "Semantics_3a_chain" and term.args[1].name == FUNCTION:
            value, body = term.args
            # S.chain passes the whole successful value to its continuation.
            before = self.show(value)
            outer, self.holes = self.holes, {**self.holes, body.args[0].name[1:]: "S.Value"}
            try:
                return call("S.chain", before, self.show(body))
            finally:
                self.holes = outer
        if term.name.startswith(RUN):
            code, flow, m, limit, inner, budget = term.args
            if limit != inner or limit != Term("#", (10,)):
                raise Unsupported("a loop inside a run with other limits")
            code, flow, m, budget = map(self.show, (code, flow, m, budget))
            if self.listed:
                return f"W.listed_within({code}, {flow}, {m}, {budget})"
            if self.printing:
                return (f"W.dispatch_by(~W.field_block,~W.advance_step,~W.round_start,~W.print_call,"
                        f"{code},{flow},{m},10n,10n,{budget})")
            if self.stepped:
                step = "held_seeing" if term.name in self.seeing else "held_ordinary"
                return f"W.drive(~W.{step},~W.round_start,{code},{flow},{m},10n,10n,{budget})"
            return f"W.looped_within({code}, {flow}, {m}, {budget})"
        if term.name == "Wasm_3a_run__looped":
            # The theorem writes these numbers without names, and the kernel would run the function for each spelling.
            return call("W.run_looped", *map(self.unnamed, term.args))
        return super().plain(term)

    def nameable(self, term):
        """Whether a repeated part gets a name. The kernel runs what a name stands for
        before it compares it, so with `spelled` everything is written in full."""
        return not self.spelled

    def defined(self, term, kind, text, given={}):
        # The prefix proof names its budget while search still sees the
        # concrete bound. Include that name in every helper which uses it.
        if self.prefix_limit is not None:
            term = replace(term, self.prefix_limit, var("rounds"))
        return super().defined(term, kind, text, given)

    def entry_budget(self, term):
        # The callee can run a second loop with the identical bound. Only
        # the loop reached at entry receives the prefix's abstract budget.
        if is_loop(term) and term.args[0] == self.entry_rounds and loop_site(term) in self.entry_loops:
            return Term(term.name, (var("rounds"), *term.args[1:]))
        return term

    def show(self, term):
        if self.entry_loops is not None:
            term = rebuilt(term, self.entry_budget)
        if self.closing is not None and term.name == "Goose_3a_descend" and loop_body(term):
            return f"G.descend({self.show(term.args[0])}, {self.show(term.args[1])}, {self.closed.format(loop_number(self.closing, term.args[2]))})"
        if term.name == "#" and self.pieces is not None and self.apart is not None and not self.whole and self.LARGE <= term.args[0] < 1 << 14:
            return self.number(term)
        kind = PIECES.get(term.name) or self.more.get(term.name)
        if self.pieces is not None and kind and term not in self.names and not self.closes(term) and term.name not in self.inline:
            free = unbound(term) if self.more else variables(term)
            inputs = {**self.inputs, **self.params, **self.holes} if self.more else self.inputs
            if self.share_bound:
                inputs = {**inputs, **self.tests}
            if self.apart is not None and term not in self.pieces and free <= set(inputs) and not (self.spelled or self.whole):
                # A name for the whole proof cannot use the names of this text.
                Rounds.apart.show(term)
            elif term not in self.pieces and free <= set(inputs):
                # Give both sides of the join the same pieces, with the
                # nested scan's initial count supplied as an argument.
                if self.scan_budget is not None and "trips" not in free and variables(self.scan_budget) <= free:
                    open_term = replace(term, self.scan_budget, var("trips"))
                    if open_term != term:
                        outer, self.holes = self.holes, {**self.holes, "trips": "Nat"}
                        try:
                            opened = self.show(open_term)
                        finally:
                            self.holes = outer
                        text = re.sub(r"\btrips\b", self.unnamed(self.scan_budget), opened)
                        self.names[term] = text
                        return text
                text = super().show(term)
                if self.prefix and re.search(rf"\b{self.prefix}_part\d", text):
                    # A name for the whole proof stands before the names of this text.
                    apart = Rounds(self.params, "", self.local, self.types)
                    apart.holes = self.holes
                    self.names[term] = apart.show(term)
                    return self.names[term]
                args = [p for p in inputs if p in free]
                formal = ", ".join(f"+{p}: {inputs[p]}" for p in args)
                name = f"piece{len(self.pieces)}"
                size = term.args[0] if term.name == "#" else len(text)
                self.pieces[term] = (text, None) if size <= 60 else (call(name, *args), f"def {name}({formal}) -> {kind}:\n  {text}\n")
            if term in self.pieces:
                self.names[term] = self.pieces[term][0]
        text = super().show(term)
        if (self.saved and term.name in self.saved.closed and 110 < len(text) <= 65536
                and text not in self.saved.parts and not variables(term)):
            self.saved.record(text, "G.Expr", {})
        if self.saved and self.initial_env is not None and term.name == proof_unfolding.BIND and term != self.initial_env:
            # The same environment may already have been printed elsewhere in the proof.
            self.saved.visible.add(text)
        if (self.share_sizes and self.saved and term.name in ("Goose_3a_execute", "Semantics_3a_update", "Semantics_3a_seq")
                and 220 < len(text) <= 250000 and text not in self.saved.parts and variables(term) <= self.inputs.keys()):
            # A table bound in a later walk can depend on a returned record.
            # Name the computation of that record, keeping Bind visible.
            self.saved.record(text, "S.Value", self.inputs)
        if self.saved and 110 < len(text) <= 2200 and term.name in self.fixed and text not in self.saved.parts:
            # The same row lookup can depend on a loop-local value.
            # Pass that value explicitly, leaving the environment visible.
            scope = self.inputs
            if self.local_inputs or term.name in ("Semantics_3a_recall", "Semantics_3a_answer__rows"):
                scope = {**scope, **self.params}
            if variables(term) <= scope.keys():
                self.saved.record(text, self.fixed[term.name], scope)
        return text

    # Numbers from here on get a name beside these names, and the step from one definition to the next.
    LARGE, GAP = 100, 32

    def unnamed(self, term):
        """The text of a term, or a number without a name."""
        return f"{term.args[0]}n" if term.name == "#" else self.show(term)

    def number(self, term):
        """The name of a large number. The kernel reads each number as nested successors, thousands in every goal."""
        if term not in self.pieces:
            n = term.args[0]
            less = (n - 1) // self.GAP * self.GAP
            self.pieces[term] = f"number{n}()", f"def number{n}() -> Nat:\n  {self.show(more(Term("#", (less,)), n - less))}\n"
        return self.pieces[term][0]

    def closes(self, term):
        """Whether a part names a loop, so that its definition takes a parameter for it, see `with_loops`."""
        # A saved answer can bind a continuation that runs the loop.
        # Its proof takes the loop body as a parameter even if the answer
        # itself is closed and could be written as a global definition.
        return self.closing is not None and any(loop_body(t) for t in terms(term, continuations=True))

    @classmethod
    def written(cls, *uses):
        """The named pieces used by the generated proof, or all pieces if no roots are supplied."""
        definitions = [(call.partition("(")[0], text) for call, text in (cls.pieces or {}).values() if text]
        if uses:
            # Search can try a proof and discard it. Children always get
            # names before their parents, so one backwards walk finds
            # every piece reachable from the proof that was kept.
            names = re.compile(r"\b\w+\b")
            needed = {name for text in uses for name in names.findall(text)}
            for name, text in reversed(definitions):
                if name in needed:
                    needed.update(names.findall(text))
            definitions = [(name, text) for name, text in definitions if name in needed]
        return "\n\n".join(text for _, text in definitions)


def mask_width(term):
    """The literal width of an unsigned maximum, before or after decoding."""
    if (term.name in ("Signed_3a_mask", ".Semantics_3a_Ones")
            or term.name == ".Semantics_3a_Limit" and term.args[0] == Term(".False")):
        size = term.args[-1]
        if size.name == "#":
            return size


def counted_out(term):
    """Whether this is a negative number that an arithmetic shift made. The kernel counts its upper bits in unary."""
    return term.name == "Bits_3a_fill" and term.args[0].name == ".True" and unbound(term) == variables(term)


def loop_body(term):
    """The body of a loop of the source tree, if it is the same in every place."""
    return term.args[2] if term.name == "Goose_3a_descend" and term.args[2].args and not variables(term.args[2]) else None


def loop_number(loops, body):
    """The number of a loop's body. Its bound variables may have other names elsewhere."""
    return loops.setdefault(named(body), len(loops))


def answering(table):
    """The variable for the answers of the called function that left this table, or None."""
    while table.name in ("Semantics_3a_answer__rows", "Semantics_3a_part__at", "Semantics_3a_right__part"):
        table = table.args[0]
    return table.args[0] if table.name == "Semantics_3a_recall" else None


def generalise(types, lemma, new, fresh, taken=frozenset(), *, nested=False):
    """The most specific sides that cover a statement and a new goal, the new variables, the
    tables whose number of rows they keep, and the variable for each pair of values."""
    pairs, kinds, kept, stays = {}, {}, {}, set()

    def opened(a, b, ty):
        if (a, b) not in pairs:
            if ty is None:
                raise Unsupported(f"no type for the part of a round {a.brief()[:120]} / {b.brief()[:120]}")
            reuse = a.name[1:] in lemma.open and a.name[1:] not in kinds and a.name[1:] not in taken
            name = a.name[1:] if reuse else f"x{next(fresh)}"
            pairs[a, b] = var(name)
            kinds[name] = ty
            if name in lemma.kept:
                kept[name] = lemma.kept[name]
            elif ty == TABLE and not reuse and a.name[1:] not in lemma.open and original(a) == original(b):
                kept[name] = original(a)
        return pairs[a, b]

    done = {}

    def visit(a, b, ty, seen=frozenset()):
        key = a, b, ty, seen
        if key not in done:
            done[key] = cover(a, b, ty, seen)
        return done[key]

    def cover(a, b, ty, seen):
        if a == b:
            stays.update(variables(a))
            return a
        if a.name == b.name == "Bits_3a_extend" and a.args[:2] == b.args[:2] and (a.args[2], b.args[2]) in pairs:
            # The program keeps a link as it is, and the condition its widened copy.
            return Term(a.name, (*a.args[:2], pairs[a.args[2], b.args[2]]))
        if ty == TABLE and answering(a) != answering(b):
            # Two paths called other functions, which both left a new table.
            return opened(a, b, ty)
        if a.name == b.name == "Semantics_3a_visits":
            # Keep the second budget linked to the rows it counts.
            return Term(a.name, (visit(*a.args, *b.args, types.arguments(a, ty)[0]),))
        if a.name == b.name == "Semantics_3a_count":
            # The length of a text that a round changes stays the length of that text.
            return Term(a.name, (visit(*a.args, *b.args, types.arguments(a, ty)[0]),))
        chain = a.name in (".Wasm_3a_SetAt", ".Goose_3a_Bind")
        shadowed = chain and len(a.args) == 3 and a.args[0] in seen
        # A continuation can copy its argument into the same slot twice.
        # Passing the second binding as an environment to the induction
        # hypothesis would take h0 (or a deeper argument) out of scope.
        if shadowed and a.name == ".Goose_3a_Bind" and a.args[:2] == b.args[:2]:
            # A nested scan can also bind a projection of a local.
            # Keep the environment open through every such binding.
            if (re.fullmatch(r"\$h\d+", a.args[1].name)
                    or nested and any(re.fullmatch(r"h\d+", p) for p in unbound(a))):
                shadowed = False
        if (a.name != b.name or len(a.args) != len(b.args) or a.name == "#" or a.name.startswith("$")
                or not a.args or ty == "Nat" or chain and (a.args[0] != b.args[0] or shadowed)):
            return opened(a, b, ty)
        if chain:
            # What a newer value hides is never read again.
            slot, value, rest = a.args
            _, other, tail = b.args
            kind = types.arguments(a, ty)
            return Term(a.name, (slot, visit(value, other, kind[1]), visit(rest, tail, kind[2], seen | {slot})))
        return Term(a.name, tuple(visit(x, y, t) for x, y, t in zip(a.args, b.args, types.arguments(a, ty))))

    sides = tuple(visit(a, b, None) for a, b in zip(lemma.sides, new))
    if clash := stays & set(kinds):
        # A variable that stays in one place and changes in another needs two names.
        return generalise(types, lemma, new, fresh, taken | clash, nested=nested)
    return sides, kinds, kept, pairs


def set_apart(sides, size, known, fresh):
    """Variables for what earlier calls of known functions left, where a statement would repeat it too often.
    What a call left is a part of what the next one gets, so its text grows with each call by a factor."""
    text = Rounds({}, "", "")
    if sum(map(text.parts, sides)) <= LONGEST:
        return sides, {}
    fixed = set(terms(size)) if size else ()
    names = {}

    def stop(part):
        if part.name != "Semantics_3a_recall" or part in fixed or not variables(part) <= known.keys():
            return None
        return names.get(part) or names.setdefault(part, var(f"x{next(fresh)}"))

    sides = tuple(rebuilt(side, stop=stop) for side in sides)
    return sides, {x.name[1:]: "S.Atom" for x in names.values()}


def original(table):
    """The table before the stores to its rows."""
    while table.name in STORES:
        table = table.args[0]
    return table


def match(pattern, term, names, found):
    """Find what the variables in `names` stand for in the term. Look at each pair of shared parts once."""
    seen, waiting = set(), [(pattern, term)]
    while waiting:
        a, b = waiting.pop()
        if (id(a), id(b)) in seen:
            continue
        seen.add((id(a), id(b)))
        if a.name.startswith("$") and a.name[1:] in names:
            if found.setdefault(a.name[1:], b) != b:
                return False
        elif a.name != b.name or len(a.args) != len(b.args) or a.name == "#" and a != b:
            return False
        elif a.name != "#":
            waiting.extend(zip(reversed(a.args), reversed(b.args)))
    return True


def ahead(term):
    """What follows the loops that run next."""
    done = {}

    def visit(t):
        if is_loop(t) and t.args[0] == FUEL:
            return FUEL
        if not t.args or t.name == "#":
            return t
        if t not in done:
            done[t] = Term(t.name, tuple([visit(a) for a in t.args]))
        return done[t]

    return visit(term)


def numbered(term):
    """Name the variable of each continuation by its depth, as `Book.function` does."""
    done = {}

    def visit(t, depth):
        if not t.args or t.name == "#":
            return t
        if (t, depth) not in done:
            if t.name == FUNCTION:
                bound = Term(f"$h{depth}")
                body = t.args[1] if t.args[0] == bound else replace(t.args[1], t.args[0], bound)
                done[t, depth] = Term(FUNCTION, (bound, visit(body, depth + 1)))
            else:
                done[t, depth] = Term(t.name, tuple([visit(a, depth) for a in t.args]))
        return done[t, depth]

    return visit(term, 0) if any(t.name == FUNCTION for t in terms(term)) else term


def start_loops(term, loops, nested=False):
    """Name the rounds that these loops have left, but not in the body of another loop."""
    done = {}

    def visit(t):
        if t in loops:
            return Term(t.name, (FUEL, *t.args[1:]))
        if nested and t.name == "Goose_3a_descend":
            # The next scan can ask for the length of a record left
            # by this one. Its body still belongs to the inner loop.
            count, *rest = t.args
            if count.name == "Semantics_3a_visits":
                return Term(t.name, (visit(count), *rest))
            if count.name == ".Succ" and Term(t.name, (count.args[0], *rest)) in loops:
                return Term(t.name, (Term(".Succ", (FUEL,)), *rest))
        if not t.args or t.name == "#" or t.name in EXPANDED:
            return t
        if t not in done:
            # The next loop of a model can start from what this one found.
            kept = t.args[:1] if is_loop(t) else ()
            done[t] = Term(t.name, (*kept, *[visit(a) for a in t.args[len(kept):]]))
        return done[t]

    return visit(term)


class Counted(Exception):
    """The variable of a loop that holds its index in a table, and its direction."""


class Later(Unsupported):
    """A loop behind another one needs a part of the entry condition."""


class Signed(Exception):
    """A loop whose rounds need to know that the length of its table is an i64 that is not negative."""


class Tallied(Exception):
    """A variable of a loop that a round increases by at most one."""


class Roomy(Exception):
    """A variable that some rounds of a loop count down, which can become negative."""


class Spanned(Exception):
    """A part of a text that a loop reads, as its start, its length and the length of the text."""


class Widen(Exception):
    """An arrival that the current statement about a loop does not cover."""


class Lemma:
    """The statement about any number of remaining rounds of one loop."""

    def __init__(self, index, name, sides, params, kinds, size=None, counter=None, way=None, floor=None, rooms=(),
                 kept=None, given=()):
        self.index = index
        self.name = name
        self.sides = sides
        # Source spelling before opening a repeated comparison.
        self.source_form = None
        # The rounds at the start, less one, and the index that counts up to it.
        # The index is None until a proof meets it, and False if there is none.
        # It goes up from zero, down from the size, or falls to the floor from
        # a start that is at most the size. If the loop closes, a round either
        # raises the index or lowers its end, which is the floor here.
        self.size = size
        self.counter = counter
        self.way = way
        self.floor = floor
        # An index whose end this loop also lowers, before the end is a variable.
        self.closing = None
        # The programs of a sizing loop and any following scans.
        self.sized = None
        # Other variables that lose one in some rounds.
        self.rooms = list(rooms)
        # Tables that a round can store into, with a table of the same length
        # that no round changes.
        self.kept = dict(kept or {})
        # Parts of texts that no round changes.
        self.spans = []
        # Whether a round needs to know that the size has a clear sign bit.
        self.signed = False
        # Variables that go up by at most one, with the zero or one that they
        # start from, and those that do not.
        self.tallies, self.others = {}, []
        free = set().union(*map(variables, sides)) - {"n"}
        # The facts about an enclosing loop mention its next index.
        free |= {p for p in params if re.fullmatch(r"y\d+", p) and f"r{p[1:]}" in free}
        if size:
            free |= variables(size)
        free |= set().union(*map(variables, self.kept.values()))
        # Every statement carries the facts from the entry condition.
        free |= set().union(*(variables(t) & set(params) for t in given))
        self.params = {**{p: t for p, t in params.items() if p in free or p == "query" or p.startswith(HIDDEN)}, **{x: t for x, t in kinds.items() if x in free}}
        self.open = [x for x in self.params if x in kinds]
        # The enclosing loops whose rounds go on behind this one.
        self.outer = [int(p[1:]) for p in self.params if re.fullmatch(r"r\d+", p)]

    def instance(self, sides):
        found = {}
        if not all(match(a, b, self.open, found) for a, b in zip(self.sides, sides)):
            return None
        return tuple(found[p] if p in self.open else var(p) for p in self.params)

    def values(self):
        """The arguments of a model's and a source tree's loop that hold values, with their types, or None.

        Each is its place, (side, argument), and its type. All others are variables or constants.
        """
        return loop_values(*self.sides)


def loop_values(model, source):
    if not model.name.startswith("Model") or source.name != "Goose_3a_execute":
        return None
    places = {}
    for i, term in enumerate(model.args[1:], 1):
        if term.name == ".Semantics_3a_Good":
            places[0, i] = "S.Value"
        elif term.args:
            return None
    return {**places, (1, 1): "G.Env"}


def placed(sides, terms):
    """Two sides with other terms at some of their arguments."""
    return tuple(Term(side.name, tuple(terms.get((k, i), x) for i, x in enumerate(side.args))) for k, side in enumerate(sides))


def left(lemma, rounds, at):
    """The type of the relation between the rounds and the index of a loop."""
    show = Rounds(lemma.params, "", "").show
    if lemma.way == "midway":
        return call("Midway.Ahead", rounds, at, show(lemma.floor), show(lemma.size))
    if lemma.way == "closes":
        return call("Closing.Closing", rounds, at, show(lemma.floor), show(lemma.size))
    relation = {"down": "Count.Down", "falls": "Falling.Falling"}.get(lemma.way, "Count.Left")
    return call(relation, rounds, at, show(lemma.size))


def copied(lemmas):
    """The facts that a proof can use more than once."""
    return {n for i, x in lemmas.items() for n in [f"b{i}"][:bool(x.counter) and x.way != "down"] + [f"d{i}{y}" for y in x.rooms] + list(same_lengths(x))}


def outer_facts(lemmas, lemma):
    """What a proof needs to go on with the enclosing loops."""
    found = {}
    for i in lemma.outer:
        if lemmas[i].way in ("falls", "closes") or lemmas[i].rooms:
            raise Unsupported("a loop inside a loop that counts down")
        if lemmas[i].counter:
            found[f"b{i}"] = left(lemmas[i], f"r{i}", f"y{i}")
        found.update(same_lengths(lemmas[i]))
        found[f"h{i}"] = hypothesis(lemmas, lemmas[i], f"r{i}")
    return found


def most(lemma, x):
    """One less than what a counting variable reaches at most."""
    return Term(".Succ", (lemma.size,)) if lemma.tallies[x] else lemma.size


def tally(lemma, rounds, at, x):
    size = Rounds(lemma.params, "", "").show(most(lemma, x))
    return f"Z.Below(Nat.add({at},{rounds}),2n+{size})"


def own_facts(lemma, rounds):
    found = {f"b{lemma.index}": left(lemma, rounds, lemma.counter)} if lemma.counter else {}
    return {**found, **{f"t{lemma.index}{x}": tally(lemma, rounds, x, x) for x in lemma.tallies},
            **{f"d{lemma.index}{x}": call("Falling.Room", rounds, x) for x in lemma.rooms}, **same_lengths(lemma)}


def same_lengths(lemma):
    show = Rounds(lemma.params, "", "").show
    return {**{f"k{lemma.index}{x}": f"{{S.rows({show(t)}) == S.rows({x}) : Nat}}" for x, t in lemma.kept.items()},
            **{f"p{lemma.index}part{i}": call("Part.Within", *map(show, span)) for i, span in enumerate(lemma.spans)}}


def sizes(lemmas):
    """The lengths, those plus one, and the ends of loops that must have a clear sign bit."""
    lemmas = [x for _, x in sorted(lemmas.items())]
    return list(dict.fromkeys([*(x.size for x in lemmas if x.counter or x.rooms or x.signed), *(x.floor for x in lemmas if x.way == "falls"),
                               *(longer(most(x, y)) for x in lemmas for y in x.tallies)]))


def longer(size):
    return Term("Nat.add", (size, Term("#", (1,))))


def granted(given):
    """The types of the facts that hold in every round."""
    show = Rounds({}, "", "").show
    return {f"+{n}": test.args[0] if test.name == "fact" else f"{{True{{}} == {show(test)} : Bool}}" for test, n in given.items()}


def hypothesis(lemmas, lemma, rounds):
    """The type of the statement about some rounds, for all values that a round changes."""
    values = "".join(f"@+{x}:{lemma.params[x]} -> " for x in lemma.open)
    facts = "".join(f"@{n}:({t}) -> " for n, t in {**own_facts(lemma, rounds), **outer_facts(lemmas, lemma)}.items())
    return f"{values}{facts}{lemma.name}_goal({', '.join([rounds, *lemma.params])})"


def lowers(term, x):
    """Whether a term is one less than a variable."""
    return term == Term("Semantics_3a_difference", (Term("#", (64,)), var(x or ""), Term("#", (1,))))


def at_most(a, b):
    return Term("Cmp.is__le", (Term("Nat.cmp", (a, b)),))


def width_of(bits):
    """The length of a list of bits that has one for every input, or None."""
    if bits.name in ("Bits_3a_digits", "Bits_3a_truncate"):
        return bits.args[0].args[0] if bits.args[0].name == "#" else None
    if bits.name == "Bits_3a_expand":
        return bits.args[1].args[0] if bits.args[1].name == "#" else None
    if bits.name in ("Bits_3a_union", "Bits_3a_intersect", "Bits_3a_xor"):
        first, second = map(width_of, bits.args)
        return first if first == second else None
    return None


def initial_group(bits):
    """The length-dependent low seven bits of an i64 magnitude, if present."""
    if bits.name == "Bits_3a_expand" and width_of(bits) == 64:
        groups = bits.args[0]
        if groups.name == ".Con" and groups.args[0].name == MAGNITUDE:
            return groups.args[0]
    return None


def fixed_word(term):
    """The number that a fixed calculation with shifts and an exclusive or gives, or None."""
    if term.name == "#":
        return term.args[0]
    if term.name in ("Bits_3a_low", "Bits_3a_shift", "Bits_3a_digits", "Bits_3a_truncate"):
        count, value = map(fixed_word, term.args)
        if None in (count, value) or count > 64:
            return None
        return value << count if term.name == "Bits_3a_shift" else value % 2 ** count
    if term.name == "Bits_3a_xor" and width_of(term):
        first, second = map(fixed_word, term.args)
        return None if None in (first, second) else first ^ second
    if term.name == "Bits_3a_expand" and width_of(term):
        groups, value, at = term.args[0], 0, 0
        while groups.name == ".Con" and groups.args[0].name == "#":
            value, at, groups = value | groups.args[0].args[0] << at, at + 7, groups.args[1]
        return value % 2 ** width_of(term) if groups.name == ".Nil" else None
    return None


def small(term):
    """The value of a calculation with numbers far below every limit, if it is one."""
    if term.name == "Bits_3a_truncate" and term.args[0] == Term("#", (width_of(term.args[1]),)):
        return term.args[1]
    if (term.name == "Bits_3a_truncate" and term.args[0] == Term("#", (32,))
            and term.args[1].name == "Bits_3a_endpoint" and (bits := closed_value(term))):
        # A narrowed signed limit (e.g. -1) and the emitted i32 literal
        # must compare against a cell with the same closed list of bits.
        return constant_bits(*bits)
    if term.name in ("Bits_3a_xor", "Bits_3a_expand") and (word := fixed_word(term)) is not None:
        # Two programs can write a mask in different ways. Both sides are lists of this length by computation.
        mask = Term("Bits_3a_expand", (expanded_mask(word).args[0], Term("#", (width_of(term),))))
        return mask if mask != term else None
    if term.name == "Bits_3a_low" and term.args[0].name == term.args[1].name == "#":
        width, value = (a.args[0] for a in term.args)
        return term.args[1] if value < 2 ** min(width, 64) else None
    if term.name == "Bits_3a_masked" and term.args[2] == Term("#", (0,)) and term.args[0].name == "#":
        return term.args[2]  # Whatever the first number is, which can be a hash.
    if term.name == "Bits_3a_single" and all(a.name == "#" for a in term.args):
        bit, value = (a.args[0] for a in term.args)
        return None if value >> bit & 1 else Term("#", (0,))
    if term.name in ("Bits_3a_exclusive", "Bits_3a_high") and all(a.name == "#" and a.args[0] < 8192 for a in term.args):
        # A hash of zero is zero.
        first, *values = (a.args[0] for a in term.args)
        if term.name == "Bits_3a_high":
            return Term("#", (values[0] >> first,))
        return Term("#", (values[0] ^ values[1],)) if first == 64 else None
    if term.name not in ("Bits_3a_extend", "Semantics_3a_multiply", "Semantics_3a_sum", "Semantics_3a_difference",
                         "Semantics_3a_safe", "Signed_3a_compare", "Signed_3a_high"):
        return None
    if not all(a.name == "#" and a.args[0] < 8192 for a in term.args if a not in (Term(".Semantics_3a_Plus"), Term(".Semantics_3a_Minus"))):
        return None
    numbers = [a.args[0] for a in term.args if a.name == "#"]
    if term.name == "Signed_3a_high":
        return Term(".False") if len(numbers) == 2 and numbers[1] < 2 ** numbers[0] else None
    if term.name == "Bits_3a_extend":
        return term.args[2] if numbers[:2] == [31, 32] else None
    if term.name == "Signed_3a_compare":
        a, b = numbers
        return Term(".LT" if a < b else ".EQ" if a == b else ".GT")
    if term.name == "Semantics_3a_safe":
        return Term(".True") if len(numbers) == 3 and numbers[0] == 63 else None
    width, *factors = numbers
    if term.name == "Semantics_3a_difference":
        return Term("#", (factors[0] - factors[1],)) if width == 64 and factors[0] >= factors[1] else None
    value = math.prod(factors) if term.name == "Semantics_3a_multiply" else sum(factors)
    return Term("#", (value,)) if width == 64 and value < 8192 else None


class Loop(Search):
    """Split tests until both sides start their next round."""

    policy = None
    # A goal can hold the rest of two branches, each with its loops.
    LONGEST = 12_000_000

    def __init__(self, plan, params, prefix, kind, lemmas, inside=()):
        super().__init__(plan, params, prefix, kind)
        if plan.narrow:
            self.HEAVIEST = 30_000
        self.text = Rounds(self.params, prefix, plan.local, plan.book.types)
        # Spelling the initial environment differently from the one
        # in the entry proof makes conversion execute its first turn.
        self.text.spelled = (Rounds.whole or plan.initial_magnitude or plan.alone and not inside
                             or plan.leading_walk and prefix in ("asks_start", "answers_start"))
        self.text.sharing = plan.narrow and not self.text.spelled
        self.comparison_steps = {}
        if ((plan.linked_calls or plan.comparison_width) and prefix.startswith("calls")
                or plan.guarded_scan and prefix.startswith(("answers", "calls", "same"))
                or plan.shared_condition):
            self.text.LONG = 178
            self.text.lighten()
            self.text.heavy = {**self.text.heavy, **LINKS}
        if plan.shared_edits:
            # Even the machine proof can name a row once and share it
            # across the separate writes to its fields.
            if prefix.startswith("runs"):
                self.text.spelled = False
                self.text.sharing = True
            self.text.LONG = 278 if prefix.startswith("runs") else 181
            self.text.lighten()
            self.text.heavy = {**self.text.heavy, **LINKS, "Goose_3a_descend": "G.Expr",
                               "Goose_3a_walk": "G.Expr"}
        self.lemmas = lemmas
        # The loops whose induction hypothesis is available.
        self.around = inside
        self.by_index = {lemma.index: lemma for lemma in lemmas.values()}
        self.used = {}
        # The proofs that a program evaluates to its value.
        self.evaluations = {}
        # Direct applications of a loop lemma before any induction step.
        self.entry_calls = {}
        # The first goal without a proof.
        self.failed = None
        # The parts of the condition that hold in every round, with the names of the facts.
        self.given = plan.given
        # The statement that proves the goal without any test before it.
        self.direct = None
        # The tables whose length has a clear sign bit, by the name of the fact.
        self.clear = {}
        # The numbers up to a length, and whether the index passed its test.
        self.limits = {}
        self.passed = False
        # Whether an index that ends before its table passed its test.
        self.capped_in = False
        # The indices of earlier reads, which are not negative, with the name of the fact.
        self.settled = {}
        # Negative numbers, with the name of the fact.
        self.negative = {}
        # The passed test of the index, for later reads and stores in the round.
        self.there = {}
        # The order of an index that is not in its table, as its name and the case.
        self.outside = {}

    def sign(self, term):
        """The proof that a number has a clear sign bit, or None."""
        if term.name == "#" and term.args[0] < 2**63:
            return "{==}"
        test = Term("Cmp.is__ge", (Term("Signed_3a_compare", (term, Term("#", (0,)))),))
        if term not in self.clear and test in self.given:
            return f"Count.sign({self.text.show(term)},Equal.sym(Bool,True{{}},{self.text.show(test)},{self.given[test]}))"
        if term not in self.clear and term in self.settled:
            order = self.text.show(test.args[0])
            return (f"Count.sign({self.text.show(term)},Equal.sym(Bool,True{{}},{self.text.show(test)},"
                    f"not_less({order},{self.settled[term]})))")
        order = Term("Signed_3a_compare", (term, Term("#", (0,))))
        if term not in self.clear and order in self.seen and self.seen[order][1] == "GT":
            return f"Unfold.positive({self.text.show(term)},{self.seen[order][0]})"
        return self.clear.get(term)

    def fits(self, term):
        """The proof that a number is below 2^64, or None."""
        show, width = self.text.show, Term("#", (64,))
        if term.name == "Semantics_3a_difference" and term.args[0] == width:
            fact = self.fits(term.args[1])
            return fact and call("Unfold.taken", *map(show, (*term.args[1:], term)), "{==}", fact)
        if term.name == "Bits_3a_low" and term.args[0] == width:
            return call("B.low_fits", "64n", show(term.args[1]))
        if clear := self.sign(term):
            return call("Unfold.word", show(term), clear)
        if self.around and term == (lemma := self.by_index[self.around[0]]).size and not lemma.signed:
            raise Signed(lemma)
        return None

    def limit(self, value, size):
        """The proof that a number is at most a length, or None."""
        test = Term("Cmp.is__le", (Term("Signed_3a_compare", (value, size)),))
        if (value, size) not in self.limits and self.seen.get(test, (None, None))[1] == "True":
            return f"Equal.sym(Bool,True{{}},{self.text.show(test)},{self.seen[test][0]})"
        if (value, size) not in self.limits and test in self.given:
            return f"Equal.sym(Bool,True{{}},{self.text.show(test)},{self.given[test]})"
        return self.limits.get((value, size))

    def capped(self, end, size):
        """The fact that a loop ends at or before the length of its table, or None."""
        return self.given.get(Term("Cmp.is__le", (Term("Nat.cmp", (end, size)),)))

    def last(self, term):
        return self.chain(term)[-1]

    def simplify(self, term):
        """Calculate with small numbers, as a loop's first round can. The evaluator doesn't build 2^64."""
        term = super().simplify(term)
        for part in list(terms(term)):
            if self.plan.guarded_scan and part.name == "Semantics_3a_bound__safe" and part.args[4] == Term("#", (0,)):
                return self.simplify(replace(term, part, Term(".True")))
            if (value := small(part)) is not None:
                return self.simplify(replace(term, part, value))
        return term

    def is_test(self, term):
        return (super().is_test(term) or term.name in ("Semantics_3a_seen", "Semantics_3a_answer__bit")
                or term.name in ("Semantics_3a_frame__allowed", "Semantics_3a_intervals")
                or term.name in ("Semantics_3a_layout", "Semantics_3a_image") and term.name in self.book.opaque
                or self.plan.shared_entry and term.name == "Semantics_3a_acyclic")

    def prove(self, left, right):
        """Go on after a goal without a proof, because another one can show that the statement is too narrow."""
        try:
            return super().prove(left, right)
        except Unsupported as error:
            if len(self.helpers) > 1500:
                raise
            self.failed = self.failed or error
            self.memo[left, right] = "unproved"
            return "unproved"

    def difference(self, left, right):
        a, b = super().difference(left, right)
        # The tests of the condition come first. The answer mostly asks the
        # same ones, and an excluded input needs no answer.
        if left.name == UNLESS:
            goal, condition = left.args
            a = goal if is_loop(self.last(condition)) or not condition.args else condition
        if Rounds.saved and right.name == proof_guards.DECIDE and right.args[2] == left:
            # Decide the entry before computing a scan that it can
            # exclude, as for totality. Keep any shared loops together.
            condition = right.args[0]
            if not is_loop(self.last(condition)):
                a = condition
        return a, b

    def resize(self, left, right):
        """Keep the loop after a fill independent of the value just resized."""
        show = self.text.show
        if left.name == right.name == "Semantics_3a_seq" and left.args[0] == right.args[0]:
            x, y = left.args[1], right.args[1]
            return call("Unfold.sequence", show(left.args[0]), show(x), show(y), self.prove(x, y))
        if (left.name == right.name == "Semantics_3a_chain" and left.args[0] == right.args[0]
                and left.args[1].name == right.args[1].name == FUNCTION):
            name = next(f"atom{i}" for i in count() if f"atom{i}" not in self.params)
            good = Term(".Semantics_3a_Good", (var(name),))
            previous, self.params = self.params, {**self.params, name: "S.Atom"}
            try:
                x, y = (self.simplify(replace(body, bound, good)) for bound, body in
                        (side.args[1].args for side in (left, right)))
                proof = self.prove(x, y)
            finally:
                self.params = previous
            return call("Unfold.following", show(left.args[0]), show(left.args[1]), show(right.args[1]),
                        f"+{name} => {proof}")
        # A negative size traps. Compare the signed model test with the
        # high bit used by the target before asking about available space.
        if left.name == "Semantics_3a_choose":
            test, yes, no = left.args
            # A failed write cursor can be read in a later round. Taking
            # the update branch then faults, and skipping it keeps the
            # failure in the arguments of the next round.
            if (right == Term(".Semantics_3a_Fault") and yes.name == "Semantics_3a_chain"
                    and yes.args[1].name == FUNCTION and yes.args[1].args[1] == right):
                return call("Unfold.failed_update", show(test), show(yes.args[0]), show(no), self.prove(no, right))
            if test.name == ".Semantics_3a_Good" and test.args[0].name == ".Semantics_3a_Bit":
                asked = test.args[0].args[0]
                if (asked.name == "Cmp.is__lt" and asked.args[0].name == "Signed_3a_compare"
                        and asked.args[0].args[1] == Term("#", (0,))):
                    x = asked.args[0].args[0]
                    high = Term("Signed_3a_high", (Term("#", (63,)), x))
                    if high in terms(right):
                        return self.rewrite(left, right, asked, high, call("Unfold.negative", show(x)))

    def masked_digit(self, left, right):
        """Relate a masked i32 subtraction to the byte subtraction on a digit path."""
        eight, wide, zero, nine = (Term("#", (n,)) for n in (8, 32, 48, 57))
        for value in terms(left):
            if value.name != "Bits_3a_low" or value.args[0] != eight:
                continue
            sub = value.args[1]
            if sub.name != "Semantics_3a_difference" or sub.args[0] != wide or sub.args[2] != zero:
                continue
            byte = sub.args[1]
            # Both comparisons must refer to the same load, including its cursor.
            low = self.seen.get(Term("Nat.cmp", (byte, zero)))
            high = self.seen.get(Term("Nat.cmp", (byte, nine)))
            if not (low and low[1] in ("EQ", "GT") and high and high[1] in ("EQ", "LT")):
                continue
            narrow = Term(sub.name, (eight, byte, zero))
            if narrow in terms(right):
                proof = call("Dec.masked", self.text.show(byte), low[1] + "{}", high[1] + "{}",
                             low[0], high[0], "{==}", "{==}")
                return self.rewrite(left, right, value, narrow, proof)
        return None

    def negative_literal(self, value, source):
        """Match a negative i64 immediate to subtraction of a source magnitude."""
        bits, = value.args
        first = initial_group(bits)
        if first is None:
            return None
        size, byte = first.args
        closed = replace(bits, first, byte)
        word = fixed_word(closed)
        if word is None or word <= 1 << 63:
            return None
        magnitude = (1 << 64) - word
        positive = expanded_mask(magnitude)
        head, rest = positive.args[0].args
        groups = Term(".Con", (Term(MAGNITUDE, (size, head)), rest))
        signed = Term("Bits_3a_value", (Term(bits.name, (groups, bits.args[1])),))
        minus = Term("Semantics_3a_difference", (bits.args[1], Term("#", (0,)), signed))
        if minus not in terms(source):
            return None
        # Keep the trailing zeros and first set bit. The proof checks that
        # the remaining bits are complements in the two literal payloads.
        zeros = (magnitude & -magnitude).bit_length() - 1
        tail = expanded_mask(magnitude >> (zeros + 1)).args[0]
        show = Rounds({}, "", "").show
        proof = call("Threshold.negative", f"{zeros}n", show(positive.args[0]), show(closed.args[0]),
                     f"B.expand({show(tail)},{63 - zeros}n)", "{==}", "{==}", "{==}", "Unit{}")
        # Rewrite the two payloads before comparing their values. Reducing
        # either word to compare the low groups can overflow the stack.
        group = self.helper(["n: Nat", "+b: Nat"], "{b == M.initial_magnitude(n,b) : Nat}",
                            "  match n:\n    case 0n: {==}\n    case 1n+k: {==}\n")
        lhs, rhs = (show(replace(t, size, var("n"))) for t in (minus, value))
        low = groups.args[0]
        both = self.helper(["+n: Nat"], f"{{{lhs} == {rhs} : Nat}}",
                           f"  %{call(group, 'n', show(head))} : "
                           f"{{{show(replace(minus, low, var('_')))} == {rhs} : Nat}}\n"
                           f"  %{call(group, 'n', show(byte))} : "
                           f"{{{show(replace(minus, low, head))} == {show(replace(value, first, var('_')))} : Nat}}\n"
                           f"  {proof}\n")
        return minus, call(both, self.text.show(size))

    def checked_tail(self, left, right):
        """Keep the original early return while advancing the checked scan."""
        if (right.name != proof_guards.DECIDE or right.args[2] != left or left.name != "Semantics_3a_choose"
                or left.args[0].name != "Semantics_3a_invert"):
            return None
        entry, checked, _ = right.args
        if checked.name == left.name and checked.args[:2] == left.args[:2]:
            # Both versions stop on the same test. Only the remaining
            # branch needs the induction hypothesis.
            tail = left.args[2]
            next_ = Term(proof_guards.DECIDE, (entry, checked.args[2], tail))
            rest = self.prove(tail, self.simplify(next_))
            return call("decided_after", *map(self.text.show, (entry, *left.args, checked.args[2])), rest)

        # The entry can expose the same comparison before either body
        # reaches it. Reuse earlier decisions before making a new split.
        for term in (entry, checked):
            chain = self.chain(term)
            for test in chain:
                if test in self.seen:
                    name, case, _ = self.seen[test]
                    return self.rewrite(left, right, test, Term("." + case), name)
            last = chain[-1]
            if term == entry and last == self.last(checked):
                continue
            if term == checked and last == self.last(left):
                break
            if last.name in COMPARE:
                return self.split(left, right, *self.comparison(left, right, chain))
            if self.is_test(last):
                return self.split(left, right, last, "Bool", (".True", ".False"))
        return None

    def step(self, left, right):
        if self.plan.shared_edits and self.around and (assignment := assigned_bit((left, right))):
            before, after, value = assignment
            if unbound(before) <= self.params.keys():
                return self.rewrite(left, right, before, after, call("written_flag", self.text.show(value)))
        if self.plan.shared_condition and (proof := proof_guards.shared_condition(self, left, right)):
            return proof
        if self.plan.guarded_scan and (proof := self.checked_tail(left, right)):
            return proof
        if self.plan.masked_digits and self.prefix.startswith("runs"):
            if proof := self.masked_digit(left, right):
                return proof
        if self.book.replacing:
            # One row edit can copy a maximum to many fields. Prove the
            # whole step at an arbitrary width before supplying the actual
            # one. Keep offsets, loop bodies and unrelated numbers fixed.
            for side in (left, right):
                for part in terms(side):
                    if width := mask_width(part):
                        return self.any_number(left, right, width, mask=True)
            for side in (left, right):
                for part in terms(side):
                    if part.name == "Wasm_3a_placed__row":
                        cells, i, xs, start = part.args
                        decoded = Term("Semantics_3a_materialize", (cells,))
                        after = Term("Wasm_3a_placed__numbers", (decoded, i, xs, start))
                        lemma = call("placed_values", *map(self.text.show, part.args))
                        return self.rewrite(left, right, part, after, lemma)
        # A previous call's chain check decides whether the next walk is needed.
        if self.plan.shared_entry:
            for side in (left, right):
                top = self.last(side)
                if top.name == "Semantics_3a_acyclic":
                    return self.split(left, right, top, "Bool", (".True", ".False"))
        # A known call can require a chain check before the caller scans
        # another table. Resolve it first so that the scan runs in step
        # with its own entry walk, using the number of rows of that table.
        if (self.plan.checked_lookup and left.name == UNLESS and self.last(left).name.startswith("Model_3a_loop")
                and (walk := self.last(left.args[1])).name == "Semantics_3a_acyclic"):
            return self.split(left, right, walk, "Bool", (".True", ".False"))
        # The caller can return before the entry walk has ended. When
        # both continuations agree, either decision gives that result.
        if right.name == proof_guards.DECIDE and right.args[1:] == (left, left):
            return self.split(left, right, right.args[0], "Bool", (".True", ".False"))
        if Rounds.saved and right.name == proof_guards.DECIDE and right.args[2] == left:
            # The entry asks about rank and the row returned by a call.
            # Decide those before moving any write across that call.
            entry = self.chain(right.args[0])
            last = entry[-1]
            if last.name == "Semantics_3a_layout" and last not in self.seen:
                return self.split(left, right, last, "Bool", (".True", ".False"))
            if last.name in COMPARE and last not in self.seen and any(
                    t.name in ("Semantics_3a_answer__number", "Semantics_3a_answer__rows") for t in terms(last)):
                return self.split(left, right, *self.comparison(left, right, entry))
        if right.name == proof_guards.DECIDE and right.args[2] == left and is_loop(self.last(right.args[0])):
            # The entry walk has reached the next link. A call condition
            # can still hide a test the original body just decided. Apply
            # that decision before generalising the two loop positions.
            for test in self.chain(right.args[1]):
                if test in self.seen:
                    name, case, _ = self.seen[test]
                    return self.rewrite(left, right, test, Term("." + case), name)
        if (self.kind == "Bool" and left.name == UNLESS and left.args[0].name == "reached"
                and right == Term(".True")):
            guarded = left.args[0].args[0]
            if (proof_guards.is_guard(guarded) and guarded.args[1] != proof_guards.TRUE
                    and self.last(guarded.args[0]).name in ("Goose_3a_descend", "Goose_3a_walk")):
                # The nested call still needs the same entry walk. Splitting
                # after consuming it would lose the condition for that call.
                return proof_guards.nested(self, guarded, left.args[1])
        if self.plan.narrow and self.kind == "S.Value" and (parts := self.only(left, right)):
            x, y = parts
            fact = call("Equal.sym", self.kind, self.text.show(x), self.text.show(y), self.prove(x, y))
            return self.rewrite(left, right, x, y, fact)
        if self.book.closed and (number := next((t for side in (left, right) for t in terms(side) if counted_out(t)), None)):
            return self.any_number(left, right, number)
        if self.plan.filling and self.kind == "S.Value" and (proof := self.resize(left, right)):
            return proof
        if self.plan.callee and (proof := self.plan.callee.step(self, left, right)):
            return proof
        if self.plan.asking:
            for side in self.difference(left, right):
                for test in self.chain(side):
                    if test in self.given:
                        return self.rewrite(left, right, test, Term(".True"), self.given[test])
        for side in (left, right):
            for term in terms(side):
                if (term.name == "Bits_3a_value" and side is left and self.plan.initial_magnitude
                        and self.prefix.startswith("runs")):
                    if fact := self.negative_literal(term, right):
                        return self.rewrite(left, right, term, *fact)
                if fact := self.stored(term) or self.seen and self.kind != "Bool" and self.parted(term):
                    return self.rewrite(left, right, term, *fact)
        a, b = self.difference(left, right)
        if self.book.writers or self.book.closed:
            # Only what the next step asks for. Most paths never need the rest.
            finished = all(t.name.startswith(".") or t.name in ("Semantics_3a_concat", "Semantics_3a_extend__cells") for t in (a, b))
            for side in (a, b):
                for term in terms(side) if finished else [*(chain := self.chain(side)), *terms(chain[-1])]:
                    if fact := self.written(term):
                        return self.rewrite(left, right, term, *fact)
        if left.name == UNLESS and left.args[1] == right == Term(".True"):
            return f"excluded({self.text.show(left.args[0])})"
        if left.name == UNLESS and a.name == ".True":
            return self.memo.setdefault((left, right), "{==}")
        if (left.name == right.name == "Semantics_3a_choose" and left.args[0] == right.args[0]
                and (self.params.get(self.last(left.args[0]).name[1:]) == "S.Atom"
                     or self.plan.comparison_width and self.around and is_loop(self.last(left.args[0])))):
            # An earlier or nested loop can leave a test that both sides share.
            pairs = list(zip(left.args[1:], right.args[1:]))
            shown = [self.text.show(x) for x in (left.args[0], *left.args[1:], *right.args[1:])]
            proofs = ["{==}" if x == y else self.prove(x, y) for x, y in pairs]
            # An induction hypothesis is a function. It can appear in both
            # arms of a match, but cannot be passed to two proof arguments.
            if any(all(re.search(rf"\bh{i}\b", p) for p in proofs) for i in self.around):
                body = f"  match bit:\n    case True{{}}: {proofs[0]}\n    case False{{}}: {proofs[1]}\n"
                values, facts = self.scope((*left.args[1:], *right.args[1:]), body)
                branch = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (var("bit"),)),))
                goal = self.goal(*(Term(t.name, (branch, *t.args[1:])) for t in (left, right)))
                name = self.helper([*self.binders(values, facts), "+bit: Bool"], goal, body)
                path = call(name, *values, *(n for n, _ in facts), "bit")
                return call("Unfold.by_choice", *shown, "+bit => " + path)
            return call("Unfold.branches", *shown, *proofs)
        ends = [self.last(t) for t in (a, b) if not (t.name.startswith(".") and not t.args)]
        if self.plan.alone and len(ends) == 2 and ends[0] == ends[1] and is_loop(ends[0]):
            # Both sides wait for the same loop, so they differ in what follows it.
            if parts := self.behind(left, right):
                x, y = parts
                fact = call("Equal.sym", self.kind, self.text.show(x), self.text.show(y), self.prove(x, y))
                return self.rewrite(left, right, x, y, fact)
        if ends and all(map(is_loop, ends)):
            if right.name == proof_guards.DECIDE and right.args[2] == left and is_loop(self.last(left)):
                # Advance the checked loop together with the original
                # loop and its entry walk, using the same round count.
                checked = self.last(right.args[1])
                if is_loop(checked) and checked not in ends:
                    ends.append(checked)
            if left.name == UNLESS and is_loop(self.last(left.args[1])):
                ends.append(self.last(left.args[1]))
            if self.kind == "Bool":
                # The next index has one form only once its calculation is known to succeed.
                for value in (x for loop in ends for x in loop.args if x.name == "Semantics_3a_checked"):
                    if self.is_test(test := self.last(value)):
                        return self.split(left, right, test, "Bool", (".True", ".False"))
            # A missing chain can start at the negative sentinel, with
            # no walk in the guard. Use its available first round before
            # abstracting over a fuel value that could also be zero.
            if (self.kind == "Bool" and left.name == UNLESS and left.args[1] == Term(".False")
                    and len(ends) == 1 and (sides := self.unrolled(left, right, a, b)) and sides[0] == sides[1]):
                return self.by_side((left, right), sides, "{==}") if self.plan.hidden else "{==}"
            if tree := self.alone(left, right, ends):
                # The value of the loop is enough. What follows it is the same on both sides.
                model = ends[0]
                show = self.text.show
                fact = call("Equal.sym", self.kind, show(model), show(tree), self.prove(model, tree))
                return self.rewrite(left, right, model, tree, fact)
            if ("passes" in self.params and any(t.args[0] == var("passes") for t in ends)
                    and (proof := self.common_turns(left, right, ends))):
                return proof
            return self.arrived(left, right, self.arrive(left, right, ends))
        if any(map(is_loop, ends)) and (sides := self.unrolled(left, right, a, b)):
            proof = self.prove(*sides)
            if (self.plan.initial_magnitude and self.kind == "S.Value" and sides[0] == left
                    and (step := next_round(right)) and any(t.name == MAGNITUDE for t in terms(step))):
                # The machine can skip the second loop before the source
                # tests its first condition. Open just that source turn.
                key = f"{self.prefix}_skipped{len(self.helpers)}"
                definitions, opened = literal_turn(self.plan, (left, right), right, sides[1],
                                                   self.params, key, self.kind)
                self.helpers.extend(definitions)
                body = f"  {opened}\n  {proof}\n"
                values, facts = self.scope((left, right), body)
                name = self.helper(self.binders(values, facts), self.goal(left, right), body)
                return call(name, *values, *(n for n, _ in facts))
            return self.by_side((left, right), sides, proof) if self.plan.hidden else proof
        # A read shares its test with the loop, so this comes before that test is decided.
        for part in (t for side in (left, right) for t in terms(side) if t.name == "Semantics_3a_fetch"):
            if variables(part) <= set(self.params):
                return self.fetched(left, right, part)
        for side in (a, b):
            test = self.last(side)
            if test.name == "Signed_3a_compare" and test.args[1] == Term("#", (0,)):
                order = self.text.show(test)
                if fact := self.negative.get(test.args[0]):
                    return self.rewrite(left, right, test, Term(".LT"), f"Equal.sym(Cmp,{order},LT{{}},{fact})")
                asked = [None, *self.chain(side)][-2]
                if (fact := self.settled.get(test.args[0])) and asked:
                    if asked.name == "Cmp.is__lt":
                        return self.rewrite(left, right, asked, Term(".False"), f"Equal.sym(Bool,Cmp.is_lt({order}),False{{}},{fact})")
                    if asked.name == "Cmp.is__ge":
                        return self.rewrite(left, right, asked, Term(".True"), f"not_less({order},{fact})")
            if (fact := self.opposite(side)) is not None:
                return self.rewrite(left, right, *fact)
            if (fact := self.upto(side, test)) is not None:
                return self.rewrite(left, right, *fact)
            if fact := self.inside_part(test):
                return self.rewrite(left, right, test, Term(".LT"), fact)
            if fact := self.there.get(test):
                return self.rewrite(left, right, test, Term(".LT"), call("Equal.sym", "Cmp", self.text.show(test), "LT{}", fact))
            if test in self.outside:
                fact, case = self.outside[test]
                return self.rewrite(left, right, test, Term(case), call("Equal.sym", "Cmp", self.text.show(test), f"{case[1:]}{{}}", fact))
            if "Semantics_3a_image" in self.book.opaque and test.name == "Signed_3a_compare":
                # A nested call's stored sign comparison must be reused
                # before splitting a later interval across all its outcomes.
                for part in self.chain(side):
                    if part in self.seen:
                        fact, case, _ = self.seen[part]
                        return self.rewrite(left, right, part, Term("." + case), fact)
            if tests := self.interval(left, right, test):
                if test == tests[1] and test.args[0] not in self.settled and self.apart(left, right, *tests):
                    return self.signed(left, right, test)
                return self.bounded(left, right, *tests)
            if self.kind == "Bool" and (found := self.nonnegative(side)):
                return self.length(left, right, *found)
            if self.kind == "Bool" and test.name == "Semantics_3a_safe" and (fact := self.offset(test)):
                return self.rewrite(left, right, test, Term(".True"),
                                    call("Equal.sym", "Bool", self.text.show(test), "True{}", fact))
            if (self.kind == "Bool" and test.name == "Semantics_3a_safe" and test.args[2] in self.clear
                    and test == self.exact("up", test.args[2])):
                return self.length(left, right, test, longer(test.args[2]))
            if (self.kind == "Bool" and test.name == "Semantics_3a_safe" and test.args[2] in self.clear
                    and test.args[:2] == self.exact("up", FUEL).args[:2] and test.args[3] == Term("#", (2,))):
                return self.length(left, right, test, longer(Term(".Succ", (test.args[2],))))
            if self.kind == "Bool" and self.around and self.tallies(test):
                return self.tallied(left, right, test)
            if self.kind == "Bool" and self.around and (index := self.below(test)) is not None:
                show = self.text.show(test)
                return self.rewrite(left, right, test, Term(".LT"), f"Equal.sym(Cmp,{show},LT{{}},in{index})")
            if self.kind == "Bool" and self.around and self.closes((left, right), test):
                return self.narrowed(left, right, test)
            if self.kind == "Bool" and self.around and self.counts((left, right), test):
                return self.counted(left, right, test)
            if self.kind == "Bool" and self.around and self.begins(left, right, test):
                raise Counted(self.by_index[self.around[0]], test.args[0].name[1:], "midway", test.args[1])
            if self.kind == "Bool" and self.around and self.falls(left, right, test):
                return self.descended(left, right, test)
            if self.kind == "Bool" and self.around and (fact := self.lowered(side)):
                return self.rewrite(left, right, fact[0], Term(".True"),
                                    call("Equal.sym", "Bool", self.text.show(fact[0]), "True{}", fact[1]))
        return super().step(left, right)

    def offset(self, test):
        """Bound base + index by the endpoint of a counted search."""
        if test.args[:2] != self.exact("up", FUEL).args[:2]:
            return None
        base, index = test.args[2:]
        show = self.text.show
        offsets = [(order.args[1], at) for order, at in self.there.items()
                   if order.name == "Nat.cmp" and order.args[0] == index]
        for size, inside in [(index, None), *offsets]:
            end = Term("Nat.add", (base, size))
            bound = Term("Bool.not", (Term("Signed_3a_high", (Term("#", (63,)), end)),))
            if bound in self.given:
                fits = call("Equal.sym", "Bool", "True{}", show(bound), self.given[bound])
                if inside is None:
                    return call("Count.endpoint", show(base), show(size), fits)
                return call("Count.offset", show(base), show(index), show(size), inside, fits)
        if offsets and not self.given and self.prefix.startswith("answers"):
            raise Later("a checked offset in the loop needs its entry condition")
        return None

    def positive_range(self, test):
        """Use signed digit bounds before subtracting or converting to an unsigned word."""
        show = self.text.show
        k, zero = Term("#", (63,)), Term("#", (0,))
        if test.name == "Semantics_3a_safe":
            op, degree, x, y = test.args
            if op.name != ".Semantics_3a_Minus" or degree != k or y.name != "#" or not 0 <= y.args[0] <= 8191:
                return None
            for asked, (seen, value, _) in self.seen.items():
                if asked.name != "Cmp.is__le" or value != "True" or asked.args[0].name != "Nat.cmp":
                    continue
                at, end = asked.args[0].args
                if x == at and end.name == "#" and 0 <= end.args[0] <= 8191:
                    return Term(".True"), call("Unfold.safe_difference", "63n", show(x), show(end), show(y),
                                               seen, "{==}", "{==}")
            return None
        degree, word = test.args
        if degree != k:
            return None

        def nonnegative(t):
            ask = Term("Cmp.is__lt", (Term("Signed_3a_compare", (t, zero)),))
            if (fact := self.seen.get(ask)) and fact[1] == "False":
                return fact[0]

        if low := nonnegative(word):
            return Term(".False"), call("Unfold.not_negative", show(word), low)
        for asked, (seen, value, _) in self.seen.items():
            if asked.name == "Cmp.is__ge" and value == "False" and asked.args[0].name == "Signed_3a_compare":
                left, right = asked.args[0].args
                if right == word and (low := nonnegative(left)):
                    return Term(".False"), call("Unfold.above_nonnegative", show(left), show(word), low, seen)
        return None

    def known_row(self, table, index):
        """Has this scan established the index bound before writing other fields?"""
        writes = []
        while table.name in STORES:
            writes.append(table)
            table = table.args[0]
        if not table.name.startswith("$"):
            return None
        name = table.name[1:]
        length = Term("Semantics_3a_rows", (table,))
        same = "{==}"
        for i in self.around:
            if initial := self.by_index[i].kept.get(name):
                same = f"k{i}{name}"
                length = Term(length.name, (initial,))
                break
        test = Term("Cmp.is__lt", (Term("Nat.cmp", (index, length)),))
        if not (guard := self.seen.get(test)) or guard[1] != "True":
            return None
        # Each write preserves this equality, even if the value changes.
        for write in reversed(writes):
            lemma = "E.still_by" if write.name.endswith("__by") else "E.still"
            same = call(lemma, *map(self.text.show, (*write.args, length)), same)
        return length, same, guard[0]

    def stored(self, term):
        """An equal form of a store to a table row or of what depends on one, and the proof."""
        if self.kind == "Bool" and self.seen and term.name in ("Signed_3a_high", "Semantics_3a_safe"):
            if fact := self.positive_range(term):
                return fact
        if term.name == "Semantics_3a_rows" and (table := term.args[0]).name.startswith("$"):
            for i in self.around:
                if same := self.by_index[i].kept.get(table.name[1:]):
                    return Term(term.name, (same,)), f"k{i}{table.name[1:]}"
            return None
        if term.name == "Nat.cmp" and term.args[0] == term.args[1]:
            # A length that replaced a part's length can meet itself.
            return Term(".EQ"), call("Equal.sym", "Cmp", self.text.show(term), "EQ{}", call("Count.level", self.text.show(term.args[0])))
        if (term.name == "Cmp.is__le" and term.args[0].name == "Nat.cmp" and term.args[0].args[1].name == "Nat.add"
                and term.args[0].args[0] == term.args[0].args[1].args[0]):
            # Two branches that each append a text need room for both.
            return Term(".True"), call("Equal.sym", "Bool", self.text.show(term), "True{}",
                                       call("Unfold.room", *map(self.text.show, term.args[0].args[1].args)))
        if term.name == "Signed_3a_high" and term.args[0] == Term("#", (6,)):
            count_ = term.args[1]
            if count_.name == "Bits_3a_masked" and count_.args[0] == Term("#", (64,)) and count_.args[2] == Term("#", (63,)):
                return Term(".False"), call("Trailing.count", self.text.show(count_.args[1]))
        if term.name == "Bits_3a_low" and term.args[1].name == term.name and term.args[0] == term.args[1].args[0]:
            return term.args[1], call("E.low_again", *map(self.text.show, term.args[1].args))
        if edit := row_edit(self.book, term):
            after, lemma, args, facts = edit
            if self.plan.shared_edits and self.around and lemma == "E.checked":
                if known := self.known_row(*args[:2]):
                    length, same, guard = known
                    return after.args[1], call("E.in_range", *map(self.text.show, (*args, length)), same, guard)
            if lemma == "E.stored":
                # A stored number can be too large to count out, so both sides are spelled as in the goal.
                lemma, args, facts = "E.stored_as", (*args, after.args[0].args[0]), ("{==}",)
            return after, call(lemma, *map(self.text.show, args), *facts)
        return None

    def number(self):
        """A new variable for a number."""
        name = f"bits{sum(p.startswith('bits') for p in self.params)}"
        self.params[name] = "Nat"
        return var(name)

    def any_number(self, left, right, number, *, mask=False):
        """Prove a goal for any number in the place of one, whose bits the kernel would count out."""
        name = self.number().name[1:]
        self.text.count(left)
        self.text.count(right)
        if mask:
            def parameter(t):
                if mask_width(t) == number:
                    return Term(t.name, (*t.args[:-1], var(name)))
                return t

            open_ = [rebuilt(x, change=parameter) for x in (left, right)]
        else:
            open_ = [replace(x, number, var(name)) for x in (left, right)]
        proof = f"  {self.prove(*map(self.simplify, open_))}\n"
        values, facts = self.scope(open_, proof)
        lemma = self.helper(self.binders(values, facts), self.goal(*open_), proof)
        return call(lemma, *(self.text.show(number) if v == name else v for v in values), *(n for n, _ in facts))

    def before_next_scan(self, term, test, value):
        """Decide this test without advancing a later inlined comparison."""
        if not (self.plan.forwarded and self.prefix.startswith("runs")):
            return replace(term, test, value)

        def stop(t):
            if t == test:
                return value
            if t.name == "Semantics_3a_binary__with" and t.args[0].name == ".Semantics_3a_Or":
                op, policy, first, rest = t.args
                if any(x.name == "Goose_3a_descend" for x in terms(rest)):
                    return Term(t.name, (op, policy, rebuilt(first, stop=stop), rest))
        return rebuilt(term, stop=stop)

    def rewrite(self, left, right, before, after, lemma):
        kind = HOLES.get(before.name)
        if before.name == "Semantics_3a_fetch" and (self.text.share_bound or self.plan.comparison_width
                                                  and (self.kind == "Bool" or self.prefix.startswith("calls"))):
            # A byte read can appear in both outcomes of every remaining
            # comparison. Give its hole a type so the motive shares them.
            kind = "S.Value"
        if self.plan.shared_edits:
            if before.name in ("Semantics_3a_set__row", "Semantics_3a_set__constant",
                               "Semantics_3a_apply:revise", "Semantics_3a_choose"):
                kind = "S.Value"
            elif before.name == "Semantics_3a_cell":
                kind = "Nat"
        if (self.plan.filling or self.plan.shared_edits) and before.name == "Semantics_3a_rows":
            kind = "Nat"
        delayed = self.plan.forwarded and self.prefix.startswith("runs")
        if (self.text.light or delayed) and not kind:
            kind = "Cmp" if before.name in COMPARE else "Bool" if before.name.startswith("Cmp.is__") or self.is_test(before) else None
        if delayed and before.name == "Nat.sub":
            kind = "Nat"
        if not (self.text.more or self.text.light or delayed) or not kind:
            return super().rewrite(left, right, before, after, lemma)
        # The parts around the change are named too, with the change as a parameter.
        self.text.count(left)
        self.text.count(right)
        goal = self.goal(left, right)
        motive = self.around_hole(kind, *(self.before_next_scan(x, before, var("hole")) for x in (left, right)))
        sides = [self.before_next_scan(x, before, after) for x in (left, right)]
        simple = [self.simplify(x) for x in sides]
        rest = self.prove(*simple)
        if before.name == "Wasm_3a_stack__use":
            # The rest of the program runs only now.
            rest = self.by_side(sides, simple, rest)
        body = f"  %{lemma} : {re.sub(r'\bhole\b', '_', motive)}\n  {rest}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper(self.binders(values, facts), goal, body)
        return call(name, *values, *(n for n, _ in facts))

    def by_side(self, sides, simple, proof):
        """The proof about two programs from the proof about what they evaluate to, each in laws of its own."""
        if self.plan.guarded_scan and self.kind == "S.Value":
            def scan(plain, decision):
                if (decision.name == proof_guards.DECIDE and decision.args[2] == plain
                        and decision.args[0].name == "flag"):
                    return plain, decision.args[0].args[0], decision.args[1]
            # One step advances the entry and both versions of the body.
            # Prove each reduction once, with the same remaining budget.
            if (before := scan(*sides)) and (after := scan(*simple)):
                steps = [self.ran_to(x, y) for x, y in zip(before, after)]
                return call("decided_sides", *map(self.text.show, (*before, *after)), *steps, proof)
        if ((self.plan.literal_scan or self.plan.forwarded) and self.kind == "Maybe<&2,Bool>"
                and all(s.name == "Semantics_3a_predicate" for s in (*sides, *simple))):
            a, b, c, d = (s.args[0] for s in (*sides, *simple))
            # Prove the two value reductions before observing their Boolean results.
            try:
                self.kind = "S.Value"
                left, right = self.ran_to(a, c), self.ran_to(b, d)
            finally:
                self.kind = "Maybe<&2,Bool>"
            return call("Unfold.predicate_sides", *map(self.text.show, (a, b, c, d)), left, right, proof)
        if self.kind != "S.Value":
            return proof
        reached = [self.ran_to(x, y) for x, y in zip(sides, simple)]
        return call("Unfold.evaluated_sides", *map(self.text.show, (*sides, *simple)), *reached, proof)

    # The turns of the machine that one law runs.
    STRIDE = 8

    @staticmethod
    def whole_result(term):
        """The result of a nested run, while the caller waits to unpack it."""
        if term.name == LOOPED:
            walk = term.args[4]
            if walk.name == ".Wasm_3a_Walk" and walk.args[0].name == ".Wasm_3a_Back":
                landing = walk.args[0].args[0]
                if landing.name == "Wasm_3a_land__whole":
                    return landing.args[0]
        return None

    def entered_call(self, term, end):
        """A single turn can start the entire nested procedure."""
        if not self.plan.narrow or "Semantics_3a_image" not in self.book.opaque:
            return None
        answer = self.whole_result(end)
        if answer is None or answer.name != "Semantics_3a_choose":
            return None
        # The callee starts with its own turn count. Re-evaluate the head,
        # keeping that count open to expose the call before it runs.
        opaque = self.book.opaque
        self.book.opaque = opaque | {"Wasm_3a_plan__turns"}
        try:
            inner = self.whole_result(self.book.quote(self.book.resume(term)))
        finally:
            self.book.opaque = opaque
        if inner is not None and inner.name == LOOPED and inner.args[3].name == "Wasm_3a_plan__turns":
            run = Term(LOOPED, tuple(map(self.plan.normal, inner.args)))
            if term.args[0] == end.args[0] == self.plan.normal(more(run.args[0], 1)) and self.plan.normal(run) == answer:
                return answer, run, self.ran_to(run, answer)
        return None

    def waiting_answer(self, term):
        """The value a sequence or suspended caller reads before it continues."""
        if term.name == "Semantics_3a_seq":
            return term.args[0]
        if self.plan.delegated_writer and term.name == "Semantics_3a_chain":
            # A delegated writer unpacks the result after the scan.
            # Expose it once before both projections read the same value.
            return term.args[0]
        if not self.plan.narrow or "Semantics_3a_image" not in self.book.opaque:
            return None
        # Both interpreters suspend the caller around the nested scan.
        # Prove the scan with the same short laws as a top-level loop.
        inner = self.whole_result(term)
        if inner is not None and inner.name == LOOPED:
            copies = inner.args[2]
            if copies.name == "Wasm_3a_rounds__left" and copies.args[0].name == ".Succ":
                return inner
        if term.name == "Semantics_3a_chain":
            inner = term.args[0]
            while inner.name in {"Semantics_3a_seq", "Semantics_3a_chain"}:
                inner = inner.args[0]
            if next_round(inner):
                return inner
        return None

    def entry_trips(self, term):
        """A scan whose first turn must stay closed while evaluating its callers."""
        if ((term.name == "Wasm_3a_looped" and (self.plan.guarded_scan or self.plan.forwarded)
             or term.name == "Wasm_3a_looped__answer" and self.plan.keyed_walk)
                and term.args[-2].name == ".Wasm_3a_Trip"):
            return term.args[-2].args[0]

    def under_calls(self, term, end):
        """Prove a step with a single nested call without evaluating it twice.

        The outer depth is a successor, so looped_run can enter the
        setter. At variable depth the setter itself cannot take a turn.
        Supply its proof only after the caller has reached that point.
        """
        def landed(value):
            parts = {answer for part in terms(value) if (answer := self.whole_result(part)) is not None}
            if len(parts) != 1:
                raise Unsupported("expected one suspended call in the update")
            return parts.pop()

        parent = more(var("child"), 1)
        opened = Term(LOOPED, (parent, *term.args[1:]))
        frontier = self.plan.normal(opened)
        run, answer = landed(frontier), landed(end)
        if run.name != LOOPED or run.args[0] != var("child"):
            raise Unsupported("the update did not stop at the callee")
        reached = replace(frontier, run, answer)
        if replace(reached, parent, term.args[0]) != end:
            raise Unsupported("the caller continued after the update")
        depth = Term("#", (0,))
        proof = self.ran_to(Term(LOOPED, (depth, *run.args[1:])), answer)
        values, facts = self.scope((term, end), "")
        self.text.holes = {"child": "Nat"}
        try:
            binders = [*self.binders(values, facts), "+child: Nat", f"done: {self.goal(run, answer)}"]
            goal = self.goal(opened, reached)
            motive = self.goal(opened, replace(frontier, run, var("_")))
        finally:
            self.text.holes = {}
        law = self.helper(binders, goal, f"  %done : {motive}\n  {{==}}\n")
        return call(law, *values, *(n for n, _ in facts), self.text.show(depth), proof)

    @staticmethod
    def branch_answers(now, end, waiting):
        """Reuse the known result when a short run stops at an unchanged fork."""
        pairs, answers = [(now, end)], {}
        while pairs:
            run, value = pairs.pop()
            if run in waiting:
                if answers.setdefault(run, value) != value:
                    return {}
            elif run.name == value.name == "Semantics_3a_choose" and run.args[0] == value.args[0]:
                pairs.extend(zip(run.args[1:], value.args[1:]))
        return answers

    def ran_to(self, term, end):
        """The proof that a program evaluates to its value.

        The kernel shares nothing, so a long run is too much for it. Here a law runs
        a few turns, for any fuel that is left. The run stops there by itself, and
        each program behind a test gets laws of its own.
        """
        if term == end:
            return "{==}"
        if (term, end) in self.evaluations:
            return self.evaluations[term, end]
        # Each step repeats the value, so its parts get names.
        for part in (term, end, end):
            self.text.count(part)
        show, body = self.text.show, "  {==}\n"
        if (self.plan.revising_scan and term.name == LOOPED and term.args[0] == Term("#", (1,))
                and term.args[2].name == "Wasm_3a_rounds__left"):
            return self.under_calls(term, end)
        if term.name == LOOPED and term.args[3].name == "#" and term.args[3].args[0]:
            fuel = term.args[3].args[0]
            turns = min(self.STRIDE, fuel)
            put = {"fuel": Term("#", (fuel - turns,)), "whole": term.args[5]}
            copies = term.args[2]
            if copies.name == "Wasm_3a_rounds__left" and copies.args[0].name == ".Succ":
                # A round runs only if a variable counts the ones behind it.
                put["rounds"] = copies.args[0].args[0]
            free = {x: var(x) for x in put}

            def some(left, whole, rounds=None):
                loop = Term(copies.name, (Term(".Succ", (rounds,)), *copies.args[1:])) if rounds else copies
                return Term(LOOPED, (*term.args[:2], loop, more(left, turns), term.args[4], whole, *term.args[6:]))

            general = some(*free.values())
            after = self.plan.normal(general)
            waits = after.name == LOOPED and after.args[3] == general.args[3]
        else:
            waits = True
        if not waits:
            nested = self.entered_call(general, after)
            self.text.holes = dict.fromkeys(free, "Nat")
            try:
                goal = self.goal(general, after)
                if nested:
                    # The machine first inspects its call depth. Prove the handoff
                    # at arbitrary depth to compare plans without running the callee.
                    answer, run, lemma = nested
                    self.text.holes["child"] = "Nat"
                    depth = var("child")
                    inside = Term(LOOPED, (depth, *run.args[1:]))
                    parent = lambda x: Term(LOOPED, (more(depth, 1), *x.args[1:]))
                    handoff = self.goal(parent(general), parent(replace(after, answer, inside)))
                    motive = self.goal(general, replace(after, answer, var("_")))
            finally:
                self.text.holes = {}
            values, facts = self.scope((term,), "")
            params = [*self.binders(values, facts), *(f"+{x}: Nat" for x in free)]
            step = "  {==}\n"
            if nested:
                bridge = self.helper([*params, "+child: Nat"], handoff, step)
                done = call(bridge, *values, *(n for n, _ in facts), *free, show(run.args[0]))
                step = f"  %{lemma} : {motive}\n  {done}\n"
            law = self.helper(params, goal, step)
            now, rest = substitute(after, put), "{==}"
            begun_text, spelled = show(more(put["fuel"], turns)), list(map(show, term.args))
            run = show(Term(LOOPED, (*term.args[:3], var("n"), *term.args[4:])))
            first = (f"Unfold.ran(n => {run},{begun_text},{show(term.args[3])},{show(now)},{show(end)},{{==}},"
                     f"{call(law, *values, *map(show, put.values()))},")
            steps = []
            waiting = dict.fromkeys(substitute(t, put) for t in terms(after) if t.name == LOOPED and t.args[3] in free.values())
            known = self.branch_answers(now, end, waiting) if self.plan.revising_scan else {}
            for part in waiting:
                value = known[part] if part in known else self.plan.normal(part)
                if part == now and value == end:
                    before = list(map(show, part.args))
                    rest, now = self.ran_to(part, value), end
                    rest = self.respelled(before, list(map(show, part.args)), end, rest)
                elif value != part:
                    steps.append(f"%Equal.sym(S.Value,{show(part)},{show(value)},{self.ran_to(part, value)}) : {self.goal(replace(now, part, var('_')), end)}")
                    now = replace(now, part, value)
            for part in dict.fromkeys(t for t in terms(now) if t.name == LOOPED and t.args[3].name == ".Succ"):
                # This run waits for a writer, with some of the turns left.
                left = self.plan.normal(part.args[3])
                with_ = lambda x: replace(now, part, Term(LOOPED, (*part.args[:3], x, *part.args[4:])))
                steps.append(f"%Unfold.same_number({show(left)},{show(part.args[3])},{{==}}) : {self.goal(with_(var('_')), end)}")
                now = with_(left)
            if now != end:
                raise Unsupported(f"{self.prefix}: a run in parts ends in another way")
            body = f"{first}{'\n    '.join(['', *steps, rest])})"
            body = f"  {self.respelled(list(map(show, term.args)), spelled, end, body)}\n"
        elif start := self.first_state(term):
            state, lemma = start
            body = f"  %Equal.sym(S.Value,{show(term)},{show(state)},{lemma}) : {self.goal(var('_'), end)}\n  {self.ran_to(state, end)}\n"
        elif (part := self.waiting_answer(term)) is not None and (value := self.plan.normal(part)) != part:
            # The parts of an answer are read one by one, and each of them would evaluate it again.
            self.text.count(part)
            self.text.count(value)
            body = (f"  %Equal.sym(S.Value,{show(part)},{show(value)},{self.ran_to(part, value)}) : "
                    f"{self.goal(replace(term, part, var('_')), end)}\n  {{==}}\n")
        elif (self.plan.narrow or self.plan.revising_scan) and (round_ := next_round(term)):
            values, _ = self.scope((term, end), "")
            name = f"{self.prefix}_round{len(self.helpers)}"
            tree = self.plan.normal(round_)
            params = {x: self.params[x] for x in values}
            opened, reduced, args = tree, end, values
            if self.plan.forwarded and self.prefix.startswith("same"):
                (opened, reduced), bounds = self.plan.scan_counts((tree, end), active=True)
                params.update(dict.fromkeys(bounds, "Nat"))
                args = [*values, *map(show, bounds.values())]
            elif self.plan.literal_scan:
                # Prove a single outer round with the inner program as
                # a variable, then put back the exact captured comparison.
                nested = {t for t in terms(tree) if t.name == "Goose_3a_descend" and t.args[0].name == "#"}
                if len(nested) == 1:
                    child, = nested
                    params["literal_loop"] = "G.Expr"
                    args = [*values, show(child)]
                    opened, reduced = (replace(t, child, var("literal_loop")) for t in (tree, end))
            share = (self.plan.literal_scan or self.plan.shared_condition
                     or self.plan.forwarded and self.prefix.startswith("same")
                     or self.plan.guarded_scan and self.prefix.startswith("calls")
                     or self.prefix.startswith("runs") and "Semantics_3a_image" in self.book.opaque)
            self.helpers += proof_unfolding.reached(name, params, opened, *term.args[1:],
                                                    show(reduced), self.plan.normal, show, once=True,
                                                    share=share,
                                                    compact=self.plan.shared_condition or "Semantics_3a_layout" in self.book.opaque)
            body = (f"  %Equal.sym(G.Expr,{show(round_)},{show(tree)},{{==}}) : {self.goal(Term(term.name, (var('_'), *term.args[1:])), end)}\n"
                    f"  {call(name, *args)}\n")
        if self.book.closed and term.name != LOOPED and body == "  {==}\n":
            body = self.beside_digits(term, end) or body
        values, facts = self.scope((term, end), "")
        binders = self.binders(values, facts)
        arguments = [*values, *(n for n, _ in facts)]
        if body == "  {==}\n" and (limit := self.entry_trips(term)) is not None:
            # A concrete successor would run the first iteration while
            # comparing the entry with the initial machine state.
            before, after = (replace(t, limit, var("trips")) for t in (term, end))
            goal = self.goal(before, after, trips="Nat")
            binders = [*binders, "+trips: Nat"]
            arguments.append(show(limit))
        elif self.plan.byte_scan and term.name == "Wasm_3a_observe" and body == "  {==}\n":
            # The next inner scan begins with the full byte count. Leave
            # this budget abstract when proving one outer iteration.
            limits = {t.args[0] for t in terms(term)
                      if t.name == "Wasm_3a_rounds__left" and t.args[0].name == ".Succ"
                      and t.args[0].args[0].name == "Semantics_3a_count"}
            if len(limits) == 1:
                limit, = limits
                before, after = (replace(t, limit, var("trips")) for t in (term, end))
                goal = self.goal(before, after, trips="Nat")
                binders = [*binders, "+trips: Nat"]
                arguments.append(show(limit))
            else:
                goal = self.goal(term, end)
        else:
            goal = self.goal(term, end)
        name = self.helper(binders, goal, body)
        self.evaluations[term, end] = call(name, *arguments)
        return self.evaluations[term, end]

    def respelled(self, wanted, given, end, proof):
        """The proof about a run for other texts of its state, some of whose parts got names in the meantime.

        The kernel would otherwise run the program once for each spelling.
        """
        if not self.plan.narrow or wanted == given or proof == "{==}":
            return proof
        return call("Unfold.respelled", *wanted, *(given[i] for i in STATE), self.text.show(end), "{==}", "{==}", "{==}", proof)

    def named_as(self, goal, old, new):
        """Name the parts of the states at a goal's loops as before, with `new` in the place of a variable.

        The kernel runs the loops of two goals once for each spelling of the same states.
        """
        if not self.plan.narrow or old == new:
            return
        value, name = self.text.show(new), old.name[1:]
        states = {run.args[i] for run in terms(goal) if run.name == LOOPED for i in STATE}
        for part in {part for state in states for part in terms(state)}:
            if part in self.text.names and name in variables(part):
                text = re.sub(rf"(?<![\w.]){name}\b", lambda _: value, self.text.names[part])
                self.text.names[substitute(part, {name: new})] = text

    def decided_case(self, *sides):
        """Prove a goal in which a test has just been decided. The kernel does not write out a number of unknown sign."""
        simple = list(map(self.simplify, sides))
        proof = self.prove(*simple)
        (left, right), (_, after) = sides, simple
        if self.book.closed and any(t.name == LOOPED for t in terms(left)) and self.digits_of(right) - self.digits_of(after):
            show = self.text.show
            motive = self.goal(left, var("_"))
            return f"\n      %Equal.sym(S.Value,{show(right)},{show(after)},{self.ran_to(right, after)}) : {motive}\n      {proof}"
        return proof

    def digits_of(self, term):
        """The calls that write a number of unknown sign, outside of functions."""
        return {t for t in terms(term) if t.name in SIGNED_DIGITS and variables(t) <= set(self.params)}

    def beside_digits(self, term, end):
        """The body of a law about an evaluation, with a variable for each number that is written, or None."""
        show, steps, shut = self.text.show, [], {}
        for old in sorted(self.digits_of(term), key=show):
            at, (kind, answer) = SIGNED_DIGITS[old.name], DIGIT_TYPES[old.name]
            put = lambda x: Term(old.name, (*old.args[:at], x, *old.args[at + 1:]))
            number = self.plan.normal(old.args[at])
            if number != old.args[at]:
                fact = f"Equal.sym({kind},{show(old.args[at])},{show(number)},{{==}})"
                steps.append(f"%{fact} : {self.goal(replace(term, old, put(var('_'))), end)}")
                term = replace(term, old, put(number))
            shut[put(number)] = answer
        if not shut:
            return None
        names = {t: var(f"written{i}") for i, t in enumerate(shut)}
        self.text.holes = {x.name[1:]: shut[t] for t, x in names.items()}
        try:
            open_ = [reduce(lambda x, t: replace(x, t, names[t]), names, side) for side in (term, end)]
            goal = self.goal(*open_)
        finally:
            self.text.holes = {}
        values, facts = self.scope(open_, "")
        law = self.helper([*self.binders(values, facts), *(f"+{x.name[1:]}: {shut[t]}" for t, x in names.items())], goal, "  {==}\n")
        return "".join(f"  {x}\n" for x in [*steps, call(law, *values, *map(show, names))])

    def first_state(self, term):
        """The first configuration of a whole run with loops, with the proof that the run begins there, or None."""
        if term.name != "Wasm_3a_run__looped":
            return None
        normal, show = self.plan.normal, self.text.show
        at, depth, code, ls, m, plan, keys, room, limit, width, trips, callees = term.args
        record = normal(Term("Wasm_3a_get", (ls, at)))
        if record.name != ".Wasm_3a_Record" or record.args[1] != Term("#", (0,)) or record.args[2].name != ".Wasm_3a_Cell":
            return None
        size = Term("Nat.add", (Term("Wasm_3a_code__size", (code,)), Term("Wasm_3a_plan__size", (plan,))))
        parts = [normal(x) for x in (Term("Wasm_3a_plan__size", (plan,)), size, Term("Wasm_3a_with__trips", (code, width, trips, callees)), plan, ls)]
        turns, size, copies, plan, ls = parts
        resting = Term(".Wasm_3a_Resting", (Term(".Wasm_3a_EmptyStack"), ls, Term("#", (0,)), room))
        walk = Term(".Wasm_3a_Walk", (resting, copies, plan, Term(".Nil")))
        state = Term(LOOPED, (depth, turns, Term(".Wasm_3a_End"), size, walk, size, record.args[0], record.args[2], keys, m, limit))
        inputs = [record.args[0], *record.args[2].args, *parts, record.args[2], room, limit]
        return state, call("Unfold.begins", *map(self.text.unnamed, term.args), *map(show, inputs), *["{==}"] * 10)

    def around_hole(self, kind, left, right, name="hole"):
        """The goal about two sides with a variable in the place of one part."""
        self.text.holes = {name: kind}
        try:
            return self.goal(left, right)
        finally:
            self.text.holes = {}

    def written(self, term):
        """What is left of a term about the digits of a number, with the proof, or None."""
        if term.name == "Bits_3a_fill" and term.args[0].name == ".False":
            return term.args[3], call("Unfold.unsigned", *map(self.text.show, term.args[1:]))
        if (term.name == "Bits_3a_low" and term.args[0] == Term("#", (64,)) and term.args[1].name == "Semantics_3a_cell"
                and (fit := self.fits(term.args[1]))):
            # A number in a row can be wider, unless a test says that its sign is clear.
            return term.args[1], call("Unfold.kept", "64n", self.text.show(term.args[1]), fit)
        if (term.name == "Signed_3a_high" and term.args[0] == Term("#", (63,)) and term.args[1].name == "Semantics_3a_cell"
                and (clear := self.sign(term.args[1]))):
            return Term(".False"), call("Equal.sym", "Bool", self.text.show(term), "False{}", clear)
        if self.book.closed and (found := proof_digits.signed_constant(term)):
            lemma, parts = found
            return proof_digits.signed_answer(*parts), call(lemma, *map(self.text.show, parts))
        if term.name == "Wasm_3a_stack__use" and (program := self.plan.hidden.get(term.args[0])):
            after = self.plan.normal(Term(term.name, (program,)))
            show = self.text.show
            code, same = "Alone.code()", self.known_as(term.args[0])
            if term.args[0] in self.book.senders:
                code = show(program)
                same = call("Equal.sym", "W.Code", code, show(term.args[0]), same)
            return after, call("Unfold.stack", show(term.args[0]), code, show(after), same, "{==}")
        if self.book.constants and (sent := self.constant(term)):
            return sent
        if term.name in ("Wasm_3a_run", "Goose_3a_execute") and (digits := self.digits(term)):
            after, fact = digits
            return after, call("Equal.sym", "S.Value", self.text.show(term), self.text.show(after), fact)
        if term.name == "Semantics_3a_joined" and term.args[0].name == "Semantics_3a_concat":
            text, more, digits = *term.args[0].args, term.args[1]
            after = Term("Semantics_3a_concat", (text, Term("Semantics_3a_concat", (more, digits))))
            return after, call("Unfold.joined", *map(self.text.show, (text, more, digits)))
        if term.name == proof_digits.ENCODED and term.args[0] == Term("#", (10,)):
            value, show = term.args[1], self.text.show
            nil, high = Term(".Nil"), Term("Bits_3a_high", (Term("#", (7,)), term.args[1]))
            if fact := self.bits(Term("#", (7,)), value):
                return Term(".Con", (value, nil)), call("Digits.one", "9n", show(value), fact)
            order, over = Term("Nat.cmp", (value, Term("#", (128,)))), None
            if (known := self.seen.get(order)) and known[1] != "LT":
                over = call("Digits.ordered", known[1] + "{}", show(order), "{==}", known[0])
            elif (known := self.seen.get(Term("Cmp.is__ge", (order,)))) and known[1] == "True":
                over = call("Digits.above", show(order), known[0])
            if over and (fact := self.bits(Term("#", (14,)), value)):
                mark = Term("Bits_3a_disjoin", (Term("#", (64,)), Term("Bits_3a_masked", (Term("#", (64,)), value, Term("#", (127,)))), Term("#", (128,))))
                return (Term(".Con", (mark, Term(".Con", (high, nil)))),
                        call("Digits.two", "8n", show(value), over, fact))
        if term.name in ("Signed_3a_high", "Bits_3a_low") and term.args[0].name == "#" and (fact := self.bits(*term.args)):
            lemma, kept = ("Unfold.clear", Term(".False")) if term.name == "Signed_3a_high" else ("Unfold.kept", term.args[1])
            return kept, call(lemma, *map(self.text.show, term.args), fact)
        return None

    def regrouped(self, left, right):
        """Join the pieces of a text from the last one on. Two programs can write them in other groups."""
        join, sides = "Semantics_3a_concat", [set(terms(side)) for side in (left, right)]
        for side, other in zip((left, right), reversed(sides)):
            for term in terms(side):
                if term.name == join == term.args[0].name:
                    text, more, last = *term.args[0].args, term.args[1]
                    if last.name == ".Con" and term not in other:
                        return term, Term(join, (text, Term(join, (more, last)))), call("Unfold.joined", *map(self.text.show, (text, more, last)))
        return None

    def digits(self, term):
        """The bytes that a writer of digits adds, in the compiled code or in the source, and the proof."""
        show = self.text.show
        if term.name == "Wasm_3a_run":
            parts = proof_digits.compiled_parts(term.args[1])
            if term.args[0] not in self.book.writers or not parts:
                return None
            output, value = parts
            place, text = output.args[:2]
            base, fit = term.args[1].args[2].args[2], self.fits(value)
            if not fit:
                return None
            after = proof_digits.result(text, Term(".Nil"), value)
            code, locals_, m = map(show, term.args)
            proof = call("Written.written", show(base), code, self.known_as(term.args[0]), *map(show, (text, value, place)), m, fit)
            return after, call("Written.placed", code, call("LM.arguments_in", *map(show, (base, place, text, value))), locals_, m, show(after), "{==}", proof)
        if parts := proof_digits.instruction_parts(term, self.book.instructions):
            return self.instruction(term, *parts)
        parts = proof_digits.source_parts(term)
        if not parts:
            return None
        first, more, value = parts
        tree, env, policy = term.args
        fit = self.fits(value)
        if not fit:
            return None
        slots, chain, others, fresh = [n.args[0] for n in proof_digits.digit_loop(tree)], [], [], []
        while slots:
            slot, bound, env = env.args
            if slot.args[0] in slots:
                slots.remove(slot.args[0])
                other = proof_digits.bound(term.args[1], proof_digits.BIND, slot)
                chain.append((slot, other))
            else:
                others.append(bound)
                fresh.append(f"v{len(fresh)}")
                chain.append((slot, var(fresh[-1])))
        text = Rounds({}, "", "", self.plan.book.types)
        names = {first: var("xs"), more: var("ys"), value: var("x")}
        shown = var("tail")
        for slot, bound in reversed(chain):
            if not bound.name.startswith("$"):
                inner, = bound.args
                bound = Term(bound.name, (Term(inner.name, tuple(names[a] for a in inner.args)),))
            shown = Term(proof_digits.BIND, (slot, bound, shown))
        given = shown
        goal = (f"{{{text.show(Term(term.name, (tree, shown, policy)))} == "
                f"{text.show(proof_digits.result(var('xs'), var('ys'), var('x')))} : S.Value}}")
        limit = ["m"] if variables(policy) else []
        written = self.plan.digits
        if goal not in written:
            binders = ["+xs: List<&2,Nat>", "+ys: List<&2,Nat>", "+x: Nat", "+tail: G.Env", *(f"+{v}: S.Value" for v in fresh), *(f"+{v}: Nat" for v in limit),
                       "fit: Z.Below(x,Z.weight(64n))"]
            name = f"digits{len(written)}"
            written[goal] = name, f"def {name}({', '.join(binders)}) ->\n  {goal}:\n  LW.loop(10n,xs,ys,x,Unfold.groups(x,fit))"
        names = {"$xs": first, "$ys": more, "$x": value, "$tail": env, **{f"$v{i}": x for i, x in enumerate(others)}}
        return self.placed(term, given, names, proof_digits.result(first, more, value),
                           call(written[goal][0], *map(show, (first, more, value, env, *others)), *limit, fit))

    def law(self, binders, goal, body):
        """The name of a law that is proved once, before all others."""
        written = self.plan.digits
        if goal not in written:
            name = f"digits{len(written)}"
            written[goal] = name, f"def {name}({', '.join(binders)}) ->\n  {goal}:\n{body(name)}"
        return written[goal][0]

    def constant(self, term):
        """What the writer of address constants leaves for a number that isn't known, in the compiled code or in the source, and the proof."""
        if term.name not in (proof_digits.CONSTANT, "Goose_3a_execute"):
            return None
        show = self.text.show
        text = Rounds({}, "", "", self.plan.book.types)
        limit = ["m"] if variables(term.args[2]) else []
        if term.name == proof_digits.CONSTANT and (places := proof_digits.constant_places(term.args[1])):
            code, locals_, m = term.args
            output, value = places
            base = locals_.args[2].args[2]
            flags = [v for v in sorted(variables(base)) if self.plan.book.wide == v]
            wide = var(flags[0]) if flags else self.width(base)
            if wide is None:
                return None
            others = sorted((variables(base) | variables(Term("", output.args[:1] + output.args[2:]))) - set(flags))
            shape = Term(locals_.name, (locals_.args[0], Term(locals_.args[1].name, (var("x"),)), Term(locals_.name, (
                locals_.args[2].args[0], Term(output.name, (output.args[0], var("xs"), *output.args[2:])), replace(base, wide, var("wide")) if flags else base))))
            flag = var("wide") if flags else wide
            state, to = text.show(shape), text.show(proof_digits.constant(var("xs"), var("x"), flag))
            paths = f"AM.paths(xs,x,{text.show(flag)})"
            values = ["xs", "x", *(["wide"] if flags else []), *others, "m"]
            binders = ["+xs: List<&2,Nat>", "+x: Nat", *(["+wide: Bool"] if flags else []), *(f"+{v}: {self.params[v]}" for v in others), "+m: Nat"]
            shut = "  match wide:\n    case True{}: {==}\n    case False{}: {==}\n" if flags else "  {==}\n"
            program = text.show(self.plan.hidden.get(code, code))
            name, known, whole = ([code.name[1:]], [self.known_as(code)], f"+{code.name[1:]}: W.Code") if code in self.plan.hidden else ([], [], "")
            heads = [whole, f"{known[0]}: {self.plan.known_programs(code)}"] if known else []
            goal = lambda code: f"{{W.signed_const({code},{state},m) == {to} : S.Value}}"
            opening = f"  %{known[0]} : {goal('_')}\n" if known else ""
            ran = self.law(binders, f"{{W.constant_result({program},{state},m) == {paths} : S.Value}}", lambda _: shut)
            law = self.law([*heads, *binders], goal(show(code)), lambda _: (
                f"{opening}  Constant.compiled({program},{state},m,{paths},{to},{{==}},{ran}({','.join(values)}),Constant.paths(xs,x,{text.show(flag)}))\n"))
            given = [show(output.args[1]), show(value), *([show(wide)] if flags else []), *others, show(m)]
            after = proof_digits.constant(output.args[1], value, wide)
            return after, call("Equal.sym", "S.Value", show(term), show(after), call(law, *name, *known, *given))
        if not (slots := self.book.constants.get(term.args[0])):
            return None
        tree, env, policy = term.args
        buffer, value, wide = (proof_digits.bound(env, proof_digits.BIND, slot) for slot in slots)
        if not all(x and x.name == proof_digits.GOOD for x in (buffer, value, wide)):
            return None
        buffer, value, wide = (x.args[0] for x in (buffer, value, wide))
        if buffer.name != proof_digits.BUFFER or buffer.args[1].name != ".Nil" or value.name != proof_digits.WORD or value.args[0].name == "#":
            return None
        good = lambda name, *args: Term(proof_digits.GOOD, (Term(name, args),))
        shown = dict(zip(slots, (good(proof_digits.BUFFER, var("xs"), Term(".Nil")), good(proof_digits.WORD, var("x")), good(wide.name, var("wide")))))
        chain, others = [], []
        while shown:
            slot, bound, env = env.args
            if slot not in shown:
                others.append(bound)
            chain.append((slot, shown.pop(slot, None) or var(f"v{len(others) - 1}")))
        tail = var("tail")
        for slot, bound in reversed(chain):
            tail = Term(proof_digits.BIND, (slot, bound, tail))
        after = text.show(proof_digits.constant(var("xs"), var("x"), var("wide")))
        goal = lambda code: f"{{G.execute({code}, {text.show(tail)}, {text.show(policy)}) == {after} : S.Value}}"
        name, known, opening = ([tree.name[1:]], [self.known_as(tree)], f"  %{self.known_as(tree)} : {goal('_')}\n") if tree in self.plan.hidden else ([], [], "")
        binders = [*(f"+{v}: G.Expr" for v in name), *(f"{v}: {self.plan.known_programs(tree)}" for v in known), "+xs: List<&2,Nat>", "+x: Nat", "+wide: Bool", "+tail: G.Env", *(f"+v{i}: S.Value" for i in range(len(others))), *(f"+{v}: Nat" for v in limit)]
        law = self.law(binders, goal(text.show(tree)), lambda _: f"{opening}  Constant.source(xs,x,wide)\n")
        text_, value, wide = buffer.args[0], value.args[0], wide.args[0]
        after = proof_digits.constant(text_, value, wide)
        return after, call("Equal.sym", "S.Value", show(term), show(after), call(law, *name, *known, *map(show, (text_, value, wide, env, *others)), *limit))

    def width(self, base):
        """The flag for 64-bit addresses in the locals of a call, once a test has decided it, or None."""
        at = self.plan.book.width_at
        found = next((t for t in terms(base) if t.name == ".Wasm_3a_FlagAt" and t.args[:3] == at), None)
        return found and found.args[3]

    @staticmethod
    def known_as(program):
        """The fact about a writer's program that is a variable."""
        return KNOWN + program.name[1:].removeprefix(HIDDEN) if program.name.startswith("$") else "{==}"

    def instruction(self, term, text, tag, value):
        """What the instruction writer of the source leaves for a number below 2^64, and the proof."""
        show, fit = self.text.show, self.fits(value)
        if not fit:
            return None
        tree, env, policy = term.args
        good = lambda x: Term(proof_digits.GOOD, (x,))
        word = lambda x: good(Term(proof_digits.WORD, (x,)))
        slots, others = self.book.instructions[tree], []
        shown = {slot: x for slot, x in zip(slots, (good(Term(proof_digits.BUFFER, (var("xs"), Term(".Nil")))), word(var("tag")), word(var("x"))))}
        chain = []
        while shown:
            slot, bound, env = env.args
            if slot not in shown:
                others.append(bound)
            chain.append((slot, shown.pop(slot, None) or var(f"v{len(others) - 1}")))
        tail = var("tail")
        for slot, bound in reversed(chain):
            tail = Term(proof_digits.BIND, (slot, bound, tail))
        text_ = Rounds({}, "", "", self.plan.book.types)
        run = text_.show(Term(term.name, (tree, tail, policy)))
        limit = ["m"] if variables(policy) else []
        goal = f"{{{run} == S.Good{{S.Buffer{{xs,B.low(8n,tag) <> Leb.encode(10n,x)}}}} : S.Value}}"
        written, hidden, types = self.plan.digits, [], []
        if tree in self.plan.hidden:
            hidden = [tree.name[1:], self.known_as(tree)]
            types = [*zip(hidden, ("G.Expr", self.plan.known_programs(tree)))]
        if goal not in written:
            binders = [*(f"+{v}: {t}" for v, t in types), "+xs: List<&2,Nat>", "+tag: Nat", "+x: Nat", "+tail: G.Env", *(f"+v{i}: S.Value" for i in range(len(others))),
                       *(f"+{v}: Nat" for v in limit), "fit: Z.Below(x,Z.weight(64n))"]
            name = f"digits{len(written)}"
            opening = ""
            if hidden:
                opening = f"  %{hidden[1]} : {re.sub(rf'\b{hidden[0]}\b', '_', goal)}\n"
                run = text_.show(Term(term.name, (self.plan.hidden[tree], tail, policy)))
            written[goal] = name, (f"def {name}({', '.join(binders)}) ->\n  {goal}:\n{opening}"
                                   f"  Digits.bytes(10n,xs,B.low(8n,tag),B.low(64n,x),x,{run},B.recover(64n,x,fit),IM.instruction(xs,tag,x))")
        byte = self.plan.normal(Term("Bits_3a_low", (Term("#", (8,)), tag)))
        after = good(Term(proof_digits.BUFFER, (text, Term(".Con", (byte, Term(proof_digits.ENCODED, (Term("#", (10,)), value)))))))
        names = {"$xs": text, "$tag": tag, "$x": value, "$tail": env, **{f"$v{i}": x for i, x in enumerate(others)}}
        return self.placed(term, tail, names, after, call(written[goal][0], *hidden, *map(show, (text, tag, value, env, *others)), *limit, fit))

    def placed(self, term, given, names, after, proof):
        """The proof about a run of the source, for the values as this search writes them."""
        show = self.text.show

        def spelled(t):
            if t.name in names:
                return show(names[t.name])
            if t.name == proof_digits.BIND or t.name in (proof_digits.GOOD, proof_digits.WORD, proof_digits.BUFFER):
                return f"{self.text.name(t.name[1:])}{{{', '.join(map(spelled, t.args))}}}"
            return show(t)

        tree, env, policy = map(show, term.args)
        return after, call("Digits.placed", tree, spelled(given), env, policy, show(after), "{==}", proof)

    def bits(self, width, value):
        """The proof that a number has at most `width` bits, from its form or from an earlier test, or None."""
        show, most = self.text.show, width.args[0]
        if most >= 8 and (digit := proof_digits.marked(value)):
            return call("Unfold.digit", show(width), show(digit), show(value), "{==}", "{==}")
        if value.name == "Bits_3a_masked" and value.args[0].name == value.args[2].name == "#":
            whole, mask = value.args[0].args[0], value.args[2].args[0]
            if (whole, mask, most) == (64, 127, 8):
                return call("Sent.seven", show(value.args[1]))
            low = mask.bit_length()
            # The kernel writes the mask in unary.
            if mask == (1 << low) - 1 and low <= min(most, whole, 8):
                return call("Literal.masked", f"{low}n", f"{whole - low}n", f"{most - low}n", show(width), show(value.args[1]), show(value), "{==}", "{==}")
        if (shift := proof_digits.shifted(value)) and (fact := self.bits(proof_digits.number(shift.args[0].args[0] + most), shift.args[1])):
            return call("Unfold.shifted", show(shift.args[0]), show(width), f"{shift.args[0].args[0] + most}n", show(shift.args[1]), "{==}", fact)
        for test, (name, case, _) in self.seen.items():
            if test.name == "Nat.cmp" and test.args[0] == value and case in ("LT", "EQ"):
                bound = test.args[1]
                if bound.name == "#" and bound.args[0] < 1 << min(most, 16):
                    return call("Unfold.inside", *map(show, (width, value, bound)), case + "{}", "{==}", "{==}",
                                call("Equal.sym", "Cmp", case + "{}", show(test), name))
            if test.name == "Cmp.is__ge" and case == "False" and test.args[0].name == "Nat.cmp" and test.args[0].args[0] == value:
                bound = test.args[0].args[1]
                if bound.name == "#" and 0 < bound.args[0] <= 1 << min(most, 16):
                    return call("Digits.limited", show(width), show(value), f"{bound.args[0] - 1}n", "{==}", name)
            if test.name == "Signed_3a_high" and test.args[1] == value and case == "False" and test.args[0].name == "#" and test.args[0].args[0] <= most:
                least = test.args[0].args[0]
                clear = call("Equal.sym", "Bool", "False{}", show(test), name)
                return call("Unfold.wider", f"{least}n", f"{most - least}n", show(width), show(value), clear, "{==}")
        return self.fits(value) if most == 64 and value.name == "Semantics_3a_difference" else None

    def same_length(self, table, wanted):
        """The proof that a table has as many rows as the one from which stores made it."""
        if table == wanted:
            return "{==}"
        if table.name in STORES:
            lemma = "E.still_by" if table.name.endswith("__by") else "E.still"
            return call(lemma, *map(self.text.show, (*table.args, Term("Semantics_3a_rows", (wanted,)))),
                        self.same_length(table.args[0], wanted))
        for i in self.around:
            if before := self.by_index[i].kept.get(table.name[1:]):
                show = self.text.show
                fact = f"k{i}{table.name[1:]}"
                if before == wanted:
                    return fact
                return (f"Equal.trans(Nat,S.rows({show(wanted)}),S.rows({show(before)}),S.rows({show(table)}),"
                        f"{self.same_length(before, wanted)},{fact})")
        raise Unsupported(f"a table with another number of rows: {table.brief()[:200]}")

    def repeated_probe(self, term):
        """A column index that runs the same scan as the test before it."""
        if not (self.plan.narrow and "m" in self.params and term.name == "Semantics_3a_choose"):
            return None
        test, yes, _ = term.args
        if yes.name != "Semantics_3a_apply:column" or yes.args[1].name != "Semantics_3a_apply:pair":
            return None
        index = yes.args[1].args[0]
        # A first decision may have exposed the scan in the test while
        # the second copy is still behind that decision in the index.
        scans = {t for t in terms(index) if t.name == "Goose_3a_execute" and t.args[0].name == "Goose_3a_descend"}
        return index if scans and any(t in scans for t in terms(test)) else None

    def forwarded_turns(self, left, right, test, kind, cases):
        """Split this row's tests before supplying the individual comparison lengths."""
        sides, bounds = self.plan.scan_counts((left, right), active=True)
        if not bounds:
            return
        self.params.update(dict.fromkeys(bounds, "Nat"))
        self.base.extend(bounds)
        try:
            proof = self.split(*sides, test, kind, cases)
            for name, count in bounds.items():
                proof = re.sub(rf"\b{name}\b", self.text.show(count), proof)
            return proof
        finally:
            del self.base[-len(bounds):]
            for name in bounds:
                self.params.pop(name)

    def literal_turns(self, left, right, test, kind, cases):
        """Keep a fixed inner loop open across the outer loop's decisions.

        Supply both the variable count and its equality to the literal.
        The kernel would otherwise unfold the comparison once per byte
        at each test before reaching the comparison's induction.
        """
        calls = {t for s in (left, right) for t in terms(s)
                 if (t.name in ("Goose_3a_descend", "Wasm_3a_rounds__left")
                     or self.plan.comparison_width and t.name.startswith("Model_3a_loop")) and t.args[0].name == "#"}
        if calls and len({t.args[0] for t in calls}) == 1:
            sides = tuple(replace(start_loops(x, calls), FUEL, var("passes")) for x in (left, right))
            if sides != (left, right):
                self.literal_count = next(iter(calls)).args[0]
                shown = self.text.show(self.literal_count)
                self.params["passes"] = "Nat"
                self.params["extent"] = f"{{{shown} == passes : Nat}}"
                self.base.extend(("passes", "extent"))
                try:
                    proof = self.split(*sides, test, kind, cases)
                    closed = re.sub(r"\bpasses\b", shown, re.sub(r"\bextent\b", "{==}", proof))
                    if self.plan.comparison_limit and self.prefix.startswith(("calls", "runs")):
                        # Keep the proof with a symbolic budget for repeated
                        # field accesses in the totality and execution proofs.
                        values, facts = self.scope(sides, proof)
                        args = [*values, *(n for n, _ in facts)]
                        # Keep the machine side of the split with its own aliases.
                        # Naming it afresh can also rename the source environment.
                        machine = None
                        if self.prefix.startswith("runs"):
                            head = self.text.show(replace(sides[0], test, var("test")))
                            machine = re.sub(r"\btest\b", lambda _: self.text.show(test), head)
                        self.comparison_steps[closed] = proof, self.binders(values, facts), args, shown, machine
                    return closed
                finally:
                    self.params.pop("passes")
                    self.params.pop("extent")
                    del self.base[-2:]
                    del self.literal_count
        return None

    def common_turns(self, left, right, ends):
        """Use the length equality once both scans are ready to start."""
        fixed = {t for t in ends if is_loop(t) and t.args[0] == self.literal_count}
        if fixed:
            open_sides = [start_loops(t, fixed) for t in (left, right)]
            ongoing = [replace(t, FUEL, var("passes")) for t in open_sides]
            waiting = [Term(t.name, (var("passes"), *t.args[1:])) if t in fixed else t for t in ends]
            proof = self.arrive(*ongoing, waiting)
            motive = self.goal(*(replace(t, FUEL, var("_")) for t in open_sides))
            body = f"  %Equal.sym(Nat,{self.text.show(self.literal_count)},passes,extent) : {motive}\n  {proof}\n"
            values, facts = self.scope((left, right), body)
            name = self.helper(self.binders(values, facts), self.goal(left, right), body)
            return call(name, *values, *(n for n, _ in facts))
        return None

    def literal_byte(self, test):
        """An index below the literal's length is in the matching view."""
        if test.name != "Cmp.is__lt" or test.args[0].name != "Nat.cmp":
            return
        index, count = test.args[0].args
        if index.name != "Nat.add" or count.name != "Semantics_3a_count":
            return
        lo, offset = index.args
        size = Term("#", (self.plan.comparison_width,))
        if offset.name != "#" or not 0 <= offset.args[0] < size.args[0]:
            return
        for known, (length, value, _) in self.seen.items():
            if known.name != "Cmp.is__eq" or value != "True" or known.args[0].name != "Nat.cmp":
                continue
            diff, n = known.args[0].args
            if diff.name != "Nat.sub" or diff.args[1] != lo:
                continue
            if n != size and (n.name != "#" or n.args[0] not in self.plan.forwarded):
                continue
            if offset.args[0] >= n.args[0]:
                continue
            hi = diff.args[0]
            bound = Term("Cmp.is__le", (Term("Nat.cmp", (hi, count)),))
            if (end := self.seen.get(bound)) and end[1] == "True":
                return call("literal_byte", *map(self.text.show, (lo, hi, count, offset, n)),
                            end[0], length, "Unit{}")

    def split(self, left, right, test, kind, cases):
        """Once a value equals a constant, no other test of that value is open."""
        if (self.plan.forwarded and self.prefix.startswith("same") and self.around
                and not any(p.startswith(("rounds_for_", "table_rounds_")) for p in self.params)):
            if proof := self.forwarded_turns(left, right, test, kind, cases):
                return proof
        if self.plan.comparison_width and self.book.known and self.kind == kind == "Bool":
            if fact := self.literal_byte(test):
                return self.rewrite(left, right, test, Term(".True"), fact)
            # Later comparisons put this length on the right, behind byte loads.
            if test.name == "Cmp.is__eq" and test.args[0].name == "Nat.cmp":
                value, size = test.args[0].args
                if (value.name == "Nat.sub" and size.name == "#"
                        and (size.args[0] == self.plan.comparison_width or size.args[0] in self.plan.forwarded)):
                    return self.replaced(left, right, test, value, size)
        if (not self.around and kind == "Bool"
                and (index := self.repeated_probe(right)) and index.name == "Semantics_3a_choose"
                and test in terms(index.args[0])):
            # The emitted code selects the lookup method again after the
            # loop. Leave that decision in the second source lookup too.
            condition, yes, no = right.args
            first = lambda value: Term(right.name, (replace(condition, test, value), yes, no))
            return super().split(left, right, test, kind, cases, right_case=first)
        if kind == "Bool" and test.name == "Cmp.is__eq" and test.args[0].name == "Nat.cmp":
            value, constant = test.args[0].args
            # The length of an input is the same in every round, that of a part of a text is not.
            if value.name == "Semantics_3a_count" and constant.name == "Nat.sub":
                value, constant = constant, value
            if (constant.name == "#" and value.name != "#" or constant.name == "Semantics_3a_count" and value.name == "Nat.sub") and any(
                    t.name in ("Nat.cmp", "Signed_3a_compare") and t.args[0] == value and t.args[1] != constant
                    or self.plan.literal_scan and value.name == "Nat.sub" and constant.name == "#"
                    and t.name == ".Succ" and t.args[0] == value
                    or constant.name != "#" and t != test.args[0] and value in t.args
                    for side in (left, right) for t in terms(side)):
                return self.replaced(left, right, test, value, constant)
        if kind == "Bool" and test.name in ("Cmp.is__lt", "Cmp.is__ge") and test.args[0].name == "Signed_3a_compare":
            order = test.args[0]
            # What is not evaluated yet can ask for this sign again.
            if order.args[1] == Term("#", (0,)) and order.args[0].name in ("Semantics_3a_cell", "Bits_3a_extend"):
                return self.signed(left, right, order)
        if self.plan.alone and not self.around and kind == "Bool" and self.kind == "S.Value":
            return self.stepwise(left, right, test)
        if ((self.plan.guarded_scan or self.plan.forwarded)
                and self.prefix == "calls_start" and "turns" not in self.params):
            # At the first branch even one extra turn would unfold both
            # table reads. Supply their common row budget after the split.
            scans = {t for s in (left, right) for t in terms(s)
                     if t.name == "Goose_3a_descend" and t.args[0].name == ".Succ"}
            limits = {t.args[0] for t in scans}
            if len(limits) == 1:
                sides = [replace(start_loops(x, scans), FUEL, var("turns")) for x in (left, right)]
                self.params["turns"] = "Nat"
                try:
                    proof = self.split(*sides, test, kind, cases)
                finally:
                    self.params.pop("turns")
                return re.sub(r"\bturns\b", self.text.show(limits.pop()), proof)
        # A fixed count can also arrive through a helper's forwarded
        # byte limit. Keep it open until the comparison itself starts.
        if (self.plan.literal_scan or self.plan.comparison_width and self.prefix.startswith(("same", "calls"))) and (
                self.around and "passes" not in self.params and self.kind != "Bool"):
            if proof := self.literal_turns(left, right, test, kind, cases):
                return proof
        if (self.plan.nested_fill and kind == "Bool" and "turns" not in self.params
                and left.name == "Semantics_3a_choose" and right.name == "Semantics_3a_chain"
                and right.args[0].name == "Semantics_3a_update"
                and right.args[0].args[0].name == "Semantics_3a_choose" and right.args[1].name == FUNCTION):
            # A resize starts a scan in either arm. A concrete budget
            # would run a whole probe before the scan's lemma applies.
            programs = {t for x in (left, right.args[1].args[1]) for t in terms(x)
                        if t.name in ("Goose_3a_descend", "Wasm_3a_rounds__left") and t.args[0].name == ".Succ"}
            limits = {t.args[0] for t in programs}
            if len(limits) == 1 and len({t.name for t in programs}) == 2:
                self.params["turns"] = "Nat"
                try:
                    sides = [replace(start_loops(x, programs), FUEL, var("turns")) for x in (left, right)]
                    proof = self.split(*sides, test, kind, cases)
                finally:
                    self.params.pop("turns")
                return re.sub(r"\bturns\b", self.text.show(limits.pop()), proof)
        if self.text.more:
            self.around_hole(kind, *(replace(x, test, var("test")) for x in (left, right)), "test")
        if self.book.closed and (number := next((
                t for side in (left, right) for t in terms(side) if t.name == "Bits_3a_fill" and t.args[0] == test), None)):
            return self.signed_split(left, right, test, number)
        if self.plan.forwarded and self.prefix.startswith("runs"):
            return super().split(left, right, test, kind, cases,
                                 right_case=lambda v: self.before_next_scan(right, test, v))
        return super().split(left, right, test, kind, cases)

    def signed_split(self, left, right, test, number):
        """Decide the sign of a number that gets a name first, so that a negative one is never counted out."""
        bits = self.number()
        self.text.count(left)
        self.text.count(right)
        named = [replace(x, number, bits) for x in (left, right)]
        open_ = var("test")
        goal = self.goal(*(replace(x, test, open_) for x in named), test="Bool")
        negative, plain = ([self.simplify(replace(x, test, Term(case))) for x in named] for case in (".True", ".False"))
        motive = self.goal(*(replace(x, bits, var("_")) for x in plain))
        body = f"""  match test:
    case True{{}}: {self.prove(*negative)}
    case False{{}}:
      %filled : {motive}
      {self.prove(*(self.simplify(replace(x, bits, number.args[3])) for x in plain))}
"""
        values, facts = self.scope((*named, number), body)
        filled = replace(number, test, open_)
        name = self.helper([
            *self.binders(values, facts), "+test: Bool",
            f"+filled: {{{self.text.show(filled)} == {bits.name[1:]} : Nat}}"], goal, body)
        shown = [self.text.show(number) if v == bits.name[1:] else v for v in values]
        return call(name, *shown, *(n for n, _ in facts), self.text.show(test), "{==}")

    def stepwise(self, left, right, test):
        """Decide a test before a loop, and rewrite what depends on it one term at a time.

        The kernel runs the loops of two programs that are not the same text.
        """
        sides = [replace(x, test, var("test")) for x in (left, right)]
        body = "  match test:\n"
        for case in (".True", ".False"):
            now = [replace(x, test, Term(case)) for x in (left, right)]
            wanted = [self.simplify(x) for x in now]
            steps = ""
            while now != wanted:
                before, after, proof = self.settling(now)
                motive = self.goal(*(replace(x, before, var("_")) for x in now))
                steps += f"      %Equal.sym(S.Value,{self.text.show(before)},{self.text.show(after)},{proof}) :\n        {motive}\n"
                now = [replace(x, before, after) for x in now]
            body += f"    case {case[1:]}{{}}:\n{steps}      {self.prove(*wanted)}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), "+test: Bool"], self.goal(*sides, test="Bool"), body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(test))

    def settling(self, sides):
        """A step that a decided test allows: the term, what it becomes and the proof."""
        for side in sides:
            for t in terms(side):
                if t.name == "Semantics_3a_within" and t.args[0].name in (".True", ".False"):
                    return t, t.args[1] if t.args[0].name == ".True" else Term(".Semantics_3a_Fault"), "{==}"
        for side in sides:
            for t in terms(side):
                if t.name == "Semantics_3a_seq" and t.args[0].name == ".Semantics_3a_Good":
                    return t, t.args[1], call("Unfold.passes", *map(self.text.show, (t.args[0].args[0], t.args[1])))
                if t.name == "Semantics_3a_seq" and t.args[0].name == ".Semantics_3a_Fault":
                    return t, t.args[0], call("Unfold.stops", self.text.show(t.args[1]))
        raise Apart(f"{self.prefix}: no step from a decided test to the loop behind it")

    def replaced(self, left, right, test, value, constant):
        for side in (left, right):
            self.text.count(side)
        goal = self.goal(*(replace(x, test, var("test")) for x in (left, right)), test="Bool")
        shown, number = self.text.show(value), self.text.show(constant)
        same = f"Nat.is_eq({','.join(map(self.text.show, test.args[0].args))})"
        equal = f"Count.equal({shown},{number},sure)"
        if test.args[0].args[0] != value:
            equal = f"Equal.sym(Nat,{shown},{number},Count.equal({number},{shown},sure))"
        body = "  match test:\n"
        before, key = self.seen, f"seen{self.tests.setdefault(test, len(self.tests))}"
        for case in (".True", ".False"):
            name = f"{key}_{case[1:]}"
            self.seen = {**before, test: (name, case[1:], "Bool")}
            sides = [self.simplify(replace(x, test, Term(case))) for x in (left, right)]
            self.path.append(f"{test.brief()} = {case[1:]};")
            if case == ".True" and sides[0] != sides[1]:
                known = [self.simplify(replace(x, value, constant)) for x in sides]
                motive = re.sub(r"\bhole\b", "_", self.around_hole("Nat", *(replace(x, value, var("hole")) for x in sides)))
                proof = f"\n      %{equal} : {motive}\n      {self.prove(*known)}"
            else:
                proof = " " + self.prove(*sides)
            self.seen = before
            proof = re.sub(rf"\b{name}\b", f"Equal.sym(Bool,{same},{case[1:]}{{}},sure)", proof)
            self.path.pop()
            body += f"    case {case[1:]}{{}}:{proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), "+test: Bool",
                            f"+sure: {{{same} == test : Bool}}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(test), "{==}")

    def fetched(self, left, right, read):
        """Decide whether a read of a list succeeds apart from the element that it finds."""
        data, i = read.args
        compiled = "m" in self.params  # The compiled code reads the element with the interpreter's own function.
        element, lemma = ("Wasm_3a_byte", "Frames.fetched") if compiled else ("Countdown_3a_element", "Count.fetched")
        inside = Term("Cmp.is__lt", (Term("Nat.cmp", (i, Term("Semantics_3a_count", (data,)))),))
        value = Term(".Semantics_3a_Good", (Term(".Semantics_3a_Word", (Term(element, (data, i)),)),))
        return self.rewrite(left, right, read, Term("Semantics_3a_within", (inside, value)),
                            f"{lemma}({self.text.show(data)},{self.text.show(i)})")

    def unrolled(self, left, right, a, b):
        """The first round of a loop that only one side still has, because the other side tested its end before it."""
        waiting = [self.last(t) for t in (a, b) if is_loop(self.last(t))]
        over = [t for t in (a, b) if not any(map(is_loop, terms(t)))]
        if len(waiting) != 1 or len(over) != 1 or waiting[0].args[0].name != ".Succ":
            return None
        rounds, = waiting[0].args[0].args
        sides = (self.plan.normal(substitute(start_loops(t, set(waiting)), {FUEL.name[1:]: Term(".Succ", (FUEL,))}))
                 for t in (left, right))
        return [self.simplify(replace(t, FUEL, rounds)) for t in sides]

    def opposite(self, side):
        """A test that an earlier one of the same numbers decided."""
        for test in self.chain(side):
            other, lemma = OPPOSITES.get(test.name, (None, None))
            if other and (known := self.seen.get(Term(other, test.args))):
                fact, case, _ = known
                return (test, Term(".False" if case == "True" else ".True"),
                        f"Count.{lemma}({self.text.show(test.args[0])},{case}{{}},{fact})")
        return None

    def upto(self, side, test):
        """The compiled code checks the next index too, which an earlier test of the index decides."""
        asked = [None, *self.chain(side)][-2]
        if not asked or asked.name != "Cmp.is__le" or test.name != "Nat.cmp" or test.args[0].name != "Nat.add":
            return None
        next_, size = test.args
        order = Term("Nat.cmp", (next_.args[0], size))
        below = Term("Cmp.is__lt", (order,))
        if next_.args[1] != Term("#", (1,)):
            return None
        for known, case, lemma in ((below, "True", "upto"), (order, "LT", "upto_order")):
            if known in self.seen and self.seen[known][1] == case:
                shown = ",".join(map(self.text.show, order.args))
                return asked, Term(".True"), f"Count.{lemma}({shown},{self.seen[known][0]})"
        return None

    def signs(self, left, right, test):
        """Test a link that is the index of a read as the read does, and only once."""
        pair = super().signs(left, right, test)
        if test.name == "Signed_3a_compare32" and test.args[1] == Term("#", (0,)):
            wide = Term("Bits_3a_extend", (Term("#", (31,)), Term("#", (32,)), test.args[0]))
            at = Term("Signed_3a_compare", (wide, test.args[1]))
            show = self.text.show
            decided = any(Term(name, (at,)) in self.seen for name in ("Cmp.is__lt", "Cmp.is__ge")) or at in self.seen
            asked = [t for side in (left, right) for t in terms(side) if t.name == at.name and t.args[0] == wide]
            if wide in self.settled or wide in self.negative or decided or at in asked or pair and asked:
                return test, at, f"Equal.sym(Cmp,{show(test)},{show(at)},Link.zero({show(test.args[0])}))"
        return pair

    def nonnegative(self, side):
        """A test of the condition that a number has a clear sign bit or is at most a length."""
        test, order = [None, *self.chain(side)][-2:]
        if not test or order.name != "Signed_3a_compare":
            return None
        value, end = order.args
        length = value.name in ("Semantics_3a_rows", "Semantics_3a_count")
        if test.name == "Cmp.is__ge" and end == Term("#", (0,)) and (length or not self.around):
            return test, value
        if test.name == "Cmp.is__le" and end in self.clear and not self.around:
            return test, order.args
        return None

    def length(self, left, right, test, size):
        """Remember that the number passed the test."""
        self.text.count(left)
        self.text.count(right)
        goal = self.goal(*(replace(x, test, var("test")) for x in (left, right)), test="Bool")
        shown = self.text.show(test)
        known, kind = (self.limits, "limit") if isinstance(size, tuple) else (self.clear, "clear")
        fact = f"{kind}{len(known)}"
        use = "sure" if known is self.limits else f"Count.sign({self.text.show(size)},sure)"
        if known is self.clear and size.name == "Nat.add":
            whole, = size.args[:1]
            lemma, whole = ("longer", whole) if whole in self.clear else ("longer_two", whole.args[0])
            use = f"Count.{lemma}({self.text.show(whole)},{self.clear[whole]},sure)"
        body = "  match test:\n"
        for value in (".True", ".False"):
            if value == ".True":
                known[size] = fact
            self.path.append(f"{test.brief()} = {value[1:]};")
            self.named_as(replace(left, test, var("test")), var("test"), Term(value))
            proof = self.decided_case(*(replace(x, test, Term(value)) for x in (left, right)))
            self.path.pop()
            known.pop(size, None)
            proof = re.sub(rf"\b{fact}\b", use, proof)
            body += f"    case {value[1:]}{{}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        name = self.helper([*self.binders(values, facts), "+test: Bool", f"+sure: {{{shown} == test : Bool}}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), shown, "{==}")

    def below(self, test):
        """This loop, if it goes down and the test compares its next index with the end of its table."""
        i = self.around[0]
        lemma = self.by_index[i]
        if lemma.way in ("up", "midway") and test == Term("Nat.cmp", (var(lemma.counter), lemma.size)) and self.capped_in:
            return i
        return i if lemma.way == "down" and test == Term("Nat.cmp", (var(f"y{i}"), lemma.size)) else None

    def counts(self, sides, test):
        """Whether a test compares the index of this loop with the end of its table, or with zero on the way down."""
        lemma = self.by_index[self.around[0]]
        at, end = test.args if test.name in ("Nat.cmp", "Signed_3a_compare") else (None, None)
        if at is None or at.name[1:] not in lemma.open or lemma.size is None:
            return False
        if lemma.way in (None, "up") and (end == lemma.size or test.name != "Nat.cmp" and self.capped(end, lemma.size)):
            way = "up"
        elif end == lemma.size and lemma.way not in ("falls", "midway", "closes"):
            way = "up"
        elif lemma.way == "midway" and end == lemma.floor and test.name != "Nat.cmp":
            way = "midway"
        elif end == Term("#", (0,)) and any(t == self.exact("down", at) for side in sides for t in terms(side)):
            way = "down"
        else:
            return False
        if lemma.counter is None:
            if lemma.closing == at:
                return False
            raise Counted(lemma, at.name[1:], way, None)
        return bool(lemma.counter) and (at, way) == (var(lemma.counter), lemma.way)

    @staticmethod
    def exact(way, at):
        """The check that the next index is an i64."""
        operation = Term(".Semantics_3a_Minus" if way == "down" else ".Semantics_3a_Plus")
        return Term("Semantics_3a_safe", (operation, Term("#", (63,)), at, Term("#", (1,))))

    def counted(self, left, right, test):
        """Before the end of the table, the next index is exact and has one round less."""
        index = self.around[0]
        lemma = self.by_index[index]
        at, size = test.args[0], lemma.size
        after = Term("Nat.add", (at, Term("#", (1,))))
        # The position in the bytes of the first parameter goes up by an unbounded sum.
        plain = lemma.way == "up" and any(after in terms(side) for side in (left, right))
        if self.sign(size) is None and not (plain and test.name == "Nat.cmp"):
            self.uncounted(size)
        midway = lemma.way == "midway"
        cap = self.capped(test.args[1], size) if test.args[1] != size and not plain and not midway else None
        if not cap and lemma.way == "up" and test.name != "Nat.cmp":
            order = Term("Nat.cmp", test.args)
            shown = ",".join(map(self.text.show, test.args))
            fact = f"Falling.counted(r{index},{shown},{self.sign(size)},b{index})"
            return self.rewrite(left, right, test, order,
                                call("Equal.sym", "Cmp", self.text.show(test), self.text.show(order), fact))
        following = f"y{index}"
        self.params[following] = "Nat"
        step = "Semantics_3a_difference" if lemma.way == "down" else "Semantics_3a_sum"
        step = Term(step, (Term("#", (64,)), at, Term("#", (1,))))
        parts = {"inside": test, "exact": self.exact(lemma.way, at)}
        go, stop = (".LT", ".True"), ((".EQ", None), (".GT", None))
        never = [(".LT", ".False")]
        relation, proof = "Turn", "next"
        if lemma.way == "down":
            parts = {"positive": test, "exact": parts["exact"]}
            go, stop, never = (".GT", ".True"), ((".EQ", None), (".LT", None)), [(".GT", ".False")]
            relation, proof = "Back", "previous"
        if plain:
            step, parts, never = after, {"inside": test}, []
            go, stop, relation, proof = (".LT",), ((".EQ",), (".GT",)), "Onward", "forward"
        if cap or midway:
            proof = "next"
        self.text.count(left)
        self.text.count(right)

        def put(values):
            sides = left, right
            for term, value in zip((*parts.values(), step), (*values, var(following))):
                sides = tuple(replace(x, term, value) for x in sides)
            return sides

        goal = self.goal(*put(map(var, parts)), **{x: "Bool" if x == "exact" else "Cmp" for x in parts})
        body = f"  match {' '.join(parts)}:\n"
        for case in (go, *never, *stop):
            sides = put([Term(c) if c else var(name) for c, name in zip(case, parts)])
            if case in never:
                shown = f"Empty.absurd({self.goal(*sides)},b{index})"
            else:
                self.path.append(f"{test.brief()} = {case[0][1:]};")
                self.capped_in = bool(cap or midway) and case == go
                if case == go and lemma.way != "down":
                    self.there[test] = f"at{index}"
                shown = self.decided_case(*sides)
                self.capped_in = False
                self.path.pop()
                if self.there.pop(test, None):
                    self.memo = {key: text for key, text in self.memo.items()
                                 if not text or not re.search(rf"\bat{index}\b", text)}
                if case == go and (cap or lemma.way != "up"):
                    shown = f"\n      (b{index},+in{index}) = b{index}\n      {shown}"
            body += f"    case {' '.join(c[1:] + '{}' if c else '_' for c in case)}: {shown}\n"
        values, facts = self.scope((left, right), body)
        values = [v for v in values if v != following]
        facts = [(n, t) for n, t in facts if n not in (f"b{index}", f"in{index}")]
        show = self.text.show
        module, place = ("Capped", f"{show(at)},") if cap else ("Count", "")
        turn = f"{module}.{relation}({','.join(parts)},{place}{following},r{index},{show(size)})"
        if midway:
            turn = f"Midway.Turn(inside,exact,{show(at)},{following},r{index},{show(lemma.floor)},{show(size)})"
        kinds = [f"+{n}: {'Bool' if n == 'exact' else 'Cmp'}" for n in parts]
        again = re.search(rf"\bat{index}\b", body)
        same = [f"+at{index}: {{{show(test)} == inside : Cmp}}"] if again else []
        name = self.helper([*self.binders(values, facts), *kinds, f"+{following}: Nat", f"b{index}: {turn}", *same], goal, body)
        ends = [show(test.args[1]), self.sign(size), cap] if cap else [] if plain else [self.sign(size)]
        proof = f"{module}.{proof}({','.join([f'r{index}', show(at), show(size), *ends, f'b{index}'])})"
        if midway:
            proof = f"Midway.next({','.join([f'r{index}', show(at), show(lemma.floor), show(size), self.sign(size), f'b{index}'])})"
        return call(name, *values, *(n for n, _ in facts), *map(show, (*parts.values(), step)), proof, *["{==}"] * len(same))

    def begins(self, left, right, test):
        """Whether a test compares an index that counts up from inside its table with another end than its length."""
        lemma = self.by_index[self.around[0]]
        if test.name != "Signed_3a_compare" or lemma.counter is not None or not lemma.size:
            return False
        at, end = test.args
        if at.name[1:] in lemma.open and any(lowers(t, end.name[1:]) for side in (left, right) for t in terms(side)):
            # The loop also moves this end, so it soon becomes a variable.
            lemma.closing = at
            return False
        return (at.name[1:] in lemma.open and end not in (lemma.size, Term("#", (0,))) and not variables(end) & set(lemma.open)
                and any(t == self.exact("up", at) for side in (left, right) for t in terms(side)))

    def falls(self, left, right, test):
        """Whether a test compares an index that counts down with the end of its loop."""
        lemma = self.by_index[self.around[0]]
        if test.name != "Signed_3a_compare" or test.args[0].name[1:] not in lemma.open or not lemma.size:
            return False
        if lemma.counter is None:
            if variables(test.args[1]) & set(lemma.open) or not any(
                    lowers(t, test.args[0].name[1:]) for side in (left, right) for t in terms(side)):
                return False
            raise Counted(lemma, test.args[0].name[1:], "falls", test.args[1])
        return lemma.way == "falls" and test.args == (var(lemma.counter), lemma.floor)

    def descended(self, left, right, test):
        """Above the end of the loop, the index is not zero and has a round for each step."""
        at, floor = test.args
        index, size = self.around[0], self.by_index[self.around[0]].size
        if self.sign(size) is None or self.sign(floor) is None:
            raise Unsupported(f"the condition must include nonnegative bounds: {size.brief()} and {floor.brief()}")
        show = self.text.show
        turn = f"Falling.Turn(inside,r{index},{show(at)},{show(size)})"
        proof = (f"Falling.turn(r{index},{show(at)},{show(floor)},{show(size)},{self.sign(size)},{self.sign(floor)},"
                 f"b{index})")
        return self.tested(left, right, test, ".GT", turn, proof)

    def tested(self, left, right, test, go, turn, given):
        """Split the test of a loop. One answer goes on with the round and has a fact about its index."""
        index = self.around[0]
        self.text.count(left)
        self.text.count(right)
        goal = self.goal(*(replace(x, test, var("inside")) for x in (left, right)), inside="Cmp")
        body = "  match inside:\n"
        for inside in (".LT", ".EQ", ".GT"):
            self.passed = inside == go
            self.path.append(f"{test.brief()} = {inside[1:]};")
            proof = self.decided_case(*(replace(x, test, Term(inside)) for x in (left, right)))
            self.path.pop()
            self.passed = False
            body += f"    case {inside[1:]}{{}}: {proof}\n"
        values, facts = self.scope((left, right), body)
        facts = [(n, t) for n, t in facts if n != f"b{index}"]
        name = self.helper([*self.binders(values, facts), "+inside: Cmp", f"+b{index}: {turn}"], goal, body)
        return call(name, *values, *(n for n, _ in facts), self.text.show(test), given)

    def closes(self, sides, test):
        """Whether a test compares an index with an end, and each round moves one of them towards the other."""
        lemma = self.by_index[self.around[0]]
        if test.name != "Signed_3a_compare" or not lemma.size or not all(t.name[1:] in lemma.open for t in test.args):
            return False
        at, end = test.args
        if lemma.counter is None:
            if not (any(lowers(t, end.name[1:]) for side in sides for t in terms(side))
                    and any(t == self.exact("up", at) for side in sides for t in terms(side))):
                return False
            raise Counted(lemma, at.name[1:], "closes", end)
        return lemma.way == "closes" and test.args == (var(lemma.counter), lemma.floor)

    def narrowed(self, left, right, test):
        """Below the end, both the next index and the next end are exact and have a round for each step."""
        lemma = self.by_index[self.around[0]]
        if self.sign(lemma.size) is None:
            self.uncounted(lemma.size)
        show = self.text.show
        values = [*map(show, test.args), show(lemma.size)]
        proof = f"Closing.turn({','.join([f'r{lemma.index}', *values, self.sign(lemma.size), f'b{lemma.index}'])})"
        return self.tested(left, right, test, ".LT", f"Closing.Turn(inside,{','.join([f'r{lemma.index}', *values])})", proof)

    def between(self, test):
        """The proof of a test that holds between the index and the end of a loop that closes, or None."""
        lemma = self.by_index[self.around[0]]
        at, end = var(lemma.counter), lemma.floor
        row = Term("Nat.cmp", test.args[0].args) if test.name == "Cmp.is__lt" and test.args[0].name == "Nat.cmp" else None
        show = self.text.show
        given = f"r{lemma.index},{show(at)},{show(end)},{show(lemma.size)}"
        clear, fact = self.sign(lemma.size), f"b{lemma.index}"
        if test == self.exact("up", at):
            return f"Closing.next({given},{clear},{fact})"
        if test == self.exact("down", end):
            return f"Closing.live({given},{clear},{fact})"
        if row and row.args[1] == lemma.size:
            if row.args[0] == at:
                return f"Closing.row({given},{fact})"
            if lowers(row.args[0], lemma.floor.name[1:]):
                return f"Closing.last({given},{fact})"
        return None

    def lowered(self, side):
        """A test that always holds when a loop takes one from a variable, and the proof."""
        lemma = self.by_index[self.around[0]]
        i, show = lemma.index, self.text.show
        if lemma.way == "closes" and self.passed:
            for test in reversed(self.chain(side)):
                if proof := self.between(test):
                    return test, proof
        for test in reversed(self.chain(side)):
            if test.name == "Semantics_3a_safe":
                op, width, value, one = test.args
                if (op, width, one) != (Term(".Semantics_3a_Minus"), Term("#", (63,)), Term("#", (1,))):
                    return None
                x = value.name[1:]
                if x not in lemma.open or not lemma.size:
                    return None
                if x == lemma.counter:
                    if not self.passed:
                        return None
                    return test, f"Falling.live(r{i},{x},{show(lemma.size)},{self.sign(lemma.size)},b{i})"
                if x not in lemma.rooms:
                    if lemma.way == "guarded":
                        return None
                    # A final lookup at i - 1 need not count down i.
                    # If the condition asks this very sub-safe question,
                    # split on it before trying a decreasing invariant.
                    if side.name == "Bool.not" and side.args[0].name == "flag" and any(
                            t.name == ".Semantics_3a_Bit" and t.args == (test,) for t in terms(side)):
                        return None
                    raise Roomy(lemma, x)
                return test, f"Falling.safe(r{i},{x},d{i}{x})"
            if (test.name == "Cmp.is__lt" and test.args[0].name == "Nat.cmp" and self.passed
                    and test.args[0].args[1] == lemma.size and lowers(test.args[0].args[0], lemma.counter)):
                return test, f"Falling.inside(r{i},{lemma.counter},{show(lemma.size)},b{i})"
        return None

    def interval(self, left, right, test):
        """A signed range check on the index of a read, and the check of the read."""
        zero = Term("#", (0,))
        if test.name != "Signed_3a_compare":
            return None
        index = test.args[0]
        seen = dict.fromkeys(t for side in (left, right) for t in terms(side))
        low = Term(test.name, (index, zero))
        for high in seen:
            if high.name == test.name and high.args[0] == index and high.args[1] != zero and test in (low, high):
                inside = Term("Cmp.is__lt", (Term("Nat.cmp", high.args),))
                if (low in seen or self.known_sign(index)) and inside in seen:
                    return inside, low, high
        return None

    def known_sign(self, index):
        """The proof that the signed check of an index against zero is not less, or None."""
        if index.name == "#" and index.args[0] < 2**63:
            return "{==}"
        return self.settled.get(index)

    def apart(self, left, right, inside, low, high):
        """Whether a loop runs between the test of a sign and the read of the row."""
        if not any(is_loop(t) for side in (left, right) for t in terms(side)):
            return False
        ahead = self.difference(*(self.simplify(self.before_next_scan(t, low, Term(".GT"))) for t in (left, right)))
        return not any(t in (high, inside) for side in ahead for t in self.chain(side))

    def signed(self, left, right, test):
        """Decide the sign of an index alone, so that a loop before its read keeps what follows unevaluated."""
        self.text.count(left)
        self.text.count(right)
        index = test.args[0]
        put = lambda value: [replace(t, test, value) for t in (left, right)]
        goal = self.goal(*put(var("lo")), lo="Cmp")
        sign, minus = f"sign{len(self.settled)}", f"minus{len(self.negative)}"
        body = "  match lo:\n"
        for known, name, cases in ((self.negative, minus, (".LT",)), (self.settled, sign, (".EQ", ".GT"))):
            known[index] = name
            before = dict(self.memo)
            for case in cases:
                self.path.append(f"{test.brief()} = {case[1:]};")
                body += f"    case {case[1:]}{{}}: {self.decided_case(*put(Term(case)))}\n"
                self.path.pop()
            del known[index]
            # A proof that uses the fact ends with it.
            self.memo = {key: text for key, text in self.memo.items()
                         if key in before or not text or not re.search(rf"\b{name}\b", text)}
        values, facts = self.scope((left, right), body)
        show = self.text.show
        checks, proofs = ["+lo: Cmp"], []
        if re.search(rf"\b{sign}\b", body):
            checks.append(f"+{sign}: {{Cmp.is_lt({show(test)}) == Cmp.is_lt(lo) : Bool}}")
            proofs.append("{==}")
        if re.search(rf"\b{minus}\b", body):
            checks.append(f"+{minus}: {{{show(test)} == lo : Cmp}}")
            proofs.append("{==}")
        name = self.helper([*self.binders(values, facts), *checks], goal, body)
        return call(name, *values, *(n for n, _ in facts), show(test), *proofs)

    def tallies(self, test):
        """Whether a test asks if a variable of this loop can go up by one."""
        lemma = self.by_index[self.around[0]]
        if test.name != "Semantics_3a_safe" or lemma.size is None:
            return False
        at = test.args[2]
        x = at.name[1:]
        if test != self.exact("up", at) or x not in lemma.open or x == lemma.counter or x in lemma.others:
            return False
        if x not in lemma.tallies:
            raise Tallied(lemma, x, 0)
        return True

    def tallied(self, left, right, test):
        """The increased variable is an i64, because it can't pass the length by more than one."""
        index = self.around[0]
        lemma = self.by_index[index]
        at, size = test.args[2], lemma.size
        x = at.name[1:]
        size = most(lemma, x)
        if longer(size) not in self.clear and not lemma.tallies[x] and longer(Term(".Succ", (size,))) in self.clear:
            raise Tallied(lemma, x, 1)
        if longer(size) not in self.clear:
            self.uncounted(longer(size))
        following, fact = f"z{index}{x}", f"t{index}{x}"
        self.params[following] = "Nat"
        step = Term("Semantics_3a_sum", (Term("#", (64,)), at, Term("#", (1,))))
        self.text.count(left)
        self.text.count(right)
        put = lambda value: [replace(replace(t, test, value), step, var(following)) for t in (left, right)]
        goal = self.goal(*put(var("exact")), exact="Bool")
        body = (f"  match exact:\n    case True{{}}: {self.decided_case(*put(Term('.True')))}\n"
                f"    case False{{}}: Empty.absurd({self.goal(*put(Term('.False')))},{fact})\n")
        values, facts = self.scope((left, right), body)
        values = [v for v in values if v != following]
        facts = [(n, t) for n, t in facts if n != fact]
        show = self.text.show
        name = self.helper([*self.binders(values, facts), "+exact: Bool", f"+{following}: Nat",
                            f"{fact}: Count.Tally(exact,{following},r{index},{show(size)})"], goal, body)
        proof = f"Count.tally(r{index},{x},{show(size)},{self.clear[longer(size)]},{fact})"
        return call(name, *values, *(n for n, _ in facts), show(test), show(step), proof)

    def entry_bounds(self, sides, tests, entries):
        """A bounds check selects which instance of the same loop runs.

        If every possible case goes straight to a loop lemma with the
        same budget, prove the dispatch for *any* budget. Otherwise the
        kernel executes a round on each side before comparing the two
        spellings of its environment, many times in one conversion.
        """
        calls = {proof for _, proof in entries if proof is not None}
        if not calls or not calls <= self.entry_calls.keys():
            return None
        limits = {self.entry_calls[proof][1] for proof in calls}
        if len(limits) != 1 or (rounds := limits.pop()).name != ".Succ":
            return None
        def budget(t):
            # Leave uses of the same expression as ordinary data alone.
            if t.name in ("Goose_3a_descend", "Wasm_3a_rounds__left") and t.args[0] == rounds:
                return Term(t.name, (var("rounds"), *t.args[1:]))
            return t

        opened = lambda t: rebuilt(t, budget)
        goal = self.goal(*map(opened, sides), rounds="Nat", inside="Bool", lo="Cmp", hi="Cmp")
        params = [*self.binders(self.params, []), "+rounds: Nat"]
        bounds = ["+inside: Bool", "+lo: Cmp", "+hi: Cmp"]
        stated = self.helper([*params, *bounds], "Data", f"  {goal}\n")
        args = [*self.params, "rounds"]
        show = self.text.show
        body = "  match inside lo hi:\n"
        for case, proof in entries:
            values = [c[1:] + "{}" for c in case]
            arm = call(stated, *args, *values)
            if proof is None:
                result = f"Empty.absurd({arm},valid)"
            else:
                lemma, _, given = self.entry_calls[proof]
                applied = call(lemma, "rounds", *(show(opened(t)) for t in given))
                name = self.helper(params, arm, f"  {applied}\n")
                result = call(name, *args)
            body += f"    case {' '.join(values)}: {result}\n"
        statement = call(stated, *args, "inside", "lo", "hi")
        law = self.helper([*params, *bounds, "valid: H.Covered(inside,lo,hi)"], statement, body)
        return call(law, *self.params, show(rounds), *map(show, tests), call("H.covered", *map(show, tests[2].args)))

    def bounded(self, left, right, *tests):
        """A read in the signed range succeeds, so not all cases are left."""
        self.text.count(left)
        self.text.count(right)
        names = "inside", "lo", "hi"
        index, size = tests[2].args
        # An earlier read at the same index can have settled the sign.
        known = self.known_sign(index)
        # An unsigned check of the same index can stand beside the read.
        order = Term("Nat.cmp", tests[2].args)
        # The fallback image rank can need the unsigned bound again after the first read.
        repeated = self.plan.forwarded and self.prefix.startswith("runs")
        ordered = ("Semantics_3a_image" in self.book.opaque or repeated
                   or any(order in terms(self.before_next_scan(side, tests[0], var("inside")))
                          for side in (left, right)))
        if ordered:
            tests = order, *tests[1:]
        sign, minus = f"sign{len(self.settled)}", f"minus{len(self.negative)}"
        # A later read of the same row can ask for the order again.
        row = f"row{len(self.there) + len(self.outside)}" if ordered and order not in self.there and order not in self.outside else None
        # The next comparison fetches this token again. Retain the
        # signed upper bound as well as the unsigned table check.
        upper = f"upper{len(self.outside)}" if repeated and tests[2] not in self.outside else None

        def put(values):
            sides = left, right
            for test, value in zip(tests, values):
                sides = tuple(self.before_next_scan(x, test, value) for x in sides)
            return sides

        goal = self.goal(*put(map(var, names)), inside="Cmp" if ordered else "Bool", lo="Cmp", hi="Cmp")
        dispatched = (self.text.share_bound and not self.around and not known and not ordered
                      and any(t.name == LOOPED for t in terms(left)))
        entries = [] if dispatched else None
        body = "  match inside lo hi:\n"
        shown = ("inside the rows", "lower bound", "upper bound")
        if known:
            body = "  match inside hi:\n"
        settled = {}
        for case in product((".LT", ".EQ", ".GT") if ordered else (".True", ".False"), *([(".LT", ".EQ", ".GT")] * 2)):
            if known and case[1] != ".GT":
                continue
            sides = put(map(Term, case))
            pattern = " ".join(c[1:] + "{}" for c in (case[::2] if known else case))
            if case[0] not in (".True", ".LT") and case[1] != ".LT" and case[2] == ".LT":
                proof = f"Empty.absurd({self.goal(*sides)},valid)"
                if entries is not None:
                    entries.append((case, None))
            else:
                self.path.append(f"{tests[2].brief()}: {pattern};")
                if not known and case[1] != ".LT":
                    # The same goal is left for zero and for a positive index.
                    self.settled[index] = sign
                    self.memo.update(settled)
                elif not known:
                    self.negative[index] = minus
                if row and case[0] == ".LT":
                    self.there[order] = row
                elif row:
                    self.outside[order] = row, case[0]
                if upper:
                    self.outside[tests[2]] = upper, case[2]
                proof = self.decided_case(*sides)
                if upper:
                    self.outside.pop(tests[2])
                    self.memo = {key: text for key, text in self.memo.items() if not text or not re.search(rf"\b{upper}\b", text)}
                if entries is not None:
                    entries.append((case, proof))
                if row and (self.there.pop(order, None) or self.outside.pop(order, None)):
                    self.memo = {key: text for key, text in self.memo.items() if not text or not re.search(rf"\b{row}\b", text)}
                if not known and self.negative.pop(index, None):
                    self.memo = {key: text for key, text in self.memo.items()
                                 if not text or not re.search(rf"\b{minus}\b", text)}
                if not known and self.settled.pop(index, None):
                    settled = {key: text for key, text in self.memo.items() if text and re.search(rf"\b{sign}\b", text)}
                    self.memo = {key: text for key, text in self.memo.items() if key not in settled}
                self.path.pop()
            body += f"    case {pattern}: {proof}\n"
        if entries and (proof := self.entry_bounds(put(map(var, names)), tests, entries)):
            return proof
        values, facts = self.scope((left, right), body)
        show = self.text.show
        first, inside = ("+inside: Cmp", "Cmp.is_lt(inside)") if ordered else ("+inside: Bool", "inside")
        given = [*values, *(n for n, _ in facts)]
        again = [f"+{row}: {{{show(order)} == inside : Cmp}}"] if row and re.search(rf"\b{row}\b", body) else []
        if upper and re.search(rf"\b{upper}\b", body):
            again.append(f"+{upper}: {{{show(tests[2])} == hi : Cmp}}")
        if known:
            name = self.helper([*self.binders(values, facts), first, "+hi: Cmp",
                                f"valid: H.Covered({inside},GT{{}},hi)", *again], goal, body)
            return call(name, *given, show(tests[0]), show(tests[2]),
                        f"covered_sign({show(index)},{show(size)},{known})", *["{==}"] * len(again))
        checks = [first, "+lo: Cmp", "+hi: Cmp", f"valid: H.Covered({inside},lo,hi)"]
        proofs = [f"H.covered({show(index)},{show(size)})"]
        if re.search(rf"\b{sign}\b", body):
            checks.append(f"+{sign}: {{Cmp.is_lt({show(tests[1])}) == Cmp.is_lt(lo) : Bool}}")
            proofs.append("{==}")
        if re.search(rf"\b{minus}\b", body):
            checks.append(f"+{minus}: {{{show(tests[1])} == lo : Cmp}}")
            proofs.append("{==}")
        name = self.helper([*self.binders(values, facts), *checks, *again], goal, body)
        return call(name, *given, *map(show, tests), *proofs, *["{==}"] * len(again))

    def arrive(self, left, right, loops):
        """Use the statement about the loop that both sides run next."""
        # For a forwarded text comparison the loop budget includes one
        # final test. Specialize its view only after the length test has
        # supplied a proof, without fixing any other view to this size.
        if (self.plan.forwarded and self.prefix.startswith("runs") and len(loops) == 2
                and (size := self.plan.forwarded_length(loops[0].args[0])) is not None):
            current = next((t for t in terms(right) if t.name == "Goose_3a_execute" and t.args[0] == loops[1]), None)
            for view in terms(current.args[1]) if current else ():
                if view.name == ".Semantics_3a_View" and view.args[1].name == "Nat.sub":
                    width = view.args[1]
                    test = Term("Cmp.is__eq", (Term("Nat.cmp", (width, size)),))
                    known = self.seen.get(test)
                    if known and known[1] == "True" and self.before_next_scan(right, width, size) != right:
                        a, b = map(self.text.show, (width, size))
                        fact = f"Count.equal({a},{b},Equal.sym(Bool,True{{}},Nat.is_eq({a},{b}),{known[0]}))"
                        return self.rewrite(left, right, width, size, fact)
        for side in (left, right):
            for t in terms(side):
                # An arm can leave an empty block behind the next round. All
                # arrivals must have the same form.
                if t.name.startswith(RUN) and t.args[0] == Term(".Wasm_3a_End") and self.last(t) in loops:
                    ended = ("Frames.ended" if not self.text.stepped else
                             "Frames.seen_ended" if t.name in self.text.seeing else "Frames.held_ended")
                    fact = call(ended, *map(self.text.show, (t.args[1], t.args[2], t.args[5])))
                    return self.rewrite(left, right, t, t.args[1], fact)
        if grown := self.pushed_limit([t.args[0] for t in loops]):
            return self.rewrite(left, right, *grown)
        rounds = loops[0].args[0]
        loops = [t for t in loops if t.args[0] == rounds]
        # A model loop and a path have arguments that change from round to round.
        key = tuple(map(loop_site, loops))
        if (index := self.repeated_probe(right)) and any(t in loops for t in terms(index)):
            # The second execution starts from the original cursor with a
            # full budget, even in a statement about one remaining round.
            condition, yes, no = right.args
            sides = (numbered(start_loops(left, set(loops))),
                     numbered(Term(right.name, (start_loops(condition, set(loops)), yes, no))))
        else:
            sides = tuple(numbered(start_loops(t, set(loops), self.plan.joined_scan)) for t in (left, right))
        if rounds.name == ".Succ" and any(t.name == ".Semantics_3a_Limit" for loop in loops for t in terms(loop)):
            # A search that starts from -1 ends in its first round.
            ended = [self.plan.normal(substitute(t, {FUEL.name[1:]: Term(".Succ", (FUEL,))})) for t in sides]
            if not any(FUEL in terms(t) for t in ended):
                proof = self.prove(*map(self.simplify, ended))
                return proof if self.text.closing is None else self.put_in(left, right, proof)
        if rounds.name == ".Succ" and self.settled and any(t in self.settled for loop in loops for t in terms(loop)):
            # A search for a number below zero that starts from an index does too.
            begun = [self.plan.normal(substitute(t, {FUEL.name[1:]: Term(".Succ", (FUEL,))})) for t in sides]
            ended = begun
            for index in self.settled:
                below = Term("Cmp.is__lt", (Term("Signed_3a_compare", (index, Term("#", (0,)))),))
                ended = [replace(t, below, Term(".False")) for t in ended]
            if ended != begun and not any(FUEL in terms(self.simplify(t)) for t in ended):
                return self.prove(*(self.simplify(replace(t, FUEL, rounds.args[0])) for t in begun))
        if rounds.name == ".Succ" and self.around and Term(".Semantics_3a_Fault") in (left, right):
            # A fault behind the loop came first in the other program. Its tests also end this loop.
            begun = [self.plan.normal(substitute(t, {FUEL.name[1:]: Term(".Succ", (FUEL,))})) for t in sides]
            ended = begun
            for test in {t for side in begun for t in terms(side) if t.name in OPPOSITES}:
                if known := self.seen.get(Term(OPPOSITES[test.name][0], test.args)):
                    ended = [replace(t, test, Term(".False" if known[1] == "True" else ".True")) for t in ended]
            if ended != begun and not any(FUEL in terms(self.simplify(t)) for t in ended):
                return self.prove(*(self.simplify(replace(t, FUEL, rounds.args[0])) for t in begun))
        if rounds.name == ".Succ" and not self.around and any(x.signed and x.size == rounds.args[0] and not self.sign(x.size) for x in self.by_index.values()):
            # The first round decides whether the length is an i64 above zero. If not, the loop ends there.
            begun = [self.plan.normal(substitute(t, {FUEL.name[1:]: Term(".Succ", (FUEL,))})) for t in sides]
            ended = [self.simplify(substitute(t, {FUEL.name[1:]: rounds.args[0]})) for t in begun]
            proof = self.prove(*ended)
            return self.by_side((left, right), ended, proof) if self.plan.hidden else proof
        # A fixed slice length folds its successor into one numeral. Keep
        # the predecessor visible to the induction on the remaining rounds.
        if self.plan.literal_scan and rounds.name == "#" and rounds.args[0] > 0:
            rounds = Term(".Succ", (Term("#", (rounds.args[0] - 1,)),))
        # The rounds that are left in a statement's own proof belong to that statement.
        own = next((k[-1] for k, x in self.lemmas.items() if k[:-1] == key and rounds == var(f"r{x.index}")), 0)
        for form in count(own):
            lemma = self.lemmas.get((*key, form))
            args = lemma and lemma.instance(sides)
            if args is not None or not lemma or self.covers(lemma, sides, rounds.name == ".Succ"):
                key = *key, form
                break
        if args is None:
            raise Widen(key, sides, self.params, rounds.args[0] if rounds.name == ".Succ" else None)
        self.used[key] = lemma
        # A name that is bound later can hold the loop itself.
        args = tuple(substitute(a, {FUEL.name[1:]: rounds}) for a in args)
        given = dict(zip(lemma.params, args))
        for a in args:
            self.text.count(a)
        again = rounds == var(f"r{lemma.index}") and lemma.index in self.around
        facts = [*self.relation(lemma, rounds, given, again), *outer_facts(self.by_index, lemma)]
        if again:
            shown = [*(self.text.show(given[x]) for x in lemma.open), *facts]
            return self.moved(lemma, rounds, args, (left, right), call(f"h{lemma.index}", *shown) if shown else f"h{lemma.index}")
        if not self.path and rounds == Term(".Succ", (lemma.size,)):
            self.direct = lemma, args, right
        clear = [self.sign(size) for size in sizes(self.by_index)]
        if None in clear:
            self.uncounted(sizes(self.by_index)[clear.index(None)])
        self.arriving = rounds
        budget = "rounds" if key == self.text.entry_loops and rounds == self.text.entry_rounds else self.text.show(rounds)
        proof = call(lemma.name, budget, *map(self.text.show, args), *clear, *self.given.values(), *facts)
        if self.text.share_bound and not self.around and not (clear or facts or self.given):
            self.entry_calls[proof] = lemma.name, rounds, args
        return self.moved(lemma, rounds, args, (left, right), proof)

    def moved(self, lemma, rounds, args, sides, proof):
        """The statement about a loop, for values that are written as in the goal.

        The kernel runs both sides of a goal that spells the same values in another
        way, and then one of them holds the other's values many times.
        """
        places = self.plan.narrow and lemma.values()
        if not places or (loop_values(*sides) or {}).keys() != places.keys() or sides[0].args[0] != rounds:
            return proof
        return moved(lemma, self.text.show, rounds, dict(zip(lemma.params, args)), sides, proof)

    def arrived(self, left, right, proof):
        """Put the loops of the source tree in for their variables, where the statement about a loop is used."""
        if self.text.closing is None or not re.match(r"\w+_loop\d+(?:_moved)?\(", proof):
            return proof
        first = self.text.show(self.arriving) if self.plan.narrow and self.arriving.name == ".Succ" else None
        if first and self.repeated_probe(right):
            # Only the first loop has a variable number of rounds.
            first = None
        return self.put_in(left, right, proof, first)

    def put_in(self, left, right, proof, first=None):
        """The step of a proof about two programs whose loops have names."""
        found = dict.fromkeys(filter(None, map(loop_body, (t for side in (left, right) for t in terms(side)))))
        # A named outer loop already contains its expanded inner bodies.
        # Substitute only the names that actually appear in the goal.
        if self.plan.literal_scan:
            goal = self.goal(left, right)
            found = {part: None for part in found if re.search(rf"\bloop{loop_number(self.text.closing, part)}\b", goal)}
        if first:
            # The kernel runs a round of two programs that differ in the name of a part, but not for a variable number of rounds.
            # Only the pending descent has a variable budget. A loop
            # already expanded in its body keeps the original bound,
            # even if it happens to be the same successor expression.
            def varying(t):
                if t.name == ".Goose_3a_Expanded":
                    return t
                # The next copy of the machine scan has not started yet.
                if self.plan.forwarded and t.name == ".Wasm_3a_Loop":
                    return t
                if t == self.arriving:
                    return var("rounds")
            left, right = (rebuilt(side, stop=varying) for side in (left, right))
            proof = proof.replace(first, "rounds")
        body, put = "", {}
        for part in found:
            # A previous substitution has already supplied the whole
            # outer body, including copies of this inner loop. Substitute
            # only the occurrences still named in the current goal.
            def close(t):
                if body := loop_body(t):
                    if body in put or body == part:
                        value = var(put[body]) if body in put else var("hole")
                        return Term(t.name, (*t.args[:2], value))
                    return t
            sides = [rebuilt(side, stop=close) for side in (left, right)]
            motive = re.sub(r"\bhole\b", "_", self.around_hole("G.Expr", *sides))
            for other, name in put.items():
                motive = re.sub(rf"\b{name}\b", lambda _: self.whole(other), motive)
            body += f"  %begun{loop_number(self.text.closing, part)} : {motive}\n"
            put[part] = f"put{len(put)}"
        values, facts = self.scope((left, right), body + proof)
        name = self.helper([*(["+rounds: Nat"] if first else []), *self.binders(values, facts)], self.goal(left, right), f"{body}  {proof}\n")
        return call(name, *([first] if first else []), *values, *(n for n, _ in facts))

    @staticmethod
    def whole(term):
        return Rounds({}, "", "").show(term)

    def pushed_limit(self, limits):
        """The compiled loop counts from the rows at the start, the source loop from those after a push."""
        for whole in limits:
            limit = whole
            while limit.name == ".Succ":
                limit, = limit.args
            if limit.name == "Semantics_3a_rows" and (table := limit.args[0]).name == "Semantics_3a_extend__cells":
                before = Term(".Succ", (Term(limit.name, table.args[:1]),))
                if any(t != whole and replace(t, before, limit) == whole for t in limits):
                    return before, limit, call("Unfold.longer", *map(self.text.show, table.args))
        return None

    def alone(self, left, right, ends):
        """The value of a loop of the source tree, if the proof can compare it without the rest of the function."""
        fault = Term(".Semantics_3a_Fault")
        if (self.plan.alone and self.kind == "S.Value" and len(ends) == 1 and ends[0].name.startswith("Model_3a_loop")
                and fault in ends[0].args and variables(ends[0]) <= set(self.params)):
            return fault if (left, right) != (ends[0], fault) else None
        if not (self.plan.alone and self.kind == "S.Value" and len(ends) == 2 and ends[0].name.startswith("Model_3a_loop")
                and ends[1].name == "Goose_3a_descend" and ends[0].args[0] == ends[1].args[0]):
            return None
        for value in terms(right):
            if value.name == "Goose_3a_execute" and value.args[0] == ends[1]:
                free = variables(ends[0]) | variables(value)
                return value if (left, right) != (ends[0], value) and free <= set(self.params) else None
        return None

    def under(self, atoms):
        """The same search for programs that also use these values."""
        self.params = {**{p: t for p, t in self.params.items() if t != "S.Atom"}, **dict.fromkeys(atoms, "S.Atom")}
        return self

    def behind(self, left, right):
        """The first smallest values on which two programs differ."""
        alike = set()

        def visit(a, b, ty):
            if a == b or (a, b, ty) in alike:
                return None
            inner = None
            if a.name == b.name and len(a.args) == len(b.args) and a.name != "#" and not a.name.startswith("$"):
                inner = next((x for x in map(visit, a.args, b.args, self.plan.types.arguments(a, ty)) if x), None)
            if inner or ty != "S.Value" or not variables(a) | variables(b) <= set(self.params):
                if not inner:
                    alike.add((a, b, ty))
                return inner
            return a, b

        found = visit(left, right, None)
        return found if self.kind == "S.Value" else None

    def only(self, left, right):
        """The smallest parts that two programs differ in, if both ask the same next question there.

        What follows them is the same on both sides and often repeats them.
        """
        found = {}

        def visit(a, b, ty):
            if a == b or (a, b, ty) in found:
                return
            found[a, b, ty] = None
            if a.name == b.name and len(a.args) == len(b.args) and a.name != "#" and not a.name.startswith("$"):
                for x in zip(a.args, b.args, self.plan.types.arguments(a, ty)):
                    visit(*x)
            # The smaller parts come first.
            found[a, b, ty] = found.pop((a, b, ty))

        visit(left, right, None)
        ends = self.last(left), self.last(right)
        for a, b, ty in found:
            if (ty == "S.Value" and (self.last(a), self.last(b)) == ends and variables(a) | variables(b) <= set(self.params)
                    and replace(left, a, b) == right):
                return a, b
        return None

    @staticmethod
    def paired_loop(model, tree, *, direct=False):
        """A model loop and its source with an optional prefix of strict reads."""
        if not (model.name.startswith("Model_3a_loop") and model.args[0].name == ".Succ"
                and (tree.name == "Semantics_3a_seq" or direct and tree.name == "Goose_3a_execute")):
            return None
        while tree.name == "Semantics_3a_seq":
            tree = tree.args[1]
        if tree.name == "Goose_3a_execute":
            loop = tree.args[0]
            if loop.name == "Goose_3a_descend" and loop.args[0] == model.args[0]:
                return loop
        return None

    @staticmethod
    def any_rounds(loop):
        """Vary the loop budget alone. The count can also be an input."""
        return Term(loop.name, (var("turns"), *loop.args[1:]))

    def pieces(self, left, right):
        """Compare two programs loop by loop.

        The value of each loop is a variable in what follows it. Gives a name for
        each value with both programs of it and the proof that they agree, and what
        the two programs do with these values.
        """
        found = []
        while left != right:
            # The last loop of a writer can be all that is left, because the function ends in it.
            if not (parts := self.behind(left, right)) or parts == (left, right) and not (found and is_loop(left)):
                raise Apart("two programs that differ outside of their loops")
            x, y = parts
            name = f"u{len(found)}"
            # A strict prefix or nested byte comparison can repeat the
            # loop during conversion of two spellings of its environment.
            # Prove their agreement for an arbitrary number of rounds.
            direct = self.plan.comparison_width and y.name == "Goose_3a_execute"
            loop = self.paired_loop(x, y, direct=direct) if self.text.share_bound or direct else None
            model, tree = x, y
            previous = self.params
            if loop:
                self.params = {**previous, "turns": "Nat"}
                model, tree = self.any_rounds(x), replace(y, loop, self.any_rounds(loop))
            try:
                proof = self.prove(self.simplify(model), self.simplify(tree))
            finally:
                self.params = previous
            found.append((name, model, y, proof, loop))
            self.params[name] = "S.Value"
            left, right = replace(left, x, var(name)), replace(right, y, var(name))
        for name, *_ in found:
            del self.params[name]
        return found, left

    def covers(self, lemma, sides, begins):
        """Whether one statement can hold for both, or what follows the loop differs."""
        merged, kinds, _, pairs = generalise(self.plan.types, lemma, sides, count(10**6), nested=self.plan.joined_scan)
        # What a known function left has one form, whatever it was given.
        left = {x.name[1:] for (a, b), x in pairs.items() if not a.name.startswith(".") and not b.name.startswith(".")}
        kinds = {x: ty for x, ty in kinds.items() if ty != "S.Atom" or x not in left}
        # A failed local update and a failed scan step can reach the same
        # model loop. Keep the failed argument in the induction statement.
        # Generalising both to arbitrary values would forget the fault.
        fault = Term(".Semantics_3a_Fault")
        if self.plan.filling and fault in sides and any(fault in pair for pair in pairs):
            return False
        follows = set().union(*(variables(ahead(t)) for t in merged))
        if begins:
            # Two branches reach the loop with other locals, which the code after it can read.
            for (a, b), x in pairs.items():
                # A canonical key can be an i32 load or the constant
                # zero. An arbitrary slot loses the type of the key.
                if (self.plan.shared_condition and kinds.get(x.name[1:]) == "W.Slot"
                        and {a.name, b.name} == {".Wasm_3a_Flag", ".Wasm_3a_Full32"}):
                    return False
                if kinds.get(x.name[1:]) == "W.Locals" and x.name[1:] in follows:
                    return False
        # A number that is -1 at first and an index later has two forms.
        # During the scan after a fill a record may instead be an arbitrary
        # successful update, quantified over by Unfold.following.
        return not any((ty == "S.Atom" and not self.plan.filling) or (ty == "S.Value" and x in follows)
                       for x, ty in kinds.items())

    def uncounted(self, size):
        """Without a condition on a length, only a test in the condition can show that an index is an i64."""
        for lemma in self.by_index.values():
            if size in (lemma.size, lemma.floor) and lemma.way == "midway":
                raise Counted(lemma, False, None, None)
            if size in (lemma.size, lemma.floor) and (lemma.way in ("falls", "closes") or lemma.rooms):
                raise Unsupported(f"the condition must include a nonnegative bound: {size.brief()[:200]}")
            if lemma.counter and lemma.size == size:
                raise Counted(lemma, False, None, None)
            for x in lemma.tallies:
                if longer(most(lemma, x)) == size:
                    above = longer(Term(".Succ", (lemma.size,))) in self.clear
                    raise Tallied(lemma, x, 1 if above and not lemma.tallies[x] else None)

    def relation(self, lemma, rounds, given, again):
        """The facts about the remaining rounds and the variables that count them."""
        return [*self.reached(lemma, rounds, given, again),
                *(self.counted_up(lemma, rounds, given[x], x, again) for x in lemma.tallies),
                *(self.room(lemma, rounds, given[x], x, again) for x in lemma.rooms),
                *(self.same_length(given[x], substitute(t, {p: v for p, v in given.items() if p not in lemma.open}))
                  for x, t in lemma.kept.items()),
                *(self.span(lemma, i, tuple(substitute(t, given) for t in span), again) for i, span in enumerate(lemma.spans))]

    def span(self, lemma, number, span, again):
        """The fact that a part ends inside its text, from the checks that made it."""
        if again and span == lemma.spans[number]:
            return f"p{lemma.index}part{number}"
        if proof := self.ending(*span):
            return proof
        raise Unsupported(f"no check that a part of a text ends inside it: {span[0].brief()[:200]}")

    def decided(self):
        """The tests that hold on this path, with the names of the facts."""
        return {test: name for test, (name, case, _) in self.seen.items() if case == "True"}

    def ending(self, start, size, total):
        show, decided = self.text.show, self.decided()
        for test in decided:
            if test.name != "Cmp.is__le" or test.args[0].name != "Nat.cmp" or test.args[0].args[0] != start:
                continue
            end = test.args[0].args[1]
            within = decided.get(at_most(end, total))
            same = within and self.equal_length(Term("Nat.sub", (end, start)), size)
            if same:
                return call("Part.part", show(start), show(end), show(size), show(total), same, decided[test], within)
        return None

    def equal_length(self, rest, size):
        """The proof that a checked length equals that of a part."""
        show, decided = self.text.show, self.decided()
        if rest == size:
            return "{==}"
        for a, b in ((rest, size), (size, rest)):
            if fact := decided.get(Term("Cmp.is__eq", (Term("Nat.cmp", (a, b)),))):
                same = call("Count.equal", show(a), show(b),
                            f"Equal.sym(Bool,True{{}},Nat.is_eq({show(a)},{show(b)}),{fact})")
                return same if a == rest else call("Equal.sym", "Nat", show(rest), show(size), same)
        return None

    def parted(self, term):
        """What compiled code computes for a checked slice, in the form that the source has."""
        show, decided = self.text.show, self.decided()
        # The other check of the same slice can come first.
        if term.name == "Wasm_3a_greater" and any(test.name == "Cmp.is__le" and {*test.args[0].args} & {*term.args} for test in self.seen):
            return Term("Bool.not", (at_most(*term.args),)), call("PartCode.greater", *map(show, term.args))
        if term.name == "Semantics_3a_difference" and term.args[0] == Term("#", (64,)):
            end, start = term.args[1:]
            if fact := decided.get(at_most(start, end)):
                return Term("Nat.sub", (end, start)), call("PartCode.minus", show(end), show(start), fact)
        if term.name == "Nat.sub":
            for test in decided:
                sides = test.args[0].args if test.name == "Cmp.is__eq" and test.args[0].name == "Nat.cmp" else ()
                size = next((x for x in sides if x.name == "Semantics_3a_count"), None)
                if size and term in sides:
                    return size, self.equal_length(term, size)
        if term.name == "Cmp.is__le" and term.args[0].name == "Nat.cmp" and term.args[0].args[0].name == "Nat.add":
            (start, size), total = term.args[0].args[0].args, term.args[0].args[1]
            if fact := self.ending(start, size, total):
                return Term(".True"), call("Equal.sym", "Bool", show(term), "True{}", fact)
        return None

    def inside_part(self, test):
        """The fact that a position before the end of a part is before the end of its text."""
        if not self.around or test.name != "Nat.cmp" or test.args[0].name != "Nat.add":
            return None
        lemma = self.by_index[self.around[0]]
        (start, at), total = test.args[0].args, test.args[1]
        order = Term("Nat.cmp", (at, lemma.size))
        before = self.there.get(order)
        if not before and self.seen.get(order, (None, None))[1] == "LT":
            before = f"Equal.sym(Cmp,LT{{}},{self.text.show(order)},{self.seen[order][0]})"
        if not before or at.name[1:] not in lemma.open or at.name[1:] in variables(start):
            return None
        span = start, lemma.size, total
        if span not in lemma.spans:
            raise Spanned(lemma, span)
        show = self.text.show
        fact = call("Part.inside", *map(show, (start, at, lemma.size, total)), before, f"p{lemma.index}part{lemma.spans.index(span)}")
        return call("Equal.sym", "Cmp", show(test), "LT{}", fact)

    def counted_up(self, lemma, rounds, at, x, again):
        """The fact that a variable has not counted more than the finished rounds."""
        fact, size = f"t{lemma.index}{x}", self.text.show(most(lemma, x))
        zero, one = Term("#", (0,)), Term("#", (1,))
        if again and lemma.index == self.around[0]:
            if at == var(f"z{lemma.index}{x}"):
                return fact
            if at == var(x):
                return f"Count.idle(r{lemma.index},{x},{size},{fact})"
            if at in (zero, one):
                return f"Count.{'one' if at == one else 'zero'}(r{lemma.index},{x},{size},{fact})"
        if rounds == Term(".Succ", (lemma.size,)):
            if at == (one if lemma.tallies[x] else zero):
                return f"Count.none({size})"
            if at == one:
                raise Tallied(lemma, x, 1)
            if at == zero:
                return f"Count.lower({size},1n+{size},Count.reflexive({size}))"
        raise Tallied(lemma, x, None)

    def room(self, lemma, rounds, at, x, again):
        """The fact that a variable stays an i64 if each round that is left takes one from it."""
        i, show = lemma.index, self.text.show
        if again and at == var(x):
            return f"Falling.keep(r{i},{x},d{i}{x})"
        if again and lowers(at, x):
            return f"Falling.step(r{i},{x},d{i}{x})"
        if rounds == Term(".Succ", (lemma.size,)) and self.sign(at):
            if not self.sign(lemma.size):
                self.uncounted(lemma.size)
            return call("Falling.begin", show(lemma.size), show(at), self.sign(lemma.size), self.sign(at))
        raise Unsupported(f"a loop counts down a number that can start below zero: {at.brief()[:200]}")

    def reached(self, lemma, rounds, given, again):
        if not lemma.counter:
            return []
        i, show = lemma.index, self.text.show
        at, start = given[lemma.counter], rounds == Term(".Succ", (lemma.size,))
        if lemma.way == "midway" and not again:
            # The signed length can also be the upper bound.
            if start and lemma.floor == lemma.size and self.sign(at) and self.sign(lemma.size):
                return [call("Midway.start", show(lemma.size), show(at), show(lemma.floor), self.sign(at),
                             call("Midway.same", show(lemma.size), self.sign(lemma.size)))]
            if start and self.sign(at) and self.limit(lemma.floor, lemma.size):
                return [call("Midway.start", show(lemma.size), show(at), show(lemma.floor), self.sign(at),
                             self.limit(lemma.floor, lemma.size))]
            # Many proofs do not need to know where the index is.
            raise Counted(lemma, False, None, None)
        if lemma.way == "falls":
            if again and self.passed and lowers(at, lemma.counter):
                return [f"Falling.again(r{i},{lemma.counter},{show(lemma.size)},b{i})"]
            if start and self.limit(at, lemma.size) and self.sign(at):
                return [call("Falling.start", show(lemma.size), show(at), self.sign(lemma.size), self.sign(at),
                             self.limit(at, lemma.size))]
            if start and not again:
                # A reverse scan can start at count - 1, including -1.
                # Retry without a relation to the remaining rounds. The
                # entry condition must justify every decrement instead.
                raise Counted(lemma, False, "guarded", None)
            raise Unsupported(f"no relation between the index and the rounds of a loop: {at.brief()[:200]}")
        if again and at == var(f"y{i}"):
            return [f"b{i}"]
        if lemma.way == "closes":
            end = given[lemma.floor.name[1:]]
            values = [*map(show, (var(lemma.counter), lemma.floor, lemma.size))]
            if again and self.passed and end == lemma.floor and at == Term("Semantics_3a_sum", (Term("#", (64,)), var(lemma.counter), Term("#", (1,)))):
                return [call("Closing.up", f"r{i}", *values, self.sign(lemma.size), f"b{i}")]
            if again and self.passed and at == var(lemma.counter) and lowers(end, lemma.floor.name[1:]):
                return [call("Closing.down", f"r{i}", *values, f"b{i}")]
            if start and at == Term("#", (0,)) and self.sign(end) and (limit := self.limit(end, lemma.size)):
                return [call("Closing.start", show(lemma.size), show(end), self.sign(lemma.size), self.sign(end), limit)]
            problem = Later if start and at == Term("#", (0,)) and not self.given else Unsupported
            raise problem(f"no relation between the index and the end of a loop: {at.brief()[:200]}, {end.brief()[:200]}")
        if start and at == (lemma.size if lemma.way == "down" else Term("#", (0,))):
            return [f"Count.{'last' if lemma.way == 'down' else 'start'}({show(lemma.size)})"]
        # A nonzero starting cursor leaves at least as many rounds as remaining bytes.
        if start and not again and lemma.way == "up" and self.sign(at) and self.sign(lemma.size):
            raise Counted(lemma, lemma.counter, "midway", lemma.size)
        if lemma.way == "down" and not again:
            # It starts below the end of the table.
            raise Counted(lemma, lemma.counter, "falls", Term("#", (0,)))
        # The variable indexes the table, but does not count its rows.
        raise Counted(lemma, False, None, None)

    def scope(self, data, body):
        free = set().union(*map(variables, data))
        show = self.text.show
        facts = {f"+{n}": f"{{Z.high(63n,{show(size)}) == False{{}} : Bool}}" for size, n in self.clear.items()}
        for (value, size), n in self.limits.items():
            facts[f"+{n}"] = f"{{Cmp.is_le(Z.compare({show(value)},{show(size)})) == True{{}} : Bool}}"
        facts.update(granted(self.given))
        order = lambda index: show(Term("Signed_3a_compare", (index, Term("#", (0,)))))
        facts.update({f"+{n}": f"{{Cmp.is_lt({order(index)}) == False{{}} : Bool}}" for index, n in self.settled.items()})
        facts.update({f"+{n}": f"{{{order(index)} == LT{{}} : Cmp}}" for index, n in self.negative.items()})
        for i in self.around:
            lemma = self.by_index[i]
            if lemma.way in ("falls", "closes") or lemma.rooms:
                facts.update(own_facts(lemma, f"1n+r{i}"))
                if self.passed and lemma.way == "closes":
                    facts[f"b{i}"] = f"Closing.Inside(r{i},{lemma.counter},{show(lemma.floor)},{show(lemma.size)})"
                elif self.passed:
                    facts[f"b{i}"] = f"Falling.Above(r{i},{lemma.counter},{show(lemma.size)})"
            if lemma.counter and lemma.way not in ("falls", "closes"):
                # Up to the test of the index, the round has not used one up.
                own = i == self.around[0] and f"y{i}" not in free
                facts[f"b{i}"] = left(lemma, *((f"1n+r{i}", lemma.counter) if own else (f"r{i}", f"y{i}")))
                if lemma.way == "down" and not own and i == self.around[0]:
                    facts[f"+in{i}"] = f"{{Nat.cmp(y{i},{show(lemma.size)}) == LT{{}} : Cmp}}"
                if lemma.way in ("up", "midway") and i == self.around[0]:
                    facts[f"+in{i}"] = f"{{Nat.cmp({lemma.counter},{show(lemma.size)}) == LT{{}} : Cmp}}"
            if i == self.around[0]:
                for x in lemma.tallies:
                    done = f"z{i}{x}" in free
                    facts[f"t{i}{x}"] = tally(lemma, f"r{i}" if done else f"1n+r{i}", f"z{i}{x}" if done else x, x)
            facts.update(same_lengths(lemma))
            facts[f"h{i}"] = hypothesis(self.by_index, lemma, f"r{i}")
        facts.update({f"+{n}": f"{{{show(test)} == LT{{}} : Cmp}}" for test, n in self.there.items()})
        facts.update({f"+{n}": f"{{{show(test)} == {case[1:]}{{}} : Cmp}}" for test, (n, case) in self.outside.items()})
        for test, (name, case, kind) in self.seen.items():
            facts[f"+{name}"] = f"{{{case}{{}} == {show(test)} : {kind}}}"
        facts = [(n, t) for n, t in facts.items() if re.search(rf"\b{n.strip('+')}\b", body)]
        # The types of the hypotheses can mention more than the goal does.
        free |= set(re.findall(r"\w+", " ".join(t for _, t in facts)))
        return [p for p in self.params if p in self.base or p in free], [(n.strip("+"), t) for n, t in facts]

    def binders(self, values, facts):
        many = {*self.given.values(), *self.there.values(), *(n for n, _ in self.outside.values()), *self.clear.values(), *self.settled.values(), *self.negative.values(), *self.limits.values(),
                *copied(self.by_index), *(n for n, _, _ in self.seen.values())}
        return ([f"+{v}: {self.params[v]}" for v in values]
                + [f"{'+' if n in many or n.startswith('in') else ''}{n}: {t}" for n, t in facts])


class Plan:
    # A callee that calls itself answers true or false.
    answer, kind = "Bool", "bit"

    def __init__(self, book, types):
        self.book = book
        self.types = types
        # A low literal group stays symbolic until the slice length is known.
        self.initial_magnitude = MAGNITUDE in book.raw
        # A direct reader combines record fields with differently typed slice inputs.
        self.mixed_tables = False
        # Every term is written out.
        self.shown = {}
        # The source expansion can also prove the unguarded side of the
        # call check, with exactly the same tree, inputs and loop limits.
        self.expansions = {}
        # A callee that calls itself, and the module of its proofs.
        self.callee, self.local, self.given = None, "", {}
        self.asking = False  # Whether the parts of the entry condition in `given` answer its tests.
        # Whether the statement about a loop leaves out what follows it.
        self.alone = self.long = False
        # The same for each step on its own, and names for the loops in the steps before them. The answers of
        # known functions make the parts of a statement so large that the kernel runs out of time without it.
        self.narrow = False
        self.several_records = False
        self.checked_lookup = self.writer_walk = False
        self.linked_calls = False
        self.shared_edits = False
        self.joined_scan = False
        self.revising_scan = False
        self.separate_walks = False
        self.answered_entry = None
        self.shared_entry = False
        self.leading_walk = False
        self.separate_tables = False
        self.masked_digits = False
        self.literal_scan = False
        self.comparison_width = 0
        self.forwarded = set()
        self.scan_limits = {}
        self.comparison_limit = None
        self.guarded_scan = False
        self.keyed_walk = False
        self.shared_condition = False
        # Whether the loops of a writer have values of their own.
        self.byte_scan = False
        self.several = self.one_call_loop = False
        self.delegated_writer = False
        self.filling = self.nested_fill = self.rebuilding = self.guarded_fill = False
        # The statements about the loop that writes the digits of a number, with their names and definitions.
        self.digits = {}
        # The programs of writers that a proof has variables for.
        self.hidden = {}
        book.fuel, book.nodes = 30_000_000, 60_000_000

    def normal(self, term):
        return self.book.quote(self.book.unquote(term))

    def forwarded_length(self, turns):
        """A scan runs once per byte and then tests for the end."""
        limit = self.scan_limits.get(turns, turns)
        if limit.name == "#" and limit.args[0] - 1 in self.forwarded:
            return Term("#", (limit.args[0] - 1,))

    def scan_counts(self, sides, *, active=False):
        """Keep later comparisons symbolic until their required counts are known.

        The model exposes each byte comparison only after one table turn.
        During that turn change the active calls, leaving the program for
        later turns intact. For source and machine entry proofs both whole
        programs are visible and we can abstract all nested calls together.
        """
        bounds, tables = {}, {}

        def abstract(term):
            if (term.name not in ("Goose_3a_descend", "Wasm_3a_rounds__left")
                    and not (active and term.name.startswith("Model_3a_loop"))):
                return term
            count = term.args[0]
            if count.name == "#" and self.forwarded_length(count) is not None:
                name = f"rounds_for_{count.args[0]}"
            elif count.name == ".Succ" and count.args[0].name == "Semantics_3a_rows":
                # A second table scan may start in either exit of the first.
                # Keep its full budget separate from the current remainder.
                name = tables.setdefault(count, f"table_rounds_{len(tables)}")
            else:
                return term
            bounds[name] = count
            return Term(term.name, (var(name), *term.args[1:]))

        if active:
            def opened(term):
                changed = abstract(term)
                if changed is not term or term.name in EXPANDED:
                    return changed

            return tuple(rebuilt(t, stop=opened) for t in sides), bounds

        # Register the new expressions as blocked on the same tests as the originals.
        return tuple(self.normal(rebuilt(t, change=abstract)) for t in sides), bounds

    def general_scans(self, sides):
        """Remember the machine's counts for matching the two byte scans."""
        result, bounds = self.scan_counts(sides)
        self.scan_limits = {var(name): count for name, count in bounds.items()}
        return result

    @property
    def explicit_turns(self):
        """Keep the loop body abstract until the proof of one round is complete."""
        return self.initial_magnitude or self.mixed_tables or self.leading_walk

    def known_programs(self, name):
        """What is known of a variable that stands for a writer's program."""
        show = Rounds({}, "", "").show
        if name in self.book.writers:
            return f"{{{show(name)} == Alone.code() : W.Code}}"
        return f"{{{show(self.hidden[name])} == {show(name)} : {'W.Code' if self.is_code(name) else 'G.Expr'}}}"

    def is_code(self, name):
        """Whether a variable stands for a compiled program."""
        return name in self.book.writers or name in self.book.senders


def induct(plan, name, params, left, right, kind, source=None, *, checked_runs=None):
    """Prove one equality between two programs that run the same loops.

    `source` is the evaluation of the source tree inside the right side.
    """
    whole = left, right
    left, right = ends = tuple(map(plan.normal, whole))
    outer, given = params, plan.given
    query = plan.callee and plan.callee.tree(ends)
    if query:
        # The kernel would run the rounds of the query at every comparison.
        left, right = (plan.normal(replace(x, query, var("query"))) for x in ends)
        params = {**params, "query": "G.Expr"}
        plan.given = {**given, Term("fact", (plan.callee.whole(plan.local),)): "whole"}
    machine = Term("Target_3a_code")
    if plan.book.writers and kind == "S.Value":
        # The kernel would run the writers too.
        for program, slots in [*((x, None) for x in plan.book.writers), *plan.book.instructions.items()]:
            if any(program == t for x in (*ends, plan.normal(machine)) for t in terms(x)):
                plan.hidden[var(f"{HIDDEN}{len(plan.hidden)}")] = program
                name_ = [*plan.hidden][-1]
                if slots:
                    plan.book.instructions[name_] = slots
                else:
                    plan.book.writers[name_] = plan.book.writers[program]
    if plan.book.constants and kind == "S.Value":
        # And the writers of address constants.
        for program, slots in [*((x, None) for x in sorted(plan.book.senders, key=repr)), *plan.book.constants.items()]:
            name_ = var(f"{HIDDEN}{len(plan.hidden)}")
            plan.hidden[name_] = program
            if slots:
                plan.book.constants[name_] = slots
            else:
                plan.book.senders.add(name_)
    if plan.hidden:
        left = plan.normal(replace(whole[0], machine, sealed(plan, plan.normal(machine))))
        right = plan.normal(sealed(plan, right))
        params = {**params, **{x.name[1:]: "W.Code" if plan.is_code(x) else "G.Expr" for x in plan.hidden}}
        Rounds.inputs = params
        plan.given = {**given, **{Term("fact", (plan.known_programs(x),)): Loop.known_as(x) for x in plan.hidden}}
    bounds = {}
    if name == "runs" and plan.forwarded and not (query or plan.hidden):
        left, right = plan.general_scans(ends)
        bounds = {x.name[1:]: n for x, n in plan.scan_limits.items()}
        params = {**params, **dict.fromkeys(bounds, "Nat")}
        Rounds.inputs = params
    facts = [t for t in plan.given if t.name != "fact"] if not plan.callee else []
    lemmas, texts, fresh, numbers = {}, {}, count(), count()
    branched, beyond = Branched.before_loops(plan, params, left, source) if plan.alone and source == whole[1] else None, False
    for _ in range(200):
        try:
            search = Loop(plan, params, name + "_start", kind, lemmas)
            if plan.narrow and source and not plan.hidden and not plan.alone:
                search.text.closing = {}
            if plan.alone:
                proof = [search.under(parts.atoms).pieces(*parts.ends) for parts in branched.leaves()] \
                    if branched else search.pieces(left, right)
            else:
                proof = search.prove(left, right)
            order, waiting = [], list(search.used)

            def visit(key):
                if key in order:
                    return
                text, used, _ = texts.get(key, (None, {}, None))
                if text is None or any(lemmas.get(k) is not v for k, v in used.items()):
                    text, used, _ = texts[key] = turn(plan, lemmas, key, kind)
                for k in used:
                    if k != key and lemmas[k].index not in lemmas[key].outer:
                        visit(k)
                order.append(key)

            for key in waiting:
                visit(key)
            for error in (search.failed, *(texts[key][2] for key in order)):
                if error:
                    raise error
            break
        except Apart:
            deeper = Branched.before_loops(plan, params, left, source, True) if plan.alone and source == whole[1] and not beyond else None
            if not deeper:
                raise
            branched, beyond = deeper, True
            lemmas.clear()
            texts.clear()
        except Widen as widen:
            key, sides, known, size = widen.args
            # A nonrecursive step need not appear in its own list of
            # dependencies. Generalizing its inputs invalidates it too.
            texts.pop(key, None)
            old = lemmas.get(key)
            if old is None:
                index = next(numbers)
                sides, kinds = set_apart(sides, size, known, fresh)
                lemmas[key] = Lemma(index, f"{name}_loop{index}", sides, known, kinds, size, given=facts)
            else:
                merged, kinds, same, pairs = generalise(plan.types, old, sides, fresh, nested=plan.joined_scan)
                kinds = {**{x: old.params[x] for x in old.open if any(x in variables(s) for s in merged)}, **kinds}
                counter = old.counter
                if counter and old.way != "falls":
                    # Two variables that were equal in the first rounds had one name.
                    counter = pairs.get((var(counter), var(f"y{old.index}")), var(counter)).name[1:]
                kept = counter if not counter or counter in kinds else None
                lemmas[key] = Lemma(old.index, old.name, merged, {**old.params, **known}, kinds, old.size, kept, old.way,
                                    old.floor if kept else None, [x for x in old.rooms if x in kinds],
                                    {**{x: t for x, t in old.kept.items() if x in kinds}, **same}, facts)
                lemmas[key].signed = old.signed
                forget(lemmas, old.index)
        except Counted as counted:
            lemma, lemma.counter, lemma.way, lemma.floor = counted.args
            texts.clear()
            forget(lemmas, lemma.index)
        except Spanned as part:
            lemma, span = part.args
            lemma.spans.append(span)
            texts.clear()
            forget(lemmas, lemma.index)
        except Roomy as roomy:
            lemma, falling = roomy.args
            lemma.rooms.append(falling)
            texts.clear()
            forget(lemmas, lemma.index)
        except Signed as signed:
            lemma, = signed.args
            lemma.signed = True
            texts.clear()
            forget(lemmas, lemma.index)
        except Tallied as counted:
            lemma, x, first = counted.args
            lemma.tallies.pop(x, None)
            if first is None:
                lemma.others.append(x)
            else:
                lemma.tallies[x] = first
            texts.clear()
            forget(lemmas, lemma.index)
    else:
        raise Unsupported(f"{name}: no statement covers every round")
    if bounds:
        # Only the inner lemmas quantify over rounds. The entry proof must use
        # the exact captured counts, including the final failed test.
        for bound, limit in bounds.items():
            proof = re.sub(rf"\b{bound}\b", search.text.show(limit), proof)
        left, right = ends
        params = Rounds.inputs = outer
        search.base = list(outer)
    formal = ", ".join([*(f"+{p}: {t}" for p, t in params.items()), *(f"{n}: {t}" for n, t in granted(plan.given).items())])
    reached = None
    if (plan.explicit_turns or plan.delegated_writer) and not plan.given and len(search.used) == 1 and not search.direct:
        # A guard can leave the initial row folded on one side of the
        # first loop application. Check the prefix for an arbitrary number
        # of rounds, then supply the bound both programs actually use.
        first_loop, = search.used.values()
        if first_loop.size is not None:
            limit = Term(".Succ", (first_loop.size,))
            initial = {**params, "rounds": "Nat"}
            # The prefix can share terms of its own over this extra parameter.
            label = search.prefix + "_rounds" if plan.mixed_tables else search.prefix
            prefix = Loop(plan, initial, label, kind, lemmas)
            if plan.delegated_writer:
                prefix.text.entry_rounds = limit
                prefix.text.entry_loops, = search.used
            else:
                prefix.text.prefix_limit = limit
                prefix.text.names[limit] = "rounds"
            if plan.mixed_tables:
                prefix.text.saved = proof_unfolding.Shared(label)
                prefix.text.inputs = initial
            step = prefix.prove(left, right)
            if prefix.failed:
                raise prefix.failed
            if plan.mixed_tables and source and whole[1] == source and not plan.hidden:
                # The prefix proof and the source expansion need the same
                # name for the result. Unfold it before instantiating the
                # budget, so a change of spelling cannot run the first round.
                value = Rounds(initial, "", "")
                value.names[limit] = "rounds"
                prefix.text.names[right] = call(name + "_value", *initial)
                reached = call(name + "_value", *params, search.text.show(limit))
            helper = prefix.helper([f"+{k}: {v}" for k, v in initial.items()],
                                   prefix.goal(left, right), f"  {step}\n")
            search.helpers = [*prefix.text.definitions, *prefix.helpers]
            if plan.mixed_tables:
                search.helpers = [prefix.text.saved.compact("\n\n".join(search.helpers))]
            if reached:
                search.helpers.insert(0, f"def {name}_value({formal}, +rounds: Nat) -> {kind}:\n  {value.show(right)}")
            proof = call(helper, *params, search.text.show(limit))
    goal, before = search.goal(left, right), []
    # A test that a fact decided before the loop is still open in the program itself.
    first = search.direct[:2] if search.direct and search.direct[2] == right else None
    if query:
        first = None
        before, goal, proof = entered(plan, name, {**params}, outer, given, whole, ends, query, kind, source, search, proof)
        plan.given, params = given, outer
        formal = ", ".join([*(f"+{p}: {t}" for p, t in params.items()), *(f"{n}: {t}" for n, t in granted(given).items())])
    elif plan.hidden:
        before, goal, proof = unsealed(plan, name, params, outer, given, whole, ends, kind, source, proof)
        plan.given, params = given, outer
        formal = ", ".join([*(f"+{p}: {t}" for p, t in params.items()), *(f"{n}: {t}" for n, t in granted(given).items())])
    elif branched:
        goal, before, proof = parted(plan, name, params, whole, source, branched, proof)
    elif plan.alone:
        goal, before, proof = joined(plan, name, params, whole, right, kind, source, proof)
    elif source:
        # A cache lookup reaches the same loop through many branches.
        # Prove the machine prefix once for an arbitrary trip count.
        if (bounds and search.text.closing is not None and whole[0].name == "Wasm_3a_looped"
                and whole[0].args[-2].name == ".Wasm_3a_Trip"
                and (limit := whole[0].args[-2].args[0]) in bounds.values() and limit.name == ".Succ"):
            proof = start_table_scan(search, params, formal, whole[0], right, left, limit, proof)
        elif search.text.closing is not None or plan.keyed_walk and search.entry_trips(whole[0]) is not None:
            proof = search.by_side((whole[0], right), (left, right), proof)
        if search.text.closing is not None:
            goal, before, proof = begun(plan, name, params, whole, right, kind, source, proof, search)
            first = None
        else:
            helper = None
            if ((plan.filling or plan.revising_scan) and whole[0].name == "Wasm_3a_run__looped"
                    and whole[0].args[-2].name == ".Wasm_3a_Trip"):
                if first:
                    search, helper, proof = first_budget(plan, name, params, whole[0], first, lemmas)
                elif (plan.rebuilding or plan.revising_scan) and plan.long and not reached and whole[1] == source:
                    guarded = sizing_after_test(name, params, whole[0].args[-2], right)
                    if guarded:
                        search, helper, proof = first_budget(plan, name, params, whole[0], None, lemmas, guarded)
            # The first machine state includes every continuation of
            # the repeated call. Check it independently of the loops.
            entry = left if search.text.share_bound and whole[0].name == "Wasm_3a_run__looped" and not first else None
            facing = None
            if plan.joined_scan and whole[0].name == "Wasm_3a_run__joined__looped":
                # Separate the scheduled code from the first traversal.
                # A conversion between two joined runs can otherwise
                # consume the entire budget before comparing a later store.
                sizes, *args = whole[0].args
                inner = Term("Wasm_3a_run__looped", tuple(args))
                if pending := search.first_state(inner):
                    state, started = pending
                    show = search.text.show
                    facing = f"W.split_records({show(sizes)},{show(state)})"
            goal, before, proof = opened(plan, name, params, whole, right, kind, source, proof, first,
                                         origin=search.text, machine=entry, reached=reached, facing=facing)
            if facing:
                section = name + "_scheduled"
                before.append(f"def {section}({formal}) ->\n  {search.goal(inner, state)}:\n  {started}")
                scheduled = call(section, *params, *granted(plan.given))
                proof = (f"%Equal.sym(S.Value,{show(inner)},{show(state)},{scheduled}) :\n"
                         f"    {{W.split_records({show(sizes)},_) == {show(whole[1])} : S.Value}}\n  {proof}")
                goal = search.goal(*whole)
            if helper:
                before.append(helper)
    if (name == "calls" and whole[1].name == proof_guards.DECIDE
            and (plan.linked_calls or plan.guarded_scan or plan.revising_scan
                 or plan.shared_condition or plan.separate_walks)):
        goal, before, proof = same_checked(plan, params, search, formal, whole, ends, goal, proof)
    if checked_runs is not None:
        # Keep the names already used for the normalized executions.
        assert right.name == proof_guards.DECIDE and right.args[2] == left
        checked_runs.extend(map(search.text.show, (right.args[1], left)))
    goals = [statement(plan, lemma, kind, bool(source and first) and lemma is first[0])
             for lemma in sorted((lemmas[k] for k in order), key=lambda x: x.index)]
    return "\n\n".join([*goals, *(texts[key][0] for key in order), *search.text.definitions, *search.helpers, *before,
                        f"def {name}({formal}) ->\n  {goal}:\n  {proof}\n"])


def entered_walk(plan, params, label, call, reached, show):
    """Expand a loop in its original environment, then expose its starting bindings."""
    tree, inputs, policy = call.args
    prepared = Term("Goose_3a_prepare", (tree, inputs))
    expanded = plan.normal(prepared)
    opened = Term("Goose_3a_execute", (var("_"), inputs, policy))
    names = ", ".join(params)
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    return [
        *proof_unfolding.expanded(f"{label}_expanded", params, tree, inputs, expanded, plan.normal, show),
        *proof_unfolding.reached(f"{label}_reached", params, expanded, inputs, policy, reached,
                                 plan.normal, show, once=True, share=plan.guarded_scan),
        f"def {label}_entered({formal}) ->\n  {{{show(call)} == {reached} : S.Value}}:\n"
        f"  %Equal.sym(G.Expr,{show(prepared)},{show(expanded)},{label}_expanded({names})) :\n"
        f"    {{{show(opened)} == {reached} : S.Value}}\n"
        f"  {label}_reached({names})",
    ]


def keyed_lookup(capture, loops):
    """A lookup can update the receiver's cache without writing table rows."""
    # An empty key list means only scalar fields may change. A missing
    # list has no such guarantee. Keep table writers on their own path
    # so their execution lemmas still use the captured code directly.
    return bool(loops and capture.keyed == [] and capture.receiver is not None
                and capture.results and len(capture.records) > 1)


def scans_separate_tables(condition):
    """Does the entry walk more than one table, including on fallback paths?"""
    def tables(expr):
        if not isinstance(expr, list):
            return
        if len(expr) >= 3 and expr[0] == "while":
            yield expr[2]
        for part in expr:
            yield from tables(part)

    scans = tables(condition)
    first = next(scans, None)
    return any(table != first for table in scans)


def separate_entry_scans(plan, params, entry, show):
    """Match the branch structure before substituting the two scans."""
    tree, inputs, policy = entry.args
    prepared = Term("Goose_3a_prepare", (tree, inputs))
    expanded, reduced = plan.normal(prepared), plan.normal(entry)
    loops = {}
    hidden = close_loops(expanded, loops)
    # Preparation supplies both walks. The same fallback can appear
    # in more than one branch, but evaluation cannot add a new walk.
    if len(loops) != 2:
        return None
    result = close_loops(reduced, loops)
    eval_hidden = plan.normal(Term("Goose_3a_execute", (hidden, inputs, policy)))
    if len(loops) != 2 or result != eval_hidden:
        return None
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    typed = ", ".join(f"+{v.name[1:]}: G.Expr" for v in loops.values())
    args = ", ".join(params)
    actual = ", ".join(show(body) for body in loops)

    def run(node):
        return show(Term("Goose_3a_execute", (node, inputs, policy)))

    step = f"def guard_step({formal}, {typed}) ->\n  {{{run(hidden)} == {show(result)} : S.Value}}:\n  {{==}}"
    start = f"Unfold.evaluated({show(tree)},{show(inputs)},{show(policy)},{show(expanded)},guard_expanded({args}))"
    bridge = (f"def entered_guard({formal}) ->\n  {{{show(entry)} == {show(reduced)} : S.Value}}:\n"
              f"  Equal.trans(S.Value,{show(entry)},{run(expanded)},{show(reduced)},"
              f"{start},guard_step({args},{actual}))")
    return [*expand(plan, "guard_expanded", params, tree, inputs, expanded, show), step, bridge], show(reduced)


def lowered_entry(plan, params, entry, show, *, name="guard", strict=False):
    """Expose a guard or guarded call without reducing its first loop turn."""
    tree, inputs, policy = entry.args
    prepared = Term("Goose_3a_prepare", (tree, inputs))
    expanded, reduced = plan.normal(prepared), plan.normal(entry)
    if plan.initial_magnitude or strict:
        # Abstract the whole traversal, including its limit. A strict
        # conjunction can otherwise force the first turn on both sides
        # before the kernel compares the two initial environments.
        programs = {}
        close_loops(expanded, programs)
        bodies = list(programs)
    else:
        bodies = [body for t in terms(expanded) if (body := loop_body(t))]
    if len(bodies) != 1:
        return None
    # Parametrize the execution over the body of the loop. It is enough
    # to evaluate the initial bindings and leave the first turn pending.
    body, = bodies
    hidden = replace(expanded, body, var("step"))
    result = replace(reduced, body, var("step"))
    if result == reduced or plan.normal(Term("Goose_3a_execute", (hidden, inputs, policy))) != result:
        return None
    args = ", ".join(params)
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())

    def run(node):
        return show(Term("Goose_3a_execute", (node, inputs, policy)))

    step = f"def {name}_step({formal}, +step: G.Expr) ->\n  {{{run(hidden)} == {show(result)} : S.Value}}:\n  {{==}}"
    if strict:
        # Expansion alone is small. Check it before substituting the
        # prepared walk into the proof for an arbitrary program.
        start = f"Unfold.evaluated({show(tree)},{show(inputs)},{show(policy)},{show(expanded)},{{==}})"
        bridge = (f"def entered_{name}({formal}) ->\n  {{{show(entry)} == {show(reduced)} : S.Value}}:\n"
                  f"  Equal.trans(S.Value,{show(entry)},{run(expanded)},{show(reduced)},"
                  f"{start},{name}_step({args},{show(body)}))")
        return [step, bridge], show(reduced)
    laws = [
        *expand(plan, f"{name}_expanded", params, tree, inputs, expanded, show),
        step,
        f"def entered_{name}({formal}) ->\n  {{{show(entry)} == {show(reduced)} : S.Value}}:\n"
        f"  %Equal.sym(G.Expr,{show(prepared)},{show(expanded)},{name}_expanded({args})) :\n"
        f"    {{{run(var('_'))} == {show(reduced)} : S.Value}}\n"
        f"  {name}_step({args},{show(body)})",
    ]
    return laws, show(reduced)


def reduced_assumption(names, entry, reduced, proof):
    """Transport the entry assumption along the checked evaluation of its guard."""
    return (f"Equal.trans(S.Value,{reduced},{entry},S.bit(True{{}}),"
            f"Equal.sym(S.Value,{entry},{reduced},entered_guard({names})),{proof})")


def same_checked(plan, params, search, formal, whole, ends, goal, proof):
    """Expose the entry to a checked table walk one binding at a time.

    The induction starts with the reduced tree. Comparing it directly
    with G.eval(K.enforce(...)) unfolds the whole walk and every lookup
    on the first step. Prove the expansion and the initial bindings
    separately, then transport just the checked side of the equality.
    """
    raw, decision = whole
    assert decision.name == proof_guards.DECIDE and decision.args[-1] == raw
    checked = decision.args[1]
    result = ends[1].args[1]
    assert plan.normal(checked) == result
    reached = search.text.show(result)
    show = Rounds({}, "", "").show
    names = ", ".join(params)
    args = ", ".join([*params, *plan.given.values()])
    laws = [
        f"def checked_calls({formal}) ->\n  {goal}:\n  {proof}",
        *entered_walk(plan, params, "checked", checked, reached, show),
    ]
    wrapped = f"{{{show(raw)} == {show(decision)} : S.Value}}"
    transport = f"{{{show(raw)} == {show(replace(decision, checked, var('_')))} : S.Value}}"
    step = f"checked_calls({args})"
    # With several known queries, converting either the original run
    # or the entry to the induction's start can open all three walks.
    # Prove these two equalities separately as well. Totality can then
    # use the same proof about the entry as call agreement.
    if (plan.separate_walks or plan.guarded_scan or plan.shared_condition) and decision.args[0].name == "flag":
        entry, = decision.args[0].args
        exposed = lowered_entry(plan, params, entry, show)
        if exposed:
            extra, value = exposed
            plan.answered_entry = value
            laws.extend(extra)
            plain = search.text.show(ends[0])
            laws.extend(entered_walk(plan, params, "plain", raw, plain, show))
            step = (f"%Equal.sym(S.Value,{show(entry)},{value},entered_guard({names})) :\n"
                    f"    {{{show(raw)} == decide(flag(_),{reached},{show(raw)}) : S.Value}}\n"
                    f"  %Equal.sym(S.Value,{show(raw)},{plain},plain_entered({names})) :\n"
                    f"    {{_ == decide(flag({value}),{reached},_) : S.Value}}\n"
                    f"  {step}")
    proof = (f"%Equal.sym(S.Value,{show(checked)},{reached},checked_entered({names})) :\n"
             f"    {transport}\n  {step}")
    return wrapped, laws, proof


def entered(plan, name, params, outer, given, whole, ends, query, kind, source, search, proof):
    """Prove the statement for any tree that equals the query's, and put the query in at the end.

    The kernel would run the rounds of the query whenever it compares two
    programs that contain it. So the sides get a name, which has the tree of
    the query as an argument, and each is reached with its loops as variables.
    """
    show = Rounds({}, "", "").show
    sources = source if type(source) is tuple else (None, source)
    hidden = [replace(x, query, var("query")) for x in ends]
    sides = [f"{name}_{word}" for word in ("left", "right")]
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    before = [f"def {side}({formal}) -> {kind}:\n  {show(x)}" for side, x, tree in zip(sides, hidden, sources) if tree]
    text = lambda k, tree: call(sides[k], *outer, tree) if sources[k] else show(hidden[k] if tree == "query" else whole[k])
    facts = "".join(f", {n}: {t}" for n, t in granted(plan.given).items())
    before.append(f"def {name}_open({formal}{facts}) ->\n  {{{text(0, 'query')} == {text(1, 'query')} : {kind}}}:\n  {proof}")
    facing, tree = text(0, show(query)), show(query)
    proof = call(name + "_open", *outer, tree, *given.values(), "{==}")
    for k in (1, 0):
        if sources[k]:
            goal, more, proof = opened(plan, sides[k], outer, whole, ends[k], kind, sources[k], proof, None,
                                       k, text(k, tree), facing)
            before += more
        facing = show(whole[1])
    return before, f"{{{show(whole[0])} == {show(whole[1])} : {kind}}}", proof


def sealed(plan, term):
    """A term with the variables in the place of the writers' programs."""
    for name, program in plan.hidden.items():
        term = replace(term, program, name)
    return term


def unsealed(plan, name, params, outer, given, whole, ends, kind, source, proof):
    """Prove the statement for any programs that equal the writers', and put those in at the end."""
    show = Rounds({}, "", "").show
    machine, loops = Term("Target_3a_code"), {}
    writers = {x: program for x, program in plan.hidden.items() if plan.is_code(x)}
    programs = {x.name[1:]: show(program) for x, program in plan.hidden.items()}
    _, before, opening = opened(plan, name, outer, whole, ends[1], kind, source, "", None, loops=loops)
    value = "_reached_end0" if plan.long and whole[1] == source else "_value"

    def goal(code, trees):
        run = Term(whole[0].name, tuple(var("_code_") if x == machine else x for x in whole[0].args))
        return f"{{{show(run).replace('_code_', code)} == {call(name + value, *trees, *outer)} : {kind}}}"

    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    facts = "".join(f", {n}: {t}" for n, t in granted(plan.given).items())
    code = call(name + "_code", *map(show, writers.values()))
    trees = [show(x) for x in loops]
    general = [show(sealed(plan, x)) for x in loops]
    reached = [re.sub(rf"\b{HIDDEN}\d+\b", lambda m: programs[m[0]], x) for x in general]
    before += [
        f"def {name}_code({', '.join(f'+{x.name[1:]}: W.Code' for x in writers)}) -> W.Code:\n  {show(sealed(plan, plan.normal(machine)))}",
        f"def {name}_open({formal}{facts}) ->\n  {goal(call(name + '_code', *map(show, writers)), general)}:\n  {proof}"]
    steps = [f"%Unfold.same_code({code},{show(machine)},{{==}}) : {goal('_', trees)}"]
    for i, (x, y) in enumerate(zip(reached, trees)):
        if x != y:
            steps.append(f"%Unfold.same_tree({x},{y},{{==}}) : {goal(code, [*reached[:i], '_', *trees[i + 1:]])}")
    end = call(name + "_open", *outer, *programs.values(), *given.values(), *("{==}" for _ in programs))
    return before, f"{{{show(whole[0])} == {show(whole[1])} : {kind}}}", opening.rstrip() + "\n" + "".join(f"  {x}\n" for x in steps) + f"  {end}"


def constant_senders(plan, wide, base):
    """The compiled writers of address constants that the program calls."""
    slot = lambda at, value, rest: Term(".Wasm_3a_SetAt", (Term("#", (at,)), value, rest))
    output = Term(".Wasm_3a_Output", (var("ptr"), var("xs"), Term("#", (11,)), Term(".Wasm_3a_Unknown")))
    given = slot(1, Term(".Wasm_3a_Wide", (var("x"),)), slot(0, output, base))
    found = set()
    for program in {t.args[2] for t in terms(plan.normal(Term("Target_3a_code"))) if t.name == ".Wasm_3a_Call"}:
        if plan.normal(Term("Wasm_3a_reservation", (program,))) != Term("#", (56,)):
            continue
        answer = plan.normal(Term("Wasm_3a_constant__result", (program, given, var("m"))))
        if answer.name == "Semantics_3a_choose" and wide in terms(answer.args[0]) and not any(t.name == ".Semantics_3a_Fault" for t in terms(answer)):
            found.add(program)
    return found


def loop_name(loops, part):
    """The variable that stands for a loop. Its bound variables may have other names elsewhere."""
    if part in loops:
        return loops[part]
    key = named(part)
    return next((v for t, v in loops.items() if named(t) == key), None) or loops.setdefault(part, var(f"loop{len(loops)}"))


def loop_parameters(loops):
    """The parameters for the named loops, and for the proofs that they are the loops of the source tree."""
    return [*((f"loop{k}", f"+loop{k}: G.Expr") for k in loops.values()),
            *((f"begun{k}", f"+begun{k}: {{{Loop.whole(body)} == loop{k} : G.Expr}}") for body, k in loops.items())]


def with_loops(loops, definitions, helpers, proof):
    """Give each definition that names a loop, itself or through others, a parameter for it.

    A step that uses the statement about a loop also takes the proof that the variable equals the loop.
    """
    texts = [*definitions, *helpers]
    names = [re.match(r"\s*def (\w+)\(", text).group(1) for text in texts]
    known = set(names)
    calls = [known & set(re.findall(r"\b(\w+)\(", text)) - {name} for name, text in zip(names, texts)]
    takes = loop_parameters(loops)
    needs = {name: [] for name in names}
    for word, _ in takes:
        found = {name for name, text in zip(names, texts) if re.search(rf"\b{word}\b", text)}
        while more := {name for name, used in zip(names, calls) if name not in found and used & found}:
            found |= more
        for name in found:
            needs[name].append(word)
    for name in names:
        # The proof about a loop names the loop itself.
        needs[name] = [w for w, _ in takes if w in needs[name] or w.replace("loop", "begun") in needs[name]]
    formal = dict(takes)

    def put(text):
        def give(m):
            given = needs.get(m.group(1))
            return m.group() + ("".join(w + ", " for w in given) if given else "")
        text = re.sub(r"(?<!def )\b(\w+)\((?!\))", give, text)
        return re.sub(r"(?<!def )\b(\w+)\(\)", lambda m: f"{m.group(1)}({', '.join(needs.get(m.group(1), []))})", text)

    def define(name, text):
        head = "".join(formal[w] + ", " for w in needs[name])
        body = put(text)
        start = f"def {name}("
        at = body.index(start) + len(start)
        if body[at] == ")":
            head = head.removesuffix(", ")
        return body[:at] + head + body[at:]

    done = list(map(define, names, texts))
    return done[:len(definitions)], done[len(definitions):], put(proof)


def start_table_scan(search, params, formal, machine, right, left, limit, proof):
    """Match the first scan to its induction before specializing the table length."""
    # The prefix and induction spell the same scan differently.
    # Compare the spellings before running its first round.
    before, after, middle = (replace(t, limit, var("trips")) for t in (machine, right, left))
    shown = search.text.show(limit)
    entry = search.ran_to(machine, left).replace(shown, "trips")
    loops = search.text.closing
    goal = search.goal(before, after, trips="Nat")
    a, b, c = map(search.text.show, (before, after, middle))
    # Instantiating a fixed inner limit can close an extra body.
    # Put those bodies back before applying the general induction.
    motive, rewrite = goal, ""
    # A nested helper can carry a loop through its implicit
    # parameters. Recover those uses before restoring any bodies.
    _, _, applied = with_loops(loops, search.text.definitions, search.helpers, proof)
    for tree, index in list(loops.items()):
        pattern = rf"\bloop{index}\b"
        if not re.search(pattern, b) or re.search(pattern, applied):
            continue
        # A newly closed body may contain several already named
        # loops. Rewrite the children while the body is still a tree.
        nested = Rounds({}, "", "")
        nested.closing = loops
        concrete = nested.show(tree)
        base = f"{{{concrete} == loop{index} : G.Expr}}"
        expand, at = "", base
        for part, inner in list(loops.items()):
            child = rf"\bloop{inner}\b"
            if inner != index and re.search(child, at):
                expand += f"  %begun{inner} : {re.sub(child, '_', at)}\n"
                at = re.sub(child, lambda _: search.whole(part), at)
        witness = f"begun{index}"
        if expand:
            lemma = search.helper([], base, f"{expand}  {witness}\n")
            witness = call(lemma)
        rewrite += f"  %{witness} : {re.sub(pattern, '_', motive)}\n"
        motive = re.sub(pattern, lambda _: concrete, motive)
        b = re.sub(pattern, lambda _: concrete, b)
    step = call("Unfold.evaluated_sides", a, b, c, b, entry, "{==}", proof.replace(shown, "trips"))
    join = search.helper([formal, "+trips: Nat"], goal, f"{rewrite}  {step}\n")
    return call(join, *params, shown)


def begun(plan, name, params, whole, right, kind, source, proof, search):
    """The same as `opened`, for steps before the loops that only know the names of the loops."""
    loops = search.text.closing
    show, inside, outside = (Rounds({}, "", "") for _ in range(3))
    show, inside.closing, outside.closing, outside.closed = show.show, loops, loops, name + "_tree{}()"
    tree, inputs, policy = source.args
    prepared = Term("Goose_3a_prepare", (tree, inputs))
    expanded = plan.normal(prepared)
    around = lambda t: replace(whole[1], source, Term("Goose_3a_execute", (t, inputs, policy)))
    text = Rounds(params, name + "_whole", plan.local, plan.book.types)
    text.closing = loops
    shown = text.show(right)
    if len(shown) >= search.HEAVIEST:
        text = Rounds(params, name + "_whole", plan.local, plan.book.types)
        text.closing = loops
        text.count(right)
        text.lighten()
        shown = text.show(right)
    start = inside.show(around(expanded))
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    facts = ", ".join([formal, *(f"{n}: {t}" for n, t in granted(plan.given).items())])
    names = ", ".join(params)
    every = [f"loop{k}" for k in loops.values()]
    trees = [f"{name}_tree{k}()" for k in loops.values()]
    known = "".join(f"{t}, " for w, t in loop_parameters(loops) if w in every)
    proofs = "".join(f"{t}, " for w, t in loop_parameters(loops) if w not in every)
    value = f"def {name}_value({formal}) -> {kind}:\n  {shown}\n" + "".join(f"# {w}\n" for w in every)
    steps, helpers, proof = with_loops(loops, [*search.text.definitions, *text.definitions, value], search.helpers, proof)
    reached = call(name + "_value", *trees, names)
    goal = lambda value: f"{{{show(whole[0])} == {value} : {kind}}}"
    ran = [f"def {name}_reached({known}{formal}) ->\n  {{{start} == {call(name + '_value', *every, names)} : {kind}}}:\n  {{==}}"]
    program = None
    if plan.forwarded and whole[1] != source:
        # Keep the same program name on both sides when reinstating
        # the concrete loops. Comparing two spellings runs the first row.
        program = call(name + "_reached_start", *trees, names)
        inside.names[var("program")] = call(name + "_reached_start", *every, names)
        ran = [
            f"def {name}_reached_start({known}{formal}) -> G.Expr:\n  {inside.show(expanded)}",
            f"def {name}_reached({known}{formal}) ->\n  "
            f"{{{inside.show(around(var('program')))} == {call(name + '_value', *every, names)} : {kind}}}:\n  {{==}}"]
    if plan.narrow and whole[1] == source:
        # One local at a time, because each use of an answer would run the whole call again.
        def close(term):
            body = loop_body(term)
            return Term(term.name, (*term.args[:2], var(f"loop{loop_number(loops, body)}"))) if body else None

        ran = proof_unfolding.reached(name + "_reached", {**dict.fromkeys(every, "G.Expr"), **params}, rebuilt(expanded, stop=close),
                                      inputs, policy, call(name + "_value", *every, names), plan.normal, show, once=True,
                                      share="Semantics_3a_image" in plan.book.opaque,
                                      compact=bool(Rounds.saved), named=bool(Rounds.saved))
        if Rounds.saved:
            program = call(name + "_reached_start", *trees, names)
    if "Semantics_3a_image" in plan.book.opaque:
        env = plan.normal(inputs)
        outside.show_bindings(env, show(env))
    before = [
        *(f"def {t} -> G.Expr:\n  {show(body)}" for t, body in zip(trees, loops)),
        *proof_unfolding.expanded(name + "_expanded", params, tree, inputs, expanded, plan.normal, outside.show),
        *ran,
        f"def {name}_begun({known}{proofs}{facts}) ->\n  {goal(call(name + '_value', *every, names))}:\n  {proof}",
        f"def {name}_source({formal}) ->\n  {{{show(whole[1])} == {reached} : {kind}}}:\n"
        f"  %Equal.sym(G.Expr,{show(prepared)},{program or outside.show(expanded)},{name}_expanded({names})) :\n"
        f"    {{{show(around(var('_')))} == {reached} : {kind}}}\n"
        f"  {call(name + '_reached', *trees, names)}"]
    proof = (f"%Equal.sym({kind},{show(whole[1])},{reached},{name}_source({names})) :\n    {goal('_')}\n"
             f"  {call(name + '_begun', *trees, *("{==}" for _ in trees), names, *plan.given.values())}")
    search.text.definitions, search.helpers = steps, helpers
    return goal(show(whole[1])), before, proof


def close_loops(term, loops, hidden=()):
    def stop(part):
        if part.name == "Goose_3a_descend" or part in hidden:
            return loop_name(loops, part)
        return None

    return rebuilt(term, stop=stop)


class Sized:
    """Keep both loops symbolic, even where an old environment has saved one.

    Give the statement about the first round explicit arguments for these
    two programs. Matching its result against the checked source then only
    compares names. Otherwise the kernel runs the scan again at each use.
    """

    def __init__(self, lemma, args):
        self.lemma = lemma
        self.loops = {}
        self.body = close_loops(lemma.sides[1], self.loops)
        self.args = args
        self.budget = Term(".Succ", (lemma.size,))
        self.closed = dict(zip(self.programs(self.budget), self.loops.values(), strict=True))
        self.terms = [close_loops(t, self.closed) for t in args]
        if len(self.closed) != len(self.loops):
            raise Unsupported("unexpected loop in a saved environment")

    def programs(self, budget):
        values = {"n": budget, **dict(zip(self.lemma.params, self.args))}
        return [substitute(body, values) for body in self.loops]

    def arguments(self, abstract=None):
        show = Rounds({}, "", "").show
        render = Rounds({}, "", "")
        render.names.update({v: show(abstract[k] if abstract is not None else k) for k, v in self.closed.items()})
        return list(map(render.show, self.terms))

    def right(self, budget, abstract=None):
        show = Rounds({}, "", "").show
        programs = self.programs(budget)
        return call(self.lemma.name + "_right", show(budget), *self.arguments(abstract),
                    *(show(abstract[p] if abstract is not None else p) for p in programs))


def revises_walked_rows(loops, emission):
    """Does the only scan lend the callee the table it walks and updates?"""
    match loops, emission:
        case [{"limit": ["rows", slot, field], "loops": []}], {"calls": [{"kind": "whole", "fields": fields}]}:
            written = emission.get("written", emission.get("record", 0))
            return slot == written and field in fields and field in emission.get("revises", ())
    return False


def sizing_after_test(name, params, trip, right):
    """Match the first loop in the working arm of a guard.

    The return arm does no work. Keep the first loop's trip count
    symbolic through the branch, retaining the scan and probe budgets.
    Use the loop order of opened() for the source side of the proof.
    """
    if right.name != "Semantics_3a_choose" or right.args[2].name != "Semantics_3a_seq":
        return None
    first = {t for t in terms(right.args[2].args[0]) if t.name == "Goose_3a_descend"}
    if len(first) != 1:
        return None
    program, = first
    if program.args[0] != trip.args[0]:
        return None
    loops = {}
    close_loops(right, loops)
    if program not in loops:
        return None
    sized = Term(program.name, (var("turns"), *program.args[1:]))
    show = Rounds({}, "", "").show
    answer = call(name + "_reached_end0", *(show(sized if t == program else t) for t in loops), *params)
    return replace(right, program, sized), answer


def first_budget(plan, name, params, machine, first, lemmas, guarded=None):
    """Reach the first loop without executing its first round.

    A large count or an early call can be costly. Keep the budget
    symbolic while matching the induction hypothesis, then instantiate
    the resulting lemma at the actual limit, leaving later limits alone.
    """
    trip = machine.args[-2]
    bound = var("turns")
    changed = Term(trip.name, (bound, *trip.args[1:]))
    start = Term(machine.name, (*machine.args[:-2], changed, machine.args[-1]))
    show = Rounds({}, "", "").show
    params_ = {**params, "turns": "Nat"}
    search = Loop(plan, params_, name + "_entry", "S.Value", lemmas)
    entered = plan.normal(start)
    if guarded is None:
        lemma, args = first
        lemma.sized = Sized(lemma, args)
        finish = plan.normal(substitute(lemma.sides[1], {"n": bound, **dict(zip(lemma.params, args))}))
        right = lemma.sized.right(bound)
        search.text.names.update(zip(args, lemma.sized.arguments()))
        search.text.names[finish] = right
    else:
        finish, right = guarded
    proof = search.prove(entered, finish)
    if search.failed:
        raise search.failed
    formal = ", ".join(f"+{p}: {t}" for p, t in params_.items())
    # Isolate execution up to this first loop, including the remaining
    # machine code. A changed instruction must satisfy that equality too.
    rounds = call(name + "_rounds", *params_)
    started = call(name + "_started", *params_)
    helper = f"""def {name}_rounds({formal}) -> S.Value:
  {show(entered)}

def {name}_started({formal}) ->
  {{{show(start)} == {rounds} : S.Value}}:
  {{==}}

def {name}_entered({formal}) ->
  {{{show(start)} == {right} : S.Value}}:
  %Equal.sym(S.Value,{show(start)},{rounds},{started}) : {{_ == {right} : S.Value}}
  {proof}"""
    return search, helper, call(name + "_entered", *params, show(trip.args[0]))


def started_loop(params, machine, first, proof, origin, show, nested=False):
    """Connect the machine prefix to the induction at a symbolic budget.

    This avoids running a hash probe or repeating a nested byte comparison
    while checking the code that leads up to the loop.
    """
    if not origin:
        return None
    lemma, args = first
    limit = Term(".Succ", (lemma.size,))
    joined = machine.name == "Wasm_3a_run__joined__looped"
    if joined:
        single = Term(".Wasm_3a_Trip", (limit, Term(".Wasm_3a_NoTrips"), Term(".Wasm_3a_NoTrips")))
        if not lemma.kept or machine.args[-2] != single:
            return None
    compared = joined or (lemma.source_form and machine.name == "Wasm_3a_run__looped")
    if compared:
        trips = machine.args[-2]
        if trips.name != ".Wasm_3a_Trip" or trips.args[0] != limit:
            return None
    elif nested and machine.name == "Wasm_3a_looped":
        # Only the outer trip is symbolic. Keep all inner scans at the
        # original bound so the induction hypothesis can use them unchanged.
        trips = machine.args[4]
        if trips.name != ".Wasm_3a_Trip" or trips.args[0] != limit:
            return None
    elif origin.product and machine.name == "Wasm_3a_looped":
        trips = machine.args[4]
        if trips != Term(".Wasm_3a_Trip", (limit, Term(".Wasm_3a_NoTrips"), Term(".Wasm_3a_NoTrips"))):
            return None
    else:
        return None
    given = list(map(origin.show, args))
    # A joined caller can lend several tables to the loop. Each
    # initially has its own length, independently of the trip count.
    lengths = ["{==}" for _ in lemma.kept] if joined else []
    if proof != call(lemma.name, origin.show(limit), *given, *lengths):
        return None
    symbolic = Term(trips.name, (var("limit"), *trips.args[1:]))
    if compared:
        # The frame height also depends on the number of rounds.
        args = [replace(x, limit, var("limit")) for x in args]
        given = list(map(origin.show, args))
    left = show(replace(machine, trips, symbolic))
    right = call(lemma.name + "_right", "limit", *map(show, args))
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    name = lemma.name + "_started"
    step = (f"def {name}(+limit: Nat, {formal}) ->\n  {{{left} == {right} : S.Value}}:\n"
            f"  {call(lemma.name, 'limit', *given, *lengths)}")
    return step, call(name, show(limit), *params)


def expand(plan, name, params, tree, inputs, expanded, show, *, shared=None):
    """Match the explicit local in Unfold.let_scope at every use of its premise."""
    bindings = Rounds.share_bound or plan.keyed_walk or plan.comparison_limit or "Semantics_3a_image" in plan.book.opaque
    if bindings or plan.joined_scan:
        text = Rounds({}, "", "")
        # A joined scan can share the size of the next walk while still
        # passing an explicit G.Bind to every Unfold.let_scope premise.
        text.share_sizes = plan.joined_scan
        if bindings:
            # Only the input environment can keep its name. Naming a
            # later binding forces conversion to unfold both continuations.
            env = plan.normal(inputs)
            text.show_bindings(env, show(inputs if plan.keyed_walk else env))
        show = text.show
    if plan.mixed_tables or plan.writer_walk:
        # Every binding in a guard mentions the whole remaining tree.
        # Share closed subtrees, keeping every environment and loop count visible.
        text = Rounds({}, "", "")
        text.spelled = True
        text.fixed = {}
        closed = {f".Goose_3a_{op}" for op in ("Let", "If", "LimitedRows", "Binary", "Block", "Column", "Return")}
        text.saved = proof_unfolding.Shared(name, closed=closed)
        parts = proof_unfolding.expanded(name, params, tree, inputs, expanded, plan.normal, text.show, shared=shared)
        return [text.saved.compact("\n\n".join(parts))]
    return proof_unfolding.expanded(name, params, tree, inputs, expanded, plan.normal, show, shared=shared)


def run_prefix(plan, name, params, loops, start, inputs, policy, value):
    """Prove what follows each binding once, even when both branches
    of the caller pass many arguments to the same looped procedure.
    Keep the name of the tree until the loops are substituted.
    """
    types = {**{v.name[1:]: "G.Expr" for v in loops.values()}, **params}
    text = Rounds({}, "", "")
    text.names[start] = call(name + "_start", *types)
    return proof_unfolding.reached(name, types, start, inputs, policy, value,
                                   plan.normal, text.show, once=True, share=True)


def opened(plan, name, params, whole, right, kind, source, proof, first, side=1, reached=None, facing=None, loops=None,
           origin=None, machine=None):
    """Reach the first loop of the source tree without running it.

    To compare two evaluations of a tree, the kernel runs a round of each loop
    and copies its value to every use. So the loops of the tree are variables
    while the kernel evaluates what is before them.
    """
    text = Rounds(params, name + "_input", "")
    show = text.show
    tree, inputs, policy = source.args
    prepared = Term("Goose_3a_prepare", (tree, inputs))
    expanded = plan.normal(prepared)
    loops = {} if loops is None else loops

    end = close_loops(right, loops, plan.hidden.values())
    # Share products in the environments before and after the loops are abstracted.
    for value in (right, end):
        for part in terms(value):
            if part.name == PRODUCT:
                text.count(part)
    count_ = len(loops)
    start = close_loops(expanded, loops, plan.hidden.values())
    if len(loops) != count_:
        raise Unsupported(f"{name}: a loop of the tree is not in its value")
    around = lambda t: replace(whole[side], source, Term("Goose_3a_execute", (t, inputs, policy)))
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    names = ", ".join(params)
    variables_ = "".join(f"+{v.name[1:]}: G.Expr, " for v in loops.values())
    facing = facing or show(whole[0])
    goal = lambda value: f"{{{facing} == {value} : {kind}}}" if side else f"{{{value} == {facing} : {kind}}}"
    before = []
    sized = first and first[0].sized
    # Several branches can enter the same keyed scan. Open the source a
    # binding at a time and keep the loop abstract while running those branches.
    keyed = plan.keyed_walk and not (first or reached)
    direct = (plan.long or sized or keyed) and whole[side] == source
    calls = direct and not sized and proof_unfolding.calls_first(start)
    named = direct and not reached and (not first or sized)
    if reached:
        pass
    elif sized:
        reached = sized.right(sized.budget)
    elif first:
        lemma, args = first
        reached = call(f"{lemma.name}_right", "1n+" + show(lemma.size), *map(show, args))
        if staged := started_loop(params, whole[0], first, proof, origin, show, plan.byte_scan):
            step, proof = staged
            before.append(step)
    elif named:
        reached = call(name + "_reached_end0", *map(show, loops), names)
    elif plan.hidden:
        # The programs that are variables in the proof are parameters of the value too.
        reached = call(name + "_value", *map(show, loops), names)
        before.append(f"def {name}_value({variables_}{formal}) -> {kind}:\n  {show(end)}")
    else:
        # Tests come before the loop.
        reached = f"{name}_value({names})"
        shown = show(right)
        if len(shown) >= Loop.HEAVIEST:
            text = Rounds(params, name + "_whole", plan.local, plan.book.types)
            text.count(right)
            text.lighten()
            shown = text.show(right)
            before += text.definitions
        before.append(f"def {name}_value({formal}) -> {kind}:\n  {shown}")
    if direct:
        before += expand(plan, name + "_expanded", params, tree, inputs, expanded, show)
        evaluation = f"Unfold.evaluated({show(tree)},{show(inputs)},{show(policy)},{show(expanded)},{name}_expanded({names}))"
        opening = f"  %Equal.sym({kind},{show(source)},{show(around(expanded))},{evaluation}) :\n    {{_ == {reached} : {kind}}}\n"
        if named:
            begun = call(name + "_reached_start", *map(show, loops), names)
            opening += (f"  %Equal.sym(G.Expr,{show(expanded)},{begun},{{==}}) :\n"
                        f"    {{G.execute(_,{show(inputs)},{show(policy)}) == {reached} : {kind}}}\n")
    else:
        if plan.several or plan.explicit_turns or plan.separate_tables:
            before += expand(plan, name + "_expanded", params, tree, inputs, expanded, show)
        else:
            before.append(f"def {name}_expanded({formal}) ->\n  {{{show(prepared)} == {show(expanded)} : G.Expr}}:\n  {{==}}")
        opening = (f"  %Equal.sym(G.Expr,{show(prepared)},{show(expanded)},{name}_expanded({names})) :\n"
                   f"    {{{show(around(var('_')))} == {reached} : {kind}}}\n")
    # Name each initial lookup once while the continuation is still a variable.
    held = plan.mixed_tables and whole[side] == source and not (calls or named)
    if calls or held:
        before += proof_unfolding.reached(name + "_reached", {**{v.name[1:]: "G.Expr" for v in loops.values()}, **params},
                                          start, inputs, policy, show(end), plan.normal, show, named, once=held, share=held)
    elif named:
        # Name both sides, so that `source` below compares two names. See proof_unfolding.reached.
        values = ", ".join([*(v.name[1:] for v in loops.values()), names])
        before.append(f"def {name}_reached_start({variables_}{formal}) -> G.Expr:\n  {show(start)}")
        if sized:
            value = sized.right(sized.budget, loops)
        else:
            before.append(f"def {name}_reached_end0({variables_}{formal}) -> {kind}:\n  {show(end)}")
            value = f"{name}_reached_end0({values})"
        if machine is not None or keyed:
            before += run_prefix(plan, name + "_reached", params, loops, start, inputs, policy, value)
        else:
            before.append(f"def {name}_reached({variables_}{formal}) ->\n  {{G.execute({name}_reached_start({values}),{show(inputs)},{show(policy)})"
                          f" == {value} : {kind}}}:\n  {{==}}")
    else:
        before.append(f"def {name}_reached({variables_}{formal}) ->\n  {{{show(around(start))} == {show(end)} : {kind}}}:\n  {{==}}")
    if first and first[0].source_form and direct and len(loops) == 1:
        # Connect the prepared source to the named loop at arbitrary
        # fuel before supplying its initial number of rows.
        lemma, args = first
        (program, hole), = loops.items()
        if program.name == "Goose_3a_descend" and program.args[0] == Term(".Succ", (lemma.size,)):
            render = Rounds({}, "", "")
            render.names[hole] = show(Term(program.name, (var("limit"), *program.args[1:])))
            value = call(lemma.name + "_right", "limit", *map(show, args))
            before.append(f"def {name}_ready(+limit: Nat, {formal}) ->\n"
                          f"  {{{render.show(end)} == {value} : {kind}}}:\n  {{==}}")
            opening += f"  %{name}_ready({show(program.args[0])}, {names}) : {{{show(around(expanded))} == _ : {kind}}}\n"
    before += [
        f"def {name}_source({formal}) ->\n  {{{show(whole[side])} == {reached} : {kind}}}:\n"
        f"{opening}  {call(name + '_reached', *map(show, loops), names)}"]
    if machine is not None:
        state = origin.show(machine)
        before.append(f"def {name}_compiled({formal}) ->\n  {goal(state)}:\n  {{==}}")
        # Converting the source loops back from their variables has its
        # own fuel limit. Keep the final composition syntactic on both sides.
        before.append(f"def {name}_compared({formal}) ->\n  {{{state} == {reached} : {kind}}}:\n  {proof}")
        proof = call("Unfold.evaluated_sides", facing, show(whole[side]), state, reached,
                     f"{name}_compiled({names})", f"{name}_source({names})", f"{name}_compared({names})")
    else:
        proof = (f"%Equal.sym({kind},{show(whole[side])},{reached},{name}_source({names})) :\n"
                 f"    {goal('_')}\n  {proof}")
    return goal(show(whole[side])), [*text.definitions, *before], proof


def found_value(value):
    """What a read behind a check gives if the check holds: a row, or a difference that does not overflow."""
    if value.name == "Semantics_3a_within" and value.args[1].name == ".Semantics_3a_Good":
        return value.args[1]
    if value.name == "Semantics_3a_checked":
        return Term(".Semantics_3a_Good", (Term(".Semantics_3a_Word", value.args[1:]),))
    return None


# The test that is false whenever this one is true, and the lemma.
OPPOSITES = {"Cmp.is__lt": ("Cmp.is__ge", "not_below"), "Cmp.is__ge": ("Cmp.is__lt", "not_from"),
             "Cmp.is__gt": ("Cmp.is__le", "not_above"), "Cmp.is__le": ("Cmp.is__gt", "not_upto")}


class Apart(Unsupported):
    """Two programs that differ outside of their loops."""


class Branched:
    """The tests and rows that a source tree reads before its first loop.

    Each path to a loop gets a statement of its own. `ends` holds the model and the
    evaluated tree on this path, and `tree` and `env` the rest of the source tree.
    With `beyond`, a path goes on behind each loop and every other value that both
    programs bind. What follows is then compared for any such value, which `atoms` names.
    """

    def __init__(self, plan, left, tree, env, policy, beyond=False, atoms=()):
        self.steps, self.kind, self.parts, self.atoms = [], "leaf", [], atoms
        while True:
            if tree.name in proof_unfolding.INSIDE and tree.name != ".Goose_3a_Call":
                self.steps.append((proof_unfolding.INSIDE[tree.name], (*tree.args, env, policy)))
                tree = tree.args[-1]
                continue
            if tree.name == proof_unfolding.LET and not proof_unfolding.calls_first(tree):
                slot, first, rest = tree.args
                value = plan.normal(Term("Goose_3a_execute", (first, env, policy)))
                if value.name == ".Semantics_3a_Good":
                    self.steps.append(("let_good", (slot, first, rest, env, policy, value.args[0])))
                    tree, env = rest, Term(proof_unfolding.BIND, (slot, value, env))
                    continue
            break
        self.left, self.tree, self.env, self.policy = left, tree, env, policy
        self.ends = left, plan.normal(Term("Goose_3a_execute", (tree, env, policy)))
        # Behind its loops, a program can still differ in how it binds a value.
        if not any(t.name == "Goose_3a_descend" for t in terms(tree)) and (not beyond or self.ends[0] == self.ends[1]):
            return
        if tree.name == ".Goose_3a_If" and left.name == "Semantics_3a_choose" and left.args[0] == self.ends[1].args[0]:
            self.kind = "test"
            self.parts = [Branched(plan, x, t, env, policy, beyond, atoms) for x, t in zip(left.args[1:], tree.args[1:])]
        elif tree.name == proof_unfolding.LET and not proof_unfolding.calls_first(tree) and (good := found_value(value)) \
                and left.name == "Semantics_3a_chain" and left.args[0] == value:
            bound, after = left.args[1].args
            self.kind, self.row, self.bound, self.after = "row", value, bound, after
            here = Term(proof_unfolding.BIND, (slot, good, env))
            self.parts = [Branched(plan, numbered(plan.normal(replace(after, bound, good))), rest, here, policy, beyond, atoms)]
        elif beyond and tree.name == proof_unfolding.LET and not proof_unfolding.calls_first(tree) \
                and left.name in ("Semantics_3a_chain", "Semantics_3a_seq"):
            model, bound = left.args[0], var("held")
            looped = any(t.name == "Goose_3a_descend" for t in terms(value))
            if left.name == "Semantics_3a_chain":
                bound, after = left.args[1].args
            else:
                after = replace(left.args[1], model, bound)
            if not looped and model != value:
                return
            atom = f"a{len(atoms)}"
            good = Term(".Semantics_3a_Good", (var(atom),))
            # When a resize succeeds, only its own table changes.
            # Name that result, so the following scan can still use
            # the known rows of the other table.
            self.updated = False
            if plan.filling and not looped and model.name == "Semantics_3a_update":
                updated = plan.normal(Term(model.name, (good, *model.args[1:])))
                if updated.name == good.name:
                    good, self.updated = updated, True
            self.good = good
            self.kind, self.bound, self.after, self.binder = "value", bound, after, "S.chain" if left.name[-5:] == "chain" else "S.bind"
            # What the two programs bind, if a loop makes it.
            self.ends, self.value, self.looped = (model, value), value, looped
            here = Term(proof_unfolding.BIND, (slot, good, env))
            self.parts = [Branched(plan, numbered(plan.normal(replace(after, bound, good))), rest, here, policy, beyond, (*atoms, atom))]

    @classmethod
    def before_loops(cls, plan, params, left, source, beyond=False):
        tree, inputs, policy = source.args
        found = cls(plan, left, plan.normal(Term("Goose_3a_prepare", (tree, inputs))), plan.normal(inputs), policy, beyond)
        return found if found.kind != "leaf" else None

    def leaves(self):
        """The parts that compare loops, in the order of `parted`."""
        inside = [x for part in self.parts for x in part.leaves()]
        return [self] if self.kind == "leaf" else [self, *inside] if self.kind == "value" and self.looped else inside


def parted(plan, name, params, whole, source, branched, proofs):
    """Prove the statement path by path, see `Branched`."""
    show = Rounds({}, "", "").show
    formal, given = ", ".join(f"+{p}: {t}" for p, t in params.items()), ", ".join(params)
    before, proofs, numbers = [], iter(proofs), count()
    run = lambda tree, env: Term("Goose_3a_execute", (tree, env, branched.policy))
    equal = lambda a, b: f"{{{a} == {b} : S.Value}}"

    def step_input(word, args):
        if word == "let_good":
            return Term(proof_unfolding.LET, args[:3]), args[3]
        constructor = next(k for k, v in proof_unfolding.INSIDE.items() if v == word)
        return Term(constructor, args[:-2]), args[-2]

    def passed(part, to):
        proof = "{==}"
        continuation = show(part.tree), show(part.env)
        for word, args in reversed(part.steps):
            printed = list(map(show, args))
            if plan.filling:
                # The next step may use names for the remaining program
                # and the locals. Compare those before executing anything.
                if word == "let_good":
                    slot, _, rest, env, policy, a = printed
                    here = rest, f"G.Bind{{{slot},S.Good{{{a}}},{env}}}"
                else:
                    rest, env, policy = printed[-3:]
                    here = rest, env
                proof = call("Unfold.resumed", *here, *continuation, policy, to, "{==}", "{==}", proof)
                tree, _ = step_input(word, args)
                continuation = Rounds({}, "", "").plain(tree), env
            proof = call("Unfold." + word, *printed, to, *(["{==}"] if word == "let_good" else []), proof)
        return proof

    def visit(part):
        """The model on this path, and the check that it agrees with the tree from its first step."""
        index = next(numbers)
        known = {**params, **dict.fromkeys(part.atoms, "S.Atom")}
        formal, given = ", ".join(f"+{p}: {t}" for p, t in known.items()), ", ".join(known)
        case, start = f"{name}_case{index}", (part.steps[0][1] if part.steps else None)
        end = show(run(part.tree, part.env))
        if part.kind == "leaf":
            model = f"{name}_left{index}({given})"
            before.append(f"def {name}_left{index}({formal}) -> S.Value:\n  {show(part.left)}")
            whole_ = part.left, run(part.tree, part.env)
            _, laws, proof = joined(plan, case, known, whole_, part.ends[1], "S.Value", whole_[1], next(proofs), model)
            before.extend(laws)
        elif part.kind == "test":
            test = show(part.left.args[0])
            sides = [visit(x) for x in part.parts]
            models, starts, checks = zip(*sides)
            model, after = (f"S.choose({test}, {', '.join(x)})" for x in (models, starts))
            law = call("Unfold.chosen", *map(show, (*part.tree.args, part.env, part.policy)), test, *starts, after, *["{==}"] * 4)
            proof = (f"%Equal.sym(S.Value,{end},{after},{law}) :\n    {equal(model, '_')}\n"
                     f"  {call('Unfold.branches', test, *models, *starts, *checks)}")
        elif part.kind == "value":
            (inner,), (slot, first, rest) = part.parts, part.tree.args
            here, policy, bound = show(part.env), show(part.policy), part.bound.name[1:]
            before.append(f"def {name}_follow{index}({formal}, +{bound}: S.Value) -> S.Value:\n  {show(part.after)}")
            ran = f"+v => G.execute({show(rest)},G.Bind{{{show(slot)},v,{here}}},{policy})"
            again = show(plan.normal(Term("Goose_3a_replaces", (slot, first))))
            if plan.filling and part.looped:
                again = call("G.replaces", show(slot), show(first))
            sides = lambda value: (f"{part.binder}({value}, +v => {name}_follow{index}({given}, v))", f"S.stage({again},{value},{ran})")
            value = running = show(part.value)
            if part.looped:
                value, running = f"{name}_left{index}({given})", show(run(first, part.env))
                before.append(f"def {name}_left{index}({formal}) -> S.Value:\n  {show(part.ends[0])}")
                whole_ = part.ends[0], run(first, part.env)
                _, laws, same = joined(plan, f"{case}_bound", known, whole_, part.ends[1], "S.Value", whole_[1], next(proofs), value)
                before.extend([*laws, f"def {case}_same({formal}) ->\n  {equal(value, running)}:\n  {same}"])
            inside, begun, check = visit(inner)
            atom = inner.atoms[-1]
            good, (model, _) = sides(show(part.good)), sides(value)
            after = sides(running)[1]
            there, initial = "there", running
            rewrite = ""
            if part.updated:
                if plan.guarded_fill:
                    # Match the updated record before reducing the scan under
                    # its binding. The same value enters both continuations.
                    updated = call("S.update", f"S.Good{{{atom}}}", *map(show, part.value.args[1:]))
                    rewrite = (f"      %Equal.sym(S.Value,{updated},{show(part.good)},{{==}}) :\n"
                               f"        {equal(*sides('_'))}\n")
                there = call("S.update", "there", *map(show, part.value.args[1:]))
                initial = show(part.value.args[0])
            before.append(
                f"def {name}_there{index}({formal}, +there: S.Value) ->\n  {equal(*sides(there))}:\n  match there:\n"
                f"    case S.Fault{{}}: {{==}}\n    case S.Good{{+{atom}}}:\n"
                f"{rewrite}      %Equal.sym(S.Value,{good[1]},{begun},Unfold.bound({again},{show(part.good.args[0])},{show(slot)},{show(rest)},{here},{policy})) :\n"
                f"        {equal(good[0], '_')}\n"
                f"      %Equal.sym(S.Value,{good[0]},{inside},{name}_followed{index}({given}, {atom})) :\n        {equal('_', begun)}\n"
                f"      {check}")
            before.insert(-1, f"def {name}_followed{index}({formal}, +{atom}: S.Atom) ->\n  {equal(good[0], inside)}:\n  {{==}}")
            law = call("Unfold.let_open", *map(show, (slot, first, rest, part.env, part.policy)), running, after, "{==}", "{==}")
            proof = f"{name}_there{index}({given}, {initial})"
            if part.looped:
                proof = (f"%Equal.sym(S.Value,{value},{running},{case}_same({given})) :\n"
                         f"    {equal(sides('_')[0], after)}\n  {proof}")
            proof = f"%Equal.sym(S.Value,{end},{after},{law}) :\n    {equal(model, '_')}\n  {proof}"
        else:
            (inner,), (slot, first, rest) = part.parts, part.tree.args
            there, value = map(show, part.row.args)
            inside, begun, check = visit(inner)
            bound = part.bound.name[1:]
            body = f"{name}_follow{index}({given}, "
            before.append(f"def {name}_follow{index}({formal}, +{bound}: S.Value) -> S.Value:\n  {show(part.after)}")
            here, policy = show(part.env), show(part.policy)
            ran = f"+v => G.execute({show(rest)},G.Bind{{{show(slot)},v,{here}}},{policy})"
            again = show(plan.normal(Term("Goose_3a_replaces", (slot, first))))
            checked = "S." + part.row.name.removeprefix("Semantics_3a_")
            sides = lambda ok: (f"S.chain({checked}({ok},{value}), +v => {body}v))", f"S.stage({again},{checked}({ok},{value}),{ran})")
            model, after = sides(there)
            yes = sides("True{}")
            atom = show(found_value(part.row).args[0])
            if Rounds.share_bound:
                # Unfold.found returns a literal Bind. The continuation
                # often names that environment. Compare them before the
                # kernel can run the call under the binding.
                tree_, env_ = step_input(*inner.steps[0]) if inner.steps else (inner.tree, inner.env)
                bound_env = f"G.Bind{{{show(slot)},S.Good{{{atom}}},{here}}}"
                raw = call("G.execute", show(rest), bound_env, policy)
                bridge = call("Unfold.spelled", show(tree_), show(env_), show(rest), bound_env,
                              policy, raw, "{==}", "{==}", "{==}")
                check = call("Equal.trans", "S.Value", inside, begun, raw, check, bridge)
                begun = raw
            before.append(
                f"def {name}_there{index}({formal}, +there: Bool) ->\n  {equal(*sides('there'))}:\n  match there:\n"
                f"    case False{{}}: {{==}}\n    case True{{}}:\n"
                f"      %Equal.sym(S.Value,{yes[1]},{begun},Unfold.found({again},{atom},{show(slot)},{show(rest)},{here},{policy})) :\n"
                f"        {equal(yes[0], '_')}\n"
                f"      %Equal.sym(S.Value,{yes[0]},{inside},{name}_followed{index}({given})) :\n        {equal('_', begun)}\n"
                f"      {check}")
            before.insert(-1, f"def {name}_followed{index}({formal}) ->\n  {equal(yes[0], inside)}:\n  {{==}}")
            law = call("Unfold.let_open", *map(show, (slot, first, rest, part.env, part.policy, part.row)), after, "{==}", "{==}")
            proof = (f"%Equal.sym(S.Value,{end},{after},{law}) :\n    {equal(model, '_')}\n"
                     f"  {name}_there{index}({given}, {there})")
        if part.steps:
            begun = show(run(*step_input(*part.steps[0])))
            proof = (f"%Equal.sym(S.Value,{begun},{end},{passed(part, end)}) :\n    {equal(model, '_')}\n  {proof}")
        else:
            begun = end
        before.append(f"def {case}_agrees({formal}) ->\n  {equal(model, begun)}:\n  {proof}")
        return model, begun, f"{case}_agrees({given})"

    tree, inputs, policy = source.args
    expanded = plan.normal(Term("Goose_3a_prepare", (tree, inputs)))
    steps = {} if Rounds.share_bound or plan.comparison_width else None
    before += expand(plan, name + "_expanded", params, tree, inputs, expanded, show, shared=steps)
    model, begun, check = visit(branched)
    if steps is not None:
        plan.expansions[tuple(params.items()), tree, inputs, policy, expanded] = name + "_expanded", steps
    env = plan.normal(inputs)
    raw, middle = show(source), show(run(expanded, inputs))
    unfolded = f"Unfold.evaluated({show(tree)},{show(inputs)},{show(policy)},{show(expanded)},{name}_expanded({given}))"
    entry = f"Unfold.entered({show(expanded)},{show(inputs)},{show(env)},{show(policy)},{begun},{{==}},{{==}})"
    before.append(f"def {name}_begun({formal}) ->\n  {equal(show(whole[0]), model)}:\n  {{==}}")
    proof = (f"%Equal.sym(S.Value,{raw},{middle},{unfolded}) :\n    {equal(show(whole[0]), '_')}\n"
             f"  %Equal.sym(S.Value,{middle},{begun},{entry}) :\n    {equal(show(whole[0]), '_')}\n"
             f"  %Equal.sym(S.Value,{show(whole[0])},{model},{name}_begun({given})) :\n    {equal('_', begun)}\n"
             f"  {check}")
    return equal(show(whole[0]), raw), before, proof


def joined(plan, name, params, whole, right, kind, source, parts, named=None):
    """Prove the statement from the equal values of its loops, see `pieces`.

    The kernel runs both sides unless they are the same text. So each program and
    what follows the loops get a name, and a loop of the source tree is a variable
    until the names agree. With `named`, the name of the left program, the tree has
    its loops already.
    """
    show = Rounds({}, "", "").show
    pieces, after = parts
    tree, inputs, policy = source.args
    expanded = tree if named else plan.normal(Term("Goose_3a_prepare", (tree, inputs)))
    begin = named or show(whole[0])
    loops = {}

    def stop(part):
        if part.name == "Goose_3a_descend":
            return loop_name(loops, part)
        return None

    def close(term):
        return rebuilt(term, stop=stop)

    start = close(expanded)
    names = list(params)
    typed = lambda types: ", ".join(f"+{p}: {t}" for p, t in types.items())
    formal = typed(params)
    before, models, trees, facts = [], [], [], []
    for k, (value, model, tree_, proof, loop) in enumerate(pieces):
        known = {u: "S.Value" for u, *_ in pieces[:k]}
        body = close(tree_)
        used = {v.name[1:]: "G.Expr" for v in loops.values() if v.name[1:] in variables(body)}
        shown = {v.name[1:]: show(t) for t, v in loops.items()}
        limits = {"turns": "Nat"} if loop else {}
        bounds = [show(loop.args[0])] if loop else []
        compared = {**shown, loops[loop].name[1:]: show(Loop.any_rounds(loop))} if loop else shown
        args = typed({**params, **known, **limits})
        before += [f"def {name}_model{k}({args}) -> S.Value:\n  {show(model)}",
                   f"def {name}_tree{k}({typed({**used, **params, **known})}) -> S.Value:\n  {show(body)}",
                   f"def {name}_equal{k}({args}) ->\n"
                   f"  {{{call(f'{name}_model{k}', *names, *known, *limits)} =="
                   f" {call(f'{name}_tree{k}', *(compared[v] for v in used), *names, *known)} : S.Value}}:\n  {proof}"]
        models.append(lambda *values, k=k, bounds=bounds: call(f"{name}_model{k}", *names, *values, *bounds))
        trees.append(lambda *values, k=k, used=used, shown=shown, closed=False: call(
            f"{name}_tree{k}", *(v if closed else shown[v] for v in used), *names, *values))
        facts.append(lambda *values, k=k, bounds=bounds: call(f"{name}_equal{k}", *names, *values, *bounds))
    if len(loops) != len([t for t in terms(start) if t.name.startswith("$loop")]):
        raise Unsupported(f"{name}: a loop of the tree is not in its value")
    before.append(f"def {name}_after({typed({**params, **{u: 'S.Value' for u, *_ in pieces}})}) -> {kind}:\n  {show(after)}")

    def value(runs, begun=(), **options):
        """What follows the loops, with the values of the loops from the given programs."""
        values = list(begun)
        for run in runs[len(values):]:
            values.append(run(*values, **options))
        return call(name + "_after", *names, *values)

    reached = value(trees)
    variables_ = "".join(f"+{v.name[1:]}: G.Expr, " for v in loops.values())
    if not named:
        before += expand(plan, name + "_expanded", params, tree, inputs, expanded, show)
    around = lambda t: show(replace(whole[1], source, Term("Goose_3a_execute", (t, inputs, policy))))
    given = ", ".join(names)
    evaluation = f"Unfold.evaluated({show(tree)},{show(inputs)},{show(policy)},{show(expanded)},{name}_expanded({given}))"
    steps, values = [], []
    for k in range(len(pieces)):
        model, run, fact = (f(*values) for f in (models[k], trees[k], facts[k]))
        steps.append(f"  %Equal.sym(S.Value,{model},{run},{fact}) :\n    {{{value(models, [*values, '_'])} == {reached} : {kind}}}\n")
        values.append(run)
    called = whole[1] == source and proof_unfolding.calls_first(start)
    repeated = Rounds.share_bound and named and loops and called
    if repeated:
        before.append(f"def {name}_reached_start({variables_}{formal}) -> G.Expr:\n  {show(start)}")
        before += run_prefix(plan, name + "_reached", params, loops, start, inputs, policy, value(trees, closed=True))
    elif called:
        before += proof_unfolding.reached(name + "_reached", {**{v.name[1:]: "G.Expr" for v in loops.values()}, **params},
                                          start, inputs, policy, value(trees, closed=True), plan.normal, show)
    else:
        before.append(f"def {name}_reached({variables_}{formal}) ->\n  {{{around(start)} == {value(trees, closed=True)} : {kind}}}:\n  {{==}}")
    unfolded = "" if named else f"  %Equal.sym({kind},{show(whole[1])},{around(expanded)},{evaluation}) :\n    {{_ == {reached} : {kind}}}\n"
    source_goal = f"def {name}_source({formal}) ->\n  {{{show(whole[1])} == {reached} : {kind}}}:\n"
    applied = call(name + "_reached", *map(show, loops), *names)
    if repeated:
        begun = call(name + "_reached_start", *map(show, loops), *names)
        applied = call("Unfold.spelled", show(tree), show(inputs), begun, show(inputs), show(policy),
                       reached, "{==}", "{==}", applied)
    before += [
        f"{source_goal}{unfolded}  {applied}",
        f"def {name}_begun({formal}) ->\n  {{{begin} == {value(models)} : {kind}}}:\n  {{==}}",
        f"def {name}_joined({formal}) ->\n  {{{value(models)} == {reached} : {kind}}}:\n{''.join(steps)}  {{==}}"]
    proof = (f"%Equal.sym({kind},{show(whole[1])},{reached},{name}_source({given})) :\n    {{{begin} == _ : {kind}}}\n"
             f"  %Equal.sym({kind},{begin},{value(models)},{name}_begun({given})) :\n    {{_ == {reached} : {kind}}}\n"
             f"  {name}_joined({given})")
    return f"{{{begin} == {show(whole[1])} : {kind}}}", before, proof


def forget(lemmas, index):
    """Drop the statements about inner loops, which use the old statement about the outer one."""
    for inner in [k for k, v in lemmas.items() if index in v.outer]:
        del lemmas[inner]


def stated(plan, lemma):
    """The text of a statement about all rounds, with the definitions of its parts."""
    whole = Rounds({"n": "Nat", **lemma.params}, lemma.name + "_side", "", plan.book.types)
    # Keep the environment spelled exactly as in the one-round rewrites.
    # Otherwise conversion may first run the entire symbolic program.
    whole.spelled = plan.alone or Rounds.whole or plan.explicit_turns
    if plan.comparison_width and not lemma.outer and lemma.name.startswith("calls") and any(
            t.name == "Goose_3a_descend" and t.args[0] == plan.comparison_limit
            for side in lemma.sides for t in terms(side)):
        # The turn proof must start with the same spelling of the source.
        whole.spelled = True
    # What a side waits for stands in it once, and the proof of a round spells it in the same way.
    whole.sharing = plan.narrow and not whole.spelled
    for s in lemma.sides:
        whole.count(s)
    for s in lemma.sides:
        whole.show(s)
    return whole


def statement(plan, lemma, kind, named=False):
    whole = stated(plan, lemma)
    places = not named and plan.narrow and lemma.values()
    if places:
        return "\n\n".join(stated_values(lemma, kind, places, whole))
    goal = f"{{{whole.show(lemma.sides[0])} == {whole.show(lemma.sides[1])} : {kind}}}"
    formal = ", ".join(f"+{p}: {t}" for p, t in lemma.params.items())
    if lemma.source_form:
        # Compare the source before opening the outer budget. Its shared
        # field projections otherwise unfold the first round repeatedly.
        actual = whole.show(lemma.sides[1])
        whole.definitions.append(f"def {lemma.name}_form(+n: Nat, {formal}) ->\n"
                                 f"  {{{lemma.source_form} == {actual} : {kind}}}:\n  {{==}}")
    if named:
        # The evaluation of the source tree has to reach this very term.
        loops = lemma.sized.loops if lemma.sized else {}
        programs = {x.name[1:]: "G.Expr" for x in loops.values()}
        formals = "".join(f", +{p}: {t}" for p, t in programs.items())
        scope = {"n": "Nat", **lemma.params, **programs} if programs else {}
        right = Rounds(scope, "", "").show(lemma.sized.body if loops else lemma.sides[1])
        whole.definitions.append(f"def {lemma.name}_right(+n: Nat, {formal}{formals}) -> {kind}:\n  {right}")
        goal = f"{{{whole.show(lemma.sides[0])} == {call(lemma.name + '_right', 'n', *lemma.params, *map(whole.show, loops))} : {kind}}}"
    return "\n\n".join([*whole.definitions, f"def {lemma.name}_goal(+n: Nat, {formal}) -> Data:\n  {goal}"])


def next_round(term):
    """The source tree of a loop with a round to go, if a term runs it."""
    if term.name == "Goose_3a_execute" and term.args[0].name == "Goose_3a_descend" and term.args[0].args[0].name == ".Succ":
        return term.args[0]
    return None


def stated_values(lemma, kind, places, whole):
    """A statement whose values are definitions, and the law that puts equal values in their places."""
    formal = lambda params: ", ".join(f"+{p}: {t}" for p, t in params.items())
    goal = lambda sides, show: f"{{{show(sides[0])} == {show(sides[1])} : {kind}}}"
    calls = {}
    for k, (place, type_) in enumerate(places.items()):
        term = lemma.sides[place[0]].args[place[1]]
        used = {p: t for p, t in lemma.params.items() if p in variables(term)}
        whole.definitions.append(f"def {lemma.name}_at{k}({formal(used)}) -> {type_}:\n  {whole.show(term)}")
        calls[place] = call(f"{lemma.name}_at{k}", *used)
    olds, news = ({place: var(f"{x}{k}") for k, place in enumerate(places)} for x in ("old", "new"))
    kinds = {f"{x}{k}": t for x in ("old", "new") for k, t in enumerate(places.values())}
    text = Rounds({"n": "Nat", **lemma.params, **kinds}, "", "", whole.types)
    parts = placed(lemma.sides, olds)
    rest = {p: t for p, t in lemma.params.items() if p in set().union(*map(variables, parts))}
    shown = goal(parts, text.show)
    for place, x in olds.items():
        shown = re.sub(rf"\b{x.name[1:]}\b", lambda _: calls[place], shown)
    steps = "".join(f"  %same{k} : {goal(placed(lemma.sides, {**dict(list(olds.items())[:k]), place: var('_'), **dict(list(news.items())[k + 1:])}), text.show)}\n"
                    for k, place in enumerate(places))
    equal = ", ".join(f"same{k}: {{old{k} == new{k} : {t}}}" for k, t in enumerate(places.values()))
    return [*whole.definitions, f"def {lemma.name}_goal(+n: Nat, {formal(lemma.params)}) -> Data:\n  {shown}",
            f"def {lemma.name}_moved(+n: Nat, {formal({**rest, **kinds})}, {equal}, made: {goal(parts, text.show)}) ->\n"
            f"  {goal(placed(lemma.sides, news), text.show)}:\n{steps}  made"]


def moved(lemma, show, rounds, given, sides, proof, back=False):
    """Use that law for the values in two sides, or `back` for the values of the statement."""
    places = lemma.values()
    fixed = set().union(*map(variables, placed(lemma.sides, dict.fromkeys(places, Term("#", (0,))))))
    olds = []
    for k, place in enumerate(places):
        free = variables(lemma.sides[place[0]].args[place[1]])
        olds.append(call(f"{lemma.name}_at{k}", *(show(given[p]) for p in lemma.params if p in free)))
    news = [show(sides[k].args[i]) for k, i in places]
    if back:
        olds, news = news, olds
    return call(f"{lemma.name}_moved", show(rounds), *(show(given[p]) for p in lemma.params if p in fixed), *olds, *news, *["{==}"] * len(places), proof)


def literal_turn(plan, sides, expr, after, scope, name, kind):
    """Prove a single turn before substituting the program for the next turn.

    Rebinding every local at each early return otherwise copies the whole
    loop into every lookup while the kernel compares the two executions.
    """
    show = Rounds({}, "", "").show
    definitions = []
    step = expr.args[0]
    _, links, body = step.args
    tail = Term(step.name, (step.args[0].args[0], links, body))
    plugged = Term("Goose_3a_plug", (body, links, var("next")))
    opened = plan.normal(Term(".Goose_3a_Block", (plugged,)))
    # A following loop is another continuation. In particular its
    # fuel may already start with Succ, so leave that program open too.
    programs = {"next": tail}
    following = {t for t in terms(after) if t.name == "Goose_3a_descend"}
    for t in terms(opened):
        if t in following and t not in programs.values():
            programs[f"next{len(programs)}"] = t

    def held(t):
        for arg, program in programs.items():
            t = replace(t, program, var(arg))
        return t

    run = replace(expr, step, held(opened))
    reached = show(held(after))
    used = {p: ty for p, ty in scope.items() if p in variables(expr)}
    params = ", ".join(f"+{p}: {ty}" for p, ty in used.items())
    inside = name + "_inside"
    more = "".join(f", +{p}: G.Expr" for p in programs)
    definitions.extend(proof_unfolding.reached(inside, {**used, **dict.fromkeys(programs, "G.Expr")}, *run.args,
                                              reached, plan.normal, show, once=True, share=True))
    definitions += [
        f"def {name}({params}{more}) ->\n"
        f"  {{{reached} == {show(run)} : S.Value}}:\n"
        f"  Equal.sym(S.Value, {show(run)}, {reached}, {call(inside, *used, *programs)})",
        f"def {name}_tree({params}) ->\n"
        f"  {{{show(replace(opened, var('next'), tail))} == {show(step)} : G.Expr}}:\n  {{==}}"]

    def goal(t):
        left, right = (show(replace(side, t, var("_"))) for side in sides)
        return f"{{{left} == {right} : {kind}}}"

    return definitions, (f"%{call(name + '_tree', *used)} : {goal(step)}\n  "
                         f"%{call(name, *used, *map(show, programs.values()))} : {goal(expr)}")


def open_round(plan, lemma, rest, kind, proof):
    """Expose the current rounds in a statement before applying its induction step."""
    fuel = Term(".Succ", (var(rest),))
    sides = [substitute(s, {"n": fuel}) for s in lemma.sides]
    definitions, steps = [], []
    for expr in dict.fromkeys(t for side in sides for t in terms(side)):
        if expr.name != "Goose_3a_execute" or expr.args[0].name != "Goose_3a_descend":
            continue
        step = expr.args[0]
        if step.args[0] != fuel:
            continue
        if not (plan.mixed_tables or plan.leading_walk or any(t.name == MAGNITUDE for t in terms(step))):
            continue
        after = plan.normal(expr)
        scope = {rest: "Nat", **lemma.params}
        extra, opened = literal_turn(plan, sides, expr, after, scope, f"{lemma.name}_turn{len(steps)}", kind)
        definitions.extend(extra)
        steps.append(opened)
        sides = [replace(s, expr, after) for s in sides]
    return definitions, "\n  ".join([*steps, proof])


def comparison_round(plan, lemma, rest, kind, proof, search):
    """Expose the current outer round while the byte comparison's budget is open.

    The body also occurs in the next outer round. Prove the substitution on
    that syntax tree, where conversion does not execute the comparison.
    """
    fuel = Term(".Succ", (var(rest),))
    count = plan.comparison_limit
    sides = [substitute(s, {"n": fuel}) for s in lemma.sides]
    scope = {rest: "Nat", **lemma.params}
    whole = Rounds({}, "", "")
    whole.names = dict(search.text.names)
    initial = Rounds({}, "", "")
    show = initial.show
    forwarding = search.comparison_steps.get(proof)
    symbolic = Rounds({}, "", "")
    definitions, steps = [], []
    for expr in dict.fromkeys(t for side in sides for t in terms(side)):
        if expr.name != "Goose_3a_execute" or expr.args[0].name != "Goose_3a_descend":
            continue
        step = expr.args[0]
        if step.args[0] != fuel:
            continue
        body = step.args[2]
        nested = [t for t in terms(body) if t.name == "Goose_3a_descend" and t.args[0] == count]
        if not nested or variables(body):
            continue
        after = plan.normal(expr)
        if not any(t in nested for t in terms(after)):
            continue
        used = {p: ty for p, ty in scope.items() if p in variables(expr)}
        params = ", ".join(f"+{p}: {ty}" for p, ty in used.items())
        name = f"{lemma.name}_turn{len(steps)}"

        def lifted(t):
            for inner in nested:
                t = replace(t, inner, Term(inner.name, (var("passes"), *inner.args[1:])))
            return t

        opened = Rounds({}, "", "")
        opened.names = dict(search.text.names)
        origin = Rounds({}, "", "")
        origin.names[lifted(body)] = opened.names[lifted(body)] = call(name + "_body", "passes")

        def equality(left, right, ty="S.Value"):
            return f"{{{left} == {right} : {ty}}}"

        def hole(t):
            printer = whole if t == after else initial
            return printer.show(replace(t, body, var("_")))

        # Field updates can repeat a result in several continuations.
        # Keep its aliases behind a single named result.
        if forwarding:
            state = name + "_state"
            value = lifted(replace(after, body, var("program")))
            definitions.append(f"def {state}({params}, +passes: Nat, +program: G.Expr) -> S.Value:\n  {show(value)}")
            visible = call(state, *used, show(count), show(body))
            symbolic.names[after] = call(state, *used, "passes", show(body))
            before = call(state, *used, show(count), "_")
            inside = call(state, *used, "passes", call(name + "_body", "passes"))
        else:
            visible, before = whole.show(after), hole(after)
            inside = opened.show(lifted(after))

        definitions += [
            f"def {name}_body(+passes: Nat) -> G.Expr:\n  {show(lifted(body))}",
            f"def {name}_open({params}, +passes: Nat) ->\n"
            f"  {equality(inside, origin.show(lifted(expr)))}:\n  {{==}}",
            f"def {name}_tree() ->\n"
            f"  {equality(call(name + '_body', show(count)), show(body), 'G.Expr')}:\n  {{==}}",
            f"def {name}({params}) ->\n"
            f"  {equality(visible, show(expr))}:\n"
            f"  %{name}_tree() : {equality(before, hole(expr))}\n"
            f"  {call(name + '_open', *used, show(count))}"]
        left, right = (show(replace(side, expr, var("_"))) for side in sides)
        steps.append(f"%{call(name, *used)} : {equality(left, right, kind)}")
        initial.names[after] = visible
        sides = [replace(s, expr, after) for s in sides]
    if steps and forwarding:
        opened, binders, args, shown, machine = forwarding
        turn = lemma.name + "_apply"
        left, right = map(symbolic.show, sides)
        definitions.append(f"def {turn}({', '.join(binders)}) ->\n  {equality(machine or left, right, kind)}:\n  {opened}")
        proof = call(turn, *[{"passes": shown, "extent": "{==}"}.get(a, a) for a in args])
        if lemma.name.startswith("runs") and not plan.narrow:
            lemma.source_form = show(lemma.sides[1])
            form = call(lemma.name + "_form", show(fuel), *lemma.params)
            steps.insert(0, f"%{form} : {equality(left, '_', kind)}")
    return definitions, "\n  ".join([*steps, proof])


def one_round(plan, lemma, rest, kind, proof, search):
    """Run the next round of a source loop once, if what follows repeats its value."""
    if plan.explicit_turns:
        return open_round(plan, lemma, rest, kind, proof)
    if plan.comparison_limit and lemma.name.startswith(("same", "calls", "runs")):
        return comparison_round(plan, lemma, rest, kind, proof, search)
    if not Rounds.whole or lemma.index == 0:
        return [], proof
    text = Rounds({}, "", "")
    left, right = (substitute(s, {"n": Term(".Succ", (var(rest),))}) for s in lemma.sides)
    text.count(right)
    repeated = [t for t, uses in text.uses.items() if uses > 1 and t.name == "Goose_3a_execute"
                and t.args[0].name == "Goose_3a_descend" and t.args[0].args[0] == Term(".Succ", (var(rest),))]
    types, rounds = {rest: "Nat", **lemma.params}, []
    for loop in repeated:
        name = f"{lemma.name}_round{len(rounds)}"
        after = plan.normal(loop)
        used = {p: t for p, t in types.items() if p in variables(loop)}
        formal = ", ".join(f"+{p}: {t}" for p, t in used.items())
        rounds.append(f"def {name}({formal}) ->\n  {{{text.show(loop)} == {text.show(after)} : S.Value}}:\n  {{==}}")
        goal = f"{{{text.show(left)} == {text.show(replace(right, loop, var('_')))} : {kind}}}"
        proof = f"%Equal.sym(S.Value,{text.show(loop)},{text.show(after)},{call(name, *used)}) :\n    {goal}\n  {proof}"
        right = replace(right, loop, after)
    return rounds, proof


def stated_record(text, left, right, proof):
    """Match the literal record of the statement before comparing repeated source calls."""
    rows = [part for part in terms(right) if part.name == proof_digits.GOOD
            and part.args[0].name == ".Semantics_3a_Field" and part in text.names]
    if len(rows) != 1:
        return proof
    row, = rows
    show = Rounds({}, "", "").show
    literal, shared = show(row), text.names[row]
    if literal == shared:
        return proof
    # Without the rewrite the kernel executes the entire loop on both
    # spellings of the row each time the source reads its answer.
    exposed = show(replace(right, row, var("_")))
    return (f"%Equal.sym(S.Value,{literal},{shared},{{==}}) :\n"
            f"    {{{text.show(left)} == {exposed} : S.Value}}\n  {proof}")


def turn(plan, lemmas, key, kind):
    """One round, given the same statement about the rounds that are left."""
    lemma = lemmas[key]
    if plan.shared_entry and kind == "Bool" and lemma.name.startswith("asks_"):
        if aligned := proof_guards.shared_walk(lemma, Rounds({}, "", "").show):
            return aligned, {}, None
    name, rest = lemma.name, f"r{lemma.index}"
    by_index = {x.index: x for x in lemmas.values()}
    facts = outer_facts(by_index, lemma)
    clear = {size: f"clear{i}" for i, size in enumerate(sizes(by_index))}
    last = Loop(plan, lemma.params, name + "_last", kind, lemmas, tuple(lemma.outer))
    search = Loop(plan, {rest: "Nat", **lemma.params}, name + "_next", kind, lemmas, (lemma.index, *lemma.outer))
    last.clear, search.clear = dict(clear), dict(clear)
    here = ", ".join(lemma.params)
    begun = [substitute(s, {"n": Term(".Succ", (var(rest),))}) for s in lemma.sides]
    record = plan.revising_scan and kind == "S.Value"
    if plan.narrow or (record and begun[0].name != LOOPED):
        # The kernel runs two programs that differ in the name of a part. So the round is spelled as in the statement.
        whole = stated(plan, lemma)
        texts = {**whole.names, **{t: whole.show(t) for side in lemma.sides for t in (side, *side.args) if t.args}}
        search.text.names = {substitute(term, {"n": Term(".Succ", (var(rest),))}): re.sub(r"\bn\b", f"1n+{rest}", text) for term, text in texts.items()}
        search.text.pinned = set(search.text.names)
    proof = search.prove(*map(plan.normal, begun))
    # Expanding a record setter in one step repeats its entire run
    # at each place that the next guard reads a field.
    # The delegated callee also projects the result of the same walk
    # more than once. Reduce each program separately in the round step.
    if (plan.hidden or plan.narrow or plan.delegated_writer or record
            or (plan.byte_scan and not lemma.outer and name.startswith("runs_"))):
        proof = search.by_side(begun, list(map(plan.normal, begun)), proof)
        if record and begun[0].name == LOOPED:
            proof = stated_record(search.text, *begun, proof)
    if plan.narrow and lemma.values():
        proof = moved(lemma, search.text.show, Term(".Succ", (var(rest),)), {p: var(p) for p in lemma.params}, begun, proof, True)
    if lemma.counter:
        never = f"Rec.never(b{lemma.index})" if lemma.way == "falls" else f"b{lemma.index}"
        if lemma.way == "closes":
            ends = ", ".join(map(Rounds(lemma.params, "", "").show, (lemma.floor, lemma.size)))
            never = f"Closing.none({lemma.counter}, {ends}, b{lemma.index})"
        base = f"Empty.absurd({name}_goal(0n, {here}), {never})"
    else:
        base = last.prove(*(plan.normal(substitute(s, {"n": Term("#", (0,))})) for s in lemma.sides))
    rounds, proof = one_round(plan, lemma, rest, kind, proof, search)
    # An inner loop can still show that this one has an index.
    error = search.failed or last.failed
    formal = ", ".join(f"+{p}: {t}" for p, t in lemma.params.items())
    show = Rounds(lemma.params, "", "").show
    fixed = "".join(f", +{n}: {{Z.high(63n,{show(size)}) == False{{}} : Bool}}" for size, n in clear.items())
    fixed += "".join(f", {n}: {t}" for n, t in granted(plan.given).items())
    given = lambda rounds: "".join(f", {'+' if n in many else ''}{n}: {t}" for n, t in {**own_facts(lemma, rounds), **facts}.items())
    many = copied(by_index)
    moving = [*own_facts(lemma, rest), *facts]
    again = "".join(f"{x} => " for x in [*lemma.open, *moving]) + call(name, rest, here, *clear.values(), *plan.given.values(), *moving)
    text = "\n\n".join([
        *last.text.definitions, *last.helpers, *search.text.definitions, *search.helpers, *rounds,
        f"def {name}_level(+{rest}: Nat, {formal}{fixed}, h{lemma.index}: {hypothesis(by_index, lemma, rest)}"
        f"{given(f'1n+{rest}')}) ->\n  {name}_goal(1n+{rest}, {here}):\n  {proof}",
        f"def {name}(n: Nat, {formal}{fixed}{given('n')}) -> {name}_goal(n, {here}):\n  match n:\n"
        f"    case 0n: {base}\n"
        f"    case 1n+ +{rest}: {call(name + '_level', rest, here, *clear.values(), *plan.given.values(), again, *moving)}"])
    return text, {**last.used, **search.used}, error


EXTRA = """
def flag(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def present(r: Maybe<&2,Bool>) -> Bool:
  match r:
    case Some{_}: True{}
    case None{}: False{}
"""
HELPERS = """
def excluded(b: Bool) -> Rec.Yes(Rec.unless(b,True{})):
  match b:
    case True{}: {==}
    case False{}: {==}

def given(+r: Maybe<&2,Bool>, +b: Bool, on: Rec.Yes(b), ok: Rec.Yes(Rec.unless(present(r),Bool.not(b)))) ->
  (&a: Bool -> {r == Some{a} : Maybe<&2,Bool>}):
  match r b:
    case Some{+a} _: (a,{==})
    case None{} True{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(ok))
    case None{} False{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(on))

def answered(+r: Maybe<&2,Bool>, ok: Rec.Yes(present(r))) -> (&a: Bool -> {r == Some{a} : Maybe<&2,Bool>}):
  match r:
    case Some{+a}: (a,{==})
    case None{}: Empty.absurd((&a: Bool -> {None{} == Some{a} : Maybe<&2,Bool>}),Rec.never(ok))

def allows(+v: S.Value, ok: {v == S.bit(True{}) : S.Value}) -> Rec.Yes(flag(v)):
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : Rec.Yes(flag(_))
  {==}
"""

# The two representations of a frame copy agree, including on an empty
# table, where ones_in deliberately avoids computing the maximum.
PLACED_ROW = """
def saved_ones(+xs:List<&2,List<&2,Nat>>, +i:Nat, +c:Nat, +n:Nat) ->
  {S.replaced(xs,i,c,Z.mask(n)) == S.replaced(xs,i,c,S.ones_in(xs,n)) : List<&2,List<&2,Nat>>}:
  match xs i:
    case Nil{} 0n: {==}
    case Nil{} 1n+t: {==}
    case h <> t 0n: {==}
    case h <> t 1n+j: {==}

def placed_values(cells:List<&2,S.Cell>, +i:Nat, +xs:List<&2,List<&2,Nat>>, +c:Nat) ->
  {W.placed_numbers(S.materialize(cells),i,xs,c) == W.placed_row(cells,i,xs,c) : List<&2,List<&2,Nat>>}:
  match cells:
    case Nil{}: {==}
    case S.Scalar{x} <> t:
      placed_values(t,i,S.replaced(xs,i,c,x),1n+c)
    case S.PowerCell{n} <> t:
      placed_values(t,i,S.replaced(xs,i,c,Z.weight(n)),1n+c)
    case S.NegativePower{n} <> t:
      placed_values(t,i,S.replaced(xs,i,c,B.boundary(True{},n)),1n+c)
    case S.Ones{+n} <> +t:
      %saved_ones(xs,i,c,n) :
        {W.placed_numbers(S.materialize(t),i,S.replaced(xs,i,c,Z.mask(n)),1n+c)
          == W.placed_row(t,i,_,1n+c) : List<&2,List<&2,Nat>>}
      placed_values(t,i,S.replaced(xs,i,c,Z.mask(n)),1n+c)
"""

LITERAL_BYTES = """
# A checked token view of the literal's size contains every compared byte.
def byte_inside(i: Nat, hi: Nat, n: Nat, end: Rec.Flag(Nat.is_le(hi,n)), at: Z.Below(i,hi)) ->
  {True{} == Nat.is_lt(i,n) : Bool}:
  match i hi n:
    case _ 0n _: match at:
    case _ 1n+h 0n: match end:
    case 0n 1n+h 1n+k: {==}
    case 1n+j 1n+h 1n+k: byte_inside(j,h,k,end,at)

def byte_offset(lo: Nat, hi: Nat, n: Nat, +i: Nat, end: Rec.Flag(Nat.is_le(hi,n)),
                at: Z.Below(i,Nat.sub(hi,lo))) ->
  {True{} == Nat.is_lt(Nat.add(lo,i),n) : Bool}:
  match lo hi n:
    case 0n 0n +size: byte_inside(i,0n,size,end,at)
    case 0n 1n+h +size: byte_inside(i,1n+h,size,end,at)
    case 1n+l 0n +size: Empty.absurd({True{} == Nat.is_lt(Nat.add(1n+l,i),size) : Bool},B.impossible(i,at))
    case 1n+l 1n+h 0n: match end:
    case 1n+l 1n+h 1n+k: byte_offset(l,h,k,i,end,at)

def literal_byte(+lo: Nat, +hi: Nat, +n: Nat, +i: Nat, +size: Nat,
                 end: {True{} == Nat.is_le(hi,n) : Bool},
                 len: {True{} == Nat.is_eq(Nat.sub(hi,lo),size) : Bool},
                 at: Z.Below(i,size)) ->
  {True{} == Nat.is_lt(Nat.add(lo,i),n) : Bool}:
  byte_offset(lo,hi,n,i,%end : Rec.Flag(_) Unit{},
    %Count.equal(Nat.sub(hi,lo),size,Equal.sym(Bool,True{},Nat.is_eq(Nat.sub(hi,lo),size),len)) :
      Z.Below(i,_) at)
"""

# What an earlier read shows about the sign of its index.
SIGNS = """
def not_less(+c: Cmp, sign: {Cmp.is_lt(c) == False{} : Bool}) -> {True{} == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: sign
    case EQ{}: {==}
    case GT{}: {==}

def above(+inside: Bool, +lo: Cmp, +hi: Cmp, sign: {Cmp.is_lt(lo) == False{} : Bool}, valid: H.Covered(inside,lo,hi)) ->
  H.Covered(inside,GT{},hi):
  match inside lo hi:
    case True{} _ _: Unit{}
    case False{} LT{} _: Empty.absurd(H.Covered(False{},GT{},hi),Rec.never(Equal.sym(Bool,True{},False{},sign)))
    case False{} EQ{} LT{}: valid
    case False{} GT{} LT{}: valid
    case False{} _ EQ{}: Unit{}
    case False{} _ GT{}: Unit{}

def covered_sign(+index: Nat, +size: Nat, sign: {Cmp.is_lt(Z.compare(index,0n)) == False{} : Bool}) ->
  H.Covered(Nat.is_lt(index,size),GT{},Z.compare(index,size)):
  above(Nat.is_lt(index,size),Z.compare(index,0n),Z.compare(index,size),sign,H.covered(index,size))
"""


def answers_of(text, predicate):
    """The helpers for a query that returns a number, from those for true or false."""
    if not predicate:
        for a, b in (("Maybe<&2,Bool>", "S.Value"), ("&a: Bool", "&a: S.Atom"), ("Some{", "S.Good{"), ("None{}", "S.Fault{}")):
            text = text.replace(a, b)
    return text


def inspect(bend, run, source_folder, modules, model, predicate=True):
    """Export the computational terms of the captures and the emitted code."""
    aliases = {**Rounds.aliases, "Contracts": "K"}
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp)
        wanted = [f"{module}.bend" for module in aliases]
        # The model of a writer can use further modules, such as the one for pushes.
        wanted += re.findall(r"^import\s+\./(\w+\.bend)", "\n".join([model, *modules.values()]), re.M)
        for name in wanted:
            if (source_folder / name).is_file() and not (folder / name).exists():
                shutil.copyfile(source_folder / name, folder / name)
                wanted += re.findall(r"^import\s+\./(\w+\.bend)", (folder / name).read_text(), re.M)
        (folder / "Model.bend").write_text(model)
        for name in ("Capture", "Requires"):
            if f"{name}.bend" in modules:
                (folder / f"{name}.bend").write_text(modules[f"{name}.bend"])
        if "Target.bend" in modules:
            code = re.findall(r"^def (?:(?:code|callee\d+)(?:_(?:first|second|part\d+|rest\d+))?|(?:return|target)\d+|inputs|plan)"
                              r"\(.*\n(?:  .*\n)+", modules["Target.bend"], re.MULTILINE)
            (folder / "Target.bend").write_text(
                "import Base\nimport ./Wasm.bend as W\nimport ./Semantics.bend as S\n\n" + "\n".join(code))
        present = {a: b for a, b in aliases.items() if (folder / f"{a}.bend").exists()}
        (folder / "Inspect.bend").write_text(
            "import Base\n" + "".join(f"import ./{module}.bend as {alias}\n" for module, alias in present.items())
            + answers_of(EXTRA, predicate) + proof_guards.DEFINITIONS)
        types = Types({path.stem: path.read_text() for path in folder.glob("*.bend")})
        return LoopBook(exported(bend, run, folder)), types


def forwarded_integer_scan(capture):
    """Does the only loop scan an integer slice passed from the caller?"""
    functions = capture.evidence["functions"]
    if len(functions) != 2:
        return False
    caller, helper = functions
    if caller.get("loops") != [{"callee": helper["root"]}]:
        return False
    match helper.get("loops"):
        case [{"limit": ["length", i], "bound": ["length", j], "loops": []}]:
            if 0 <= i < len(helper["params"]) and 0 <= j < len(caller["params"]):
                ty = caller["params"][j]
                return (helper["params"][i] == ty and ty in capture.integer_slices
                        and dict(helper.get("integer_slices", ())).get(ty) == capture.integer_slices[ty])
    return False


def forwarded_widths(capture):
    """The small literal lengths of a repeated inlined comparison."""
    root, *helpers = capture.evidence["functions"]
    calls = [x for x in root.get("loops", ()) if "literal" in x]
    if not calls:
        return set()
    functions = {f["root"]: f for f in helpers}
    lengths = {x["literal"] for x in calls}
    # The first call supplies the shared scan's limit. Only later
    # calls with a different length carry an explicit override.
    for key in {x["callee"] for x in calls}:
        for step in functions[key]["loops"]:
            for scan in functions[step["callee"]]["loops"]:
                match scan.get("bound"):
                    case ["sum", ["literal", size], ["literal", 1]]:
                        lengths.add(size)
                    case _:
                        return set()
    # The totality proof expands each byte separately. Use the
    # ordinary loop induction for larger strings.
    return lengths if max(lengths) <= 9 else set()


def comparison_width(capture):
    """Find a common small literal width forwarded through a record writer's helper.

    The totality proof considers each byte separately. Leave comparisons
    wider than eight bytes and dynamic lengths to the ordinary induction.
    """
    entry, *helpers = capture.evidence["functions"]
    if not (capture.emission and capture.emission.get("stores")
            and any("callee" in part for loop in entry.get("loops", ()) for part in loop.get("loops", ()))):
        return 0
    width = 0
    for fn in helpers:
        for loop in fn.get("loops", ()):
            if "limit" not in loop:
                continue
            match loop:
                case {"limit": ["length", i], "bound": ["sum", ["literal", n], ["literal", step]], "loops": []}:
                    if not (type(step) is int and step == 1 and fn["results"] == [1]
                            and type(i) is int and 0 <= i < len(fn["params"])
                            and fn["params"][i] in (12, fn.get("frozen_slice_id"))
                            and type(n) is int and 0 < n <= 8 and width in (0, n)):
                        return 0
                    width = n
                case _:
                    return 0
    return width


def eligible(capture):
    return "loops" in capture.evidence["functions"][0]


def entry_walk(capture, contracts):
    """A straight-line caller can repeat a bounded walk required by a known call."""
    if not (capture.known and contracts and contracts.entry):
        return False
    condition = contracts.scope["entry"]["requires"]
    calls = contracts.scope["calls"]

    def contains(expr, walk):
        return expr == walk or isinstance(expr, list) and any(contains(part, walk) for part in expr[1:])

    for call in calls:
        rule = call["requires"]
        if not isinstance(rule, list):
            continue
        # A writer can check the same walk first and only then establish
        # the remaining call conditions on a branch that uses its result.
        if rule[:1] == ["while"] and (len(calls) == 1 and condition == rule
                                    or isinstance(condition, list) and condition[:2] == ["&&", rule]):
            return True
        if rule[:1] == ["along"] and contains(condition, rule):
            return True
    return False


def bounded_word_scan(capture):
    """One bounded word search with no calls or external state."""
    entry = capture.evidence["functions"][0]
    return (len(capture.evidence["functions"]) == 1 and not capture.evidence.get("known")
            and not entry.get("emission") and entry.get("params") == [5] and entry.get("results") == [5]
            and entry.get("loops") == [{"limit": ["sum", ["literal", 64], ["literal", 1]], "loops": []}])


def word_agreement(plan, params, machine, modulo):
    """Induct on a common round count, then specialize both limits at the entry."""
    source = plan.normal(modulo)
    if (machine.name != "Wasm_3a_looped" or machine.args[4].name != ".Wasm_3a_Trip"
            or source.name != "Goose_3a_execute" or source.args[0].name != "Goose_3a_descend"):
        raise Unsupported("expected a direct word loop on both sides")
    trip, walk = machine.args[4], source.args[0]
    count, bound = trip.args[0], walk.args[0]
    if (count != Term("Nat.add", (Term("#", (64,)), Term("#", (1,))))
            or bound.name != "Semantics_3a_after__known" or bound.args[1] != Term("#", (65,))):
        raise Unsupported("the word loop needs the same 65 rounds on both sides")
    # Change only the two outer loop limits. The generated kernel proof
    # applies the induction at the real limit and checks the equality
    # below for both zero and nonzero inputs.
    def turns(program, loop, index, n):
        args = program.args
        step = Term(loop.name, (n, *loop.args[1:]))
        return Term(program.name, (*args[:index], step, *args[index + 1:]))

    left = turns(machine, trip, 4, var("turns"))
    right = turns(source, walk, 0, var("turns"))
    body = induct(plan, "word_steps", {**params, "turns": "Nat"}, left, right, "S.Value")
    show = Rounds(params, "runs").show
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    written = show(turns(machine, trip, 4, var("_")))
    return f"""{body}

def word_limit(+input: Nat) -> {{S.after_known(input,65n) == Nat.add(64n,1n) : Nat}}:
  match input:
    case 0n: {{==}}
    case 1n+i: {{==}}

def runs({formal}) ->
  {{{show(machine)} == {show(modulo)} : S.Value}}:
  %word_limit({show(bound.args[0])}) : {{{written} == {show(modulo)} : S.Value}}
  word_steps({", ".join(params)}, {show(bound)})"""


def nested_byte_scan(capture):
    """Nested bounds over the same byte field of a read-only record."""
    entry = capture.evidence["functions"][0]
    loops = entry.get("loops", ())
    fields = (entry.get("projected") or {}).get("observed", ())
    if (len(loops) != 1 or not loops[0].get("loops") or len(fields) != 1
            or not capture.evidence.get("general") or entry.get("emission") or capture.known
            or entry["results"] != [5]):
        return False
    field = fields[0]
    table = field.get("table") or {}
    bound = ["rows", 0, field["ordinal"]]
    return (table.get("row") == 6 and table.get("stride") == 1
            and loops[0].get("limit") == bound
            and all(child.get("limit") == bound for child in loops[0]["loops"]))
def whole_revision(capture):
    """The writer delegates its loop to a callee returning the whole record."""
    functions = capture.evidence["functions"]
    entry = functions[0]
    writer = entry.get("emission") or {}
    calls, loops = writer.get("calls") or [], entry.get("loops") or []
    if len(calls) != 1 or len(loops) != 1 or calls[0].get("kind") != "whole":
        return False
    index = calls[0].get("function")
    return (isinstance(index, int) and 0 < index < len(functions)
            and loops[0] == {"callee": functions[index]["root"]})


def requests_agreement(capture, source):
    """Let a manual total proof import the source and machine inductions."""
    entry = capture.evidence["functions"][0]
    writer = entry.get("emission") or {}
    # A direct call of a single leaf procedure can be part of the same
    # table traversal. Its body remains in both inductions. The caller
    # still supplies a proof about the enforced call condition.
    calls = writer.get("calls") or ()
    bodies = capture.evidence["functions"]
    callee = (bodies[1].get("emission") or {}) if len(bodies) == 2 else {}
    index = calls[0].get("function") if len(calls) == 1 else None
    leaf = (type(index) is int and index == 1 and calls[0].get("kind") == "whole"
            and callee.get("procedure") and not bodies[1].get("loops") and not callee.get("calls"))
    table = (writer.get("procedure") and writer.get("steps") and writer.get("revises")
             and (not calls or leaf or whole_revision(capture))
             and not capture.evidence.get("known"))
    local = "work_list" in entry and not writer
    # A keyed loop returns a value alongside the updated receiver.
    # The manual proof can relate the search and write-back paths.
    keyed = (entry.get("keyed") and entry.get("results") and entry.get("receiver") is not None
             and not writer and not capture.evidence.get("known"))
    # A byte scan can need a separate arithmetic invariant for totality.
    # Agreement still uses the original source, model and machine code.
    scan = (capture.evidence.get("general") and not writer and not capture.known
            and entry.get("params", [])[:1] == [12] and entry["results"] == [5])
    scan = scan or nested_byte_scan(capture)
    return (eligible(capture) and (local or table or keyed or scan or bounded_word_scan(capture))
            and not proof_calls.eligible(capture)
            and bool(re.search(r"^import[ \t]+\./LoopAgreement\.bend[ \t]+as[ \t]+\w+[ \t]*$", source, re.M)))


def propose(bend, run, source_folder, modules, model, capture, contracts, expected, supplied_laws=False, target=None,
            partial=False, *, agreement_only=False):
    """Write PROOF.bend and BACKEND.bend for a query with loops."""
    recursive = proof_calls.eligible(capture)
    if recursive and supplied_laws or expected is not None:
        raise Unsupported("a loop with an expected result needs a manual proof")
    book, types = inspect(bend, run, source_folder, modules, model, capture.predicate)
    with _reduction_lock:
        limit = sys.getrecursionlimit()
        try:
            sys.setrecursionlimit(max(limit, 80000))
            callee = recursive and proof_calls.Callee(bend, run, source_folder, modules, model, capture, contracts)
            return proof(book, types, capture, contracts, supplied_laws, target, target_names(modules),
                         callee, partial or agreement_only, modules.get("Target.bend", ""), agreement_only)
        except RecursionError as error:
            raise Unsupported("the search for a loop proof reached the recursion limit") from error
        except (IndexError, KeyError, StopIteration, Neutral) as error:
            raise Unsupported(f"the search could not reduce the exported program: {error!r}") from error
        finally:
            sys.setrecursionlimit(limit)


class Opened:
    """Two source programs with their loops as variables."""

    def __init__(self, plan, name, params, trees, inputs, policy):
        self.plan, self.name, self.params, self.inputs, self.policy = plan, name, params, inputs, policy
        self.trees, self.loops = trees, {}
        self.expanded = [plan.normal(Term("Goose_3a_prepare", (tree, inputs))) for tree in trees]
        self.programs = [self.run(tree) for tree in self.expanded]

    def run(self, tree):
        return Term("Goose_3a_execute", (tree, self.inputs, self.policy))

    def close(self, term):
        def stop(part):
            return self.loops.setdefault(part, var(f"loop{len(self.loops)}")) if part.name == "Goose_3a_descend" else None

        return rebuilt(term, stop=stop)

    def ranked(self, types, closed, entry, show):
        """Compare the guarded and plain scans under the caller's entry."""
        plan, name = self.plan, self.name
        checked, plain = closed
        decision = Term(proof_guards.DECIDE, (entry, checked, plain))
        values = []
        out = [induct(plan, name + "_open", types, plain, decision, "S.Value", checked_runs=values)]
        # Evaluate one binding at a time before applying the case
        # analysis. Otherwise conversion runs the whole caller for
        # each reference to an earlier local.
        for side, program, value in zip(("checked", "plain"), closed, values):
            out += proof_unfolding.reached(name + "_" + side, types, *program.args, value,
                                           plan.normal, show, once=True, compact=True, named=True,
                                           share="Semantics_3a_image" in plan.book.opaque)
        a, b = values
        args = ", ".join(types)
        decide = lambda a, b: f"{{{b} == decide({show(entry)},{a},{b}) : S.Value}}"
        # Compare the two spellings of each prepared tree before
        # executing it. The caller supplies the real scans and
        # both equalities by conversion, as in proof_guards.spelled.
        bridge = name + "_prepared"
        inputs, policy = map(show, checked.args[1:])
        first = call(name + "_checked_start", *types)
        second = call(name + "_plain_start", *types)
        head = ", ".join(f"+{p}: {t}" for p, t in types.items())
        head += (f", +left: G.Expr, +right: G.Expr, same_left: {{left == {first} : G.Expr}},"
                 f" same_right: {{right == {second} : G.Expr}}")
        run = lambda tree: call("G.execute", tree, inputs, policy)
        goal = lambda a, b: decide(run(a), run(b))
        out.append(f"def {bridge}({head}) ->\n  {goal('left', 'right')}:\n"
                   f"  %Equal.sym(G.Expr,left,{first},same_left) :\n    {goal('_', 'right')}\n"
                   f"  %Equal.sym(G.Expr,right,{second},same_right) :\n    {goal(first, '_')}\n"
                   f"  %Equal.sym(S.Value,{run(first)},{a},{name}_checked({args})) :\n"
                   f"    {decide('_', run(second))}\n"
                   f"  %Equal.sym(S.Value,{run(second)},{b},{name}_plain({args})) :\n"
                   f"    {decide(a, '_')}\n"
                   f"  {call(name + '_open', *types)}\n")
        spelling = (*map(show, self.expanded), "{==}", "{==}")
        return out, bridge, decide, spelling

    def compare(self, wanted, *, nested=False, entry=None):
        """Prove that both programs agree if every condition holds, and say it about the trees."""
        plan, name, show = self.plan, self.name, Rounds({}, "", "").show
        given = ", ".join(self.params)
        closed = [self.run(self.close(tree)) for tree in self.expanded]
        asked = self.close(plan.normal(wanted)) if entry is None else None
        types = {**{v.name[1:]: "G.Expr" for v in self.loops.values()}, **self.params}
        # A checked answer can occur again at several uses of a record.
        # Run the two trees once each before comparing the paths.
        share = entry is None and not nested and (Rounds.share_bound or plan.checked_lookup or plan.writer_walk)
        spelling = ()
        if entry is not None:
            out, bridge, decide, spelling = self.ranked(types, closed, entry, show)
        else:
            bridge = name + "_open"
            out = [proof_guards.compare(plan, types, asked, *closed, name=bridge, nested=nested,
                                        share=share, spell=plan.joined_scan)]
            there = show(Term("reached", (wanted,)))
            decide = lambda a, b: f"{{decide({there},{a},{b}) == {b} : S.Value}}"
        checked, plain = (f"G.eval({show(tree)},{show(self.inputs)},{show(self.policy)})" for tree in self.trees)
        # Use the caller's expansion only on its own unguarded tree. A
        # matching step can also occur beneath the guard inserted at a call.
        prior = plan.expansions.get((tuple(self.params.items()), self.trees[1], self.inputs, self.policy, self.expanded[1]))
        laws = []
        for i, (tree, expanded) in enumerate(zip(self.trees, self.expanded)):
            if plan.several_records and not plan.joined_scan and not share:
                # Check G.prepare in one equality. Expanding one binding at
                # a time would repeat every table in the guarded call.
                laws.append(f"Unfold.evaluated({show(tree)},{show(self.inputs)},{show(self.policy)},{show(expanded)},{{==}})")
                continue
            if prior and i == 1:
                lemma = prior[0]
            else:
                lemma = f"{name}_expanded{i}"
                steps = prior[1].copy() if prior else None
                out += expand(plan, lemma, self.params, tree, self.inputs, expanded, show, shared=steps)
            laws.append(f"Unfold.evaluated({show(tree)},{show(self.inputs)},{show(self.policy)},{show(expanded)},{lemma}({given}))")
        first, second = map(show, self.programs)
        formal = ", ".join(f"+{p}: {t}" for p, t in self.params.items())
        if share or (entry is None and plan.joined_scan):
            spelling = (show(wanted), *map(show, self.expanded), "{==}", "{==}", "{==}")
        out.append(f"def {name}({formal}) ->\n  {decide(checked, plain)}:\n"
                   f"  %Equal.sym(S.Value,{checked},{first},{laws[0]}) :\n    {decide('_', plain)}\n"
                   f"  %Equal.sym(S.Value,{plain},{second},{laws[1]}) :\n    {decide(first, '_')}\n"
                   f"  {call(bridge, *map(show, self.loops), *self.params, *spelling)}\n")
        return ["\n\n".join(out)]


def literal_product(term):
    """Multiplication by the bits of a large unsigned literal."""
    return (term.name == ".Goose_3a_Binary" and term.args[0].name == ".Semantics_3a_Multiply"
            and term.args[2].name == ".Goose_3a_Magnitude")


def comparison_body(body, scans, *, allow_fixed=False):
    """Keep the original programs under one symbolic outer turn count."""
    active = body
    for scan in scans:
        active = replace(active, scan, Term(scan.name, (var("rounds"), *scan.args[1:])))
    return active if active != body or allow_fixed else None


def comparison_entry(plan, params, allowed, checked, plain):
    """Expose the three executions at shared symbolic scan counts.

    A single program value is reused while assembling the returned fields.
    Its binding must remain pending when comparing the entry with the
    induction, since the first round can include a fixed nested comparison.
    """
    sources = {"plain": plain, "checked": checked, "require": allowed.args[0]}
    expanded = {key: plan.normal(Term("Goose_3a_prepare", src.args[:2])) for key, src in sources.items()}
    scans = {t for body in expanded.values() for t in terms(body)
             if t.name == "Goose_3a_descend" and t.args[0].name == ".Succ"}
    limits = {t.args[0] for t in scans}
    if len(limits) != 1:
        return None
    limit, = limits
    show = Rounds({}, "", "").show
    if plan.forwarded:
        # The second row scan can be nested in the first. Replace all
        # row and byte counts together, before running any initial code.
        active, counts = plan.scan_counts(expanded.values())
        bodies = dict(zip(sources, active))
    else:
        # A row setter can require only a bound on the table length.
        # Keep that condition fixed while both program budgets vary.
        bodies = {key: comparison_body(body, scans, allow_fixed=plan.revising_scan and key == "require")
                  for key, body in expanded.items()}
        counts = {"rounds": limit}
    actual = list(map(show, counts.values()))
    formal = ", ".join(f"+{p}: {ty}" for p, ty in params.items())
    scope = {**params, **dict.fromkeys(counts, "Nat")}
    full = ", ".join(f"+{p}: {ty}" for p, ty in scope.items())
    definitions, reduced, values, steps, shared = [], {}, {}, {}, {}
    for key, src in sources.items():
        name = "calls_" + key
        tree, inputs, policy = src.args
        body = expanded[key]
        active = bodies[key]
        if active is None:
            return None
        run = Term("Goose_3a_execute", (active, inputs, policy))
        reduced[key] = plan.normal(run)
        if substitute(reduced[key], counts) != plan.normal(src):
            return None
        prior = plan.expansions.get((tuple(params.items()), tree, inputs, policy, body))
        if prior:
            lemma, original = prior
            shared.update(original)
        else:
            lemma = name + "_expanded"
            definitions += expand(plan, lemma, params, tree, inputs, body, show, shared=shared)
        if plan.forwarded:
            # Give both sides the same prepared program, so opening the
            # entry does not run either concrete loop during conversion.
            definitions.append(f"def {name}_start({full}) -> G.Expr:\n  {show(active)}")
            program = call(name + "_start", *params, *actual)
            ready = call("G.execute", call(name + "_start", *scope), show(inputs), show(policy))
            started = call("G.execute", program, show(inputs), show(policy))
        else:
            program = ready = started = None
        evaluated = call("Unfold.evaluated", show(tree), show(inputs), show(policy), program or show(body), call(lemma, *params))
        values[key] = call(name + "_value", *params, *actual)
        steps[key] = call(name + "_entry", *params)
        definitions += [
            f"def {name}_value({full}) -> S.Value:\n  {show(reduced[key])}",
            f"def {name}_open({full}) ->\n"
            f"  {{{ready or show(run)} == {call(name + '_value', *scope)} : S.Value}}:\n  {{==}}",
            f"def {name}_entry({formal}) ->\n"
            f"  {{{show(src)} == {values[key]} : S.Value}}:\n"
            f"  %Equal.sym(S.Value,{show(src)},{started or show(Term(run.name, (body, inputs, policy)))},{evaluated}) :\n"
            f"    {{_ == {values[key]} : S.Value}}\n"
            f"  {call(name + '_open', *params, *actual)}"]

    decision = Term(proof_guards.DECIDE, (Term("flag", (reduced["require"],)), reduced["checked"], reduced["plain"]))
    given = Rounds.inputs
    try:
        if plan.forwarded:
            Rounds.inputs = scope
        definitions.append(induct(plan, "calls_scan", scope, reduced["plain"], decision, "S.Value"))
    finally:
        Rounds.inputs = given

    def goal(plain, checked, require):
        return f"{{{plain} == decide(flag({require}),{checked},{plain}) : S.Value}}"

    opened = {key: call("calls_" + key + "_value", *scope) for key in sources}
    definitions.append(f"def calls_entries({full}) ->\n  {goal(**opened)}:\n"
                       f"  {call('calls_scan', *scope)}")
    here = {key: show(src) for key, src in sources.items()}
    lines = [f"def calls({formal}) ->\n  {goal(**here)}:"]
    for key, value in values.items():
        lines.append(f"  %Equal.sym(S.Value,{here[key]},{value},{steps[key]}) :\n"
                     f"    {goal(**{**here, key: '_'})}")
        here[key] = value
    lines.append(f"  {call('calls_entries', *params, *actual)}")
    return "\n\n".join([*definitions, "\n".join(lines)])


def calls_in_walk(plan, params, allowed, checked, plain):
    """Prove agreement by induction on the original and checked programs."""
    # Keep the program first so that a link in its original width and
    # the widened link in the entry walk share an induction variable.
    decision = Term(proof_guards.DECIDE, (allowed, checked, plain))
    narrow, separate = plan.narrow, plan.separate_walks
    # Each forwarded comparison uses the same scan with a different
    # byte limit. Prove the entry guard and both executions separately
    # so converting one result does not run the remaining scans.
    forwarded = bool(plan.forwarded)
    plan.narrow = plan.guarded_scan or plan.shared_condition or forwarded
    plan.separate_walks = separate or forwarded
    try:
        if (Rounds.saved and (plan.comparison_width or plan.forwarded)) or (plan.revising_scan and allowed.name == "flag"):
            same = comparison_entry(plan, params, allowed, checked, plain)
            if same is None:
                same = induct(plan, "calls", params, plain, decision, "S.Value")
        elif Rounds.saved and not plan.forwarded:
            tree, inputs, policy = checked.args
            opened = Opened(plan, "calls", params, (tree, plain.args[0]), inputs, policy)
            same = opened.compare(None, entry=allowed)[0]
        else:
            same = induct(plan, "calls", params, plain, decision, "S.Value")
    finally:
        plan.narrow, plan.separate_walks = narrow, separate
    names, show = ", ".join(params), Rounds({}, "", "").show
    repeat = "".join(f"  +{n} = {n}\n" for n in params)
    result = (f"def Safety.calls({names}, ok):\n{repeat}"
              f"  decided({show(allowed)},{show(checked)},{show(plain)},allows({show(allowed.args[0])},ok),"
              f"Equal.sym(S.Value,{show(plain)},{show(decision)},calls({names})))\n")
    lemmas = proof_guards.LEMMAS + (proof_guards.SCANS if plan.guarded_scan else "")
    return [lemmas, same, result]


def guards(plan, params, source, present, allowed):
    """Prove that every call meets the condition of its function."""
    exact = Term(".Semantics_3a_Exact")
    inputs = Term("Capture_3a_inputs", tuple(map(var, params)))
    tree = Term("Contracts_3a_enforce", (Term("Capture_3a_tree"), Term("Requires_3a_rules")))
    checked, plain = Term("Goose_3a_eval", (tree, inputs, exact)), source(exact)
    # Splitting guards runs one round of every loop at each comparison.
    # This repeats the work on a hash even for a single loop. In either
    # case first prove agreement with the loops as variables.
    plain_tree = Term("Capture_3a_tree")
    # A single loop inside a callee can run in two environments with
    # the same inputs. Keep its body visible unless a writer and its
    # callee check the same entry walk. In that case the shared run
    # can use one variable for each distinct prepared loop.
    abstract = (plan.several_records or plan.writer_walk or (plan.several and not plan.one_call_loop)
                or any(map(literal_product, terms(plan.normal(plain_tree)))))
    opened = abstract and not plan.guarded_scan and Opened(plan, "closed", params, (tree, plain_tree), inputs, exact)
    program = plan.normal(opened.programs[0] if opened else checked)
    # A cache hit skips the rank test. Keep that test on the miss
    # path by comparing the guarded and plain programs in the same walk.
    layout = plan.narrow and "Semantics_3a_layout" in plan.book.opaque
    if allowed and not opened and (layout or any(t.name == ".Goose_3a_Abort" for t in terms(program))):
        return calls_in_walk(plan, params, allowed, checked, plain)
    if allowed and plan.forwarded:
        # Keep each call beside its own slice and length test.
        return calls_in_walk(plan, params, allowed, checked, plain)
    # A guard can check the callee's walk before a condition on
    # its result. The two walks have different local slot numbers.
    guard = plan.normal(allowed.args[0]) if plan.shared_entry and allowed and not opened else None
    show = Rounds({}, "", "").show
    outer = inner = None
    if (guard and guard.name == "Semantics_3a_binary__with" and guard.args[0].name == ".Semantics_3a_And"
            and guard.args[2].name == "Goose_3a_execute" and guard.args[2].args[0].name == "Goose_3a_descend"):
        outer = lowered_entry(plan, params, allowed.args[0], show, strict=True)
        inner = lowered_entry(plan, params, checked, show, name="protected", strict=True)
    plan.leading_walk = bool(outer and inner)
    wanted = proof_guards.questions(program)
    there = Term("reached", (wanted,))
    total = Term(UNLESS, (there, Term("Bool.not", (allowed,)))) if allowed else there
    names = ", ".join(params)
    held = []

    def questions():
        if plan.shared_entry:
            first = proof_guards.initial_walk(plan, params, total, show, induct)
            if first:
                return first
        return induct(plan, "asks", params, total, Term(".True"), "Bool")

    try:
        asks = questions()
    except Unsupported:
        if not allowed:
            raise
        # A call behind a loop can need a part of the condition that the loop doesn't mention.
        plan.given, held = proof_calls.granted(plan.normal(allowed.args[0]), plan.book.types)
        plan.asking = True
        try:
            asks = questions()
        except Unsupported:
            if opened:
                raise
            # Collecting questions ahead of a loop can ask for a helper
            # precondition even on the short-circuit path. Compare the
            # programs directly so both take the same branch first.
            asks = None
        finally:
            plan.asking, plan.given = False, {}
        if asks is None:
            return calls_in_walk(plan, params, allowed, checked, plain)
    given = ", ".join([names, *held])
    steps, assumption, original = [], "ok", checked
    if plan.leading_walk:
        steps = [*outer[0], *inner[0]]
        plan.answered_entry = outer[1]
        assumption = reduced_assumption(names, show(allowed.args[0]), plan.answered_entry, assumption)
        allowed, checked = Term("flag", (guard,)), program
    on = (f"asked({show(there)},{show(allowed)},allows({show(allowed.args[0])},{assumption}),asks({given}))"
          if allowed else f"asks({names})")
    proof = f"decided({show(there)},{show(checked)},{show(plain)},{on},closed({names}))"
    if plan.leading_walk:
        proof = (f"Equal.trans(S.Value,{show(original)},{show(checked)},{show(plain)},"
                 f"entered_protected({names}),{proof})")
    nested = "asks_both(" in asks
    lemmas = proof_guards.LEMMAS + (proof_guards.NESTED if nested else "")
    return [lemmas, *steps, asks,
            *(opened.compare(wanted, nested=nested) if opened else
              [proof_guards.compare(plan, params, wanted, checked, plain, nested=nested)]),
            f"def Safety.calls({names}{', ok' if allowed else ''}):\n" + "".join(f"  +{p} = {p}\n" for p in params)
            + ("  +ok = ok\n" if held else "") + f"  {proof}\n"]


def target_names(modules):
    """The parameters of the locals that the emitted code starts with."""
    inputs = re.search(r"^def inputs\((.*)\) -> W\.Locals:", modules.get("Target.bend", ""), re.M)
    return re.findall(r"(\w+): (?:Nat|Bool|List)", inputs[1]) if inputs else []


def machine_limits(capture, target):
    """The limits of the emitted loops, as in the statement of the theorem."""
    def build(name, *args):
        prefix = ".Wasm_3a_" if name.startswith("W.") else "Semantics_3a_"
        return Term(prefix + name[2:], tuple(var("p" + a[5:]) if type(a) is str else a for a in args))

    def number(n, term):
        if term is None:
            return Term("#", (n,))
        for _ in range(n):
            term = Term(".Succ", (term,))
        return term

    root, callees = query_loops(capture.evidence["functions"])
    return write_limits(target, root, callees, call=build, number=number, plus=lambda a, b: Term("Nat.add", (a, b)))


def edged(term, edges):
    """Put 1 + a variable for the numbers of bits k of the constants -2^k, other than -1."""
    def stop(part):
        if part.name == ".Goose_3a_Boundary" and part.args[0] == Term(".True") and part.args[1].args[0]:
            return Term(part.name, (part.args[0], Term(".Succ", (edges.setdefault(part.args[1].args[0], var(f"edge{len(edges)}")),))))
        return None

    return rebuilt(term, stop=stop)


def beyond(test, edges):
    """Whether a term compares a small number with a constant -2^k."""
    if test.name != "Signed_3a_compare" or test.args[0].name != "#" or test.args[1].name != "Bits_3a_boundary":
        return False
    sign, bits = test.args[1].args
    return (sign == Term(".True") and bits.name == ".Succ" and bits.args[0] in edges.values()
            and test.args[0].args[0] < 64)


def procedure(capture, target, started, limits):
    """The run of a procedure with loops, with its record in a local or the module environment."""
    number = lambda n: Term("#", (n,))
    keys = Term(".Nil")
    for f in reversed(capture.written_fields):
        keys = Term(".Con", (number(f["ordinal"]), keys))
    lengths = [Term("Semantics_3a_count", (var(f"p{i}"),)) for i in target.get("spare_lengths", [])]
    room = number(target["spare_bytes"]) if target["spare_bytes"] or not lengths else None
    for n in lengths:
        room = Term("Nat.add", (room, n)) if room else n
    place = capture.written if capture.written is not None else 0
    if capture.records[place].get("variables"):
        code = Term("Target_3a_code")
        return Term("Wasm_3a_procedure__looped", (
            number(target["procedure"]["depth"]), code, started, Term("Wasm_3a_module__record", (started,)), var("m"),
            Term("Target_3a_plan"), keys, room, number(target["procedure"]["stack"]),
            Term("Wasm_3a_with__trips", (code, *limits))))
    name, sizes = "Wasm_3a_run__looped", ()
    if joined_sizes(capture.evidence["functions"][0]):
        sizes = Term(".Nil")
        for n in reversed(joined_sizes(capture.evidence["functions"][0])):
            sizes = Term(".Con", (number(n), sizes))
        name, sizes = "Wasm_3a_run__joined__looped", (sizes,)
    return Term(name, (
        *sizes, number(place), number(target["procedure"]["depth"]), Term("Target_3a_code"), started, var("m"),
        Term("Target_3a_plan"), keys, room, number(target["procedure"]["stack"]), *limits))


def asks_answer(tree):
    return any(t.name == ".Goose_3a_Known" for t in terms(tree))


def cache_hits(condition, capture, width):
    """Try a single cache hit on row zero while its key stays zero."""
    if not isinstance(condition, list):
        return
    match condition:
        case ["if", ["!=", ["cell", ref, key, str(key_name)], ["i32.cast", index]], 0,
              ["mask", 32, ["u64.shr", ["cell", ["field", _, member] as table, row, str(name)], shift], 3]]:
            if ref == table and key == row == index and type(shift) is int and 0 <= shift < 7:
                for i, t in capture.tables.items():
                    if capture.fields[i].get("name") == member:
                        columns = {c.get("name"): c["ordinal"] for c in t["columns"]}
                        if key_name != name and max(columns.get(k, width) for k in (key_name, name)) < width:
                            yield i, columns[name], 2 << shift
    for part in condition[1:]:
        yield from cache_hits(part, capture, width)


def repeated_index(tree):
    """Two columns of the same table use one call as their row index."""
    seen = set()
    for t in terms(tree):
        if t.name != ".Goose_3a_Column" or t.args[1].name != ".Goose_3a_Pair":
            continue
        table, (index, _) = t.args[0], t.args[1].args
        if index.name == ".Goose_3a_Call":
            if (table, index) in seen:
                return True
            seen.add((table, index))
    return False


def witness(plan, capture, condition):
    """Give an input that meets the condition. Links in it can be negative, and then a chain ends."""
    lines = {"narrow": "+narrow: {Z.compare(B.extend(31n,32n,low),0n) == LT{} : Cmp}",
             "wide": "+wide: {Z.compare(least,0n) == LT{} : Cmp}",
             "one": "+one: {Z.compare(S.difference(64n,0n,1n),0n) == LT{} : Cmp}"}
    limits = [n for n in dict.fromkeys(proof_search.literals(condition)) if n < 64]
    width = 1 + max([0, *(t.args[0] for t in terms(plan.book.quote(plan.book.unquote(Term("Requires_3a_entry"))))
                          if t.name == "#" and t.args[0] < 256)])
    # A member ordinal selects a table, not a column. For example, member
    # 236 in a guard on Lifetimes otherwise makes a 237-cell witness for
    # a three-column row. Each negative cell expands during conversion.
    columns = [x["ordinal"] for t in capture.tables.values() for x in t["columns"]]
    if columns and not capture.row_slices:
        width = min(width, 1 + max(columns))
    # The kernel would write out a constant such as -2, so the condition is met for any such constant.
    edges = {}
    tree = edged(plan.book.quote(plan.book.unquote(Term("Requires_3a_entry"))), edges)
    zero, nil = Term("#", (0,)), Term(".Nil")
    pack = lambda items: nil if not items else Term(".Con", (items[0], pack(items[1:])))
    rows = [nil, pack([nil]), *(pack([pack([cell] * width)]) for cell in (var("low"), var("least")))]
    rows += [pack([pack([Term("#", (n,))] * width)]) for n in limits if n]
    numbers = [Term("#", (n,)) for n in sorted({0, 1, *limits, *(n + 1 for n in limits)})]
    choices = []
    for i in range(len(capture.parameters)):
        kind = capture.param_type(i).replace(" ", "")
        choices.append([Term(".False"), Term(".True")] if kind == "Bool" else numbers if kind == "Nat" else
                       [Term(".Semantics_3a_EmptyRecord")] if kind == "S.Atom" else
                       rows if kind == "List<&2,List<&2,Nat>>" else [nil, pack([zero])])
    first = [c[0] for c in choices]
    # A row of ones, for a condition that divides, comes last.
    ones = [] if 1 in limits else [pack([pack([Term("#", (1,))] * width)])]
    wider = [c + ones if c is rows else c for c in choices]
    # First the same rows in every table, and then a change in one input only.
    same = [[x if c is rows else c[0] for c in choices] for x in rows]
    one = [[*first[:i], x, *first[i + 1:]] for i, c in enumerate(choices) for x in c]
    # Then rows of negative links beside one column of zeros, such as the kind of a node.
    links = [pack([pack([zero if n == column else var("low") for n in range(width)])]) for column in range(min(width, 32))]
    beside = [[x if c is rows else c[0] for c in choices] for x in links]
    # An empty reverse walk starts at 0 - 1. Expanding that word
    # inside every guard can exhaust the checker. Try one-row hits
    # with a literal tag and a zero link before the empty walk.
    def reverse(expr):
        if not isinstance(expr, list):
            return False
        if len(expr) == 8 and expr[0] == "while" and isinstance(expr[3], list):
            start = expr[3]
            if len(start) == 3 and start[0] == "i64.sub" and start[2] == 1:
                return True
        return any(reverse(arg) for arg in expr[1:])

    def hits():
        count = 1 + max(columns, default=0)
        empty = pack([pack([zero] * count)])
        zeroes = [empty if c is rows else c[0] for c in choices]
        for tag in reversed(limits):
            if tag:
                row = pack([pack([Term("#", (tag,))] * count)])
                for i, j in product(range(len(choices)), repeat=2):
                    if choices[i] is numbers and choices[j] is rows:
                        sample = zeroes.copy()
                        sample[i], sample[j] = Term("#", (1,)), row
                        yield sample

    positive = list(islice(hits(), 64)) if reverse(condition) and capture.tables else []
    if plan.mixed_tables:
        # Distinguish two ordinals in one integer slice before filling
        # whole record tables with negative cells. A first difference
        # can settle a comparison without reading the records at all.
        unit = Term("#", (1,))
        pair = pack([pack([zero]), pack([unit])])
        for i, ty in enumerate(capture.parameters):
            if i < len(capture.fields) or ty not in capture.integer_slices:
                continue
            for j, choice in enumerate(choices):
                if choice is numbers:
                    sample = first.copy()
                    sample[i], sample[j] = pair, unit
                    positive.append(sample)
    # Repeating the same value in every cell also sets the key.
    if "Semantics_3a_image" in plan.book.opaque:
        for i, column, tag in dict.fromkeys(cache_hits(condition, capture, width)):
            if choices[i] is rows:
                cells = [zero] * width
                cells[column] = Term("#", (tag,))
                positive.append([*first[:i], pack([pack(cells)]), *first[i + 1:]])
    # For a call inside a linked walk, a negative head can skip the
    # whole walk. Leave the other tables empty to avoid expanding
    # negative cells in every copy of the arguments of the known call.
    short = []
    endings = []
    if plan.narrow and asks_answer(tree):
        head = pack([pack([var("low")] + [zero] * (width - 1))])
        short = [[*first[:i], head, *first[i + 1:]] for i, c in enumerate(choices) if c is rows]
        # A linked walk can also take its first cursor from a full-width
        # table column. End it there without populating the table it walks.
        for term in terms(tree):
            if (term.name != ".Goose_3a_Let" or term.args[1].name != ".Goose_3a_Column"
                    or term.args[2].name != ".Goose_3a_LimitedRows"):
                continue
            key = term.args[1].args[1]
            if key.name == ".Goose_3a_Pair" and key.args[1].name == ".Goose_3a_Integer":
                ordinal = key.args[1].args[0]
                if ordinal.name == "#" and ordinal.args[0] < width:
                    cells = [zero] * width
                    cells[ordinal.args[0]] = var("least")
                    head = pack([pack(cells)])
                    endings.extend([*first[:i], head, *first[i + 1:]] for i, c in enumerate(choices) if c is rows)
    # A negative cursor never enters the body of this walk. When it
    # contains every symbolic boundary, prove the short case for any
    # body. Otherwise conversion also reduces each untaken helper call.
    skipped = abstract = None
    if plan.writer_walk and not edges:
        # A writer whose only query scans the argument table can satisfy
        # its entry with a negative first link, independent of the suffix.
        head = pack([pack([var("low")] * width)])
        endings.extend([*first[:i], head, *first[i + 1:]] for i, c in enumerate(choices) if c is rows)
    # A cursor supplied as a scalar enters the walk through B.low.
    # Try its least signed value before constructing nonempty input tables.
    scalar_end = plan.shared_condition and not edges
    if scalar_end:
        endings.extend([*first[:i], var("least"), *first[i + 1:]]
                       for i, choice in enumerate(choices) if choice is numbers)
    if endings and (edges or plan.writer_walk or scalar_end):
        for t in terms(tree):
            if t.name == ".Goose_3a_LimitedRows" and t.args[2].name == ".Goose_3a_If":
                body = t.args[2].args[1]
                abstract = replace(tree, body, var("skipped"))
                if variables(abstract) == {"skipped"}:
                    skipped = body
                    break
    tried = set()
    start = len(positive) + len(short)
    samples = (*positive, *short, *endings, *same, *one, *islice(product(*choices), 400),
               *islice(product(*wider), 400 if ones else 0), *beside)
    for index, sample in enumerate(samples):
        sample = tuple(sample)
        hide = skipped is not None and start <= index < start + len(endings)
        if sample in tried:
            continue
        # The general search can still try a short input with the body visible.
        if not hide:
            tried.add(sample)
        entry = abstract if hide else tree
        if not edges and not hide:
            entry = Term("Requires_3a_entry")
        term = Term("Goose_3a_eval", (entry, Term("Capture_3a_inputs", sample), Term(".Semantics_3a_Exact")))
        inputs = {"skipped": "G.Expr"} if hide else {edge.name[1:]: "Nat" for edge in edges.values()}
        scope = {"low": "Nat", "least": "Nat", "below": "Nat", **inputs}
        search = Loop(plan, scope, "meets", "S.Value", {})
        # Table entries are already words. A scalar is truncated at entry.
        scalar = var("least") in sample
        word = Term("Bits_3a_low", (Term("#", (64,)), var("least"))) if scalar else var("least")
        search.negative = {Term("Bits_3a_extend", (Term("#", (31,)), Term("#", (32,)), var("low"))): "narrow",
                           word: "wide",
                           var("below"): "one"}
        try:
            plan.book.known = True
            left = search.simplify(term)
            # The value 0 - 1 after a loop that counts down is open too.
            minus = Term("Semantics_3a_difference", tuple(Term("#", (n,)) for n in (64, 0, 1)))
            if index < len(positive) and minus in terms(left):
                tried.remove(sample)
                continue
            left = search.simplify(replace(left, minus, var("below")))
            # A small number is above a constant such as -2.
            steps, clear = "", {}
            while test := next((t for t in terms(left) if beyond(t, edges)), None):
                fact = clear.setdefault(test, f"clear{len(clear)}")
                steps += (f"%Equal.sym(Cmp,{search.text.show(test)},GT{{}},{fact}) : "
                          f"{{{search.text.show(replace(left, test, var('_')))} == S.bit(True{{}}) : S.Value}}\n  ")
                left = search.simplify(replace(left, test, Term(".GT")))
            proof = re.sub(r"\bbelow\b", "S.difference(64n,0n,1n)", steps + search.prove(
                left, Term(".Semantics_3a_Good", (Term(".Semantics_3a_Bit", (Term(".True"),)),))))
        except (Unsupported, Widen):
            continue
        finally:
            plan.book.known = False
        if search.failed:
            continue
        show = search.text.show
        shown = [show(x) for x in sample]
        actual = [re.sub(r"\bleast\b", "Z.weight(63n)", re.sub(r"\blow\b", "Z.weight(31n)", x)) for x in shown]
        if scalar:
            lines["wide"] = "+wide: {Z.compare(B.low(64n,least),0n) == LT{} : Cmp}"
        least_proof = "Count.least_input()" if scalar else "Count.least()"
        met = [f"""def met(+low: Nat, +least: Nat, {", ".join(lines.values())}) ->
  {{G.eval(Requires.entry(),C.inputs({", ".join(shown)}),S.Exact{{}}) == S.bit(True{{}}) : S.Value}}:
  {proof}"""]
        if edges or hide:
            # Instantiate symbolic boundaries or the skipped body as trees.
            def concrete(part):
                text = show(part)
                for bits, edge in edges.items():
                    text = re.sub(rf"\b{edge.name[1:]}\b", f"{bits - 1}n", text)
                return text

            actual_tree = concrete(tree)
            arguments = [concrete(skipped)] if hide else [f"{k - 1}n" for k in edges]
            facts = [f"+{n}: {{{show(t)} == GT{{}} : Cmp}}" for t, n in clear.items()]
            bits_of = {edge: bits for bits, edge in edges.items()}
            known = []
            for t in clear:
                x, k = t.args[0].args[0], bits_of[t.args[1].args[1].args[0]]
                known.append(f"Count.beyond({k - 1}n,{63 - k}n,{x}n,{{==}},{{==}},{{==}})")
            formal = ", ".join(["+low: Nat", "+least: Nat", *lines.values()])
            met = [f"""def met_with({", ".join([*(f"+{n}: {t}" for n, t in inputs.items()), formal, *facts])}) ->
  {{G.eval({show(entry)},C.inputs({", ".join(shown)}),S.Exact{{}}) == S.bit(True{{}}) : S.Value}}:
  {proof}""", f"""def met_tree() -> {{{actual_tree} == Requires.entry() : G.Expr}}:
  {{==}}""", f"""def met({formal}) ->
  {{G.eval(Requires.entry(),C.inputs({", ".join(shown)}),S.Exact{{}}) == S.bit(True{{}}) : S.Value}}:
  %met_tree() : {{G.eval(_,C.inputs({", ".join(shown)}),S.Exact{{}}) == S.bit(True{{}}) : S.Value}}
  {call("met_with", *arguments, "low", "least", *lines, *known)}"""]
        return "\n\n".join([*search.text.definitions, *search.helpers, *met, f"""def Safety.satisfiable():
  {"".join(f"({x}," for x in actual)}met(Z.weight(31n),Z.weight(63n),Count.least32(),{least_proof},Count.minus_one()){")" * len(actual)}
"""])
    raise Unsupported("no simple input meets the condition")


def loop_tree(plan, root, machine):
    """Spell an initial value without referencing later proof pieces."""
    shown = Rounds({}, "", "")
    shown.pieces = None
    if root.name == "Requires_3a_entry":
        shown.names[root] = "Requires.entry()"
    if machine:
        # Keep the original calls by name instead of copying each callee's body.
        for fn in plan.book.raw:
            if re.fullmatch(r"Target_3a_callee[0-9]+", fn):
                shown.names[plan.normal(Term(fn))] = shown.show(Term(fn))
    return shown


def loop_literal(plan, literal, root, name, machine=False, *, share_code=False):
    """Share the model's length-dependent identity for a loop constant.

    The first turn can widen an initial u32 or negate a large magnitude
    before the input length is known. Either can expand a large word in
    unary. Prove equality of the trees or instruction lists before running
    them, keeping the payload or exponent symbolic during conversion.
    """
    if not literal:
        if not (machine and share_code):
            return root, ""
        # A cached walk can reach the same loop from many branches. Prove
        # the exact decoded instruction tree once and run that shared code.
        # This also isolates instruction edits before a large symbolic run.
        value = plan.normal(root)
        shown = loop_tree(plan, root, machine)
        alias = Term(name)
        plan.book.specialized[alias] = plan.book.unquote(value)
        return alias, f"""def {name}() -> W.Code:
  {shown.show(value)}

def {name}_same() -> {{{shown.show(root)} == {name}() : W.Code}}:
  {{==}}
"""
    size, payload = literal.args
    value = plan.normal(root)
    kind = "W.Code" if machine else "G.Expr"
    if literal.name == MAGNITUDE:
        # Preserve the shape of the list so width checks still reduce.
        # The target uses the two's complement of the source magnitude.
        constructor = ".Wasm_3a_Magnitude64" if machine else ".Goose_3a_Magnitude"
        magnitude, = payload.args
        groups = expanded_mask((1 << 64) - magnitude if machine else magnitude).args[0]
        old = Term(constructor, (groups,))
        payload, tail = groups.args
        literal = Term(MAGNITUDE, (size, payload))
        new = Term(constructor, (Term(".Con", (literal, tail)),))
    elif literal.name == "Model_3a_initial__power":
        constructor = ".Wasm_3a_Boundary64" if machine else ".Goose_3a_Boundary"
        old, new = (Term(constructor, (Term(".True"), x)) for x in (payload, literal))
    else:
        constructor = ".Wasm_3a_Literal32" if machine else ".Goose_3a_Literal32"
        old, new = (Term(constructor, (x,)) for x in (payload, literal))
    if old not in terms(value):
        return root, ""
    opened = replace(value, old, new)
    shown = loop_tree(plan, root, machine)
    body = shown.show(replace(opened, literal, Term(literal.name, (var("n"), payload))))
    # Give the search the same local abbreviation as the emitted proof.
    alias = Term(name, (size,))
    plan.book.specialized[alias] = plan.book.unquote(opened)
    return alias, f"""def {name}(+n: Nat) -> {kind}:
  {body}

def {name}_same(n: Nat) -> {{{shown.show(root)} == {name}(n) : {kind}}}:
  match n:
    case 0n: {{==}}
    case 1n+k: {{==}}
"""


def literal_pieces(machine, value, pieces):
    """Expose the named field ordinals one at a time at the public runner."""
    goal = f"{{{machine} == {value} : S.Value}}"
    proof = ""
    for term, (call, definition) in pieces.items():
        if term.name != "#" or not definition or call not in goal:
            continue
        literal = f"{term.args[0]}n"
        proof = f"%Unfold.same_number({call}, {literal}, {{==}}) :\n    {goal.replace(call, '_')}\n  " + proof
        goal = goal.replace(call, literal)
    return proof


def used_numbers(machine, value):
    """Align the runner arguments without normalizing an entire run at the final join."""
    goal = f"{{{machine} == {value} : S.Value}}"
    proof = ""
    # A large runner argument can already be named when Rounds builds
    # its pieces. Restore each public literal before the ordinary kN
    # rewrites, so the kernel need not unfold a concrete execution.
    public = goal
    for n in dict.fromkeys(re.findall(r"\bnumber(\d+)\(\)", goal)):
        atom = re.compile(rf"\bnumber{n}\(\)")
        proof = f"%Unfold.same_number(number{n}(), {n}n, {{==}}) :\n    {atom.sub('_', public)}\n  " + proof
        public = atom.sub(f"{n}n", public)
    for n in dict.fromkeys(re.findall(r"\b(\d+)n\b(?!\+)", goal)):
        if int(n) < 4:
            continue
        atom = re.compile(rf"\b{n}n\b(?!\+)")
        proof += f"%Unfold.same_number(k{n}(), {n}n, {{==}}) :\n    {atom.sub('_', goal)}\n  "
        goal = atom.sub(f"k{n}()", goal)
    return proof


def proof(book, types, capture, contracts, supplied_laws, target, target_inputs=(), callee=None, partial=False,
          target_text="", agreement_only=False):
    plan = Plan(book, types)
    if capture.known and contracts:
        ranks = ("Semantics_3a_frame__allowed",)
        if eligible(capture) and contracts.entry and "Semantics_3a_layout" in rank_tests(contracts.scope["entry"]["requires"]):
            ranks += ("Semantics_3a_layout",)
            if "Semantics_3a_image" in rank_tests(contracts.scope["entry"]["requires"]):
                ranks += ("Semantics_3a_image",)
        keep_entry_tests(book, contracts, ranks=ranks)
    loops = capture.evidence["functions"][0].get("loops", ())
    plan.one_call_loop = len(loops) == 1 and "callee" in loops[0]
    # A procedure can append to one record and then call a scan over
    # a slice in the other. The guard follows the same nested walk.
    effects = capture.evidence["functions"][0].get("emission") or {}
    plan.joined_scan = bool(effects.get("joined") and effects.get("pushes") and any("callee" in x for x in loops))
    plan.filling = any("fill" in item for item in loops)
    plan.nested_fill = plan.filling and any(item.get("loops") for item in loops)
    plan.rebuilding = plan.nested_fill and "W.Rebuilding{" in target_text
    plan.guarded_fill = agreement_only and plan.nested_fill and "Requires_3a_rules" in book.raw
    Rounds.inline, Rounds.share_bound = (), False
    Rounds.listed = any("work_list" in fn for fn in capture.evidence["functions"])
    Rounds.printing = bool(capture.writer and capture.known and not capture.emission)
    Rounds.stepped, Rounds.pieces, Rounds.whole, Rounds.more = bool(capture.emission), None, False, {}
    Rounds.apart = None
    Rounds.scan_budget = None
    Rounds.saved = None
    Rounds.local_inputs = False
    Rounds.seeing = frozenset(name for name, body in book.raw.items()
                              if name.startswith(RUN) and re.search(r"\bWasm_3a_held__seeing\b", body))
    if callee:
        plan.callee = callee
        book.opaque |= callee.opaque
    writer = capture.emission and re.search(r"^def writer\d+\(\) -> W.Code:\n  callee(\d+)\(\)", target_text, re.M)
    book.closed = bool(writer or capture.emission and capture.known)
    book.replacing = not capture.known and revises_many(capture)
    params = {f"p{i}": capture.param_type(i) for i in range(len(capture.parameters))}
    names = ", ".join(params)
    values = tuple(map(var, params))
    exact = Term(".Semantics_3a_Exact")
    inputs = Term("Capture_3a_inputs", values)
    model = Term("Model_3a_run", values)
    literal, show = None, Rounds({}, "", "").show
    if "Model_3a_initial__groups" in book.raw:
        found = [t for t in terms(plan.normal(model)) if t.name == "Model_3a_initial__groups"]
        if len(found) > 1:
            raise Unsupported("several initial literals in called loops")
        literal = next(iter(found), None)
    if "Model_3a_initial__power" in book.raw or plan.initial_magnitude:
        tables = [var(f"p{i}") for i, t in enumerate(capture.parameters)
                  if i >= len(capture.fields) and t in capture.integer_slices]
        tree = plan.normal(Term("Capture_3a_tree"))
        helper = "Model_3a_initial__power"
        if plan.initial_magnitude:
            helper = MAGNITUDE
            zero = Term(".Goose_3a_Integer", (Term("#", (0,)),))
            negate = Term(".Semantics_3a_Minus"), Term(".False"), zero
            payloads = set()
            for t in terms(tree):
                if (t.name == ".Goose_3a_Compute" and t.args[:3] == negate
                        and t.args[3].name == ".Goose_3a_Magnitude"):
                    bits = Term("Bits_3a_expand", (t.args[3].args[0], Term("#", (64,))))
                    number = fixed_word(bits)
                    if number is None or not 0 < number < 1 << 63:
                        raise Unsupported("expected a positive i64 magnitude")
                    payloads.add(Term("#", (number,)))
        else:
            payloads = {t.args[1] for t in terms(tree)
                        if t.name == ".Goose_3a_Boundary" and t.args[0] == Term(".True")}
        if literal or len(tables) != 1 or len(payloads) != 1:
            raise Unsupported("expected one integer slice and one initial negative literal")
        # Match the reduction of Nat.sub(S.visits(table), 1n) on an open table.
        rows = Term("Semantics_3a_rows", (tables[0],))
        size = Term("Nat.sub", (rows, Term("#", (0,))))
        literal = Term(helper, (size, payloads.pop()))
    tree, opening = loop_literal(plan, literal, Term("Capture_3a_tree"), "initial_tree")
    source = lambda policy: Term("Goose_3a_eval", (tree, inputs, policy))
    present = Term("present", (model,))
    condition = contracts.scope["entry"]["requires"] if contracts and contracts.entry else None
    total, premise = present, ""
    if condition:
        requirement, premise = loop_literal(plan, literal, Term("Requires_3a_entry"), "initial_entry")
        allowed = Term("flag", (Term("Goose_3a_eval", (requirement, inputs, exact)),))
        total = Term(UNLESS, (present, Term("Bool.not", (allowed,))))
    result = "Maybe<&2,Bool>" if capture.predicate else "S.Value"
    answer = Term("Semantics_3a_predicate", (source(exact),)) if capture.predicate else source(exact)
    plan.keyed_walk = keyed_lookup(capture, loops)
    plan.separate_tables = (capture.evidence.get("general", False) and not (capture.known or capture.emission)
                            and scans_separate_tables(condition))
    plan.mixed_tables = (bool(capture.tables) and len(capture.integer_slices) > 1
                         and not capture.known and not capture.emission)
    # With many locals before and between the loops, what follows a loop is too large to repeat.
    plan.long = bool(capture.emission or "LOC" in __import__("os").environ) and sum(t.name == ".Goose_3a_Let" for t in terms(plan.normal(Term("Capture_3a_tree")))) >= LOCALS
    # The leaf writer shares the caller's record bindings. Splitting
    # these bindings from the loop would hide the entry projections
    # needed to unfold the model and the captured tree together.
    leaf_writer = agreement_only and not whole_revision(capture) and bool((capture.evidence["functions"][0].get("emission") or {}).get("calls"))
    if leaf_writer:
        plan.long = False
    plan.alone = plan.long
    if condition and contracts.calls and not partial:
        plan.comparison_width = comparison_width(capture)
        if not plan.comparison_width:
            plan.forwarded = forwarded_widths(capture)
        if plan.comparison_width:
            plan.comparison_limit = Term("#", (plan.comparison_width + 1,))
    plan.literal_scan = any(loop.get("bound", [])[:1] == ["literal"]
                            for f in capture.evidence["functions"][1:] for loop in f.get("loops", ()))
    # A nested scan can stop early on a key mismatch. Run each side
    # of a round separately so that the kernel sees the inner scan
    # once, even when the outer scan borrows two records.
    nested_read = (not capture.emission and len(capture.records) > 1 and capture.results == [5]
                   and any(item.get("loops") for item in loops))
    # A predicate scanning module rows can call another predicate on
    # a different record. The entry and both bodies walk the same rows.
    plan.guarded_scan = bool(loops and condition and contracts.calls and capture.predicate
                             and not capture.known and not capture.emission and len(capture.records) > 1
                             and capture.records[0].get("variables"))
    # A caller and its entry walk can both test the same compound
    # condition of a known comparison on each row.
    plan.shared_condition = bool(loops and condition and contracts.calls and capture.known
                                 and not capture.emission and proof_guards.asks_condition(condition))
    plan.narrow = bool(capture.known and eligible(capture)) or nested_read or plan.literal_scan or plan.guarded_scan
    # A predicate, repeated lookup or check of a known answer can repeat
    # every borrowed table at each guard. Compare with the loops abstract.
    checks_answer = bool(plan.narrow and condition and contracts.calls and asks_answer(plan.normal(requirement)))
    borrowed = plan.narrow and len(capture.records) > 1
    plan.checked_lookup = borrowed and checks_answer and not capture.emission
    # A writer can use one table scan as an argument to a known writer.
    # Its guard and the caller's entry walk then repeat the same lookup.
    if Rounds.printing and plan.one_call_loop and condition and contracts.calls:
        calls = contracts.scope["calls"]
        plan.writer_walk = len(calls) == 1 and calls[0]["requires"] == condition
    plan.several_records = borrowed and (capture.predicate or plan.checked_lookup or repeated_index(plan.normal(tree)))
    # The call check and the original program unfold the same integer
    # scan under several record bindings. Compare with the loop as a
    # variable, then supply the prepared loop to both sides once.
    if (not partial and condition and contracts.calls and len(capture.records) > 1
            and not (capture.known or capture.emission) and forwarded_integer_scan(capture)):
        plan.several_records = True
    # A probe before a loop needs no sharing with the loop's call step.
    plan.linked_calls = (plan.narrow and "Semantics_3a_ready" in book.opaque
                         and any(loop.name == ".Goose_3a_LimitedRows" and
                                 any(t.name == ".Goose_3a_Call" for t in terms(loop))
                                 for loop in terms(plan.normal(Term("Capture_3a_tree")))))
    plan.separate_walks = plan.linked_calls and len(capture.known) >= 3 and not (callee or premise)
    plan.shared_entry = not plan.narrow and entry_walk(capture, contracts)
    # A repeated call through another looped procedure duplicates the
    # nested environment in the source, safety and execution goals. A
    # direct scan can keep its single execution lemma.
    Rounds.share_bound = (
        plan.long and capture.emission and not plan.narrow and not plan.filling
        and len(loops) > 1 and "callee" in loops[0] and all(loop == loops[0] for loop in loops)
        and any(fn["root"] == loops[0]["callee"] and any("callee" in step for step in fn.get("loops", ()))
                for fn in capture.evidence["functions"][1:]))
    # Each nested scan uses the same view and carries the outer cursor.
    # Name the common subterms on both sides of the translation.
    plan.byte_scan = byte_scan = agreement_only and nested_byte_scan(capture)
    Rounds.share_bound = Rounds.share_bound or byte_scan
    # Even a single delegated walk repeats the caller's bindings at
    # every branch of both passes. Name those terms in their scope.
    plan.delegated_writer = agreement_only and whole_revision(capture)
    if plan.delegated_writer:
        Rounds.share_bound = True
    if Rounds.share_bound:
        book.shared_quotes = {}
        Rounds.whole = True
        Rounds.inputs, Rounds.pieces, Rounds.more = params, {}, LINKS if byte_scan else WRITTEN
    if plan.filling:
        # Keep the whole scan out of each statement about a value
        # on the way from the sizing loop to that scan.
        Rounds.inputs, Rounds.pieces, Rounds.more = params, {}, FILLING
        if plan.nested_fill:
            # The loop goal, Unfold.let_scope and Unfold.let_good must
            # agree on the bindings before the kernel runs the nested
            # loops. A different name on either side obscures the match.
            Rounds.inline = (proof_unfolding.BIND, proof_unfolding.LET)
    # A writer gives the values of all loops but its last one a name of their own.
    plan.several = any(t.name == proof_unfolding.LET and t.args[1].name == ".Goose_3a_Share" and any(x.name in (".Goose_3a_LimitedRows", ".Goose_3a_Across") for x in terms(t.args[1]))
                       for t in terms(plan.normal(Term("Capture_3a_tree"))))
    # A channel scan can pass the same emitted prefix to the number
    # writer at several sites. Keep the saved buffer and answer together.
    # A scan with a ranked frame repeats the row projections alone.
    if plan.narrow and not plan.filling:
        if plan.several and plan.one_call_loop and any("G.Append{" in body for body in capture.definitions):
            Rounds.more = {**LINKS, ".Semantics_3a_Buffer": "S.Atom",
                           "Semantics_3a_concat": "List<&2,Nat>", "Semantics_3a_answer__bytes": "List<&2,Nat>"}
        elif "Semantics_3a_frame__allowed" in book.opaque and "Semantics_3a_layout" not in book.opaque:
            Rounds.more = LINKS
    # A guard that threads several cursors through an ordinary
    # walk can repeat a call on each one. Name their shared branches
    # across the agreement, call and totality proofs.
    repeated = (isinstance(condition, list) and condition[:1] == ["while"]
                and isinstance(condition[1], list) and len(condition[1]) > 1
                and contracts.calls and eligible(capture) and not callee
                and not (plan.narrow or plan.several or plan.filling or plan.long)
                and sum(t.name == ".Goose_3a_Call" for t in terms(plan.normal(Term("Capture_3a_tree")))) > 1)
    # Saving a row for undo and replacing a wide row both repeat the
    # table and its index in the proof of each successive store.
    plan.shared_edits = (not (plan.narrow or plan.several or plan.filling or callee)
                         and (bool(contracts and contracts.calls) and copies_flags(capture)
                              or leaf_writer or not plan.long and book.replacing))
    # A store in the table that bounds this walk keeps its old length,
    # but the first step still reaches every inlined update and call.
    plan.revising_scan = plan.shared_edits and plan.long and revises_walked_rows(loops, capture.emission)
    # Independent scans of different fields reuse the same input record
    # and continuation in the source, entry and machine obligations.
    row_scans = [loop["limit"] for loop in loops
                 if loop.get("limit", [])[:1] == ["rows"] and not loop.get("loops")]
    repeated = repeated or plan.shared_edits or plan.keyed_walk or (
        not (callee or capture.emission or plan.narrow or plan.filling)
        and any(limit != row_scans[0] for limit in row_scans[1:]))
    ranked = plan.narrow and "Semantics_3a_layout" in book.opaque
    shared_scan = bool(plan.forwarded or plan.joined_scan)
    ranked = ranked or shared_scan
    if ranked or plan.comparison_width:
        # Layout guards and nested comparisons repeat closed expression trees.
        closed = ()
        if plan.comparison_width or shared_scan or "Semantics_3a_image" in book.opaque:
            closed = {f".Goose_3a_{name}" for name in
                      ("Let", "If", "LimitedRows", "Binary", "Share", "Block", "Update", "Known", "Column", "Return")}
        Rounds.saved = proof_unfolding.Shared("source", closed=closed)
        if plan.comparison_width or shared_scan:
            # The same input references and loop cursors appear on both sides.
            Rounds.inputs, Rounds.local_inputs = params, True
    if plan.narrow or repeated:
        # The statement about a loop and the step that proves it name the same parts of the tree.
        Rounds.pieces, Rounds.inputs = {}, params
        Rounds.apart = Rounds(params, "", "", book.types)
        Rounds.apart.spelled = True
    before = plan.given, Rounds.inputs, *map(dict, (plan.hidden, plan.digits, book.writers, book.instructions))
    try:
        same = induct(plan, "same", params, model, answer, result, source(exact))
    except Apart:
        # The loop can stand behind tests inside a called function. Follow the paths to it then.
        plan.given, Rounds.inputs, plan.hidden, plan.digits, book.writers, book.instructions = before
        plan.alone = plan.long = False
        same = induct(plan, "same", params, model, answer, result, source(exact))
    # A linked walk repeats the checked table lookups. A guard that
    # asks for a known answer repeats the calls in the program. Keep
    # their names until both inductions have used them.
    shared = plan.linked_calls or checks_answer or plan.shared_condition
    if plan.narrow and not shared:
        same = "\n\n".join([Rounds.written(), same])
        Rounds.pieces = None
    plan.alone = False
    guarded_writer = plan.delegated_writer and "Requires_3a_rules" in book.raw
    if plan.guarded_fill or guarded_writer:
        # A manual rebuild or delegated writer compares calls before and
        # after enforcing the rule. Expand both trees one local at a time.
        guarded = Term("Contracts_3a_enforce", (tree, Term("Requires_3a_rules")))
        expanded = plan.normal(Term("Goose_3a_prepare", (guarded, inputs)))
        steps = expand(plan, "guarded_expanded", params, guarded, inputs, expanded, Rounds(params, "", "").show)
        same = "\n\n".join([same, *steps])
    if plan.filling:
        same = Rounds.written() + "\n\n" + same
        Rounds.pieces, Rounds.more = None, {}
    checked, held = [], []
    if callee:
        entry = plan.normal(Term("Goose_3a_eval", (Term("Requires_3a_entry"), inputs, exact))) if condition else None
        plan.given, held = callee.granted(entry)
        guarded = Term("Goose_3a_eval", (Term("Contracts_3a_enforce", (Term("Capture_3a_tree"), Term("Requires_3a_rules"))), inputs, exact))
        checked = [induct(plan, "calls", params, guarded, source(exact), "S.Value", (guarded, source(exact)))]
    elif contracts and contracts.calls:
        checked = guards(plan, params, source, present, allowed if condition else None)
    if shared:
        same = "\n\n".join([Rounds.written(), same])
        Rounds.pieces = None
    # A nested byte scan takes its fixed limit from the literal. Only
    # expand these small loops for totality, where abstracting the cursor
    # away from its offset and length would lose the bounds on the reads.
    previous = book.known
    if plan.forwarded:
        plan.comparison_width = max(plan.forwarded)
    if plan.comparison_width:
        book.known = True
    # Without the total statement nothing says when the source has an answer.
    try:
        answers = "" if partial else induct(plan, "answers", params, total, Term(".True"), "Bool")
    except Later:
        if not condition or callee:
            raise
        plan.given, held = proof_calls.granted(plan.normal(Term("Goose_3a_eval", (Term("Requires_3a_entry"), inputs, exact))), book.types)
        answers = induct(plan, "answers", params, total, Term(".True"), "Bool")
    finally:
        if plan.comparison_width:
            book.known = previous
            if plan.forwarded:
                plan.comparison_width = 0
    if repeated:
        same = Rounds.written() + "\n\n" + same
        Rounds.pieces = None
    plan.given = {}
    if Rounds.share_bound:
        Rounds.whole = False
        same = Rounds.written(same, *checked, answers) + "\n\n" + same
        Rounds.pieces, Rounds.more = None, {}
    value = f"G.eval(C.tree(),C.inputs({names}),S.Exact{{}})"
    if capture.predicate:
        value = f"S.predicate({value})"
    repeat = "".join(f"  +{p} = {p}\n" for p in params)
    law = "Safety.total" if supplied_laws else "L.defined"
    given = names + (", ok" if condition else "")
    alias = "" if supplied_laws else f"def Safety.total({given}):\n  L.defined({given})\n\n"
    formal = ", ".join(f"+{p}: {t}" for p, t in params.items())
    entry = f"G.eval(Requires.entry(),C.inputs({names}),S.Exact{{}})"
    assumption, translate = "ok", ""
    if premise:
        measure = show(literal.args[0])
        current = f"G.eval({show(requirement)},C.inputs({names}),S.Exact{{}})"
        premise += f"""
def initial_allowed({formal}, ok: {{{entry} == S.bit(True{{}}) : S.Value}}) ->
  {{{current} == S.bit(True{{}}) : S.Value}}:
  %initial_entry_same({measure}) : {{G.eval(_,C.inputs({names}),S.Exact{{}}) == S.bit(True{{}}) : S.Value}}
  ok
"""
        entry, assumption = current, f"initial_allowed({names},ok)"
    if opening:
        current = value.replace("C.tree()", "_")
        translate = (f"%Equal.sym(G.Expr,C.tree(),{show(tree)},initial_tree_same({show(literal.args[0])})) :\n"
                     f"    {{M.run({names}) == {current} : {result}}}\n  ")
    if held:
        repeat += "  +ok = ok\n"
    if callee:
        checked.append(f"def Safety.calls({given}):\n{repeat}  calls({', '.join([names, *held])})\n")
    if plan.separate_tables and not plan.answered_entry:
        if exposed := separate_entry_scans(plan, params, allowed.args[0], show):
            extra, plan.answered_entry = exposed
            checked.extend(extra)
    if (plan.explicit_turns or plan.forwarded) and condition and not plan.answered_entry:
        if exposed := lowered_entry(plan, params, allowed.args[0], show):
            extra, plan.answered_entry = exposed
            checked.extend(extra)
    if plan.answered_entry:
        assumption = reduced_assumption(names, entry, plan.answered_entry, assumption)
        entry = plan.answered_entry
    defined = (f"given(M.run({names}),flag({entry}),allows({entry},{assumption}),answers({', '.join([names, *held])}))" if condition else
               f"answered(M.run({names}),answers({names}))")
    laws = f"def {law}({given}):\n{repeat}  {defined}\n\n{alias}"
    if partial:
        checked = []
    # In a helper module, translation is the only source theorem. The
    # importing proof must supply its own totality and all other laws.
    law_imports = "" if agreement_only else "import ./Safety.bend as Safety\nimport ./LAWS.bend as L\n"
    partial_law = f"\ndef L.defined({names}):\n{repeat}  translation({names})\n" if partial and not agreement_only else ""
    script = "\n".join([
        IMPORTS + """import ./Query.bend as Q
import ./Guard.bend as H
import ./Countdown.bend as Count
import ./Falling.bend as Falling
import ./RowEdit.bend as E
import ./Trailing.bend as Trailing
import ./Model.bend as M
import ./Capture.bend as C
""" + law_imports + ("import ./Requires.bend as Requires\n" if condition else "") + (proof_calls.SOURCE if callee else "import ./Requires.bend as Req\nimport ./Contracts.bend as K\n" if checked or plan.guarded_fill or guarded_writer else "")
        + (LITERAL_BYTES if plan.comparison_width or plan.forwarded else "")
        + ("\n" + WRITTEN_FLAG + "\n" if any("written_flag(" in part for part in (same, *checked, answers)) else "")
        + SIGNS + answers_of(EXTRA + HELPERS, capture.predicate), *([callee.source] if callee else []),
        *([opening] if opening else []), *([premise] if premise else []), same, *checked, answers, f"""
{"" if partial else laws}def translation({formal}) -> {{M.run({names}) == {value} : {result}}}:
  {translate}same({names})
""" + partial_law, *([witness(plan, capture, condition)] if condition else [])])
    if "Unfold." in script:
        script = script.replace("import ./Falling.bend as Falling\n", "import ./Falling.bend as Falling\nimport ./Unfolding.bend as Unfold\n")
    if "Midway." in script:
        script = script.replace("import ./Falling.bend as Falling\n", "import ./Falling.bend as Falling\nimport ./Midway.bend as Midway\n")
    if "Part." in script:
        script = script.replace("import ./Falling.bend as Falling\n", "import ./Falling.bend as Falling\nimport ./TextPart.bend as Part\n")
    if "Capped." in script:
        script = script.replace("import ./Falling.bend as Falling\n", "import ./Falling.bend as Falling\nimport ./Capped.bend as Capped\n")
    if "Literal." in script:
        script = script.replace("import ./Falling.bend as Falling\n", "import ./Falling.bend as Falling\nimport ./KnownNumber.bend as Literal\n")
    if "Closing." in script:
        script = script.replace("import ./Falling.bend as Falling\n", "import ./Falling.bend as Falling\nimport ./Closing.bend as Closing\n")
    # Name repeated widths and offsets after grouping the shared parts.
    # Preserve the final laws and the runner's exact arguments.
    if ranked or plan.comparison_width:
        last = "def translation(" if partial else f"def {law}("
        start = script.index(last)
        if plan.joined_scan:
            # Unfold.let_scope passes the new environment to its premise
            # as a constructor. Keep the corresponding bindings visible.
            expansions = "\n".join(line for line in script[:start].splitlines() if "Unfold.unfold(" in line)
            Rounds.saved.visible.update(text for text, (kind, _) in Rounds.saved.parts.items()
                                        if kind == "G.Env" and text in expansions)
        script = named_numbers(Rounds.saved.compact(script[:start]) + script[start:], last, minimum=4)
        Rounds.saved = None
        Rounds.local_inputs = False
    elif plan.revising_scan:
        last = "def translation(" if partial else f"def {law}("
        script = named_numbers(script, last, minimum=4)
    if target is None:
        return script, None
    # The machine proof has no entry condition. Keep the inner loop's
    # budget symbolic until after opening the outer round, but turn off
    # the byte rules that rely on the entry condition.
    plan.literal_scan = plan.literal_scan or plan.comparison_limit is not None
    plan.comparison_width = 0
    # The addresses of the inputs follow the inputs.
    pointers = [p for p in target_inputs if p not in params]
    inputs_ = {**params, **{p: "Nat" for p in pointers}, "m": "Nat"}
    started = Term("Target_3a_inputs", tuple(map(var, [*params, *pointers])))
    limits = machine_limits(capture, target["loops"])
    if capture.emission:
        machine = procedure(capture, target, started, limits)
    elif capture.writer and capture.known:
        machine = Term("Wasm_3a_print__looped", (
            Term("Target_3a_code"), started, var("m"), Term("#", (capture.writer["position"],)), *limits))
    else:
        if callee:
            runner = "Wasm_3a_looped__calling"
        elif capture.built:
            runner = "Wasm_3a_looped__built"
        elif capture.results and capture.receiver is not None:
            runner = "Wasm_3a_looped__answer"
        else:
            runner = "Wasm_3a_listing" if Rounds.listed else "Wasm_3a_looped"
        machine = Term(runner, (
            Term("Target_3a_code"), started, var("m"), *limits, *(callee.budgets() if callee else ())))
    # Prove the decoded code once. A change to a nested scan can first
    # surface in any of the lemmas that start a loop.
    code, execution = loop_literal(plan, literal, Term("Target_3a_code"), "initial_code", True,
                                   share_code=plan.keyed_walk or byte_scan)
    if execution:
        machine = replace(machine, Term("Target_3a_code"), code)
    modulo = source(Term(".Semantics_3a_Modulo", (var("m"),)))
    plan.local = "User." if callee else ""
    # Keep both the row scan and the inlined cursor refresh shared.
    if plan.joined_scan:
        Rounds.share_bound = True
        book.shared_quotes = {}
    if byte_scan and machine.name == "Wasm_3a_looped" and machine.args[4].name == ".Wasm_3a_Trip":
        budget = machine.args[4].args[0]
        if budget.name == ".Succ" and budget.args[0].name == "Semantics_3a_count":
            Rounds.scan_budget = budget
    Rounds.whole = byte_scan or plan.joined_scan or (bool(plan.long or plan.several or plan.mixed_tables) and not plan.narrow)
    # Share the large record offsets as well as the instruction tree.
    Rounds.pieces, Rounds.inputs = {} if Rounds.whole or plan.narrow or repeated else None, inputs_
    if plan.mixed_tables:
        # Keep each branch of the prepared source visible. A name for
        # the tree can hide a loop with a concrete count at this join.
        Rounds.inline = (".Goose_3a_Let", ".Goose_3a_If", ".Goose_3a_Block")
    Rounds.apart = Rounds(inputs_, "", "", book.types)
    Rounds.apart.spelled = True
    # A nested comparison carries the same row and bindings through the scan.
    nested_call = capture.emission and any("callee" in part for loop in loops for part in loop.get("loops", ()))
    if Rounds.share_bound or nested_call:
        Rounds.more = LINKS if byte_scan or plan.joined_scan else WRITTEN
    if writer:
        book.writers = {book.quote(book.invoke(f"Target_3a_callee{writer[1]}", ())): writer[1]}
        book.opaque.add(proof_digits.ENCODED)
        words, nodes = ({x["id"]: x for x in capture.evidence[part]} for part in ("tokens", "nodes"))
        book.instructions = {}
        for f in capture.evidence["functions"]:
            if "known" not in f and words[nodes[f["root"]]["token"]]["text"] == "wb_op":
                book.instructions.update(proof_digits.instructions(plan.normal(Term("Goose_3a_prepare", (Term("Capture_3a_tree"), inputs))), f["index"]))
        Rounds.more = WRITTEN
    book.constants, book.senders = {}, set()
    if book.closed:
        words, nodes = ({x["id"]: x for x in capture.evidence[part]} for part in ("tokens", "nodes"))
        for f in capture.evidence["functions"]:
            if "known" not in f and words[nodes[f["root"]]["token"]]["text"] == "wa_const":
                book.constants.update(proof_digits.constants(plan.normal(Term("Goose_3a_prepare", (Term("Capture_3a_tree"), inputs))), f["index"]))
        if book.constants:
            flags = {x["name"]: f"p{len(capture.parameters) - len(capture.globals) + i}" for i, x in enumerate(capture.globals)}
            book.wide = flags.get("cg_wide")
            at = [t.args[:3] for t in terms(plan.normal(started)) if t.name == ".Wasm_3a_FlagAt" and t.args[3] == var(book.wide or "")]
            book.width_at = at[0] if at else None
            book.opaque.add(proof_digits.CONSTANT_DIGITS)
            if at:
                book.senders = constant_senders(plan, var(book.wide), plan.normal(Term("Wasm_3a_shared__inputs", (started,))))
            else:
                book.constants = {}
    if plan.filling:
        # Even the initial size can expand to thousands of equal rows.
        # Leave this call intact for the kernel to compare on both sides.
        book.opaque.add("Semantics_3a_repeated__cells")
        # Keep the guard and row count as parameters of named pieces.
        # Otherwise the expressions for fetching and hashing a row are
        # printed anew for each use of either.
        Rounds.more = FILLING
    if ranked:
        Rounds.saved = proof_unfolding.Shared("machine")
    plan.masked_digits = "W.Mask32{}" in target_text and "W.Sub32{}" in target_text
    if agreement_only and bounded_word_scan(capture):
        runs = word_agreement(plan, inputs_, machine, modulo)
    else:
        runs = induct(plan, "runs", inputs_, machine, modulo, "S.Value", modulo)
    digits = [text for _, text in plan.digits.values()]
    # Rewriting an initial literal can still mention additional pieces below.
    written = Rounds.written(runs, *digits) if Rounds.share_bound and not (opening or execution) else Rounds.written()
    runs = "\n\n".join([written, *digits, runs])
    if ranked:
        start = runs.index("def runs(")
        runs = Rounds.saved.compact(runs[:start]) + runs[start:]
        Rounds.saved = None
    here = ", ".join(inputs_)
    # Repeated row offsets in a record update would otherwise expand
    # to thousands of successors at every suspended setter call.
    name_numbers = ranked or plan.mixed_tables or plan.revising_scan
    # A joined result carries a list of widths as well as a list of field keys.
    literal_keys = plan.filling or machine.name == "Wasm_3a_run__joined__looped"
    parts = "".join(f"import ./{module}.bend as {name}\n" for module, name in (("Unfolding", "Unfold"), ("TextPart", "Part"), ("TextPartCode", "PartCode"), ("KnownNumber", "Literal"), ("SignedAnswer", "Sent"), ("DecimalAgreement", "Dec"), ("SymbolThreshold", "Threshold"), *proof_digits.MODULES)
                    if f"{name}." in runs or (name_numbers or literal_keys) and name == "Unfold")
    rewrites = ""
    if opening or execution:
        measure = show(literal.args[0]) if literal else ""
        if literal:
            parts += "import ./Model.bend as M\n"
        runs = opening + execution + runs
        if execution:
            lhs = show(replace(machine, code, var("_")))
            rhs = show(replace(modulo, tree, Term("Capture_3a_tree")))
            rewrites += (f"%Equal.sym(W.Code,T.code(),{show(code)},initial_code_same({measure})) :\n"
                         f"    {{{lhs} == {rhs} : S.Value}}\n  ")
        if opening:
            rhs = show(replace(modulo, tree, var("_")))
            rewrites += (f"%Equal.sym(G.Expr,C.tree(),{show(tree)},initial_tree_same({measure})) :\n"
                         f"    {{{show(machine)} == {rhs} : S.Value}}\n  ")
    if name_numbers:
        # Keep identical initial runs at every internal join. The public
        # law still spells the literal keys and width from Target.bend.
        rewrites += used_numbers(show(machine), show(modulo))
    elif literal_keys and Rounds.pieces:
        # Keep the public literals aligned with the named offsets in runs.
        # Otherwise the kernel may execute the whole machine to compare
        # two spellings of a field key or a result width.
        rewrites += literal_pieces(show(machine), show(modulo), Rounds.pieces)
    final = f"""{runs}

def T.execution({here}):
{"".join(f"  +{p} = {p}{chr(10)}" for p in inputs_)}  {rewrites}runs({here})
"""
    if name_numbers:
        final = named_numbers(final, "def T.execution(", minimum=4)
    signs = PLACED_ROW + SIGNS if "placed_values(" in runs else SIGNS
    if "written_flag(" in runs:
        signs = WRITTEN_FLAG + "\n" + signs
    return script, IMPORTS + parts + f"""import ./Target.bend as T
import ./Capture.bend as C
import ./Guard.bend as H
import ./Countdown.bend as Count
import ./Falling.bend as Falling
import ./LoopFrames.bend as Frames
import ./RowEdit.bend as E
import ./Trailing.bend as Trailing
{(proof_calls.MACHINE if callee else "") + signs + (callee.machine if callee else "")}
""" + final
