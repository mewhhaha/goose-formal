# What preservation means for the Wasm32 compiler

The [predicate check](predicates.md) proves a result for a selected
compilation. For a supported return expression `e`, a checked
`predicate --wasm` run establishes the following equations, with the
input argument omitted for a constant function.

```text
C.tree() = Block(Return(lower(e)))
G.eval(C.tree(), C.inputs(x), Exact) = bit(meaning(e, x))
W.run(Target.code(), Target.inputs(x), m) = bit(meaning(e, x))
```

The last equation holds for every input pattern and modulus parameter
of this interpreter. It follows from a structural induction on predicates,
the [exact-to-modular simulation](../src/Refine.bend) and the execution
proof for this body. The body encoding, typed entry and direct links
are checked under the [Wasm assumptions](wasm.md). This bypasses the
intermediate compiler transformations. It leaves open whether every
run of each pass preserves behavior.

## Running the compiler in Wasm

Use the [pinned checkout](platform.md) and its trusted Node host.
The following commands build and replay both example modules at
two optimization levels on each of two builds of the compiler.

```sh
set -e
set --
for sample in calendar arithmetic; do
  for level in 0 2; do
    d=examples/$sample
    output=$(./gooxedo batch "$d/$sample.goose" "$d/plan.json" --complete --wasm -O"$level")
    set -- "$@" "$(printf '%s\n' "$output" | tail -n 1)"
  done
done
./gooxedo hosted ../goose-to-wasm "$@" -O0
./gooxedo hosted ../goose-to-wasm "$@" -O2
```

The default 256-page compiler built at `-O2` exhausted its data region
on calendar. A 1,024-page maximum worked for small programs but failed
to load the standard library. The hosted command now uses the
[self-build profile](platform.md#wasm-self-build) and checks its [entry point](wasm.md#selfhost-startup-and-exit).
It prints an entry receipt. Replaying that receipt reproduces the
compiler startup check. Rerun `hosted` to compare program outputs.

For each program, the command requires full replay of a current
module receipt. It runs the unmodified compiler in Node on the same
source with the same library flags. It compares the digests of the
checked IR and entire emitted binary with the replayed archive and
checks the ordered function names, IDs and source locations. Compiler
timings are excluded. It checks the source hashes again at the end.

All eight combinations matched. This extends each selected proof to
the identical bytes produced in that run, with its original assumptions
and preconditions. It does not show that both compilers agree on other
inputs or that a shared transformation is correct. Native compilation,
the host, the checkers and the proof assumptions still matter.

## Checking actual optimizer changes

Run `make compiler`, then use its module receipt in the following command.
Use a trusted local selfhost checkout. This builds and runs a native
compiler from its sources and adjacent `native` headers. The command
needs Clang, a few GiB of RAM and roughly 2 GiB of scratch space.

```sh
./gooxedo optimizer build/module-.../module.json
python3 tests/optimizer.py build/optimizer-.../optimizer.json
```

The [observer](../trusted/optimizer.py) copies the sources to a temporary
directory. It changes the driver to dump the IR on both sides of
`optimize_program` and continue to Wasm emission. The usual dump reports
an integer approximation of floating literals. The observer separately
captures their actual 64-bit payloads, including computed constants.

For each optimization level the input dump and final library must match
the unmodified compiler byte for byte. At `-O2` both must also match the
module receipt. The report records hashes of the observed driver,
optimizer, copy events, both IR dumps, Wasm, module receipt and argument proof.
Re-run the command to reproduce the measurements. The large snapshots
are temporary. Matching endpoints checks for an observable instrumentation
difference on these builds. It does not establish that the middle of
every run is identical.

### Measured local rewrites

The [checker](../trusted/folds.py) recomputes closed expressions from the
original tree. It follows immutable scalar initializers and checks fixed
array lengths, finite integer operations, ordinary and wrapping casts,
Boolean equality, and exact finite floating operations. It checks the
actual payload bits for floating replacements, including the sign of
zero. Identity casts and a false left operand of `||` must select the
correct expression. The checks assume typed inputs, initialized immutable
values and the pinned node and operator encoding.

| Change to an existing node | -O0 | -O2 |
|---|---:|---:|
| Immutable variable replaced with a constant | 13,542 | 13,542 |
| Unary expression folded | 7,637 | 7,637 |
| Binary expression folded | 686 | 686 |
| Constant cast folded | 183 | 183 |
| Identity cast removed | 77 | 77 |
| Exact floating expression folded | 10 | 10 |
| Fixed array length folded | 3 | 3 |
| Disjunction simplified | 1 | 1 |
| **Local expression checks** | **22,139** | **22,139** |

The optimized run additionally replaces 14,180 calls with blocks. For
each such call, the checker verifies the callee and result identity and
matches the original argument list against the block's initial bindings.
It requires fresh temporary symbols with the expected caller, parameter
origin, type, initializer and order. The 31,557 arguments include 18,123
previously linked to a following argument. Detaching them accounts for
every changed sibling link. The [Bend theorem](../src/Arguments.bend)
relates direct argument evaluation to installation on a private stack.
It preserves the ordered arguments and final state, or the state at the
first failure. Each argument can depend on the state left by earlier
ones. The theorem assumes the same terminating argument effects and
that those effects cannot inspect private temporaries. The checker
normalizes the matching identities to positions and checks the kernel
statement for every observed arity from zero through ten.

### Floating division in the optimizer

Run `make interfaces` to check the division projection at both optimization
levels. Replay the emitted `division.json` with `./gooxedo replay`. On the
pinned compiler it covers 147 integer operations and one additional site
in `opt_fold_binary`. The two categories have different guarantees.

[The floating projection](../trusted/float_fold.py) checks the source
tokens and typed expression tree for the float branch, including the
operation tag and the two uses of the same quotient in the NaN test. It
recognizes the corresponding Wasm instructions from the supplied float
values through the guarded call, and checks the narrowing in the setter.
At `-O0` this uses `opt_float_value`. At `-O2` the setter does the
conversion inline. The division receipt records the roots, function
indices, instruction offsets and module hash. The projection rejects a
changed instruction sequence and does not infer a theorem from the
function name alone.

[The Bend proof](../src/FloatFold.bend) starts with the divisor zero
test after operand conversion and the resulting binary64 quotient.
The guard accepts exactly a nonzero divisor and a finite quotient
whose magnitude is strictly less than the binary64 value of `1.0e308`.
A rejected fold keeps the division. An accepted binary64 fold preserves
the quotient, including the sign of zero. For binary32 it proves
agreement with one nearest-even rounding of the exact result under
`Margin`. In common integer units, the first rounding error must be
smaller than the distance to the binary32 midpoint, or preserve an
exact midpoint. Rank and its successor are adjacent magnitude encodings.
The endpoint pairs include zero and the least subnormal, and the largest
finite value and infinity. A finite intermediate result can overflow
when narrowed.

[The binary32 proof](../src/FloatQuotient.bend) derives that midpoint
condition from a weaker, local assumption about the binary64 result.
It decodes unsigned exponent and fraction fields with a separate sign.
The significand includes an implicit bit only for normal numbers. The
effective exponent of a subnormal is one. Let Δ be the spacing at the
lower of the two target encodings and let the exact magnitude in those
units be `n/d`. The two operands have the same format, so after
cancelling powers of two at least one of `n` and `d` is an unscaled
significand below 2²⁴.

For a fine spacing Δ/(2k), [GridBounds](../src/GridBounds.bend) requires
`k = 2^(26 + extra)` with a natural `extra`. This is an equality on
the target and intermediate exponents. The binary64 significand `y`
must differ from `2nk/d` by strictly less than one unit. Correct rounding
to nearest gives at most half a unit. The proof uses the weaker bound.

* When `d ≤ k`, the exact scaled numerator `2nk` and the scaled
  midpoint `(2r+1)dk` are multiples of `k` for the target significand
  `r`. Unequal multiples differ by at least the allowed error bound.
  At equality the midpoint is also on the fine grid. Two fine grid
  points less than one step apart coincide, which preserves ties
  for both parities.
* A larger denominator can arise only with an unscaled numerator.
  Then `4n ≤ d`. [Grid](../src/Grid.bend) proves that even a full
  fine-grid step cannot move the choice above the first midpoint.
* At the last target binade a separate lemma applies to any magnitude
  reaching the next power of two. It selects the upper rank. For
  overflow outside the fine-grid range, apply this lemma separately
  to both magnitudes after checking each reaches 2¹²⁸.

The intended domain uses two checked float nodes, a primitive result type
with a matching arithmetic mode (`type_id == aux`, either 10 or 11), and
stable storage. The grid proof concerns finite inputs after operand
conversion, a nonzero divisor and a finite intermediate. It assumes
the supplied fields are the actual IEEE encodings, the adjacent target
pair is correct, the sign is preserved and the binary64 division meets
the accuracy bound. Normalization of the inputs, the IEEE instruction
semantics, type classification, addressing, alias resolution and storage
remain trusted. The guard proof also covers zero divisors, NaNs and
infinities. The projection trusts the source and instruction recognizers.
Earlier dispatch, unrelated setter effects and full execution of the
three routines remain outside this local result.

The [independent oracle](../tests/float_fold.py) divides exact rationals
and rounds directly to the target grid. The [runtime test](../tests/float_fold.mjs)
calls the private optimizer in the actual compiler and compares every
stored payload to that oracle and an independent Wasm division. Each
build produced 5,242 matching payloads and preserved 1,638 expressions.
The cases include both zero signs, subnormal ties, all normal binary32
exponents, the cutoff and its neighbors, infinity and NaN. Of the
finite binary32 checks, 3,015 used the fine-grid rule and 280 the
overflow rule. These include 258 exact ties and four signed cases
one unit to either side of a midpoint after clearing denominators.

### Copies before caller-specific optimization

The observer records the block and its new nodes immediately after
`opt_replace`, before `opt_node` simplifies them. The
[copy checker](../trusted/inlining.py) uses the final optimized callee
as its reference. It walks the two trees in lockstep, checks every
child and sibling and builds separate maps for labels and symbols.
A return becomes a break targeting the new block. A loop jump must
still target its corresponding loop. The checker collects declarations
before checking uses, including multiple names introduced together.
It checks raw float bits and requires each new symbol to be fresh,
owned by the caller and attached to its own declaration.

At `-O2` the 14,180 original calls and 115 more calls found inside
earlier copies produced 14,295 events. They account for 31,862 parameter
temporaries and 32,856 locals, all 64,718 new symbols. The checker
matched 520,582 body nodes including 14,345 converted returns and
6,471 existing jumps. The 566,765 allocations in these events also
include one working block per event and 26 detached provenance records.
It recognizes the shape of those records without proving their meaning.

For 9,007 events every allocated row after the working block remained
identical through the final snapshot.

### Later changes to copied rows

For the other 5,288 events the [local checker](../trusted/folds.py)
uses the saved copy as its input expression and the final rows for
its dependencies. For example, a conjunction may select its right
operand only if the optimized left operand is the literal true.
A false left operand can justify a false result without inspecting
the right operand. The checker recomputes 16,844 scalar constants
and matches 1,007 conditional replacements and 16 conjunctions to
the selected arm. It accounts for 191 sibling links detached by
nested calls and 45 links that skip only empty statements.

These are local implications. They assume the already simplified
operands are valid in context. Two optional references propagate a
literal null. Three more uses with a narrowed reference type copy the
same null representation. The checker does **not** show that those
uses are unreachable or safe. It also checks the arithmetic identity
of two untyped negations without assigning a source meaning to them.

Every appended row is classified. Outside the copy events the checker
found 205 unused tail-loop candidates and six bindings at `-O2`, and
five bindings at `-O0`. It checks that no ordinary child, sibling,
origin, capture, branch target or symbol declaration points at them.
Fields absent from the dump, including symbol provenance, are outside
this check.

### Bounds checks

The copy relation factors out 2,893 flag differences with the final
callee. The two comparisons against the final IR report 3,676 flags
added to original rows and 2,938 added to copied rows. These counts
overlap. Neither run changed the original symbol rows or type and token
tables.

[Guard analysis](../trusted/guards.py) inventories the final rows with
a bounds flag, including inherited flags. At `-O0` all 25 are literal
indices within fixed arrays. The 6,645 flags at `-O2` split into ten groups.

| Pattern | Sites | Evidence |
| --- | ---: | --- |
| Whole slice | 650 | Both endpoints omitted, no relative bounds |
| Repeated index | 1,356 | Earlier unmarked check with the same receiver and index |
| Signed range | 998 | An earlier guard exits for a negative or too-large index |
| Paired slices | 495 | A length mismatch exits before a loop over the first slice indexes the second |
| Fixed arrays | 42 | 31 literal indices and 11 byte indices into 256-element arrays |
| Signed arithmetic | 23 | 11 quotients derived from lengths and 12 operations under sign guards |
| Short-circuit conjunction | 154 | Signed lower and upper comparisons before the right operand |
| Counted loops | 257 | `for i in 0..a.len` over an array whose length stays put |
| Control flow | 2,668 | Facts about local numbers and lengths that hold on every path to the access |
| Unmatched | 2 | Two indices in `byte_set` |

For `i >= 0 && i < a.len && a[i] != 0`, short-circuit evaluation
reaches the read only after both comparisons succeed. The checker
matches the resolved index and array, following the first operand
through fields and binary operators. In `b[a[i]]` only the access to
`a` is justified, provided the receiver `b` is a simple place.
The [Bend law](../src/Guards.bend) covers a negative index and all
three orderings against the length. The 121 i64 and 33 i32 cases
assume stable reads and ordinary signed comparisons, including
value-preserving widening from i32 to i64 for the length comparison.
The tests include a changed receiver, a different index, an inclusive
upper bound, an intervening call and an OR in place of AND.

In `for i in 0..a.len` the limit is read once and tested before every
turn. The checker accepts `a[i]` anywhere in the body if the start is a
nonnegative literal, the limit is excluded and both places have the same
root and field. The index must stay an i64 that is never borrowed,
assigned or captured by a block argument. The
[moved load check](#array-loads-moved-out-of-loops) then has to give a
reason for every write in the loop to miss the pointer and length of
`a`. Growing `a` is refused too, although it would be safe.
Loops with deferred code or closures are left unmatched.
The [Bend law](../src/Guards.bend) covers any start, length, number of
turns and steps in a turn, with any effects and any choice of the steps
that index the array. That includes branches and inner loops. It assumes
that the length is still the one the loop tests. [The tests](../tests/counted.goose)
include a `pop`, a new slice, another array, an unknown start, a later
index, deferred code, and an index borrowed directly or in a block.

The [control flow rule](../trusted/bounds.py) runs on what the patterns
above leave. It walks each function in evaluation order and carries
facts about local integers and array lengths, such as `i >= 0`,
`i < a.len`, `i <= 7`, `a.len >= 3` or `a.len <= b.len`. They come from
conditions, assertions, assignments, `for` loops, pushes and accesses
that kept their check or were already shown to be in bounds. A number
in a field of a local record counts as a local integer. An array can be
a local, a global variable or one of its fields, or have a fixed length.
A slice variable set to a whole array has its length, and one set to a
text or a list has as many elements as that. The rule also
reads sums, products, masks, remainders and right shifts, when they
cannot wrap. Masking works in unsigned 64 bits too, so `h & (a.len - 1)`
is an index of any `a` that is not empty. The rule takes for granted that
no array has more than 2^62 elements. A Wasm32 length has 32 bits.

A number in a record behind a local reference, such as `s.pos`, gets
facts as well. Other references can lead to the same record, so the rule
asks which fields a write could reach under any name. Assigning `t.pos`
drops the facts about `pos` in every record behind a reference, and so
does assigning a whole record with that field inside. Assigning an
element of an array or the target of an `i64&` drops the facts about all
fields of that type. Writing to an element of a byte array drops them all. A call drops what
the functions that it can reach might write. Facts also end when the
reference is pointed at another record.

A join keeps only facts that hold on both paths, and the weaker of two
limits. A loop repeats until its entry facts survive the body, including
every `continue`. If a limit still rises after two turns, it is dropped.
Assigning an index drops its facts, apart from what is known about the
new value. For a whole record or array that happens before the new
value is computed. It is built in place, so nothing learned about it
counts until all its parts are stored. A function's result is
built where its caller keeps it, so a function that returns records,
arrays or slices learns no length of the same kind from globals and
references. A result that is not a number can share the storage
of a returned local, so the results after it start without facts. A return from another
function builds its value in a place the rule can't see, so no fact holds
while it is computed. Several results
assigned at once are treated the same way. Popping from an array, replacing it, or calling a function
that might do either drops the facts about its length. Which functions
might is computed over the whole call graph, by the kind of array.
Growing an array keeps `i < a.len` and its smallest size. A number that
is borrowed or used in a block argument gets no facts, and neither do the
fields of a record that is. Functions with deferred code, `yield` or
unsafe casts to or from anything but numbers are skipped.

A slice `a[i..j]` needs `0 <= i <= j <= a.len`. The rule refuses ends
that are counted from the back.

The two accesses left are in `byte_set` of the standard library. They
index a fixed array with a counter that grows by at most one in each of
256 turns. The rule checks that the counter is below 3, but not that it
can never wrap around to a negative number.

The [Bend law](../src/FactFlow.bend) covers runs of any length with any
effects. If the facts hold at the start, each step keeps them, and they
put every index below its length, then removing the checks changes
nothing. Smaller laws cover combining `i < n` with `n <= a.len`, moving
an index by one and growing an array. The limits of masks, remainders,
shifts, sums and products have no law of their own yet. That the walk computes such facts
for the compiler's IR is trusted, as is the reading of each condition.
[Labelled accesses](../tests/bounds.goose) check both answers in a few
seconds, without a module receipt. The arguments also build the observed
compiler and repeat this on optimized code.

```sh
python3 tests/bounds.py
python3 tests/bounds.py ../goose-to-wasm/selfhost clang
```

The [arithmetic check](../trusted/quotient.py) traces nonnegative i64
dividends to a length, an immutable binding of such a value or a
quotient of one. Six divisions by 2, four by 8 and one by 64 use
this rule. Six divisions and six remainders by 10 use a comparison
with a nonnegative literal on the current branch or loop iteration.
Reassigning the dividend ends the fact. Only immutable scalar parameters
can keep it across calls. Preceding actions are recorded and assumed
to preserve the sign, including through aliases.

[Quotient.bend](../src/Quotient.bend) proves signed division and
remainder agree with unsigned operations for a nonnegative dividend
and positive divisor. For powers of two it uses the quotient and
remainder identity to prove that a logical right shift computes the
quotient. The kernel statements are checked against the observed
operations and divisors. These are local IR checks. They assume valid
lengths and do not match these sites to emitted instructions.

For a fixed array the report gives the largest possible index and the
number of spare elements beyond it. The checker accepts nonnegative
i64 literals up to 255 and u8 indices, with no relative indexing or
implicit conversion. The proof covers all values up to the stated
maximum. In particular a byte index requires at least 256 elements.
This assumes a well-typed byte value and a valid array of the given
length. Evaluation of the index and its effects still takes place.

For repeated indices the checker walks expression and statement trees in
evaluation order. It compares resolved symbols, types, dereferences
and members. Each arm inherits the incoming facts. At an `if` join or
the end of a short-circuit expression, the same earlier check and the
same ordered stores must reach both paths. A bypass edge cannot inherit
a check that only ran on the other arm. The Bend join law allows each
arm to have its own outcome, including a trap. The projection assumes
the syntactic facts imply the corresponding predicate on each edge.

A builtin length read on a simple place keeps the facts. Other calls,
unknown operations and loop boundaries discard them. After a store,
only an earlier access to the assigned element can survive, conditional
on the listed assignments preserving its guard. If the control flow rule
shows this too, the access counts there, as all 491 do. A new index binding
cannot reuse a check on the old binding. A signed range guard stays
available for the same array and index until invalidated.

On the same optimized IR, intersecting facts at short-circuit joins
added 281 matches. Statement joins added 21, the length rule added
10 and carrying signed range facts added 50. A fresh instrumented run
confirmed the increase from 3,847 to 4,209 of 6,645 flags. The
[branch cases](../tests/joins.goose) include an index reassignment,
a call and a store that only occur on one arm.

The paired
case requires two slice names with the same integer element type.
The loop compares each element to the other slice at its own iteration
index and exits on a mismatch. Neither slice can be reassigned on a
back edge. Both checks accept a return or an explicit break to the
enclosing inline block. An inlined return carries its results in
`left`, so the traversal follows nested blocks there as well.

The range law covers all three orderings for nonnegative indices and
the early exit for a negative index. The paired law uses induction on
the lengths and index. It assumes iteration supplies a valid index in
the first slice. [Tests](../tests/optimizer.py) reject a strict upper
comparison, a different exit target, the wrong slice length and an
unrelated iteration index.

[Bend](../src/Guards.bend) proves the whole slice check succeeds for
every length, including zero. For repeated checks the first failure
still stops evaluation. If the check succeeds and its truth is stable,
removing the second check preserves both normal and stopped outcomes
of arbitrary intervening effects. The proof assumes a well-typed IR, ordinary sequential
evaluation, a real check at the first access, stable reads and no hidden
mutation. In particular, it does not discharge alias or header separation
across writes. No access in the compiler rests on that any more. The traversal and projection into these
models remain trusted. No body replay or whole-pass claim follows.

## Array loads moved out of loops

At `-O2` the code generator reads an array's pointer and length once
before a loop when it believes that nothing in the loop changes them.
Run the check on the [pinned compiler](platform.md) with

```sh
./gooxedo hoists ../goose-to-wasm/selfhost
```

This builds a copy of the compiler that reports each descriptor it
caches and each access that uses one. The Wasm must match the ordinary
compiler byte for byte. The [checker](../trusted/hoists.py) ignores
the result of `cg_hoist_disjoint`. It walks the whole loop again in the
optimized IR and must find a reason why each write misses every cell
read to reach the pointer and length. It refuses the build otherwise.

| Rule | Why the write misses the descriptor |
|---|---|
| `slots` | Both lie directly in named storage, in different variables or fields. |
| `older` | The descriptor came by reference from the caller and the write is to a local of this call. |
| `kinds` | The written value holds no descriptor of that type. Constness and array capacity do not count as a difference. |
| `spare` | New elements land past the length. The array's own length is checked by the rules above. |
| `private` | The descriptor is a slice variable that no reference or closure can reach, so no call can change it. |
| `calls` | The called body writes only plain data or its own locals and calls nothing but read-only builtins. |

A slice and the array it views are different descriptors that share
elements. Writing an element therefore needs no separation unless the
element itself holds a descriptor. A reborrowed reference has no known
root, so only `kinds` can separate it. The pointer inside a reference
or reference field is a further cell that must stay unchanged. Shrinking
an array that may contain the descriptor is refused, because a later
push could reuse its cells.

[Bend](../src/Hoists.bend) proves that a loop with the cached descriptor
and one that reloads it before every effect reach the same memory, state
and exit. It holds for any number of effects, any behavior between them
and a descriptor of any width. It needs only the effects that the original
loop reaches to miss the descriptor. [Separate.bend](../src/Separate.bend)
derives that from distinct slots, including nested fields and older
storage, and from distinct kinds of cells. One concrete loop
satisfies the premise while storing elsewhere, and another shows that the
results differ without it.

| Compiler build | Descriptors cached | Loops over a cached view | Accesses checked |
|---|---:|---:|---:|
| Wasm32 | 1,236 | 851 | 2,016 |
| Wasm64 | 566 | 851 | 1,279 |

[The tests](../tests/hoists.py) run both builds. They also break three
of the compiler's rules. Each broken compiler prints a wrong answer for
[aliasing loops](../tests/hoist_aliases.goose) that the ordinary compiler
gets right, and the checker refuses the moved load.

**The pinned compiler gets at least three patterns wrong.** It looks for
writes in only the first [result of an inlined function](../tests/hoist_results.goose)
and only the first [initializer of a declaration](../tests/hoist_bindings.goose).
A `pop` in the second leaves the loop with the old length, so both
programs print 1224 at `-O2` instead of 924. It also keeps using cached
lengths in [deferred code](../tests/hoist_defer.goose) that runs when
the loop returns, even if [another loop](../tests/hoist_defer_loop.goose)
in that code caches the same array on a different exit. So each access
is checked against the loop whose copy it used. An inner loop that needs
the length can also [take over the pointer](../tests/hoist_defer_pointer.goose)
that an outer loop cached, so the inner loop must start inside the outer
one. The checker refuses all five programs. The compiler's own build
passes, so it contains no such access.

The projection from IR to these laws is trusted. That includes the
`private`, `calls` and `spare` rules, which have no Bend statement of
their own, and the use of the loop theorem once for the pointer in a
reference and again for the descriptor behind it. The kinds of cells are
fixed for one effect, although growing an array turns spare cells into
elements. The projection also assumes well-typed IR, checked lifetimes
and that growing one array never moves another or writes outside its own
data region. Unsafe casts outside the loop are not examined. The emitted
load instructions and the bounds checks that use a cached length are not
compared with this model. This is evidence for each checked compilation
and leaves the general pass theorem open.

## Relation required at each pass

Fix the entry point, input values, platform, import implementations and
resource assumptions. A run starts in a pair of related states. The
relation maps source values and live allocations to the representations
at the next stage. It records which regions belong to the caller, which
are mutable, which references may alias and which storage is private.
Renaming a local or relocating an allocation can change the mapping.
All aliases to the same live object must agree under the updated mapping.

An observable behavior consists of the ordered external events and an
outcome. Events include calls and returns across the import boundary,
visible writes through shared references and transfers of ownership.
The outcome is one of the following.

* A normal return includes the result tuple, externally visible globals,
  live caller memory and ownership of returned values.
* A specified failure includes its class, prior events and any visible
  state the failure contract preserves. A trap cannot implement a
  successful return. A resource failure can be excluded only by a stated
  resource premise such as sufficient spare capacity.
* Divergence includes every finite prefix of observable events and the
  fact that no return or failure occurs. An infinite sequence of private
  steps cannot implement a terminating source execution.

For every allowed target run there must be a source run with matching
observations, related result and final states, and the same outcome.
Require a target execution to exist for every admitted entry. A stuck
state is a failed proof obligation. Under deterministic semantics this
requires the same behavior in both directions. Private scratch writes
can disappear only with a proof of disjointness and restoration of all
required frame state. For consecutive passes, compose state relations
through an intermediate state and apply observation matching backwards
from the final run to the original run.

These are specification requirements for the full compiler. The current
`S.Fault` includes unsupported or undefined evaluations. [Refines](../src/Refine.bend)
places no requirement on the modular result for such an exact evaluation.
Totality excludes that case on the admitted domain. A loop budget
exhaustion is a fault and gives no evidence of divergence. The local
interpreters have no general import trace or divergence semantics.

## Passes to check

The links identify the pinned
[driver path](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/driver.goose#L1842-L1936).
The checked dump and the Wasm library come from separate invocations.
The check-only path can run bounds analysis for check-free obligations.
The code generation path calls the optimizer before emitting the library.
Each row lists the relation that a general proof still needs.

| Stage | Required correspondence |
|---|---|
| [Binding and operation lowering](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/checker.goose#L8441-L8532) | Resolve each source occurrence to its declaration and overload. Preserve evaluation order, coercions and the lifetime of every borrow. |
| [Record layout](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/checker.goose#L2174-L2303) | Map field identities to byte extents, alignment and components. Preserve all permitted aliases and disjointness of other fields. |
| [Folding and inlining](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/optimizer.goose#L1265-L1460) | Relate original frames to renamed slots. Evaluate each actual once. Preserve overflow, short-circuit evaluation, early exits and effects. |
| [Tail calls](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/optimizer.goose#L1642-L1723) | A back edge must enter with the simultaneous argument values of the recursive call. Prove matching return and divergence behaviors. |
| [Bounds and pass scheduling](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/optimizer.goose#L4278-L4516) | Every eliminated check needs a path invariant valid after aliasing writes. Check which transformations actually ran for each optimization level. |
| [Function body emission](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen.goose#L8092-L8152) | Relate variables and continuations to slots, stack shapes, branch depths and scratch storage. Check instruction evaluation, calls, failure paths and frame restoration. |
| [Collection and region layout](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen.goose#L11186-L11567) | Preserve reachable functions, table entries, initial global values, memory limits and disjoint storage. |
| [Module assembly](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen.goose#L12739-L12953) | Check function indices, signatures, exports, imports, thunk identities, helper bodies, section lengths and initialized data against the final bytes. |

The same relation is required at `-O0` and `-O2`. The optimizer's
`inline_calls` flag can also be enabled by check-free declarations.
An optimization level alone cannot certify which rewrites happened.
A per-pass proof would need intermediate artifacts or independently
checkable certificates for these rewrites. C generation, native
providers, Wasm64 and execution by a particular engine remain separate
targets.
