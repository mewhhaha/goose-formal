# Contracts, results and calls

A precondition describes the inputs a caller must supply. With no
preconditions Gooxedo requires a successful result on every input.
Opt in with `--contracts FILE` or the `contracts` field of a batch request.

## Contract interface for receipt format 8

Start with a Goose source file and an optional Bend law file. To get
editable proofs and inspect the obligations before checking them, run

```sh
src=examples/calendar/calendar.goose
draft=$(./gooxedo goals "$src" working_day --wasm \
    --returns '["&&","is_weekday",["!","is_holiday"]]')
cat "$draft/LAWS.bend" "$draft/Safety.bend"
./gooxedo verify "$src" working_day "$draft" --wasm
```

With no expression, `goals` normally drafts a success law for the projected
signature. For [paired slices](#compare-two-slices) it can also draft an
elementwise comparison law. You can instead give an existing Bend file as the third
argument. For example, try `weekday examples/calendar/weekday.bend`.
Gooxedo preserves those laws and attempts their proofs by reduction and
case analysis. Hints go to standard error. Standard output contains the
new directory. There is no verdict or receipt until `verify` succeeds.

Keep the same function selector, `--module`, `--params`, `--library`,
`--contracts`, `--wasm` and optimization options when verifying.
Copy the following user files to your project to keep edits. The other
files show the context Gooxedo generates again on each verification.

| Input | Meaning |
|---|---|
| `--contracts FILE` | [JSON list of conditions](#writing-a-condition) for the entry and named callees. Use the same file with both commands. There is no implicit assumption from a previous proof. |
| `LAWS.bend` | Named postconditions, including effects and termination properties. Each law must mention `Model.run` directly. Write one `for` binder per line for automatic proof search. |
| `PROOF.bend` | Implement each imported law with a Bend `def`. Supply the [safety proofs](#proof-obligations) here when reduction is insufficient. |
| `CALLS.bend` | Optional separate implementation of `Safety.calls`. |
| `BACKEND.bend` | Optional implementation of `Target.execution` for the selected Wasm build. |

The file names and roles above are the user interface. The generated
proof text and internal helper names may change. Verifying a directory
treats its laws as custom Bend statements. For automatic reconstruction
of an exact JSON result on replay, pass `--returns` directly to
`verify` instead. For automatic proofs of custom laws, pass just the
law file. Neither workflow requires keeping the draft.

### Effects and unchanged state

Describe both the new value and what stays unchanged. For example,
the [byte writer](../examples/emission/byte/LAWS.bend) imports `Bits` as
`B`, `Semantics` as `S` and the generated model as `Model`. It specifies

```python
law emit:
  for +xs: List<&2,Nat>
  for +x: Nat
  {Model.run(xs,x) == S.Good{S.Buffer{xs,[B.low(8n,x)]}} : S.Value}
```

This fixes the old prefix and exactly one appended byte. It assumes
the exclusive live buffer and successful allocation described by the
receipt. It does not specify arbitrary heap regions or allocation failure.
Likewise, express a cursor update through its resulting record, as in
[advance](../examples/advance/LAWS.bend).

### Loop invariants and termination

Use a Bend predicate in the law file for the relation between the initial
state, intermediate states and result. In the proof file, prove it at
entry and after each step, then derive the postcondition at exit.
For a bounded model, include a decreasing measure or a bound on steps
and prove the available budget suffices. Success at one arbitrary test
budget cannot establish termination on all inputs.

The [probe law](../examples/tables/probe/LAWS.bend) gives a complete
example. Its `FirstSlot` predicate packages a path with `d` misses,
the returned index, a strict bound on `d` and a proof about **every**
budget. [The proof](../examples/tables/probe/PROOF.bend) connects that
predicate to the projected loop, including wraparound. It supplies the
entry witness and totality proof separately. See the [run instructions](../examples/tables/probe).
Only recognized loop forms can be projected. General loop annotations,
arbitrary recursion and unrestricted heap effects remain unsupported.

### Diagnosing a failed proof

Read the selected Goose file, line, column and function name first.
This locates the declaration, including an imported overload. For a law
file the diagnostic also identifies the original law and, when available,
the case Bend failed to prove. In the [calendar example](../examples/calendar)
an incorrect upper bound fails for Saturday. A failed proof search alone
does not establish that the law is false.

* For `Safety.satisfiable`, provide an admitted input or correct the condition.
* For `Safety.calls`, check the callee arguments along each executed branch.
* For `Safety.total`, inspect possible faults, bounds and loop exhaustion.
* For `Target.execution`, inspect the emitted instructions and memory assumptions.
* If branch search reaches its limit, `goals` keeps the obligations for
  manual proof. If projection itself fails there may be no model to inspect.

## A cursor that moves after a successful read

```sh
lib=../goose-to-wasm/build/bin/stdlib/binary.goose
spec=examples/advance/conditions.json
./gooxedo verify "$lib" advance examples/advance --contracts "$spec" --wasm
./gooxedo verify "$lib" read_u8 examples/reader --params 'Reader&' --contracts "$spec" --wasm
```

The [file](../examples/advance/conditions.json) names the declaration
and gives its condition as an expression over the function's parameters.

```json
[
  {
    "function": "advance",
    "params": "Reader&,bool,i64",
    "requires": ["||", ["!", "ok"],
      ["<=", ["+", "size", ["position", "r"]], ["len", ["data", "r"]]]]
  }
]
```

For `advance`, the result is **conditional**. If `ok` is false the
position stays unchanged, even for an invalid starting position or
size. If `ok` is true the mathematical sum of size and position must
fit in the input slice. That excludes negative i64 bit patterns on
valid slices. In this case the position increases by exactly `size`.
The [proof](../examples/advance/PROOF.bend) supplies a concrete witness
that a one-byte advance is possible.

For `read_u8`, the result is **unconditional**. The precondition applies
to a captured helper. The caller must meet it every time that helper
executes. The [caller proof](../examples/reader/CALLS.bend) uses the
first read's success bit to justify the update. It works even when the
Wasm optimizer inlines the helper.

### An i64 position shared across reads

A function that returns values can also take one exclusive `i64&`, such
as the position in the compiler's [cache readers](../examples/cache/get).
The model takes the word it holds on entry and pairs every result with
the word it holds on exit. In a condition, the parameter's name is its
entry value.

```sh
selfhost=../goose-to-wasm/selfhost
./gooxedo verify "$selfhost/main.goose" cache_get_u32 examples/cache/get/u32 \
  --module "$selfhost/cache.goose" --contracts examples/cache/get/u32/conditions.json --wasm
```

The condition requires a nonnegative position with room for four more
bytes below 2^63. The position need not be inside the slice. If fewer
than four bytes remain, the reader returns zero and `false` and leaves
the position alone. The eight-byte reader makes two such reads. With
four to seven bytes remaining it still returns zero and `false`, but
the position has moved by four. Its [law](../examples/cache/get/u64/LAWS.bend)
states this case.

A second reference parameter, a wrapping or narrower update, and a call
that passes anything except the parameter itself are rejected. The one
exception is a caller that owns the position. It can lend a mutable i64
local, as `driver_number` does with `let n, ok = cache_parse_uint(text, &pos)`,
and the model then carries on from the word that the callee left there.
Both extractors accept this only in a `let` with two results.

[`cc_compiler_parallel_used`](../examples/loops/cc_compiler_parallel_used.json)
looks for a global symbol named `GP_COMPILER_PARALLEL_MARKER`.
It skips nonglobal symbols and missing token indices. The entry
condition checks every eligible token, including those after an
earlier match. Only a token whose 32-bit width is 27 needs a readable
span of text. The comparison may stop on the first different byte.
Its loop has room for all 27 bytes and a final test, even when the
first symbol has a shorter name.

[`cc_parse_helper_id`](../examples/loops/helper-id/conditions.json)
reads a decimal helper number from `buf[at..to]`. An empty or reversed
range returns −1 before reading any byte. Otherwise the proof requires
`0 ≤ at < to ≤ buf.len` and a signed limit below 2⁵⁹. A nonpositive
limit is allowed. The loop consumes every digit but updates the number
only while it is below the limit. Each update therefore fits in a
signed 64-bit word, even if the decimal run is arbitrarily long.

The result must be strictly below the limit. A following ASCII letter
or underscore inside the range also makes the reader return −1.
The [proof](../examples/loops/helper-id/PROOF.bend) keeps the cursor
within the slice. The accumulator is a number and can exceed the
length of the slice, as it does on the one-byte input `9`.
The machine proof uses both bounds on the digit before replacing
its masked 32-bit subtraction with the source byte subtraction.

`cache_parse_uint` walks the position across the text in a loop. The
loop must be bounded by `pos < text.len`. The model gives it one trip
per byte plus one, and running out of trips is a fault, so the proof has
to show that the position grows. The [law](../examples/cache/parse/LAWS.bend)
says what every exit leaves behind. Text without a digit at the position,
and a number above 2^63 - 1, both return zero and `false`, and the
position stops at the first digit that does not fit. The condition is a
nonnegative position. The [law for `driver_number`](../examples/driver/number/LAWS.bend)
needs no condition: the result is `true` only if the digits are the whole text.

`driver_size` cuts an optional `K`, `M`, `G` or `T` and an optional `B`,
in either case, off the end of a size and gives the rest to `driver_number` as a checked
subslice. Its [law](../examples/driver/size/LAWS.bend) allows at most 18
digits and rejects any size of 2^63 or more. The condition is a
nonnegative length. The model counts the reader's trips from the
subslice, so its proof first shows that exact and wrapping arithmetic
agree on where the subslice ends.

A loop may also advance by whole blocks, as in `cache_sp_bytes`:
`while pos <= limit` reads eight bytes at fixed offsets and adds eight,
and a second loop reads what is left. Both loops run under the same trip
limit, one trip per byte of the slice plus one. The
[law](../examples/cache/bytes/LAWS.bend) says that the function absorbs the
length, then each full block as a little-endian word, and then one more
word only if bytes are left. The condition is a nonnegative length.

A position can also end a slice, as in `cache_expect`, which compares
`text[pos..pos + literal.len]` with a literal. That end is an ordinary
checked addition, because the emitted code adds 64-bit words. The same
holds in a function whose body has a loop over a range, `for i in a..b`.
In every other function `a..a + b` keeps the mathematical sum, which the
slice check bounds. The [law](../examples/cache/expect/LAWS.bend) says
that the answer is `true` exactly when the literal fits before the end of
the text and its bytes are those at the position, and only then does the
position move. The condition is a nonnegative position and literal length
whose sum stays below 2^63.

## Signed arithmetic

For [this Goose function](../examples/arithmetic/arithmetic.goose), the
precondition admits exactly the pairs whose signed sum fits in i64.

```sh
./gooxedo verify examples/arithmetic/arithmetic.goose add --wasm -O2 \
  --contracts examples/arithmetic/add.json --returns '["i64.add","a","b"]'
```

```json
[{"function": "add", "requires": ["add-safe", "a", "b"]}]
```

The check includes both endpoints, −2^63 and 2^63 − 1. Removing the
precondition leaves a reachable overflow, so Gooxedo cannot prove
totality. `sub-safe` and `i64.sub` have the corresponding meaning for
subtraction. `mul-safe` tests the exact signed product and `i64.mul` returns
the product under the same overflow policy. Use signed i64 operands or
integer literals. For i32 parameters use `["widen", x]` first.

The [i32 sum and difference](../examples/arithmetic/i32.json) use
`["defined", ["i32.add", "a", "b"]]` and its subtraction counterpart.
An i64 return type widens the result after the i32 overflow check.
For example, adding 1 to the largest i32 still overflows in
`fn next(x: i32) -> i64 { return x + 1; }`.
The [addition law](../examples/arithmetic/add_i32/LAWS.bend) and
[subtraction law](../examples/arithmetic/sub_i32/LAWS.bend) check
the overflow decision using signed ranks. The rank of a signed i32
is its mathematical value plus 2^31. With the guard satisfied, the
answer is the low word of the sum or difference.

With [one i32 and one i64](../examples/arithmetic/mixed.json), the
i32 is sign extended before the operation. Widen the same operand
in the guard and in the result. For `a: i32` and `b: i64`, the
subtraction guard is `["sub-safe", ["widen", "a"], "b"]`.
Reversing the operands admits `0 - INT64_MIN`, which overflows.
The exact contracts exclude overflow. The release Wasm tests also
check the wrapped value immediately beyond each signed endpoint.

For an i32 `x`, [subtraction from a negative literal](../examples/arithmetic/offsets.goose)
uses the same width even when the checked literal node is an i64.
Write the literal as −1 − t, where 0 ≤ t < 2^31. Then −1 − t − x
fits exactly when x + t fits. The [rank proof](../src/SignedOffset.bend)
shows that both tests reduce to comparing the rank of x with the
unsigned pattern of the literal. When both tests pass, the result word
is the bitwise complement of x + t. The proof cancels x + t modulo
2^32 and uses the bounds on both word patterns to show equality.

For example, `-1000 - x` requires `["defined", ["i32.add", "x", 999]]`.
The last safe input is 2147482648. Its successor gives an exact source
fault and wraps in release Wasm. All three
[contracts](../examples/arithmetic/offsets.json) also check
`["==", ["i32.add", "x", 0], "x"]`. This constrains the proof's
natural number to the 32-bit input domain. The
[complement law](../examples/arithmetic/from_minus_one/LAWS.bend)
covers every such input, including both signed endpoints.

The compiler's multiplication guard returns a Boolean. Its contract
uses `mul-safe` as the **result**, with no entry condition. This checks
both acceptance and rejection, including the boundary at −2^63.
With `SELFHOST` set to the compiler's `selfhost` directory, run

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json --only opt_mul_safe --wasm -O2 --check-group
```

Use `["div-safe", "value", "divisor"]` to exclude a zero divisor and
−2^63 divided by −1. A nonzero divisor alone is insufficient.
`["i64.div", "value", "divisor"]` truncates toward zero. See the
[proof and compiler alignment example](wasm.md#signed-division).

`["i64.rem", "value", "divisor"]` computes the [Euclidean remainder](wasm.md#signed-remainder).
For this operation, `["!=", "divisor", 0]` suffices. The examples below
check variable operands and the compiler's constant-divisor lowering.

```sh
./gooxedo batch examples/division/math.goose examples/division/plan.json --wasm -O2
```

For unsigned words, use `u64.div` and `u64.rem` with a nonzero divisor.
The [unsigned examples](../examples/division/unsigned.json) include
signed operations that become unsigned after a lower-bound test.

```sh
./gooxedo batch examples/division/unsigned.goose examples/division/unsigned.json --wasm -O2
```

For a complete example, run the [signed product plan](../examples/products/plan.json).
Its ten functions cover variable factors, 0, 1, 2, 4, 8, 16 and 2^32.
The doubling and 2^32 cases exercise both operand orders.
The proof search splits the successful and overflowing paths at the
product test. Bend checks that the program, the guard and the return
expression use the same operands.

```sh
./gooxedo batch examples/products/math.goose examples/products/plan.json --wasm -O2
```

The compiler's [word offset](../examples/emission/word-count/LAWS.bend)
multiplies by the result of `wa_bytes()`. Its condition depends on the
target width.

```json
["if", "cg_wide", ["mul-safe", "words", 8], ["mul-safe", "words", 4]]
```

[The range proof](../src/Product.bend) admits a product of magnitude
2^63 exactly when its sign is negative. The `outcome` law describes
the source result even on overflow. The `offset` law proves the returned
word on admitted inputs.

Unary i64 negation uses checked subtraction from zero. The
[checker root lookup](../examples/checker/root-head/LAWS.bend)
uses a nonnegative key directly in `root_nodes`. A negative key encodes
a `root_symbols` index as `-value - 1`. Its
[entry condition](../examples/checker/root-head/conditions.json)
checks both subtractions on the negative path. The source negation
of −2^63 overflows before the final subtraction. On that input the
optimized Wasm body wraps and returns the missing-head sentinel.
The `wrapped` law characterizes this path as well. The
[index proof](../src/RootNumber.bend) establishes the nonnegative
symbol index `(2^64 - 1) - bits64(value)` for every negative key.
The [writer](../examples/checker/root-index/LAWS.bend) uses the same index.
Its condition bounds only the table that the key selects.

The [signed cache writer](../examples/emission/i32) requires
`["fits-i32", "v"]`. The contract compares the original i64 with
the sign extension of its low 32 bits. The [cast proof](../src/Narrowing.bend)
relates this independent test to the checked conversion, so negative
values down to −2³¹ are included. The writer appends four little-endian
bytes, and the reader recovers the 32-bit pattern.

Conditions can be path dependent. In [cg_align](../examples/codegen/align.json),
an alignment of one bypasses all arithmetic. On the other path,
`value + alignment` must fit before the contract uses that sum in the
next subtraction. Logical AND and OR short-circuit in evaluation order.
The existing `+` operator still denotes an unbounded sum of natural
magnitudes, as used for slice endpoints.

## Integer arrays

For an observed `i32`, `u32`, `i64` or `u64` array field, `value` names
the single element column. For example, the following postcondition for
`check_variable_index` returns the signed sentinel for missing indices.

```json
["if", ["||", ["negative", "symbol"],
              ["signed>=", "symbol", ["len", ["field", "c", "variable_lookup"]]]],
  -1, ["cell", ["field", "c", "variable_lookup"], "symbol", "value"]]
```

The index expression is evaluated before the bounds check. A function
that observes only an array length cannot mention its elements in a
contract. The [capture count contract](../examples/tables/integers/cg_capture_count.json)
follows an integer lookup into a record array and allows a missing row.

[Encoding a lifetime root](../examples/integer_slices/encode-root.json)
looks in an integer table before searching a slice. Zero maps to itself.
For another nonnegative root, a nonnegative source in the table takes
precedence over every entry in the slice. Otherwise the first matching
index `i` gives `-2 - i`, with `-1000000000` for no match. The condition
only checks the slice on the search path. It requires the length to fit
a signed word and the subtraction to fit a signed i32 at every index.
This is sufficient even when the first match is at the end of the slice.

The model keeps the exponent in `-2` symbolic until the slice length is
known. Both branches of `initial_power` return the given exponent. Before
evaluating the loop, the proof checks that inserting this identity leaves
the source tree, the entry condition and the Wasm instructions unchanged.
This avoids expanding a 64-bit negative constant into a unary number
while checking the first iteration.

## Check ordered output

[announce.goose](../examples/output/announce.goose) writes its argument
to stdout, then two bytes to stderr. Its [law](../examples/output/announce.bend)
specifies the channel, order, and payload for every message, including
an empty one.

```sh
d=examples/output
./gooxedo verify "$d/announce.goose" announce "$d/announce.bend" --wasm -O2
```

A successful void body returns a trace. Each element pairs a Boolean
(`False` for stdout, `True` for stderr) with a byte view. The outer
pair joins this event to the rest of the trace. `S.bit(True{})`
terminates it. This distinguishes an empty call, an empty payload and
two adjacent writes. Use the same `write` function in your own law.

The direct stream profile supports straight-line calls to
`write_stdout` and `write_stderr` on a byte parameter or UTF-8 literal,
and empty procedures. It admits zero arguments or one `const u8[:]`
or `i64` argument. A call to a second output function can supply the
remaining events, as in [guide_usage](../examples/output/usage/LAWS.bend).
If a single diagnostic call precedes a constant i64 return, the result
pairs the complete trace with that status. The
[editor fallback](../examples/output/editor/LAWS.bend) proves both
the argument to `driver_error` and status 2. The compiler plan uses the same profile for the
[driver diagnostic](../examples/output/error/LAWS.bend), the
[versioned guide header](../examples/output/header/LAWS.bend) and
the guide sections. The two extractors check the external links.
The module audit binds the `env` import names and packed i64 signatures.
Bend checks the actual call indices, each quoted instruction and the
bytes from initialized static views. The proof assumes those static
bytes still have their original values, the input is readable, and the
host writes each requested view in order, returns normally and leaves
module state unchanged. It covers the requests made by the program.
Host failures and device delivery are outside the theorem.

### Insert a row into a bucket

[`type_link`](../examples/tables/type-link) puts one row into the chain of
its hash bucket. Its [condition](../examples/tables/type-link/conditions.json)
requires the row and at least one bucket. The bucket must be empty, or
its last row must exist and either be smaller than the new row or belong
to a finite chain. The number of buckets
does not need to be a power of two for the proof. A mask of any other
length reaches only some of them.

[`O.linked`](../src/OrderedLink.bend) defines the result. In the third
case `O.gap` follows the chain while its rows are smaller than the new
one, then the link of the new row and the one in front of it change.
No hash, no other link and no other bucket changes. The law follows the
steps of the function. It does not require or conclude that a chain is
in ascending order, or that the new row was absent from it. A row that is
already linked can end up behind itself. Callers have to unlink it first,
as `type_reindex` does.

### Synchronize a hash index

[`type_index_sync`](../examples/tables/type-index) hashes every type that
has no link yet and puts it into its bucket. With fewer buckets than types
it first doubles their number, empties them and links the old types again.
Its [condition](../examples/tables/type-index/conditions.json) allows any
index that covers all types. Otherwise there must be one link for each
indexed type, fewer than 2³⁰ types in total, and either too few buckets or
no bucket whose last row lies behind the indexed ones.

[`Y.synced`](../src/TypeSync.bend) defines the result: the same types, the
links with the hash of every new type, and the buckets. Two more laws
describe it. If the chains held exactly the indexed types in ascending
order, they do so for all types afterwards. A rebuild gives that order
whatever the old buckets and links held. It also leaves two buckets for
every type, and their number is an u32. The condition of `type_link` is
proved for both of its calls, and that of `type_hash_of` for its one call.
Stored hashes of old types are kept. A
change to an indexed type has to go through `type_reindex`.

### Look up a hash bucket

[`type_find`](../examples/tables/type-find) synchronizes the index and
returns the first row in the bucket of a hash. Its
[condition](../examples/tables/type-find/conditions.json) is the one of
`type_index_sync` and at least one bucket: the index has buckets already or
there is a type that it does not cover yet. The [law](../examples/tables/type-find/LAWS.bend)
gives the answer and the record after the call.

### Number the rows of a table

[`node_extra_index`](../examples/tables/node-extras) returns the row of
`node_extras` that belongs to a node, and adds the row if there is none. An
array holds the number of each row plus one, so zero means no row. A
non-negative id is a position in `node_extra_direct`, which is filled with
zeros up to that position first. A negative id is looked up in the hash table
`node_extra_slots`, which is rebuilt with twice the size at half load.

[`X.result`](../src/NodeExtras.bend) defines the result. Two more
[laws](../examples/tables/node-extras/LAWS.bend) describe it. An entry that
exists is used again and changes nothing. After any call the entry of the id
is the answer plus one, and that row holds the id. For a direct entry that
existed before, the second law assumes that its row was the right one,
because the function does not check it.

The [condition](../examples/tables/node-extras/conditions.json) keeps the
lengths and the id below 2³⁰, since an entry has 32 bits. For a direct entry
it says that the entry names an existing row. For a negative id it says that
the hash table is empty or satisfies the condition of `node_extra_slot`, and
that a rebuild finds a free slot for every row with a negative node.

### Read the extra row of a known node

[`check_names_storage`](../examples/known/check_names_storage.json) can
reject a negative pool or node before any lookup. For a pool without a
component owner, its entry condition follows the same left links as
`check_place_root`. Otherwise it checks the entry to
`check_resolve_component`, including the token views that can be used
in a name comparison. The resolver can replace the symbol table. The
condition requires the pool to exist in that new table only when a
successful resolution reaches a member. The member's left child must be
readable only when its symbol matches the new component.

[`cg_index_add_scaled`](../examples/known/cg_index_add_scaled.json) and
[`cg_publish_header`](../examples/known/cg_publish_header.json) need a slot
and a byte count that fit the signed 32-bit event fields only when they
read a local. No header read occurs if publication is disabled or the
helper is absent.

[`cg_sp_resolve_params`](../examples/known/cg_sp_resolve_params.json)
checks the byte count again before each get and set, on the function
returned by the preceding call. An unchecked call or a missing resolver
leaves both parameters untouched.
[`cg_resolve_location`](../examples/known/cg_resolve_location.json)
similarly checks the resolver's result before saving a local. A missing
resolver returns the original slot without reading it.
[`cg_temporary`](../examples/known/cg_temporary.json) checks the selected
type and the space it occupies, then threads the current frame and byte
buffer through the address and save calls. The saved slot includes the
parameters and the existing locals.

[`cg_copy_frame_prefix`](../examples/known/cg_copy_frame_prefix.json)
first checks the type walk required by `cg_frame_prefix`, including every
tail index and offset addition. A zero answer leaves the body untouched.
Otherwise each `cg_get` must accept its local and the code length at the
point of that read. The second length follows the destination read and
the first address conversion. The final buffer includes both address
conversions, the byte count and the four bytes of `memory.copy`.

[`cg_wire_add_i64`](../examples/known/cg_wire_add_i64.json) checks the
length used by `cg_set` after the get, the constant and the add opcode.
Small constants append two bytes directly. Larger ones take the buffer
returned by `wb_signed_op` before the add.
[`wB_slice_repoint`](../examples/known/wB_slice_repoint.json) reads the
pointer first in wide mode. In narrow mode it checks the byte count
after the signed mask and the bitwise-and opcode.

[`cg_message_bytes`](../examples/known/cg_message_bytes.json) reads the
cursor, data and length slots. The inlined `wb_copy` appends the four
bytes of the memory copy instruction. Two more reads use the buffer
with that prefix. Finally `cg_set` checks the current length after the
addition opcode, which depends on the address width.

[`cg_frame_tail_destination`](../examples/known/cg_frame_tail_destination.json)
reads an existing parent destination and a field node. A negative
construction asks for a fresh state. Any other construction must name
an existing state. The header must fit a local read, and the save must
fit after the read, the field offset and the addition have changed
the code buffer. The parent’s lifetime and entry pass through unchanged.

[`cg_region_cursor_slot`](../examples/known/cg_region_cursor_slot.json)
loads the header’s second word and saves it. With a fixed heap this is
the result. With a dynamic heap the next two reads use the returned
slot. The final save must still fit after the first save changes the
local table. On a wide target the two truth-test bytes and the select
byte count toward the code length at that point.

[`cg_region_publish_at`](../examples/known/cg_region_publish_at.json)
stores the top through the cursor. Only the statistics path checks
the serial increment and the labels for a conditional update to the
maximum. A dynamic heap adds an outer condition. Each new block sees
the fields returned by the previous call, including the serial after
the outer block opens and the label stack after the inner one closes.

[`cg_owner_read_capacity`](../examples/known/cg_owner_read_capacity.json)
checks the header slot and current code length. Ordinary owners load
the fourth control word directly. The image path opens a conditional
block, so its serial must increment safely. Both widths check the code
length after the image load. With event recording enabled the next
slot read sees an extra event with that length as its start, operand
zero and opcode five. The buffer includes the else byte in either case.
The final block close needs a label in the table returned by the opener.

[`cg_set_array_anchor`](../examples/known/cg_set_array_anchor.json)
reads the array kind and length width from the indexed type. A variable
array with zero stored width uses mode six and a one-byte length. A
limited array uses mode five and a two-word length. The other modes
depend on the stored width. The writer emits the anchor, mode, data
address, initial length and variable flag at words 4, 5, 0, 1 and 3.
Each slot read uses the current code buffer and both slots must fit a
signed i32. The tests distinguish the order of writes and include both
address widths for all six modes.

[`cg_sp_call_fix`](../examples/known/cg_sp_call_fix.json) checks each slot
and the current code length just before each `cg_get`. A missing
previous span (`was == -1`) emits zero. Other negative values of
`was` emit the largest signed 64-bit integer. Any negative `now` emits
zero. Only the checked call needs the location slot.

[`cg_sroa_has_padding`](../examples/known/cg_sroa_has_padding.json),
[`cg_record_prefix`](../examples/known/cg_record_prefix.json) and
[`cg_byte_record_bound`](../examples/known/cg_byte_record_bound.json)
follow links starting at the type's first field. Each guard checks the
next addition against the running signed total before advancing the
field cursor. The padding search can stop at the first padded field,
even if the remaining links cycle. The prefix stops before the tail and
does not read it. The byte bound uses ten bytes for an encoded scalar
and returns at least one. Both size sums use the wide offset condition
below only on padding fields with the sentinel. Ordinary fields use
`cg_size` with the current width flag when a size is needed.

[`node_layout_aux`](../examples/known/node_layout_aux.json) returns
the signed offset directly unless it is −2³¹. Even a negative ID needs
no table in that case. The sentinel selects a wide offset. For that
case the condition uses the direct entry installed by
`set_node_layout_aux`, with a nonnegative ID and a positive one-based
index into the extra rows. The subtraction must be defined as an i32.
The guarded call proof shows that this path needs no hash lookup.

[`cg_inline_argument`](../examples/known/cg_inline_argument.json) and
[`cg_callback_expression`](../examples/known/cg_callback_expression.json)
inspect the origin only on the matching node kind. If the extra flag is
absent the helper returns the i32 sentinel −1. A negative origin skips
the second read. On a call, the callback test instead follows a symbol
only when it is present, and looks up its node only for a non-builtin
function.

[`cg_named_result`](../examples/known/cg_named_result.json) and
[`cc_has_capture`](../examples/known/cc_has_capture.json) start a chain
at the corresponding field of the extra row. A negative link terminates
the walk. Each visited binding must be a node. A matching ordinal or
symbol stops the walk before the next link is read. A cycle with no
match exhausts the bound and does not satisfy the condition.

[`cc_inline_argument`](../examples/known/cc_inline_argument.json) can
check the node itself or walk a list of bindings. Its condition checks
each link and each required direct lookup along the list. The code can
return false earlier if the origin of a binding is missing or is not a
parameter. In that case the proof allows either outcome of the remaining
entry checks, since neither can change the result.

[`thread_queue_declaration`](../examples/known/thread_queue_declaration.json)
walks origins while the two node kinds agree. A negative declaration
needs no node. A missing flag, a negative origin or a change of kind
ends the walk. In that last case the proof checks the origin's kind
but needs no extra row for it. A cycle of matching kinds fails the
bounded walk. The C wrapper
[`cc_queue_declaration`](../examples/known/cc_queue_declaration.json)
uses the same condition for its entry and the delegated call.

[`cg_bundled_host_param`](../examples/paths/cg_bundled_host_param.json)
requires each nonnegative type index it reads to be in range. Scalar
and slice forms need only the first type. References can also need a
target type. Only a constant reference to a struct with a declaration
on the `b` path needs the library lookup. A token outside the table
returns false. A valid token needs a source, and only a library source
needs a valid text interval for the `ByteSet` comparison.

[`ws_fn_is_eligible`](../examples/known/ws_fn_is_eligible.json) checks
one node before scanning the checker's specializations. An out-of-range
node number returns false. A node of another kind, a missing body or a
negative symbol also needs no further checks. For a function with a body
and a nonnegative symbol, the entry condition requires a valid symbol,
the [library lookup condition](../examples/loops/library_node.json),
the direct lookup below if the extra flag is set, and a specialization
count that fits a nonnegative signed i64. This applies even when the
flags, owner, library or origin would rule the function out before the
scan. The scan rejects the function on the first specialization whose
original node matches it.

The [inlined instance](trust.md#checking-a-read-only-receiver) of
`library_node` takes a read-only `const Program&` even though its
declaration says `Program&`.

When a lookup needs an extra row, these proofs require a positive
one-based direct entry pointing inside `node_extras`. The compiler can
also search `node_extra_slots` on a miss. The direct entry keeps that
fallback unreachable, even if the slot table is empty.

The call proof also checks the entry of each inlined accessor. For
`node_origin`, `node_named_results` and `node_captures` this includes
paths that can use the hash table. The caller proves the applicable
branch on each visit. When the repeat test depends on an origin, its
earlier comparison still applies after the accessor check.

### Beside a record update

A void body that edits its record can also make one call to a stream
helper. The capture stores its trace in one more field of the record,
numbered after all declared fields. The field starts as the empty trace,
so a path that reports nothing leaves `S.bit(True{})` there. The
[option setters](../examples/options) use this for `DriverOptions`,
which has fields 0 to 49. Their [laws](../examples/options/target/LAWS.bend)
state the new option on a known name. On an unknown name the option
keeps its old value, `bad` is set, and field 50 holds the three writes
of the diagnostic. The order between a write and a store to the record
is not observed.

The call must be in the entry function, whose only record must be the
one it edits. The helper must take one byte view. A second call is
rejected, since it would replace the events of the first one.

For `driver_help`, the middle write loads `GOOSE_TO_WASM_VERSION`.
The two projections resolve its immutable literal declaration. The
module checker runs the compiler's straight-line initializer through
the call site of `main` and reads the descriptor from the global's
layout address. It cross-checks the pointed-to bytes with active data
segments. Bend checks the load, the resolver path with an empty alias
list, and all three writes, including the 2,399-byte final literal.
The descriptor and bytes must still hold those values at entry.
This check supports initialized literals up to 4,095 bytes.

The silent laws for [gp_barrier](../examples/output/empty/LAWS.bend)
and [gp_daemon_serve_finish](../examples/output/finish/LAWS.bend)
apply to the empty Wasm fallbacks. See the [platform boundary](platform.md)
for the native implementations.

## Compare two slices

For a loop shaped like [these two functions](../examples/iterate/paired.goose),
`goals` can draft a result law and induction proof from the checked
operations. The functions can have different names in your project.

```sh
src=examples/iterate/paired.goose
draft=$(./gooxedo goals "$src" equal_order --wasm -O2)
./gooxedo verify "$src" equal_order "$draft" --wasm -O2

rules=examples/iterate/window.json
draft=$(./gooxedo goals "$src" at_position --contracts "$rules" --wasm -O2)
receipt=$(./gooxedo verify "$src" at_position "$draft" --contracts "$rules" --wasm -O2 | tail -1)
./gooxedo replay "$receipt" --require-current
```

The [i32 result](../examples/iterate/specs-order/LAWS.bend) requires
equal lengths and a match at every position for signed lengths
representable on Wasm32. The [byte result](../examples/iterate/match-bytes/LAWS.bend)
checks a pattern at a given offset. Its [contract](../examples/iterate/window.json)
requires a nonnegative start and a representable signed end position.
When that position exceeds the requested window, the answer is false
even for an empty buffer. Otherwise, the buffer must contain the entire
pattern range.

The entry condition comes from the supplied file. When adapting this
example, change the function and parameter names in the JSON file.
Passing an existing law file or `--returns` keeps your own specification.
The drafts remain unchecked until `verify` succeeds.

## Calls that update a cache inside a predicate

A Boolean expression can call a function that changes the caller's
record. The [example](../examples/receiver_queries/query.goose)
writes the first key and uses `||` to skip the second call on a hit.
The [entry condition](../examples/receiver_queries/select_key/conditions.json)
requires the first key to be in range. The second key may be out of
range on a hit. On a miss both writes execute. If the keys coincide,
the later value wins.

```sh
d=examples/receiver_queries
./gooxedo batch "$d/query.goose" "$d/plan.json" --wasm -O2 --complete --check-calls
```

The two projections bind each executed query once. Its answer controls
the next branch, and its receiver supplies the next read or write.
This also covers `&&`, negation, comparisons on matching Boolean or
signed 64-bit results, local results and guarded setters on a single
receiver. The [update law](../examples/receiver_queries/update_key/LAWS.bend)
checks a conditional classification followed by a write to another key.
The proofs include the changed rows and every untouched row. They do
not establish which entries in an application cache are trustworthy.

On a fault the formal observation is a fault. Separate
[runtime checks](../tests/receiver_queries.mjs) inspect memory at a
trap, including when a valid write precedes a failing second lookup.

## Indices into record tables

The lifetime checker's [life_is_ref](../examples/tables/refs/laws/life_is_ref.bend)
returns false on a negative type ID. Otherwise the checker reads the type
kind and tests for a reference or slice. The function itself has no upper
bound guard. Its [contract](../examples/tables/refs/life_is_ref.json)
requires a valid row on the path that reads the table.

```json
[
  {"function": "life_is_ref", "requires":
    ["||", ["negative", "ty"], ["<", "ty", ["len", ["field", "p", "types"]]]]}
]
```

The field must be part of the checked projection. The audit reconstructs
its ordinal from the declaration and checks the corresponding member
expression in BendTT. The proof includes the empty-table case for negative
IDs. Admitting the first index past the end breaks the proof of totality.

The [alternative type contract](../examples/lifetimes/alt-type/conditions.json)
selects between two tables. A negative signed 32-bit component means
the lifetime root supplies the type. The root index can be arbitrary on
the other path. A negative index widens to a 64-bit pattern above every
valid Wasm32 table length.

```json
[
  {"function": "life_alt_type", "requires":
    ["if", ["negative", ["field", "alt", "component"]],
      ["<", ["widen", ["field", "alt", "root"]], ["len", ["field", "l", "roots"]]],
      ["<", ["widen", ["field", "alt", "component"]], ["len", ["field", "p", "nodes"]]]]}
]
```

## Conditional calls through symbol and type tables

The optimizer's [array test](../examples/optimizer/array/conditions.json)
reads a symbol only when a nonnegative index is within the optimizer's
facts. It tests bits 1 and 7 of the symbol flags and bit 2 of the facts.
Only an eligible symbol with a nonnegative type ID needs a row in the
types table. The [proof](../src/ArraySymbol.bend) characterizes the whole
domain, including the inputs that would reach an invalid row.

The [receiver test](../examples/optimizer/receiver/conditions.json)
calls that helper only for impure arguments and a negative field number.
Its proof checks the helper's condition on precisely that path. The
[shared proof for table reads](../src/Rows.bend) follows short-circuit
branches and allows the compiler to eliminate the second explicit
index check. The machine still checks each memory access.

## Bitmap scans

The [first live cell](../examples/bitmap/scan/live.json) uses this rule.

```json
["bitmap", ["field", "l", "live_bits"], ["field", "l", "live_words"], "after"]
```

Both fields must be distinct observed arrays of scalar u64s on the same
record. The [entry predicate](../src/Semantics.bend) checks both lengths
fit u32 and every data word fits u64. For `n` data words there must be
exactly `ceil(n / 64)` summary words. Bit `b` of summary word `g` is set
if and only if `64*g + b < n` and the data word there is nonzero. This
forces all padding bits clear. Two empty arrays are valid.

The signed i64 parameter `after` may be −1 or any value from 0 through
2⁶³−2, including positions beyond the last cell. The sentinel starts the
search at zero. The upper bound lets the source add one without overflow.
A stale summary fails the precondition. The compiler routine itself
assumes consistency and does not validate it at run time.

## Following table links

For a fixed number of hops, the [symbol decoder](formal-count.md) uses

```json
["counted-prefix", ["field", "p", "nodes"], "fn_node", "first", "next",
  ["i64.sub", ["i64.sub", 0, 1000000], "e"]]
```

The operands are one observed table, an i64 index parameter, two signed
i32 columns of the table and an i64 count. The count must lie in
`[0, len(table)]`. The parameter must index a row. Starting at that row's
sign-extended `first`, require a valid cursor initially and after each
of exactly that many sign-extended `next` links. The final cursor needs
no successor. Repeats are allowed. This Boolean expression expands to
ordinary guarded reads and a bounded `G.Walk`. The caller supplies no
loop body, fuel or expected result.

[Checking a cached slice of symbols](../examples/lifetimes/decode-symbols.json)
takes two walks. `life_watch_can_decode_lsyms` returns false for a negative
function index or one outside `watch_fn_sym_base`. Otherwise it also reads
`watch_fn_sym_count`, even when the base is negative. A negative base or
a count mismatch stops the check before either walk.

The first walk counts formal parameters, starting at the function node's
`first` and following `next` to a negative index. Each reached row must
exist. A cycle exhausts the bound supplied by the nodes table. The second
walk checks up to `count` cells from `first` in the encoded slice. A
nonnegative code indexes `p.symbols`. A code from −999999 to −1 denotes
local index `-1 - code`. Smaller codes denote formal index
`-1000000 - code`. Each index must be below its corresponding count for
the check to succeed.

The condition guards each reached read and signed addition or subtraction.
The first invalid code returns false immediately, so no later row in that
slice needs to exist. The [examples](../tests/decode_symbols.py) include a
one-cell slice with the maximum signed i64 count and an invalid first code.

The checked source subtracts `1000000` from zero. The machine uses the
negative constant directly. To avoid expanding a 64-bit word into unary
during loop conversion, `initial_magnitude` keeps the low seven bits
symbolic until the length of `enc` is known. Both branches return those
bits unchanged. The proof checks the identity on the source tree, the
condition and the Wasm instructions. It then checks that the two literal
magnitudes add to `2^64` and that the subtraction yields the Wasm word.

[Ordering functions in a lifetime island](../examples/lifetimes/compare-functions.json)
starts by comparing unsigned hashes. The last two arguments to
`life_isl_cmp_fn` select positions in the input slices. A difference in
`local_h0` decides the order before the first read of `local_h1`. Unequal
hashes in either slice avoid all reads of `isl_fns` and the program tables.
The proof that the precondition can hold uses `local_h0 = [0, 1]`, positions
1 and 0, and empty slices and tables for all remaining inputs.

On a tie, both node indices must be valid. Each nonnegative node symbol
needs a row in `p.symbols`, even when the other symbol is negative. A
negative symbol or name token denotes a missing name. Missing names sort
first, and a comparison with one skips both token rows.

With two names, both token rows must exist and both signed i32 differences
`end - start` must fit before widening to i64. The comparator scans up to
the smaller length, skipping the scan when that length is nonpositive.
Only reached text offsets need to be valid. The first different byte decides
the result, so the [cases](../tests/island_compare.py) include a read past
the end that is avoided on unequal bytes but faults on equal bytes.
On equal prefixes the signed lengths decide the order.

The [lifetime root encoder](../examples/lifetimes/encode-root.json) returns
an i32 and a success bit. For a negative root it returns zero with
`allow_none`. Root zero and the globals root use distinct constants.
None of these cases reads a table. Other roots need a row in `l.roots`.

When a positive frame owns the root, `life_isl_enc_cls_ord` first tries
the frame's class range. If the root lies outside that range, the helper
scans `typed_roots` up to the first match. The caller passes its fifth
argument unchanged to the helper's fourth parameter. The
[capture](../trusted/general_loops.py) uses that
input's row count plus one for the final test. Only a direct name for
the same read-only integer slice can supply this limit, and a previously
chosen text or table limit still takes precedence.

Only calls from the branch where `fid > 0` and `rt.class_frame == fid`
must satisfy the
[class ordinal contract](../examples/slice_queries/class_ordinal/conditions.json).
It requires a valid frame row. Both `3 * class_base` and
`classes + 3 * class_base` must fit signed i64, as must `r - classes`
on a direct hit. The unsigned value of the product plus
`typed_roots.len` must be at most `INT64_MAX`. These bounds exclude
negative class bases and can exclude calls whose source would return
normally, for example when both the range check and an empty scan skip
the multiplication. `Safety.calls` proves that inserting the helper's
check preserves every answer under the encoder's entry condition.

A nonnegative class ordinal becomes `2 + ordinal`. A global symbol needs
a row in `l.isl.glob_ord` only after the symbol and flag checks succeed.
Its nonnegative ordinal becomes `-1 - ordinal`. The condition guards the
signed arithmetic that each path reaches and requires the encoded values
to fit i32. A missing ordinal gives zero and a false success bit.

For the globals constant, [Wasm](../src/Wasm.bend) returns a 32-bit pattern
under the success flag. For an offset it returns the low 32 bits. The
[tests](../tests/island_encode.py) distinguish both result orders and
reject patterns of the wrong width.

A table cell can supply the index of a later lookup. For instance, the
[C code generator](../examples/tables/pool-mode) reads a symbol to get
a node number. Either negative sentinel means no pool. Otherwise a
second lookup reads the node flags. The [condition](../examples/tables/pool-mode/conditions.json)
guards the first read before it refers to the node number.

```json
[
  {"function": "cc_pool_mode", "requires":
    ["||", ["negative", "symbol"],
      ["&&", ["<", "symbol", ["len", ["field", "p", "symbols"]]],
        ["||", ["negative", ["cell", ["field", "p", "symbols"], "symbol", "node"]],
          ["<", ["cell", ["field", "p", "symbols"], "symbol", "node"],
            ["len", ["field", "p", "nodes"]]]]]]}
]
```

The [Wasm generator](../examples/tables/pool-stride) also checks
`m.pool_global`. When the pool is disabled, or the symbol is outside
the table, its [contract](../examples/tables/pool-stride/conditions.json)
requires no valid link. A live link must be in the node table. The
answer then depends on the flags and the target address width.
The two generators treat the flags differently. For instance, setting
only bit 18 yields a stride of 512 in `cg_global_pool_stride` and
mode zero in `cc_pool_mode`.

A cell expression names a column by its Goose field name. Only columns
already observed by the program are available. An out-of-range lookup
in an evaluated condition faults, so the input fails the precondition.
The index is a signed parameter, a column or a nonnegative literal.
Short-circuit operators let the condition avoid that lookup altogether.
A Boolean column can guard a later lookup. For example, the
[visibility contract](../examples/lifetimes/visible/conditions.json)
requires a frame only when the current island is nonzero and the key
identifies a local cell.
The [function result example](../examples/tables/result/conditions.json)
also shows how to follow a signed 32-bit link through three tables.
The kernel audit reconstructs the table and column ordinals and checks
the entire condition against the term in the proof.

Use `["byte", ["field", "m", "fn_pin_ret"], index]` for a byte-array
element. The index must be an integer expression. A signed i32 index is
widened before the read. An invalid index faults whenever the read is
evaluated. The [byte proof](../src/QueryByte.bend) preserves this test
while relating the loaded value to the Wasm interpreter's byte lookup.
In [the pin decision](../examples/tables/node-pins/conditions.json),
dispatch and missing backend functions bypass this read. Only an
ordinary function with a valid backend index consults the flag.

`cg_call_sroa_return` checks the combined function and builtin mask
against the ordinary function flag. Search recognizes a closed i64 OR
of small constants as a candidate for the folded Wasm mask. Bend still
checks the equality. The return law requires a positive result slot
and matching result type before returning the slot.

The [paged lookup](../examples/tables/paged) takes two signed i32
slices. Its domain law proves both directions of the entry condition.
Negative keys, missing pages and negative directory entries return
`-1` even with an empty pool. On a hit, the signed directory entry
plus the low ten bits of the key must index the pool.

The [two callers](../examples/tables/paged_fields) pass whole views of
embedded arrays, such as `st.sr_dir[..]`. The checked call binds each
view to its own formal parameter. The audit follows the parameter into
the callee to identify element reads. A length test alone only observes
the header.

### Recursion with a depth limit

A query on a record, a row and a depth may call itself when its first
statement tests `node < 0 || depth > K`, as in the [literal tree check](../examples/checker/literal-tree).
Each nested call must pass `depth + 1`. The capture reads `K` from the
test. It allows `K + 2` calls on a path, whatever the depth at entry, so
that the call past the limit can return early. An entry at a positive
depth has calls to spare. A call beyond that number faults, and the
totality theorem has to show that none is needed. This also covers a
guard that does not return. A query with a
negative depth would recurse for longer, and the [condition](../examples/checker/literal-tree/conditions.json)
excludes it.

```json
["visits", ["field", "p", "nodes"], "node", "depth", 64, [
  [["||", ["==", "kind", 18], ["==", "kind", 19]], ["left", ["field", "p", "nodes"]]],
  [["==", "kind", 19], ["right", ["field", "p", "nodes"]]],
  [["==", "kind", 17], ["symbol", ["field", "p", "symbols"]], ["node", ["field", "p", "nodes"]], ["right", ["field", "p", "nodes"]]]
]]
```

This condition follows the links from the row `node`, for `65 - depth`
routes at most. A depth past the limit, or a negative one, asks only for
the start row, so the condition also requires `depth >= 0`. Every index on the way must be negative, which ends the
route, or select a row. Each route starts with a [row test](#paths-in-either-direction)
and lists its steps. A step names a signed link of the current row and
the table that it enters. All tables belong to one record. A route that
ends in the first table goes on from that row with every route again. In
the example, a name leads to its symbol, then to the declaration, then to
the declared value.

The condition says nothing about rows that the routes do not reach, nor
about a column in a row whose test fails. Other nodes keep offsets and
tokens in the same columns, so a condition on whole columns would be
false for real programs. It allows cycles, because the limit ends them.
The nodes need not hold a tree. The last route may ask for a row
that the query no longer reads.

The [constant tree check](../examples/checker/float-constant-tree)
also asks for the numeric type of a name between its own calls. A name
that fails those tests continues with the statements after its `if`, so
the capture holds a second copy of them, with its own recursive calls.
An immutable local that those statements declare has the same slot in
both copies. A mutable one or a copied row is rejected. The extractor also rejects a nested `if` that ends in such a test
when another statement follows it in the same block.
[Shared lemmas](../src/DepthCall.bend) cover the Wasm of a function that
calls itself and answers with a boolean.

A caller without a depth can enter such a query at zero. The
[literal operand check](../examples/checker/literal-scalar) starts both
queries this way, and its condition writes `0` in place of the depth
parameter. No other number is accepted there. The caller lists the
condition of each query and proves it for its own arguments.
A query with a depth limit can also call another one, or itself, at any
depth. The number of calls does not depend on the depth, so the source
and Wasm models give the inner query the same number everywhere.
The [floating literal check](../examples/checker/float-literal-tree) does
both. It calls itself for operands, blocks and the arms of a conditional,
and it starts the integer literal check at the row itself, one level down.
Its [Wasm proof](../src/FloatLiteralCall.bend) runs each block once with the
answers of the inner calls left open, and a
[second module](../src/FloatLiteralWalk.bend) shows that the source gives the
same answer at every depth.

A step may end in `"required"`, as in `["left", ["field", "p", "nodes"], "required"]`.
Its link must then select a row. Without the word, a negative link ends
the route. A query needs this if it reads the row without a test for a
negative index. The floating literal check does so for both operands of
arithmetic, because it reads their types as soon as it knows the operator.

### Recursion bounded by the rows

A query without a depth guard in its first statement may still call itself
when its first statement after any guards binds the row at one of its
numbers to an immutable local, or a column of that row, as in the
[check for closed control flow](../examples/checker/bottom). The capture
then allows one call more than that table has rows. When every call
follows a link of that row, a path that visits no row twice never needs
more, and only the last call can have an index without a row. A guard has to answer that call, because the read of the
row would fault. A call beyond that number faults too.

```json
["ends", ["field", "p", "nodes"], "node", [
  [["==", "kind", 11], ["last", ["field", "p", "nodes"]]],
  [["==", "kind", 27], ["right", ["field", "p", "nodes"]]],
  [["==", "kind", 27], ["third", ["field", "p", "nodes"]]],
  [["==", "kind", 20], ["symbol", ["field", "p", "symbols"]]]
]]
```

This condition uses the same routes as the one above, but it is stricter.
Every path from the row `node` must end, so a cycle that the routes can
reach makes it false. Two paths may meet, and the rows that no route
reaches may hold anything. A route can be followed more often than the
query does. Here the first one also covers a block that a jump can leave
early, for which the query answers without a call.

Such a query can also loop over the children of its row, as
[`cg_index_effects`](../examples/codegen/recursive/index-effects.json) does:

```goose
var child = n.first;
while child >= 0 {
    if cg_index_effects(p, child) { return true; }
    child = p.nodes[child].next;
}
```

The body may start with immutable locals. Then it needs at least one
guard, and all of them have to return the same answer. The last statement
moves the cursor along a link. Only the tests of the guards can hold
nested calls. Each start of a loop gets one visit more than its table has
rows, apart from the bound on the calls, and a visit beyond that number
faults. The condition has to name the first child and the `next` link as
routes. It then covers the later children too, although the query may
stop at an earlier one. A function body that the parser has not read yet
keeps a token number in `left`, so a condition that follows `left` from
every row does not cover such a tree.

The record may be followed by up to four numbers, such as the two rows
that [`model_top_const_eq`](../examples/codegen/recursive/top-const-eq.json)
compares and its depth. The row that bounds the calls can come from any
of them, and a call may pass each one on, replace it by a link or add to
it. A condition on two rows joins one `ends` for each with `&&`. A call
binds its arguments one after another, so an argument may not read a
number whose place an earlier argument has taken, also when that number
stays the same. A test like `depth > 64` on the last number changes the
form when it is part of the first statement. With one row and a depth it
bounds the calls, as above, unless the body has a loop as one of its
statements. Then the rows bound them, as for
[`cg_heap_expr_mentions_global`](../examples/codegen/recursive/mentions-global.json).
With more numbers the query needs a loop. Later tests of the depth do not
change the bound on the calls.

The children can also be rows of another table, such as the fields of a
type. The rows of the types then bound the calls and those of the nodes
bound the loop. A second list of routes, with the table that they start
from, says how a path goes on through the fields. It is the last part of
the condition for [`cg_snapshot_field`](../examples/codegen/recursive/snapshot-field.json):

```json
["ends", ["field", "p", "types"], "id", [
  [["==", "kind", 8], ["declaration", ["field", "p", "nodes"]], "stop"],
  [["==", "kind", 8], ["first", ["field", "p", "nodes"]]],
  [["&&", ["==", "kind", 5], ["==", "array_kind", 0]], ["element", ["field", "p", "types"]]]
], [["field", "p", "nodes"], [
  [true, ["next", ["field", "p", "nodes"]]],
  [true, ["type_id", ["field", "p", "types"]]]
]]]
```

A path goes on from the row where a route ends if that belongs to one of
the two tables. With `"stop"` at the end, as for the declaration of a
type, the row only has to exist. A path must end before it has visited
more types than there are, and each list of fields on it must end as well.

The cursor can also take a new value under a guard just before the loop.
[`cg_from_bytes_needs_check`](../examples/codegen/recursive/from-bytes.json)
starts at `t.first`. For a struct with a declaration, it replaces that
cursor with `p.nodes[t.declaration].first`. The two readers evaluate
the initializer first, then the test and only the selected value. The
condition checks both field lists of a struct even when the declaration
supplies the cursor. For an ordinary checked struct they list the same
fields. Tuples use only their own list, and padding fields need no type.

```sh
./gooxedo batch "$src/main.goose" examples/compiler.json --only cg_from_bytes_needs_check --wasm -O2
```

[`model_zero_is_value`](../examples/codegen/recursive/zero-value.json)
starts with an empty list. A struct or enum uses the list on its
declaration, if present. A tuple uses its own list. Only fixed arrays
follow their element, and padding fields skip their type. The proof
counts the rows along these paths, so the condition also checks them
when the depth guard or an early answer would stop the query sooner.
For example, in `struct Cell { next: Cell&, key: i64, }`, the reference
is a leaf. It requires a value other than zero. The query never follows
the link from the reference back to `Cell`.

Some queries read the first row without a test for a negative index, such
as [`cg_field_defaults`](../examples/codegen/recursive/field-defaults.json).
Their links end in `"required"`, and a second part, joined to the `ends`
by `&&`, asks for the start row itself: `["signed>=", "id", 0]`. A padding
field has no type and the query skips it, so the route through the fields
starts with `["bit-clear", "flags", 19]`.

A query of this kind needs no handwritten proof when its condition is one
`ends` or several joined by `&&`, it is the only recursive function that it
calls and the plan gives no expected result. If the file also has the
condition of a function that it calls, the generator proves that each such
call meets it, at every level. It may hold two loops, for which the condition has to
be a single `ends`, and the first child must come from its own row. A
number that a call adds one to must have passed a test like `depth > 64`
with a limit below 254, which keeps the sum in range. The query can also
mark its rows as described [below](#marked-rows). With `"auto": true` in
the plan or `--auto`, the [recursive proof generator](../proof_recursion.py)
writes the laws for all levels of calls by induction on their number:

```sh
./gooxedo verify "$src/main.goose" cg_replayable \
  --module "$src/codegen.goose" --wasm -O2 --auto \
  --contracts examples/codegen/recursive/replayable.json
```

It proves definedness and compilation, as for other automatic proofs.
[Recursion.bend](../src/Recursion.bend) holds the lemmas on replies and
routes that every such proof uses. A query may copy its row, as
`let n = p.nodes[node]` does. Each call then needs a stack frame, and
[FrameRecursion.bend](../src/FrameRecursion.bend) has the lemmas that
restore the frame of the caller. The receipt names the stack space.

The answer can be a flag or an `i64`, as in
[`check_pattern_first`](../examples/checker/recursive/pattern-first.json).
The generator also covers a query with a [depth limit](#recursion-with-a-depth-limit)
that has no loop and calls itself with `depth + 1`, such as
[`model_resizable_array_in`](../examples/checker/recursive/resizable-array.json).
Its condition is an `ends` for the start row and, joined by `&&`,
`["signed>=", "depth", 0]`. The proof counts the calls from the depth and
the rows on the path from the `ends`. [DepthLimit.bend](../src/DepthLimit.bend)
has these lemmas.

For a query with two tables, `visits` takes the same second table and
routes as `ends`. Both [the heap growth query](../examples/codegen/recursive/heap-type-growth.json)
and [the reference query](../examples/codegen/recursive/heap-type-refs.json)
test the row index first, then return at `depth >= 12`. The last depth
that can recurse is 11. Both conditions also require a nonnegative depth.
Only a route back to the type table spends one level. A list of fields or
variants must end within its own visit bound every time it is entered.
For example, the growth query can follow a `Cell&` field of `Cell` back
to the same type until depth 12. A sibling list that never ends fails
the condition even if its first field could decide the answer. The routes
can also inspect the type of a padding field that the query skips.

[`life_has_generics`](../examples/checker/recursive/has-generics.json)
takes a nonnegative depth and stops after depth 16. A negative type
index returns true even past that cutoff. A reference, slice or array
follows its element. For a struct or enum, the path to the fields goes
through a nonnegative declaration index. A missing declaration leaves
the cursor at its negative initializer. A tuple uses its own first
field. Each list must end, but references can lead back to a type the
query has already seen.

```sh
./gooxedo batch "$src/main.goose" examples/compiler.json --wasm -O2 \
  --only cg_heap_type_can_grow --only cg_heap_type_has_ref_or_slice
```

[`source_embed_literal`](../examples/paths/embed-literal.json) takes
the left child of a cast or a unary `*`. At a name it can instead
follow the symbol to its declaration and then the right child. The
condition asks for a terminating path along those links from the given
node. It allows negative links and leaves unrelated rows alone. It is
conservative at a name, checking the whole route even when flags, the
declaration kind or the depth cutoff would stop the query sooner.
The [three row copies](wasm.md#record-tables) share one frame per call.

For example, with a file called `payload.txt` next to this module,
the checker resolves the argument `path` to an immutable global.
Its declaration's right child is the string literal, so the query
returns the token of `"payload.txt"` after one recursive call.

```goose
let path = "payload.txt";
let data = embed_file(path);
export fn length() -> i64 { return data.len; }
```

Check the compiler query itself with

```sh
./gooxedo batch "$src/main.goose" examples/compiler.json --only source_embed_literal --wasm -O2
```

The generator runs outside the trusted
part. When it finds no proof, for example because the condition leaves
out a link that the query follows, it names the tests on the way to the
fault it could not exclude.

### Marked rows

[`opt_length_le`](../examples/optimizer/length-le/conditions.json) follows
relations that can form a cycle, so no condition on the paths would do. It
keeps the rows that it is using in the bits of its last argument:

```goose
for i in 0..bs.elen {
    let bit = 1 << i;
    if (seen & bit) != 0 { continue; }
    let e: const OptLenEq& = bs.eqs[i];
    if e.a_sym == a_sym && e.a_field == a_field &&
       opt_length_le(bs, e.b_sym, e.b_field, b_sym, b_field, seen | bit) { return true; }
}
```

The query needs one to five `i64` arguments besides its record, where the
last one holds the marks, a loop from zero to a count in the record, and a body that starts with the bit and the test
that skips a marked row. More immutable locals and skipping tests may
follow, and then guards that all return the same answer. Only the tests of
the guards can hold nested calls. As above, the rows of the table bound
the calls, and a call past the bound faults.

The generator proves that this never happens for `opt_length_le`. It follows
the code that the compiler emits for that query, so another query of this
form may be captured and still need a wider generator or a manual proof. Each nested call marks a row
that was free, so it leaves one free row less, see
[Marks.bend](../src/Marks.bend). The condition has to say that the count
fits both the table and the 64 bits of the marks:

```json
["&&", ["<=", ["field", "bs", "elen"], 64],
       ["<=", ["field", "bs", "elen"], ["len", ["field", "bs", "eqs"]]]]
```

The compiler keeps at most 8 relations. The arguments may be any numbers,
and marks that are set at the start only make the search smaller.

[`opt_has_len_min_raw`](../examples/optimizer/has-length-min/conditions.json)
calls this query in a loop over a second table. The generator proves the
query under the limits of its caller, with the lemmas of
[LoopedCall.bend](../src/LoopedCall.bend), and uses that result in the
statement about the remaining rounds. The caller's condition has to
include what the query needs. The query itself is checked on entry only:

```json
{"function": "opt_length_le", "checked": "entry", "requires": …}
```

Its loop ends at a count in the record, not at the length of the table.
The condition says that this count is at most the length, and
[Capped.bend](../src/Capped.bend) shows from it that every index that
passes the loop's test is a row. This works for one recursive query that
returns a Boolean.

### Descending links

The [scope lookup](../examples/tables/ancestors/lin.json) uses

```json
["&&", ["earlier", ["field", "c", "scopes"], "parent"],
       ["||", ["negative", "inner_scope"],
              ["<", "inner_scope", ["len", ["field", "c", "scopes"]]]]]
```

`earlier` checks **every row** of the projected table. At row `i` the
named signed i32 or i64 column must be negative or less than `i`.
An i32 link is sign extended. Row zero can only have a negative parent.
Each nonnegative step strictly decreases the row number, so no path can
cycle. Together with the starting condition this gives a finite path of
valid row indices, including an empty path for a negative start.

An acyclic table with a forward link can fail this condition, even if a
particular lookup would stop immediately. The proof does not establish
how the compiler builds these tables.

### Rows in a second table

`rows-within` also checks **every row** of the projected table. The
named signed i32 or i64 column must be negative or less than the number
of rows in the target table. It gives no order, so links of a table
into itself can still form a cycle.

```json
["rows-within", ["field", "p", "symbols"], "type_id", ["field", "p", "types"]]
```

Use it when the function finds the row by a rule that the condition
language cannot express. The [index key](../examples/optimizer/index-key)
reads the type of a symbol after two walks over the nodes. If a chain
of links gives the row, prefer `guarded-rows`, which leaves the rows
outside the chain unrestricted.

### Runs of rows

[`life_effect_recursive`](../examples/tables/effect/conditions.json)
looks up a root in a set. The set names a run of another table by its
first row and a count.

```json
["valid-runs", ["field", "l", "sets"], "first", "count", ["field", "l", "alts"]]
```

`valid-runs` checks every row of the first table. Both columns must be
i32. The count must be zero, or neither column may be negative and
`first + count` must be at most the number of rows in the last table. A
row with a zero count can have any first row.

### Lists of children

[`validation_contains_binding`](../examples/tables/nested/conditions.json)
walks a list of children and calls itself for each one.

```json
["child-lists", ["field", "p", "nodes"], "first", "next", ["left", "right", "third"]]
```

`child-lists` checks every row of the table. The path from the `first`
column along `next` must reach a negative link after visiting only valid
rows, each at most once. Every column in the last list must be negative
or name a row. All of these must be different i32 columns, and the last
list may be empty.

This does not make the table a tree. Two rows can share a child, and a
row can be its own descendant. The function has to limit its own depth.

### Paths in either direction

The [type resolution contract](../examples/tables/resolve/conditions.json)
specifies the link, starting ID and rule for taking a step.

```json
["acyclic", ["field", "p", "types"], "element", "type_id", ["==", "kind", 7]]
```

Starting at `type_id`, a negative ID ends the path. A nonnegative ID
must name an existing row that has not already appeared on the path.
If the test fails, the current row is the endpoint. Otherwise follow
its `element` column. A self-link in a non-reference row is harmless.
A reachable cycle of references or a link to a missing row fails the
condition. Unreachable rows impose no restrictions. The start and link
can be signed i32 or i64. Narrow values are sign extended.

Use the JSON literal `true` for a loop that follows every nonnegative
cursor. For example, `["acyclic", ["field", "p", "nodes"], "next", "first", true]`
accepts an empty table with `first = -1`. Every visited row must lead
eventually to a negative sentinel. The selector `"while-link-nonnegative"`
models a different loop that reads the first row before testing its
signed i32 successor. It requires a valid starting row.

The table can also be a parameter of its own, such as the
`const LifeKill[:]` slice in [`life_field_killed`](../examples/row_slices/killed/killed.json).
Name the parameter instead of a field.

```json
["acyclic", "kills", "next", "first", true]
```

A path through a slice only accepts the test `true`. The condition
follows the link with one test for each row and a final one, so a path
that repeats a row runs out of tests and never gives true. It is an
error rather than false, so negating the condition doesn't admit it
either. The other conditions on links still expect the table of a record.

Use `linked-rows` when following a chain also requires a lookup in a
second table. For example, [the lifetime checker](../examples/lifetimes/has-class)
starts at the first alternative in a set. Every visited alternative
must name an existing root.

```json
["linked-rows", ["field", "l", "alts"], "next",
  ["cell", ["field", "l", "sets"], "set", "first"], "root", ["field", "l", "roots"]]
```

The start, link and second index can independently be signed i32 or
i64. Each i32 is sign extended before use. The chain must reach a
negative sentinel within one visit per row and one final check. A
missing row in either table or a cycle fails the condition. Rows
outside the chain are unrestricted. If a function can return on an
early hit, this condition still checks the rest of the chain. Include
a separate bound for the starting lookup, as in the example.

Use `guarded-rows` for walks that check the sign of a child before
reading its row. A negative child skips the read and traversal continues.
Every nonnegative child must fit the target table. The `direct` form
checks just that read, as in [the namespace lookup](../examples/tables/namespace-in).

```json
["guarded-rows", ["field", "p", "symbols"], "next", "symbol",
  "node", ["field", "p", "nodes"], "direct"]
```

The `via` form checks one more signed lookup in the target table when
its row passes a test. In [the parameter scan](../examples/lifetimes/slice-params)
only a reference type (kind 7) needs an element lookup. An absent
element skips that lookup too.

```json
["guarded-rows", ["field", "p", "nodes"], "next",
  ["cell", ["field", "p", "nodes"], "function_node", "first"],
  "type_id", ["field", "p", "types"], ["via", ["==", "kind", 7], "element"]]
```

Both forms check the whole reachable chain even if the body can return
early. Each signed width comes from the checked column. In particular,
a negative i32 link stops the walk, while a negative i32 child skips a
read. The [shared proof](../src/GuardedPath.bend) covers both widths,
bounds failures and the distinction between returning an index and
testing existence.

Use `search-via` when each iteration reads one row from a table and
uses its signed link to look up a successor in a second table. For
example, [the cutoff check](../examples/tables/function-cutoff/LAWS.bend)
starts at the current function node.

```json
["search-via", ["field", "p", "nodes"], "symbol", ["field", "c", "function_node"],
  ["field", "p", "symbols"], "owner", ["param", "owner"]]
```

A negative node or symbol ends this path. An owner equal to the named
i64 argument ends the search immediately, even if it is outside the node
table. Otherwise the owner becomes the next node. Both signed link widths
come from their respective column declarations. The condition rejects
a missing row on either read or a path still running after one visit
per node and a final sentinel test. The loop law specifies the returned
token separately.

Use `follow` with the same table, link, starting ID and row test to
refer to the signed i64 endpoint in a condition or result. For example,
the checker strips a chain of synthetic unary nodes before reading a
variable name.

```json
["follow", ["field", "p", "nodes"], "left", "node",
  ["&&", ["==", "kind", 18], ["bit-set", "flags", 34]]]
```

The query allows one step per row and one final check for a sentinel.
A missing row or a cycle that keeps taking steps gives a fault. A
negative endpoint is a valid result of this query. Check for it before
using the ID in a `cell` expression. The [linearity
contract](../examples/tables/var_named/conditions.json) also requires
that a nonnegative lookup result indexes the variable table, only when
the terminal node is a name and its symbol is in range. The
[proof](../src/LinearSafety.bend) uses the finite path guaranteed by
`acyclic` to justify that lookup. A cyclic input can loop in native Wasm
and falls outside the totality guarantee.

Row tests can compare a signed column to a tag from 0 to 8191 with
`==` or `!=`, ask for a zero-based bit of an i64 column with `bit-set` or
`bit-clear`, or combine tests with `&&` and `||`. They also support `["nonnegative", column]`,
`["!=", column, "$index"]` and `["positive", "$index"]` for the
current row number. Tests may use only columns the program observes.
A leading `["positive", "$index"]` makes zero an additional sentinel.
For [lifetime cycle heads](../examples/tables/cycle/conditions.json)
that test comes before every field access. A frame whose link is
negative or refers to itself is the endpoint. A longer reachable
cycle is rejected.

The [place lookup](../examples/tables/place/conditions.json) follows
`left` only for member, index, slice and unary nodes. A name returns
the signed symbol immediately. Other terminal nodes and negative
starts give −2. The [laws](../examples/tables/place/LAWS.bend) identify
the endpoint, show that every successful walk satisfies the condition,
and relate every finite visit budget to the standard one.

A search can also compare a signed column to an i64 parameter.
For [exit lookup](../examples/tables/exit/conditions.json) the first
ID comes from another table. The `param` form distinguishes the
argument from the row column of the same name.

```json
["acyclic", ["field", "l", "exits"], "next",
  ["cell", ["field", "l", "frames"], ["field", "l", "frame"], "first_exit"],
  ["!=", "node", ["param", "node"]]]
```

A missing frame faults when evaluating the starting ID. A match
makes the row terminal, so its next link may be invalid.

[Chains](../src/Chains.bend) turns a successful check into a list of
distinct followed IDs and an endpoint. This relation is independent
of both interpreters. [PathComplete](../src/PathComplete.bend) proves
that every successful bounded walk satisfies the condition. A repeated
row would force every subsequent row to repeat, including the endpoint.
[The source proof](../src/PathSource.bend) checks that the program takes
exactly those steps.

[PathBound](../src/PathBound.bend) proves that a walk with *any*
finite budget that returns a value also returns it with one visit per
row plus a final guard. Each step removes exactly one available row.
The `cutoff` law records both this implication and equality of all
results, including faults, above the bound. Together these establish
that no terminating path is lost by the choice of budget.

### Ranked layouts

The [size class contract](../examples/memo/size_class/conditions.json)
checks two kinds of links. A type has a list of fields, and each
non-padding field can lead to another type.

```json
["ranked-layout", ["field", "p", "types"], ["field", "p", "nodes"], "id",
  ["containers", "kind", 8, 9, "declaration"], ["links", "first", "next", "type_id"],
  ["bit-set", "flags", 19]]
```

The key is an i64 parameter. A negative key is an immediate end.
Every other key must fit a nonnegative signed i32 and index a type.
For either container tag (8 or 9), a nonnegative declaration must
index a node. Its signed i32 `first` field starts the chain. Each
nonnegative field must index a node. The check follows `next` even
when the padding bit suppresses a visit to `type_id`.

The check permits a shared child and rejects cycles on either path.
Every child gets a fresh field budget. The maximum depth and visits
per field list are the respective row counts plus a final sentinel.
This conservative domain checks both container kinds even if a fixed
enum or a cache hit would return early. It makes no claim about the
freshness of a cached result. The [invariant](../src/SizeGraph.bend)
proves that a write to the size cache or a successful traversal
preserves this condition for every key.

### When a size cache can be trusted

The [fresh law](../examples/memo/size_class/LAWS.bend) requires both
the ranked layout above for the requested ID and
[`ClassInvariant.Valid(xs,ys)`](../src/ClassInvariant.bend) for the
incoming node and type tables. For every type row, compare column 24
with the low 32 bits of its index. A different tag or a zero in the low
two bits of column 25 is a miss. A matching live code must be one plus
the size class [computed without the cache](../src/SizeFresh.bend).
This condition includes children hidden behind parent hits. The other
bits of the memo word can encode unrelated queries.

On this domain the result agrees with recomputation and the returned
table satisfies the same cache condition. An immediate repeat returns
the same class and table. [The proof](../src/ClassAgreement.bend)
uses the table returned by each child, including writes made before
visiting a shared sibling. [The compiled check](../tests/fresh_compiled.bend)
applies the receipt's execution theorem to both calls.

A caller can start with the low two bits clear in every row. After
changing layout data, re-establish validity or invalidate the affected
entries, including dependent parents. A matching tag alone permits a
stale answer. The ordinary `cached` law describes that behavior even
when `fresh` cannot be used. The ranked layout is checked by the entry
contract. Cache validity is an extra premise of `fresh` that a caller
must prove.

### Ranked image searches

The [image search contract](../examples/memo/image_fields/conditions.json)
adds a direct edge from an array type to its element. The root must
index an existing type. A variable array (mode 1) and a limited array
(mode 2) with a negative count return immediately. All other array
modes require a valid element. Each recursive query gets a fresh
field scan and a shorter type path.

```json
["ranked-image", ["field", "p", "types"], ["field", "p", "nodes"], "id",
  ["containers", "kind", 8, 9, "declaration"], ["links", "first", "next", "type_id"],
  ["bit-set", "flags", 19], ["arrays", 5, "array_kind", 1, 2, "count", "element"]]
```

The [graph proof](../src/ImageGraph.bend) guarantees a Boolean answer
on this domain. The [decision rule](../src/ImageRule.bend) also covers
faults and short circuits outside it. For example, an invalid next
link violates the condition even when the current field returns true.
Check the optimized Wasm body and the source theorem with

```sh
src=../goose-to-wasm/selfhost
proofs=examples/memo/image_fields
./gooxedo verify "$src/main.goose" cc_image_fields "$proofs" \
  --module "$src/codegen_c_storage.goose" --wasm -O2 \
  --contracts "$proofs/conditions.json"
```

### Ranked fixed storage

The [storage contract](../examples/memo/fixed_storage/conditions.json)
follows the search of `cc_fixed_storage`. It differs from the image contract
in two ways. An open or owning array never needs its element, and a tuple's
fields are part of the path.

```json
["ranked-storage", ["field", "p", "types"], ["field", "p", "nodes"], "type_id",
  ["containers", "kind", 8, 9, "declaration"], ["links", "first", "next", "type_id"],
  ["bit-set", "flags", 19], ["arrays", 5, "array_kind", 1, 2, "count", "element"],
  ["tuple", 13, "first"], ["fixed", 0]]
```

A negative or out-of-range key is allowed and answers true. Every other
key must fit a nonnegative signed i32. A fixed array (mode 0) and a limited
array (mode 2) with a nonnegative count need a valid element. Structs and
enums start at their declaration and tuples at their own `first` link. The
link and type budgets are those of the ranked layout, and `next` is followed
even when the padding bit skips a child. The condition ignores cached
answers and also checks the siblings after a child without fixed storage.

The [rule](../src/StorageRule.bend) gives the answer and the final type
table, including the cache writes of every child. The
[graph proof](../src/StorageGraph.bend) shows that the rank survives those
writes. The array element and the first field share one descent, so the
optimized body has a single [link theorem](../src/StorageCode.bend) for both
recursive calls.

### Ranked tail records

The [tail contract](../examples/memo/relative_tail_struct/conditions.json)
follows `cc_relative_tail_struct`. It asks whether a record ends in a
growing array, at any depth of last fields, and holds a link relative to
itself.

```json
["ranked-tail", ["field", "p", "types"], ["field", "p", "nodes"], "id",
  ["containers", "kind", 8, 9, "declaration"], ["links", "first", "next", "type_id"],
  ["bit-set", "flags", 19], ["arrays", 5, "array_kind", 1, 2, "count", "element"],
  ["tuple", 13, "first"], ["fixed", 0],
  ["width-cache", "cc_memo_id", "cc_memo_flags", 20, "cc_region_width_cache"], ["tail", "tail", 3, 4]]
```

The columns are those of the ranked storage and width contracts. The last
entry names the tail column and the modes of a growing and a grow-shrink
array. A key outside the table is allowed and answers false. Every other
key must fit a nonnegative signed i32. A declared struct with a tail needs
a finite path through its tails, and at each struct on that path:

- its declaration and its tail node are rows of the field table, and the
  tail's type is negative or a row of the type table,
- the struct has a ranked layout and ranked storage,
- each field before the tail that is not padding has ranked storage and a
  ranked width, and
- the element of a growing tail array has ranked storage, and the
  condition of `cc_self_run` if the array can only grow.

The condition ignores cached answers and early exits, so it can reject a
table on which the search would succeed.

| Step | Proof |
| --- | --- |
| Rule | [TailRule](../src/TailRule.bend) states the answer and the revised rows, with the rules of the five queries it calls |
| Source and calls | [TailRun](../src/TailRun.bend) follows the source and [TailRoot](../src/TailRoot.bend) joins it to the captured tree, plain and with checked calls |
| Totality | [TailSafety](../src/TailSafety.bend) and [TailTotal](../src/TailTotal.bend) show that an admitted query answers |
| Linked body | [TailLink](../src/TailLink.bend) rebuilds the code around its calls and [TailFlow](../src/TailFlow.bend) composes the steps between them |
| Wasm | [TailBody](../src/TailBody.bend) follows one level, [TailWasm](../src/TailWasm.bend) the descent and [TailExecution](../src/TailExecution.bend) equates it with the source |

The [receipt test](../tests/relative_tail_struct.py) compares all memory
after each call with a separate model of the function and its callees.

### Ranked frames

The [frame contract](../examples/memo/frame_size/conditions.json) follows
`cc_frame_size`, which adds up the frames of nested types. It has the
parts of `ranked-tail` and one more:

```json
["frame", "size", "length_storage", "cc_frame_size_cache", 21, 25,
  "kind", 5, ["bit-set", "flags", 43]]
```

These are the i64 columns for the size, the tag size and the cached frame,
the memo bit of a cached frame, the bit of a true tail answer, and the
kind and the flag that mark the declaration of a root struct. A key outside
the table is allowed and answers 0. Every other key must fit a nonnegative
signed i32, and each type on its path needs:

- the ranked layout and image of `cc_image_type`, and the condition of
  `cc_self_run`,
- a declaration that is a row of the field table, if it is a struct,
- the tail condition, unless it is a root struct. A tail answer that is
  already cached as true must belong to a struct that has a tail and is no
  root struct,
- a ranked width, if it is an enum, and
- the same for each of its fields, variants and tail. The type of a field
  of a root struct and of a variant can be negative. Every other one is a
  row of the type table.

The sizes are signed 64-bit sums. The condition computes a weight for the
key. The weight of a type is the absolute value of its cached frame or, if
larger, the sum of its absolute size and tag, the weights of its fields and
tail, and what the function itself can add. It counts every branch. The weight
must stay below 2^63, so no partial sum overflows. Unlike the other ranked
conditions this one reads cached frames, because a stale frame can hold
any number.

The [indirect passing test](../examples/known/cc_indirect.json) requires
this rank only for arrays, structs, enums and tuples. Missing type IDs
and other kinds return false without a frame query. For a composite,
the caller compares the signed answer with 4096 and keeps the returned
type table on both sides of that threshold. The proof covers arbitrary
answers for the requested program and type, including stale cache values.

The [helper convention](../examples/known/cc_helper_indirect.json) first
asks about image types, self runs and relative tails. A positive answer
at any step returns false. Each later check uses the type table returned
by the previous call. In particular a nonnegative ID must still be in
range for the self-run query. The kind just before the frame query
determines whether a further query about relative fields can run. When
that frame is at most 4096 bytes, the storage rank is checked on the
table returned with the frame size. The call proof checks the condition
of the inlined `cc_indirect` as well as those of the five known queries.

The [flat relative image entry](../examples/known/cc_flat_relative_image.json)
requires a type index in range and below 2³¹. A matching memo key and
a nonzero pair of bits at offset 6 admit any kind. The pair 2 returns
true, while 1 and 3 return false. A hit preserves the full program.
On a miss a non-struct records false. A struct first requires the
size rank on the original tables. If the size query returns a class
other than one, the key must still be in range on the returned table.
The caller then records false on that table. A stale key clears the
old flags before setting the new pair. Class one reaches the field
scan and remains outside this entry. The caller keeps all five layout
helpers as known functions and checks the four memo calls against
their own entries.

The [bounded relative image entry](../examples/known/cc_bounded_relative_image.json)
requires the same index bounds and a flat memo hit. A true hit skips
the self-relative query even when its own conditions would fail.
A false hit requires the [self-relative entry](../examples/memo/self_relative_image/conditions.json).
The caller returns that query's answer and replaces only the type table
with the one it returns. The flat scan is inlined, with its five layout
queries and the self-relative query checked against their own proofs.

The [flat reference entry](../examples/known/cc_flat_image_reference.json)
accepts a negative index without reading the table. Otherwise the row
must exist. Only a non-optional reference with negative length storage
needs the bounded entry, applied to its element. Other rows return
false with the input tables unchanged.

The [tuple channel test](../examples/known/cc_tuple_channels.json)
asks for a frame only for a tuple. A signed size above 4096 ends the
query. For smaller answers, the first link and every component kind
come from the type table **after** the frame query. An invalid component
type behaves like a scalar. An invalid field index fails the condition.
Finding an array, struct, enum or tuple ends the walk without reading
the next link. A cycle that finds no such field exhausts the row bound.

| Step | Proof |
| --- | --- |
| Rule | [FrameRule](../src/FrameRule.bend) states the answer and the revised rows |
| Source and calls | [FrameSource](../src/FrameSource.bend) follows the source with `cc_root_component_size` inside it, [FrameNested](../src/FrameNested.bend) its other queries, and [FrameRoot](../src/FrameRoot.bend) joins them to the captured tree |
| Totality | [FrameTotal](../src/FrameTotal.bend) and [FrameCases](../src/FrameCases.bend) show that an admitted query answers within its weight |
| Repeat lookup | [FrameReadback](../src/FrameReadback.bend) proves that a write sets the matching tag and bit 21 and stores the entire answer. [FrameRetry](../src/FrameRetry.bend) shows that a repeat leaves the returned program unchanged, even for stale hits. |
| Fresh lookup | [FrameCold](../src/FrameCold.bend) proves that the ordinary fields survive every nested write. [FramePosted](../src/FramePosted.bend) connects a cold miss to its published frame. |
| Linked body | [FrameLinked](../src/FrameLinked.bend) and [FrameHelper](../src/FrameHelper.bend) rebuild both functions around their calls |
| Wasm | [FrameArms](../src/FrameArms.bend) joins the four loops, [FrameSearch](../src/FrameSearch.bend) follows one level, [FrameInduction](../src/FrameInduction.bend) the descent and [FrameExecution](../src/FrameExecution.bend) equates it with the source |

For [any admitted cold computation](../examples/memo/frame_size/README.md#fresh-computation-after-publication)
at a valid in-range key, the published frame agrees with running again
after clearing all four C memo fields in every returned row. The fresh
call also recreates the entire returned table.

In a [partially populated frame cache](../examples/memo/frame_size/README.md#partially-populated-caches),
a live entry must pass the [uncached layout check](../src/FrameInvariant.bend).
The empty cache meets this condition. Installing a checked frame
preserves it. Every hit at a valid in-range key then agrees in value
with recomputation on the cold table, even when the latter writes
other rows. The [backend proof](../examples/memo/frame_size/BACKEND.bend)
applies this comparison to the linked Wasm bodies. These laws cover
hits and independently certified insertions. A miss in a partially
populated table can also read other kinds of memo entries. Their
validity requires separate checks.

For [open arrays](../examples/memo/frame_size/README.md#fresh-computation-for-open-arrays),
clearing the requested row’s memo word and rerunning the query gives 24.
A matching live frame therefore agrees with this computation if it holds
24. No other row is consulted for its layout.

The [receipt test](../tests/frame_size.py) compares all memory after each
call of both functions with the same separate model as for the tails.

[`cc_root_component_size`](../examples/memo/root_component_size/conditions.json)
is the other function of the pair. It reads the row of its type before the
query tests the key, so its condition also asks that a key that is not
negative has a row. [ComponentRoot](../src/ComponentRoot.bend) puts the
function around the query in the captured tree, and
[ComponentWasm](../src/ComponentWasm.bend) in the compiled code. Its answer is
at most ten more than the weight. Its
[receipt test](../tests/root_component_size.py) uses the same model.

### Relative field layout

[`cc_relative_fields`](../examples/memo/relative_fields/conditions.json)
(`codegen_c_storage.goose:542`) asks whether a value holds a relative
link: a reference with a stored width. With `self_only` it asks for a
link that is relative to the value itself, so a reference into a pool
does not count. The search enters fixed arrays, limited arrays with a
count, and the fields of structs, enums and tuples. It skips padding and
the direct references of a tuple, and it stops at the first link.

The [entry condition](../src/StorageGraph.bend) ranks the same paths
independently of memo contents. An open array ends a path, so a record
may own a growing array of its own type. Each child must be out of range
or have a key that fits an i32. The rank ignores hits and early exits.
It can therefore reject a table on which the search would succeed.

| Step | Proof |
| --- | --- |
| Rule | [RelativeRule](../src/RelativeRule.bend) states the answer and the revised rows. Each question has its own pair of memo bits |
| Model and source | [RelativeAgree](../src/RelativeAgree.bend) and [RelativeSource](../src/RelativeSource.bend) equate both with the rule |
| Calls and totality | [RelativeSource](../src/RelativeSource.bend) also covers the checked calls, and [RelativeTotal](../src/RelativeTotal.bend) shows that an admitted query answers |
| Rows | [RelativeStable](../src/RelativeStable.bend) shows that a query changes no cell outside the two memo columns. This is a library lemma, not a receipt law |
| Wasm | [RelativeStart](../src/RelativeStart.bend) and [RelativeAdvance](../src/RelativeAdvance.bend) follow the field loop, and [RelativeExecution](../src/RelativeExecution.bend) the whole query by induction on nested calls |

`Target.execution` holds for every pair of tables, key, question, header
layout and memory modulus. The laws give the answer outside the table,
on a hit and on a miss. A hit returns the stored answer even if it is
stale. They do not claim that a cached answer matches a fresh search. A
caller that needs this must establish it for its table.

The [receipt test](../tests/relative_fields.py) changes the source, the
contract, both recursive calls and their mode argument. It then compares
314 calls with a separate search written in Python, including all memory,
and rejects seventeen altered programs.

### Ranked region widths

The [width contract](../examples/memo/region_width/conditions.json)
uses the same layout and image ranks for each in-range query. A negative
key or a key at or above the type count returns zero with the original
tables. A tuple starts at its own `first` node. Structs and enums start
at the declaration's first node. Only a struct skips padding. Each
recursive width call has a shorter type path and a fresh field budget.
Following `next` consumes the current field budget even for padding.

The [recursive rule](../src/RegionRule.bend) first checks the memo tag
and bit 20. A hit reads the signed i32 width, even if it is stale. On a
miss, an image contributes one. Other arrays contribute zero for modes
0, 1 and 2, and one otherwise. Structs and tuples sum child widths.
Enums take their signed maximum starting at zero. Each step uses the
table returned by the previous step, including changes by the image
query. The final write prepares the tag, stores the low 32 bits of the
answer and sets bit 20. The [publication law](../examples/memo/region_width/LAWS.bend)
proves that signed readback recovers the answer on an admitted miss.

The [bound](../src/RegionGraph.bend) counts each occurrence of a shared
child. For a sum it adds absolute bounds, and for a maximum it takes the
largest bound. Each in-range type costs at least one and at least the
magnitude of its tagged cached width if present. A miss requires a bound
below 2³¹. This can exclude paths with cancellation or early returns.
A direct hit can return −2³¹. The graph checks still apply on hits.
The contract describes existing cache contents. A caller relying on
agreement with a fresh computation must separately establish validity.

Two callers require this same rank before asking for a width. Their
conditions use the answer for the actual program tables and type ID.
The [transfer width](../examples/known/cc_transfer_width.json) adds one,
so the answer must permit that signed addition. A real admitted width
fits an i32, but the caller's proof ranges over arbitrary answer lists.
The [map writer](../examples/known/cc_map_value.json) needs a spare serial
number only when the width is nonzero. A zero width leaves the output
and serial unchanged, even if the serial has reached 2⁶³−1.

From the repository root with the [pinned tools](../README.md#prove-a-standard-library-function)
and `SELFHOST` set to the compiler's selfhost directory, run

```sh
set -eu
mkdir -p build
log=$(mktemp build/region-width-XXXXXXXX)
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only cc_region_width --only cc_image_type --only cc_memo_get2 \
  --only cc_kind --only cc_size_class --only root_struct_type \
  --only cc_memo_set2 --only cc_memo_prepare --only cc_image_fields \
  --wasm -O2 --check-group --coverage "$SELFHOST" > "$log"
receipt=$(tail -n 1 "$log")
./gooxedo replay "$receipt" --require-current --check-group
for test in region_conditions region_capture region_links region_width region_writes
do
  python3 "tests/$test.py" "$receipt"
done
```

The entry tests use nonempty structs, tuples and enums. The runtime
test compares the whole memory of the optimized module after each
query and also exercises truncation beyond the proof's magnitude bound.
Those wider cases only describe Wasm execution. The changed-write
tests re-encode two well-typed substitutions and require BendTT to
reject the corresponding execution proofs. This group covers the width
query and its callees. It leaves the frame-size callers open.

### Ranked prefix queries

The [variable prefix contract](../examples/memo/prefix_frame/conditions.json)
adds the recursive calls of `cc_variable_prefix_frame` to the layout and
image ranks. It takes the same arguments as `ranked-image`.

```json
["ranked-prefix", ["field", "p", "types"], ["field", "p", "nodes"], "id",
  ["containers", "kind", 8, 9, "declaration"], ["links", "first", "next", "type_id"],
  ["bit-set", "flags", 19], ["arrays", 5, "array_kind", 1, 2, "count", "element"]]
```

A negative or past-end key is always admitted at the entry. Any other key
needs a ranked layout and a ranked image path. A struct or enum also needs
a nonnegative declaration, and each unpadded member must meet the same
requirements on a shorter type path. A member may be negative, but not past
the end, because its size is read first. The condition checks every member, also
those after the one that ends the scan. It does not read the memo
columns, so it assumes nothing about whether cached answers are fresh.

On a miss the [rule](../src/PrefixRule.bend) answers true only for a
type of size class two whose declaration is not a root. One member must
then be either of size class one without being an image, or have a
variable prefix itself. Each query reads the table returned by the one
before it. The answer goes to bits 14 and 15 of the memo word. The
[laws](../examples/memo/prefix_frame/LAWS.bend) state the cases.

### Guarded field scans

`cc_self_relative_image` returns false without writing for a negative or
past-end type ID. For an in-range ID the
[entry condition](../examples/memo/self_relative_image/conditions.json)
requires a ranked layout. A struct also requires a nonnegative
declaration in the node table and a ranked image graph. This conservative
check covers even the suffix skipped by a break. Padding suppresses the
child lookup while still requiring a valid next link. The
[entry witnesses](../tests/GuardCases.bend) include the same out-of-range
child with padding set and clear. A positive witness also proves that a
self-reference followed by a terminal byte array passes the entry
condition and makes the scan return true.

A matching nonzero memo pair at bit 4 is authoritative, including a stale
answer. On a miss, only a struct with size class 1 starts the scan. The
[decision rule](../src/GuardRule.bend) uses the table returned by the
size query. It reads the next link before testing padding, so a variable
byte array qualifies only at the physical end of the chain. A padded
field after the array prevents a match. An unsupported active field clears the
success flag and breaks. Both exits still run the setter on the updated
table, preserving the size query's writes.

The independent projections carry a signed i32 cursor and three flags
through the existing bounded walk. Only the guard and the continuation
may update the receiver. [The loop proof](../src/GuardRounds.bend)
relates the optimized locals at each backedge to the projected state.
It charges one visit per node plus the final test. The nested size
query has its own depth and visit bounds. The [binding checks](../tests/guard_links.py)
reject mixing these bounds or substituting another function's loop.

The caller [`cc_self_run`](../examples/memo/self_run/conditions.json)
short-circuits on a negative key. A nonnegative key must be in bounds
because the caller reads its own type row. Only a grow array (kind 5,
mode 3) invokes the scan. The condition

```text
["with-key", "id", ["cell", ["field", "p", "types"], "id", "element"], predicate]
```

reads the element with the original key. It evaluates the unchanged
callee predicate with that element bound to `id`, on the same receiver.
The [entry witnesses](../tests/RunCases.bend) select a self-link to the
child and a terminal byte array. They check that the child's word changes
from 2 to 34 on a miss, that a stale hit at 18 survives, and that the
parent's different answer does not affect either outcome.

### A condition on every step of a walk

`["along", key, table, test, check, step]` starts at an i64 parameter.
While `test` holds for the key, `check` must hold too, and the key moves
to `step`. All three may read observed tables at the key, so a walk can
alternate between two tables. The number of rows in `table` bounds the
steps. A key that still passes `test` after one more than that many
steps makes the condition a fault, so a cycle is never accepted.
[`cg_frame_owner`](../examples/memo/frame_owner/conditions.json) uses it
to ask for a callee's entry condition at each type on its path, and
[`cg_record_image`](../examples/memo/record_image/conditions.json) does the
same for its recursion. The [tests](../tests/frame_owner.py) alter all six arguments.

A seventh argument, `["along", key, table, test, check, step, start]`,
starts the walk at an i64 expression instead of a parameter. The key is
then a new name that only this walk can use. It must differ from every
parameter and every enclosing key. A bare number such as `0` has no
width of its own, so it cannot be the start.
[`check_in_defer_body`](../examples/tables/defer_body/conditions.json)
uses one such walk for the entries of an inline table, from the count in
a record field minus one, and another for the enclosing functions.

### A condition on every round of a loop

`["each", key, table, start, end, check]` asks for `check` at every i64
from `start` up to, but not including, `end`. The key is a new name that
only `check` can use. [`life_only_static`](../examples/loops/life_only_static.json)
uses it to ask that every alternative of a set is inside its table.

[`check_has_format_hooks`](../examples/loops/check_has_format_hooks.json)
needs no checks if the checker has already found a hook. Otherwise each
remaining symbol index must be in bounds and safe to increment. A negative
node or a nonnegative owner skips the name test. For other rows the
[`token_is` condition](../examples/tokens/is/conditions.json) permits a
negative or past-end token number, which counts as a miss, or a token whose
byte range lies inside the text. Even a built-in symbol needs this check
because the mask test follows the name test. The loop advances the cursor
before it stops on a match. The [examples](../tests/format_hooks.py)
include a match followed by a malformed token. The code stops in time to
return an answer but the condition checks the whole suffix and rejects
that input.

`["while", keys, table, starts, test, steps, check]` follows a loop whose
steps aren't a plain count. The keys get the values of `starts`. While
`test` holds, `check` must hold too, and each key moves to its step. For
one key, write the name, start and step without a list. With several, a
step sees the new values of the keys before it, as assignments in a loop
body do. An eighth argument is a condition on the values that end the
loop. [`cc_dispatch_parameter`](../examples/loops/cc_dispatch_parameter.json)
follows a list of fields and counts them at the same time.

`table` is an observed table, an observed text or the name of a slice
parameter. Its number of rows bounds the rounds, with one more for the
final test. A longer run makes the condition a fault. A loop with a
counter can revisit a row if it stops within this budget. `each` is a
short form of `while`. Unlike [`along`](#a-condition-on-every-step-of-a-walk),
both repeat their rounds in the way a
[general loop](trust.md#read-only-functions-with-any-loops) does, so the
automatic proof can follow the condition and the function together. The
[tests](../tests/each_condition.py) compare them with a plain reading.

[`validation_checkfree`](../examples/loops/validation_checkfree.json)
follows at most 64 owners. A negative node or a depth of 64 stops
the walk before the next node lookup. A set flag stops it before the
symbol lookup, as does a negative symbol. Only a step that actually
follows an owner needs a valid symbol index. The final condition
distinguishes a node that ends the walk from a missing node. The
[closed cases](../tests/checkfree.py) exercise the independent limit
on visits imposed by the size of the node table.

### A pair of capture keys

The [capture lookup](../examples/loops/cg_capture_pair_slot.json) multiplies
the function and symbol by 1,000,003 and 16,777,619. Both products must
fit in a signed 64-bit word. Their bitwise XOR, masked by the number of
slots minus one, supplies the first index. A nonpositive slot ends the
search. A positive slot is a one-based index into the capture rows.

The condition follows the same probes as the body. It checks each slot
and each capture row that the search reads. The first matching pair
ends the walk, even in a full table. On a mismatch, adding one must
be safe and the mask applies again. An empty table is refused. A cycle
without a match or a free slot exhausts the walk's budget. No condition
is imposed on unvisited rows.

### A search of hash slots

`["probe", slots, rows, column, key, start, free, found]` follows open
addressing with linear steps. `slots` is an observed `i32[:]` field, and
each nonnegative slot holds a row number of `rows`. A negative slot is
free. The search begins at the i64 expression `start` and moves from
slot `i` to `(i + 1) & (len(slots) - 1)`. It ends at a free slot, where
`free` must hold, or at a slot whose row has `key` in the i64 `column`,
where `found` must hold. Both conditions can use `$slot` for the slot
number, and `found` can use `$entry` for the row number.

The number of slots bounds the search. A table without a free slot and
without the key makes the condition a fault, and so does a slot or a row
number outside its table. Unlike `linear-table`, the condition asks
nothing of the slots that the search doesn't visit.
[`opt_collect_fact`](../examples/optimizer/collect-fact/conditions.json)
uses it to ask for a spare row at a free slot and for a sum that fits at
a known symbol. Its [tests](../tests/collect_fact.py) alter each argument.

### A cursor that waits for a cache write

`cg_frame_owner` asks `cg_byte_record` about each struct before it loads
that struct's tail. The query can write a memo to the type table, so the
next load, both exits and the final array test must use the receiver it
returned. The captured loop keeps the pair `(cursor, receiver)` as its
state. Its exit test and its step each evaluate the query from the same
pair, and both continue with the receiver in the query's result. The
copies are pure and therefore equal. A true answer returns before the
tail is read. Links go from a type through a node to the next type, so
the node table bounds the number of visits.

The emitted body has a loop of its own and a call to a second function
with a loop. The caller keeps its loop, with one more visit than there
are nodes. The linker unrolls the query with a fresh budget of the same
size. The [kernel audit](../trusted/kernel.py) requires both loops and
the query's original index. A budget that runs out is always a trap.

The [proof](../examples/memo/frame_owner) covers every pair of tables.
Its [rule](../src/FrameOwner.bend) follows the tail of each struct and
asks the query about every type on the way. The entry condition walks
the same chain with [`along`](#a-condition-on-every-step-of-a-walk). Each
struct meets the query's own condition, and its tail is negative or a
valid node. The condition allows for the last struct's missing tail only
if the node table has a row to spare.

The [machine proof](../src/FrameOwnerMachine.bend) never opens the body
of the query. It takes the [proof of the call](../src/ByteCallEntry.bend)
as a flag and a new type table, and [resumes the caller](../src/ByteCallFlow.bend)
with them. The source proof also leaves the callee closed, which keeps
the check in the independent kernel under two minutes.

The [walk test](../tests/receiver_walk.py) evaluates nine tables in the
model, the captured source and the decoded instructions. It compares the
answer and every cell of both tables. Changed variants must fail when
they lose a write, keep a stale cursor, store another memo or read a tail
that the source skips.

```sh
goals=$(./gooxedo goals "$src/main.goose" cg_frame_owner \
  --module "$src/codegen.goose" --wasm -O2 | tail -n 1)
python3 tests/receiver_walk.py "$goals"
```

A [smaller walk](../examples/receiver_walk/walk.goose) with the same shape
has a proof for every input. Each visit marks a row in `types`, returns
early if the row was already marked, and otherwise follows a link in
`nodes`. The [laws](../examples/receiver_walk/mark_chain/LAWS.bend) give
the answer and every row of the final table. They also show that a
self-linked row sees the mark from the visit before, which a walk with
a stale receiver would miss. The [machine proof](../src/MarkChainMachine.bend)
carries the written table through each back edge of the optimized loop.
The entry condition asks for an acyclic path and at least as many type
rows as node rows. It is sufficient, not necessary.

```sh
d=examples/receiver_walk
./gooxedo batch "$d/walk.goose" "$d/plan.json" --wasm -O2 --complete --check-calls
```

### A query in a condition beside a second record

A void function can test a query that writes its first record and then
write another record in the chosen branch. The model and the captured
source run the condition once. They bind its answer and the updated
record before either branch, and every later read uses that record. The
arguments of the query, including calls that only read, finish first.

[`enter`](../examples/condition_effects/enter.goose) follows a link in
the condition, marks that row and then writes a second struct. Its
[laws](../examples/condition_effects/enter/LAWS.bend) give both records.
They also show that a row linked to itself reads back the mark, which a
stale receiver would miss. The kernel audit refuses a loop in any
function that writes one of the records, including the query.

```sh
d=examples/condition_effects
./gooxedo batch "$d/enter.goose" "$d/plan.json" --wasm -O2 --complete --check-calls
```

### A recursive query inside a cache write

`cg_record_image` caches the answer for a record after asking about its
tail. The last argument of its final `cg_memo_set` holds that question,
and the question can write other rows. The model and the captured source
finish the argument first. They then call the setter with the receiver
and answer from its result. The other arguments must be locals or
literals, so their values do not depend on this order.

Each level of the recursion enters one row of the type table, which
bounds the depth. `cg_byte_record` runs once per level and starts its own
field loop with a budget from the node table. The Wasm statement links
that loop first and then the recursive call, in the same way as the
aggregate queries above. The kernel audit requires one direct call to the
function itself, outside every loop. A cycle uses up the depth and is a
trap.

The [proof](../examples/memo/record_image) covers every pair of tables.
Its [rule](../src/RecordImage.bend) asks the byte-record query, reads
the cache, and then lets the type of the tail decide. An array and an
enum give an answer of their own. Any other type is asked in turn, with
the tables that the first query left. The entry condition walks the same
chain with [`along`](#a-condition-on-every-step-of-a-walk), and each
record on it meets the condition of `cg_byte_record`. It asks for a valid
tail even where a cached answer would stop first, so it is sufficient,
not necessary.

The machine proof cuts one [level](../src/RecordImageCode.bend) of the
optimized body into four parts and keeps the byte-record query, the
setter and the next level as open callees. [One level](../src/RecordImageTurn.bend)
is one step of the rule, and [induction](../src/RecordImageRun.bend) on
the depth gives the whole call. Three ways to miss the cache leave
different registers, and so do three ways to look up a kind. The proof
names these cases and takes them all through the call.

The [recursion test](../tests/record_image.py) also compares 16 tables in all
three interpreters. Changed variants must fail when they lose a child's
write, recur on the wrong key, store another memo, read the tail of a
cached answer or skip the enum's own answer.

```sh
goals=$(./gooxedo goals "$src/main.goose" cg_record_image \
  --module "$src/codegen.goose" --wasm -O2 | tail -n 1)
python3 tests/record_image.py "$goals"
```

A [smaller query](../examples/receiver_walk/tail.goose) with the same
shape has a proof for every input. It returns a cached answer, answers
for a row without a tail, or asks about the tail and caches the result.
The [laws](../examples/receiver_walk/closed/LAWS.bend) give the answer
and every row of the final table. They also show that the inner call's
write is still there after the caller's own write. The
[machine proof](../src/MarkTailMachine.bend) carries the child's table
through each return of the optimized call. The entry condition asks for
links that run strictly backwards in both tables and at least as many
nodes as types. This query has no loop, so the recursive call is the only
one that needs a budget.

```sh
d=examples/receiver_walk
./gooxedo batch "$d/tail.goose" "$d/tail-plan.json" --wasm -O2 --complete --check-calls
```

The [last function](../examples/receiver_walk/tail.goose) of that file
asks this query about two rows, and asks the second question only after
a no. Its [laws](../examples/receiver_walk/either/LAWS.bend) say that the
second call reads the table that the first one returned. The
[machine proof](../src/MarkTwiceMachine.bend) reuses the proof of the
recursion for each call. The two calls get the same number of rounds,
because no call changes the number of rows.

`cg_image_owner`, `cg_region_value` and `cg_named_array_mode` call the
recursion of `cg_record_image` in the same way. The linker binds the byte
loop inside the recursion first and then the recursion itself, so the
caller holds the same code that the proof of `cg_record_image` is about.
The last two also walk the frame owners. The
[caller test](../tests/image_callers.py) runs each function on the tables
of the record-image test in the model, the checked source and the linked
Wasm. It rejects changed bindings, instructions and source evidence.
These three functions have no proof for every input yet.

```sh
for f in cg_image_owner cg_region_value cg_named_array_mode; do
  goals=$(./gooxedo goals "$src/main.goose" $f \
    --module "$src/codegen.goose" --wasm -O2 | tail -n 1)
  python3 tests/image_callers.py "$goals"
done
```

To check the scan, both callers, their callees and the image queries
that share these helpers, run

```sh
src=../goose-to-wasm/selfhost
./gooxedo batch "$src/main.goose" examples/compiler.json \
  --only cc_run_reference --only cc_self_run --only cc_self_relative_image \
  --only cc_size_class --only root_struct_type \
  --only cc_memo_get2 --only cc_memo_set2 --only cc_memo_prepare \
  --only cc_image_type --only cc_variable_enum_image \
  --only cc_kind --only cc_image_fields \
  --wasm -O2 --coverage "$src" --check-group
```

Use the printed module directory as `$dir`. The survey runs current
replay and then counts both projections, decoded bodies and verified
receipts separately. The standard Wasm tests compare the returned
Boolean and memory against independent layout and memo expectations.

```sh
python3 tests/guarded_callers.py "$dir/module.json" --replay
python3 tests/guarded_layout.py "$dir/module.json"
python3 tests/guarded_cases.py "$dir/module.json"
python3 tests/guarded_cases.py "$dir/module.json" cc_self_run
python3 tests/guard_capture.py "$dir/function-713000"
python3 tests/guard_links.py "$dir/function-713000"
python3 tests/guard_links.py "$dir/function-713222"
python3 tests/guard_links.py "$dir/function-713264"
python3 tests/guarded_writes.py "$dir/function-713000"
python3 tests/run_selection.py "$dir/function-713222"
python3 tests/run_reference.py "$dir/function-713264"
sha256sum "$dir/module.json" "$dir/function-713264/receipt.json"
./gooxedo survey "$src/main.goose" --tree "$src" -O2 --json
```

At proof checkpoint `37a3aa1` on `fe6a5e5`, **three of the four decoded
roots** in the [26-root sample from #159](../tests/guarded_callers.py)
passed isolated local replay. The ordinary `-O2` group retained the
original 11 bodies and 29 conditional pairs. With the new caller,
`--require-current --check-group` replayed 12 bodies and matched **36
distinct conditional caller–callee pairs** (29 retained and seven
added), including nested calls. Two further pairs were unconditional.
The 411-root compiler plan still needs full CI on the proposed merge.

| First historical stop | Roots | Both projections and Wasm decoding | Isolated optimized replay |
| --- | ---: | ---: | ---: |
| `cc_self_relative_image` | 15 | 4 | 3 |
| `cc_flat_relative_image` | 8 | 0 | 0 |
| `cc_relative_tail_struct` | 2 | 0 | 0 |
| `cc_variable_prefix_frame` | 1 | 0 | 0 |
| Total | 26 | 4 | 3 |

[`cc_run_reference`](../examples/memo/run_reference/conditions.json)
(`codegen_c_storage.goose:130`, root 713264, Wasm index 2802) joins
`cc_self_run` and `cc_self_relative_image`. At that revision only
`cc_stage_kind` (639234) decoded without a receipt. It now has a [full
proof](#the-remaining-decoded-caller-in-159). The other 22 roots had
projection gaps at that checkpoint. The [flat scan checks](#two-guarded-loops-in-one-wasm-quote)
revisit the eight callers in its group. The whole-tree Python surveys of the base and checkpoint were
byte-identical, including diagnostics, at **418/2,803** projected roots.
The previously reported recursive query binding gap for
`cc_empty_global_owner_init` is outside this sample.

Both profiles used Goosew `2ac92981326333b71a1e6b3c911c69171c149cca`
and Bend 2.0.41. The compiler profile separately replayed just the new
caller locally with 32,768 maximum pages and `examples/selfhost.regions`.
To reproduce that check with the pinned sibling checkout, use a fresh
output directory.

```sh
python3 - <<'PY'
from pathlib import Path
from tempfile import mkdtemp
from tools.ci_compiler import prove
out = Path(mkdtemp(dir="build")) / "members"
result = prove(["cc_run_reference"], out)
print(out / result["reproduced"]["cc_run_reference"])
PY
```

The modules differ. The caller's 474 instruction bytes, checked IR,
source and model projections, BendTT book and checked statements match.
The local SHA-256 values below identify the recorded files. Absolute
paths in receipts and timed statistics in the archive can change the
file digests on a fresh build.

| Evidence | SHA-256 |
| --- | --- |
| Ordinary group `module.json` | `3650afb8bb7efef609e91d584ad7cb456162b15b3eff3e18af55f83ab1c4aecf` |
| Ordinary caller receipt | `c6056ddc398b7f75c4741d0df072cd099456a8b0ca3701c72c5fba44377075ff` |
| Compiler-profile caller receipt | `26fcb9dd872f2f5b7d7561ea2455dc20ab57e4c0dac12b048e6fe83e24b027ab` |
| Ordinary `Module.wasm` | `a988dda4a74e39ffaa13650d9797d09d93a3e5e07f955a4fba3d4cee7f698e74` |
| Compiler-profile `Module.wasm` | `573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7` |
| Caller instructions in both profiles | `ae2ee96aaee2ea0a486d88a5fdbbb9570f4cd347b90b3c217473475a2ca6e4f9` |
| Caller `Proof.bendtt` in both profiles | `030bfd75aa77bbaba0efc9f7174f7bfb1eec7b07886338ebabf442f5fb84c144` |

| Local controls | Guarded scan | `cc_self_run` | `cc_run_reference` per profile |
| --- | --- | --- | --- |
| Source and contract rejections | 18 checked IR, 4 source, 5 reprojected | 4 malformed bindings, 2 changed selections, 1 changed projection | 4 changed selections, 4 projections each rejected against source and BendTT |
| Loop, receiver, slot and statement rejections | 26 | 29 | 29 |
| Re-encoded variants rejected by BendTT execution lemmas | 6 | 2 | 5 |
| Original Wasm calls / edited-copy checks | 42 / 4 | 38 / 5 | 48 / 6 |

The ordinary five-function harness checked 182 calls and 21 edited
copies. With the new caller that totals 230 calls and 27 edited-copy
checks across six functions. All six caller edits failed the encoding
or linkage audit and changed the runtime result or memory. Four also
failed the execution lemma (kind, two length comparisons and the
optional bit). The other two edits passed the parent key instead of
the element or dropped a memo store while still returning false. The
fifth execution variant selected the count instead of the element.
The fast scan regression checks both changed stores. The standalone
`guarded_writes.py` also covers the padding skip, early return instead
of break, wrong memo read and stale setter flag.

### The remaining decoded caller in #159

[`cc_stage_kind`](../examples/memo/stage_kind/conditions.json) is in the
compiler plan. It answers 1 for a grow or grow-shrink array whose element
has size class 0, 2 for a value image and 0 otherwise. A grow array, but
not a grow-shrink one, also answers 0 when `cc_self_run` finds that its
element can point into itself. The laws cover every key, table size and
memo state. The entry condition is the one the stage test below spells out
from the existing call contracts.

| Step | Proof |
| --- | --- |
| Rule | [StageRule](../src/StageRule.bend) states the answer and the revised rows |
| Model and source | [StageModel](../src/StageModel.bend) and [StageSource](../src/StageSource.bend) equate both with the rule |
| Calls and totality | [StageCalls](../src/StageCalls.bend) and [StageTotal](../src/StageTotal.bend) discharge the self, scan and image conditions at entry and the size condition on the returned rows |
| Linked caller | [StageCode](../src/StageCode.bend) rebuilds the code around its three calls and bounds the scratch frame |
| Wasm | [StageChoice](../src/StageChoice.bend) follows every branch and [StageExecution](../src/StageExecution.bend) replaces each call by its reply |

`Target.execution` holds for every pair of tables, key, header layout and
memory modulus. The row counts fix its depth and visit budgets.
`tests/check.py` rejects changed selections, keys, bindings, conditions
and re-encoded branches on each member receipt. It also runs 31 cases
twice and fourteen altered copies.

The optional [stage test](../tests/stage_kind.py) checks the selected
extractor against the recorded digest and uses both modules above. Supply
the ordinary group directory, its recorded manifest hash and the
compiler-profile module.

```sh
python3 tests/stage_kind.py "$dir/module.json" --checkout "$SELFHOST/.." \
  --expect-manifest "$manifest_sha" --page-wasm "$page_wasm"
```

For an extractor comparison, generate the ordinary group above separately
with the default wtime extractor and with `GOOXEDO_EXTRACTOR=clang`.
Record each manifest SHA-256 when generated. The Clang survey requires
`--replay` for a module. Supplying only raw IR, statistics and Wasm can
show projections but gives no receipt credit. The following opt-in test
checks mixed inputs, default receipt reporting, current Clang group replay
and both stage checks. The stage witnesses give no receipt themselves.

```sh
python3 tests/extractor_receipts.py \
  --clang "$clang_dir/module.json" "$clang_sha" \
  --wtime "$wtime_dir/module.json" "$wtime_sha" \
  --checkout "$SELFHOST/.." --page-wasm "$page_wasm"
```

`codegen_c.goose:398` (root 639234, Wasm 2568) inlines `cc_kind`.
A negative key returns zero. Grow and grow-shrink arrays call
`cc_self_run` (2801). Only a false result reaches `cc_size_class` (2797)
on the element read from the **returned** receiver. The other path calls
`cc_image_type` (2798). Both optimized modules have the same 610
instruction bytes and linked bodies. The test checks the full encoding
and links, 31 runtime cases twice per profile and fourteen altered copies
per profile. Forwarding the parent instead of the element inside
`cc_self_run` moves the false memo write while preserving the answer.

[StageFrame](../src/StageFrame.bend) proves a successful self query
preserves the row count and all cells except columns 24 and 25. This
transports ranked layout to the selected element after a false reply.
[StageKind](../tests/StageKind.bend) proves the linked branch structure
for arbitrary budgets. For a live caller row and a false self reply,
`recheck` connects the entry's selected layout condition to the size
gate at slots 14 and 15 on the returned table. Ten concrete witnesses
compare the extracted model, the captured IR and the IR with call
checks enabled. Each compares both the result and the updated receiver.
The empty table, two-row grow and two-row cached image witnesses also
check the complete framed Wasm result.

In `stage_class_one`, a grow array at key 1 selects an integer at key 0
with nonzero storage. Its memo flags 18 encode a false self reply and
size class 1, matching the direct size rule. The caller returns 0 with
both rows unchanged. The runtime test checks this same input twice
on each profile. The proof covers the functional result only.

For the fixed array at key 1, `fixed_miss` starts with tag 1 and flags
17. The image query returns false and changes the flags to 21, preserving
the size and self replies and the integer at key 0. On the returned
table, `fixed_hit` reads that cached false reply and leaves both rows
unchanged. Both calls return 0. The runtime test repeats this sequence
on each profile. The two functional witnesses do not check framed
execution of the image miss or the false fallback. The general proof does.

`cut` isolates the `If32` after `cc_self_run` in the linked branch.
Given the input locals, a live row and a resumed false reply, `reread`
proves that the selected Wasm path enters the size query with the
element from the revised rows and carries those rows as mutable state.
The header still supplies the original bounds. This step keeps the
size body symbolic and retains the comparison and branch exits.
`changed` checks a false reply that updates memo flags from 1 to 17.
`stale` rules out substituting the old state at size entry even though
the key and scalar answer agree.

On the two-row grow witness, `kind_locals` and `grow_locals` check
the two optimized prefixes that populate the caller's saved locals.
`link_scan` reconstructs the wrapper at call 2801, including its call
to `cc_self_relative_image` (2800). `scan_body` checks that the proof
helper selects the exact quoted body of 2800 under the caller's `If32`.
`scan_result` applies the existing scan and loop proofs at depth 3
with one visit, element 0 and no field nodes. The nested call returns
false and changes the memo flags from 1 to 17. `grow_return` uses that
result to resume the wrapper and caller and reach the size query on
the revised rows. Separate controls distinguish losing the saved
alias local and losing the memo write.

On that same witness, `size_zero` links the actual size body (2797)
at depth 3 with one visit. Its memo lookup reads tag 1 on element 0,
returns class zero and preserves flags 17. Starting just after the
kind and mode checks, `grow_exit` follows the linked self call, size
call and comparison to the outgoing branch at depth 1. Local 2 holds
the stage result 1 and the receiver still has flags 17. Two altered
copies keep the write but return the raw size tag or change the
caller’s exit value. Both give stage result 0.

`bypass` joins the mode checks to that branch. Leaving the array
block reduces the branch depth to zero, so execution skips the image
call and fallback. `grow_stack` joins the kind checks at entry, leaves
the outer block and reads local 2. It checks the linked caller from
entry through the final read under `W.limited` with the same depth 3,
one visit and `W.scratch()` as the branch proof. The result stack
contains 1 and the exact revised table has flags 17 on row 0.
Changing the branch depth to zero instead runs the image call and sets
flags 4 on row 1. Replacing the final read with zero leaves the table
intact but changes the result.

The framed walk computes its allowance from the entire linked caller,
including the image arm that this input skips. `stage_frame` proves
that the self and size calls pass on the allowance of the image arm.
`image_fields_frame` follows both recursive child sites at each depth
with one field visit. Together these give `grow_budget`, the equality
of `W.allowance(code())` and `W.scratch()` at normal kernel fuel.
As a separate control, `wrong_frame` rules out that equality when a
synthetic 56-byte frame replaces the 48-byte default in the skipped arm.

`grow_machine` uses that allowance and `grow_stack` to check the
complete framed result for the input in `changed`. It returns 1 and
the exact revised table with flags 17 on row 0.

On the two-row cached image witness, row 1 is a variable array with
tag 1 and flags 8. Both mode comparisons fail. `image_true` follows
the inlined memo lookup in the linked `cc_image_type` (2798), which
finds code 2 in bits 2 and 3. `image_branch` follows the true reply
past the zero fallback. `image_machine` uses the same frame allowance
at depth 3 with one visit and returns 2 with both rows unchanged.
In the runtime control, changing only flags 8 to 4 returns 0. Altering
the linked memo comparison or the caller's success constant on the
original input also returns 0. Neither altered encoding passes audit.

These witnesses pin selected results and give no receipt. The general
laws in `examples/memo/stage_kind` cover every other size outcome, image
miss and negative image reply.

### Conditional execution of the other guarded loops

After replaying the group, use the same module archive for the following
checks. The step and mutation checks need the `cc_image_type` member to
bind the resolver and projection. These checks do not issue compiler receipts.

```sh
python3 tests/guarded_dependencies.py "$dir/module.json"
python3 tests/guarded_steps.py "$dir/module.json"
python3 tests/guarded_flat.py "$dir/module.json"
python3 tests/guarded_readers.py "$dir/module.json"
python3 tests/guarded_bindings.py "$dir/module.json"
```

The [dependency check](../tests/guarded_dependencies.py) matches 69
source call sites across 19 declarations with checked IR, then looks up
the corresponding Wasm indices. The flat scan reaches `cc_frame_size` on line 188. Frame
size calls itself and `cc_root_component_size`, which calls frame size
back on line 356. This pair is the recursive group. There is no path
back to the flat scan. Frame size also needs `cc_self_run` and
`cc_relative_tail_struct`. Neither the tail nor the variable-prefix scan
reaches frame size.

The [step check](../tests/guarded_steps.py) decodes the instructions
from the same optimized module. BendTT checks the loop bytes and direct
call bindings for the flat and tail loops. The extra table columns come
from checked declarations with their original offsets and integer
widths. The resolver comes from the linked image query. Other selected
bodies remain code parameters. Their execution premises use the current interpreter's `W.iteration`, including its
restrictions on nested loops and scratch allocation. A future callee
proof must satisfy those premises for the same receiver and execution
mode.

* The [flat step](../tests/guarded_steps/FlatScanStep.bend) uses the
  734-byte loop at instruction-body offset 714. It threads the table
  through image, fixed storage, region width and frame size calls.
  The final comparison rereads the element and its size from the last
  returned table.
* The [tail step](../tests/guarded_steps/TailScanStep.bend) uses the
  279-byte loop at offset 1224. The tail guard precedes the node read.
  Padding skips both calls. Width runs only after a successful fixed
  storage check, using its returned table. The recursive tail selection
  and the later relative-field queries still need separate proofs.

The variable-prefix scan has no step check, because
[its whole function](../examples/memo/prefix_frame/LAWS.bend) is proved.

#### The flat loop in #159

The [flat rule](../tests/guarded_steps/FlatScanRule.bend) specifies
`cc_flat_relative_image`, including the size guard, cache hits at bit 6
and publication on a miss. It uses the existing rules for the four child
queries on the rows returned by each preceding call. Padding advances
without looking up a type. Invalid fields break with `ok` cleared, so
the outer predicate can still write the negative result.

The [induction](../tests/guarded_steps/FlatScanRounds.bend) proves the
isolated loop for any fuel using `W.rounds`. The [linked caller](#two-guarded-loops-in-one-wasm-quote)
uses `W.budgeted` so a frame query can itself execute a signed loop.
The induction's conclusion retains the owner, key, advanced cursor,
relative flag, ok flag, saved alias and complete mutable state. A
further backedge at zero fuel traps. Only the selected path needs
[child execution premises](../tests/guarded_steps/FlatScanCalls.bend).
These require the actual interpreter result and returned rows for each
reached child, and the same table extent at each turn and the frame
comparison. The [result proof](../tests/guarded_steps/FlatScanFinish.bend)
executes the next 17 bytes at offset 1449. A normal loop exit puts
`ok && relative` in local 3 and preserves the owner, key and returned rows.

The [examples](../tests/guarded_steps/FlatScanExamples.bend) instantiate
the loop and result theorem for an array miss in the actual linked
`cc_image_type` body, followed by a scalar and a break. The result is
false, and bit 3 set by the child survives in the final table. The three
unselected bodies trap. A separate witness checks
the four-call execution premises on a fixed trace with simple bodies.

The [mutation check](../tests/guarded_flat.py) validates and re-encodes
three edited Wasm bodies. BendTT rejects exiting on padding, returning
from the function instead of breaking, and leaving the relative flag
false. It rejects a replacement child returning the same positive image
answer with unchanged rows, and a rule that discards the frame call's
returned rows. The checker first accepts the original proofs with the
same dependencies.

### Receiver updates inside the flat scan

Both source readers now project `cc_flat_relative_image` on Goosew
`2ac9298` at `-O2` (root 713586, Wasm index 2806). Its 18 captured
declarations include the nested frame query and the pure guarded scan
in `cc_self_relative_image`. The new path applies only when the updating
scan itself is the requested root.

The IR reader uses `G.ShortFold` to run a step once and keep its last
state even on a break. A step packs the current receiver, successor and
flags. The link table bounds the visits, with no extra test on break.
The existing query reader handles the short-circuit operands and reads
each borrowed field from the latest receiver. The Goose extractor threads
that receiver through both the next visit and the post-loop assignment.
On the path that bypasses the scan, both readers retain updates by the
outer size guard.

The [reader test](../tests/guarded_readers.py) generates the two trees
from the same checked input, validates the source and checks the quoted
interpreter tree against BendTT. The [continuation laws](../tests/guarded_steps/FlatScanReaders.bend)
select the reference branch from that tree and split its execution at
the guard. They check the receiver, cursor and both flags for arbitrary
successful answers and check that a fault cannot continue the scan.
A separate witness executes the captured function on a memo hit.

On two misses, the independent flat rule and the lowered model produce
the same entire returned record. In the first, the image query writes a
positive answer before a later field breaks. In the second, the image
and fixed-storage queries both write negative answers and the guard
itself breaks. Direct conversion of the entire captured function on
these misses exceeds the kernel's fuel, so the continuation laws leave
the guard answer as a parameter. The test checks the original proofs
before dropping the updated receiver in each tree or leaving the
relative flag stale in the lowered step.

These reader examples cover concrete misses. The isolated `W.rounds`
proof takes the selected child results as premises. The [linked loop
proof](#two-guarded-loops-in-one-wasm-quote) establishes those results
under `W.budgeted`. The caller proof uses that result between the
entry guard and the final write on a miss. The reader examples add
no function receipt.

### Two guarded loops in one Wasm quote

The [binding test](../tests/guarded_bindings.py) reads the same archive
and quotes the 14 linked bodies, including the resolver. The root
returns a Boolean, while the frame query and its helper each return
an integer. The pair still uses its own recursion budget. Both the
caller and `cc_self_relative_image` walk the link table. Each requires
a separate `W.looping` proof on its own code. The kernel checks the
original instruction spans and call bindings, including the back edges
of six more recursive queries.

To limit memory use, the test checks byte laws and execution in
separate BendTT runs. The first run covers all 14 original bodies,
the call bindings and the loop and scratch bounds. The second covers
the three edited callers. Five more runs check the concrete cases,
the general entry proofs, the full source proof, the linked queries
and the caller's use of the source and query results.

An eighth run checks the complete caller proof. The test combines the
last three BendTT books, retaining every declaration and requiring
byte-for-byte agreement wherever a name occurs in more than one book.
Two applications supply the miss handler and the linked loop proof
at the same captured frame pair. Five more supply the source and
execution proofs for each generated law and for the answer on admitted
inputs. BendTT checks the whole book again, including each application
at its stated type. The test checks the interpreter profiles on every
run.

The test compares the compiled declarations for every executable
target definition, the capture, the model and all their dependencies.
These include the flag that tells the image query to use the current
receiver. The test rejects a missing model entry, a changed first block
under its original name, a change to the code type behind unchanged
instructions and a change to the receiver flag.

The outer loop has two backedges. Padding continues immediately,
and ordinary fields reach the bottom of the loop. The single-backedge
unroller used by `W.enter_pair` cannot handle the former. For this
caller, `W.enter_scan` substitutes the linked pair at the frame call
and applies `W.budgeted` to the caller. It allows one more visit
than there are nodes. Each visit uses a copy of the loop body.
A branch to its header advances to the next copy with the updated
locals and machine state. A deeper branch exits through one label
and skips the later copies. A backedge from the last copy traps.
The [budget proof](../tests/guarded_steps/FlatScanBudget.bend) checks
the visit count on the linked quote for arbitrary tables.

The copies leave every callee intact. A frame query can itself reach
the self-relative scan. That loop still needs `W.bounded` and a fresh
visit count, even when its first cursor is negative. The kernel rejects
both omitting the copies and replacing the inner loop handler with
`W.nested` on this empty scan. The quote and replay both check
the signed cursor test and assignment, both backedges, the two distinct
breaks and the single frame call. Nine stack-valid edits test these
checks, including replacing a break with a return before the setter.

The [loop proof](../tests/guarded_steps/FlatScanReach.bend) starts
at the loop in the linked Wasm. It checks the signed cursor test at
every visit. A [negative cursor](../tests/guarded_steps/FlatScanOuter.bend)
leaves the loop without reading a field or changing locals or memory.
A cursor of zero passes the sign test and still needs a bounds check.
Changing the quoted test from `i32.lt_s` to `i32.le_s` fails an
independent kernel check.

The [field proof](../tests/guarded_steps/FlatScanRawLink.bend) reads
the loop from the complete quote and substitutes the four query bodies
at their call indices. For a nonnegative cursor it checks the
[node and type bounds](../tests/guarded_steps/FlatScanRawPrefix.bend),
saves the next link and skips padding. A scalar continues. An
unsupported kind clears the success flag and breaks. The proof covers
all paths that reach no reference without any assumptions on the
results of the four queries.

At each reached reference the [call contracts](../tests/guarded_steps/FlatScanRawAnswers.bend)
require the four linked bodies to implement their rules on tables
with the original row count. The [caller](../tests/guarded_steps/FlatScanRawInvoke.bend)
uses a result only when control reaches the corresponding call. It
reloads the element from the latest rows before each query and
[compares the frame size](../tests/guarded_steps/FlatScanRawFrame.bend)
using the table returned by the final query. A failed query traps.
The kernel rejects redirecting the image substitution to the fixed
storage call and reversing the quoted frame comparison.

The [linked query proof](../tests/guarded_steps/FlatScanRawMachine.bend)
discharges all four contracts using the image, fixed storage, region
width and frame search proofs. Every call starts with the argument
locals of a callee and the latest table. Its length determines the
same recursion depth as the original input. The [frame link](../tests/guarded_steps/FlatScanRawKit.bend)
checks the named frame and root-component bodies and their two
distinct indices. The kernel rejects substituting the frame index
for the helper index. A second check rejects marking the helper
as the caller instead of a callee.

The [restart proof](../tests/guarded_steps/FlatScanRestarted.bend)
carries the returned locals and revised table into the next visit.
It checks the receiver, key, cursor, relative and success flags, alias
flag and shared base. There is no premise for a field after a break
or fault. The [loop theorem](../tests/guarded_steps/FlatScanRawServed.bend)
requires the field-entry locals and the original row count. The
[caller](../tests/guarded_steps/FlatScanTraverse.bend) initializes
the cursor and flags from the declaration and proves that the
size query preserves the row count. The
[loop exit](../tests/guarded_steps/FlatScanStop.bend) reads the
success flag before the relative flag. A rejecting break
clears the answer even if an earlier field set the relative flag.

The [caller theorem](../tests/guarded_steps/FlatScanTotal.bend) applies
the linked loop proof at the installed frame pair for each reached visit.
The [execution theorem](../tests/guarded_steps/FlatScanCorrespondence.bend)
then compares the complete linked Wasm with the captured source under
wrapping arithmetic for arbitrary tables, keys, ABI addresses and
moduli. It includes faults and the revised record on every return.
For each successful exact model result, the translation proof and
`Refine.returned` transfer that result to wrapping source evaluation.
The compiled law uses the execution theorem to show that the linked
Wasm returns the same result. The test compares all four statements
with the generated translation, preservation, execution and compiled
laws. The test renders each generated binder as a function argument
and qualifies the imported target in the two machine laws.

The [input check](../tests/guarded_steps/FlatScanDomain.bend) tests
the signed key and memo first. For a struct miss it checks the size
graph. Class one requires a valid declaration and enough visits to
reach a break or the end of the field chain. The check follows the
rows from each selected query and requires room for the final write.
It accepts exactly the inputs on which the checked rule gives an
answer. From that condition alone, `succeeds` constructs the flag
and updated rows and proves that the rule, exact model, exact source
and linked Wasm all return them. The examples include a scalar miss
and a cached false result on a struct without a declaration. Clearing
that cache makes the same struct fail the check. In a separate
two-visit example, a cached image sets the relative flag. A rejecting
field then sets the answer to false and the setter records it. The
same walk fails with just one visit available or with a malformed
child graph. The kernel rejects four changes to the input check.
These reject cache hits or accept malformed size graphs, failed
visits or exhausted walks. The test also checks that the guard
has no dependency on the result of the caller in the checked rule,
the model, the captured source or the linked Wasm.

The [entry proof](../tests/guarded_steps/FlatScanEntry.bend) splits the
captured expression, lowered model and linked Wasm on the same signed
test for arbitrary node and type tables, key and ABI addresses. It uses
the low 64 bits of the key. A negative key skips the types header load.
A key at or above the row count takes the other rejecting path. Both
return false and leave the complete record unchanged, in agreement
with the checked rule. In-range keys resume at the memo read, with the
types header in Wasm local 5. The proof identifies each continuation.
Changing `>=` to `>` admits the key equal to the row count. The kernel
rejects that change independently in the captured guard and in a Wasm
body with its own byte proof. The Wasm edit uses `i64.gt_u` after the
negative-key test. On an empty table the proof follows the edited
branch to the memo read at key zero.

The [memo proof](../tests/guarded_steps/FlatScanMemoChecks.bend)
covers arbitrary in-range keys and rows. The getter checks the tag
against the low 32 bits of the key, then reads bits 6 and 7. A matching
code 2 returns true. Codes 1 and 3 return false. All three return the
original record, even when the cached answer is stale. The linked Wasm
agrees with wrapping evaluation for every modulus. The checked rule
and lowered model agree with exact evaluation when the key also passes
the signed 32-bit conversion.

A zero code or a tag mismatch resumes the miss branch. The
[source proof](../tests/guarded_steps/FlatScanMemoSource.bend)
retains the original receiver and binds zero to the memo result.
The [Wasm proof](../tests/guarded_steps/FlatScanMemo.bend) splits the
actual caller after the two memo blocks and checks that the receiver
and key remain in locals 0 and 1, the stack is empty and the saved
state contains the original type rows.

The [miss proof](../tests/guarded_steps/FlatScanMiss.bend) resets
the Boolean to false. A non-struct row bypasses the size query.
For a struct, the [linked size guard](../tests/guarded_steps/FlatScanQuery.bend)
selects the field scan only on class one. Other classes keep the false
answer and all writes by the size query. A failed query or missing
declaration [traps](../tests/guarded_steps/FlatScanTraps.bend) before
the setter. On every successful path the
[setter](../tests/guarded_steps/FlatScanStore.bend) publishes the
selected bit on the last returned rows. The kernel
rejects reversing either guard, forcing a true result on a rejecting
break, and losing the final write. The lost-write body has its own
encoding proof. The other three edits change one instruction in the
kernel input. Two further checks swap the column used to fetch the
declaration or the first field. The
[dispatcher](../tests/guarded_steps/FlatScanClosed.bend) proof
fails on either substitution.

The [cached fixture](../tests/guarded_steps/FlatScanCached.bend) runs
the full caller on one struct whose key matches and whose code is 2.
The linked Wasm, captured expression and lowered model all return
true without changing the tables. The kernel rejects an edit of the
captured getter to read the pair at bit 4. A separate Wasm edit
changes the test from code 2 to code 3 and supplies its own encoding
proof. The same change fails the general memo read and the cached
fixture.

The [size guard](../tests/guarded_steps/FlatScanSize.bend) uses the
flat caller's [bindings](../tests/guarded_steps/FlatScanBindings.bend)
to identify body 2 in the captured expression and query 8 in the model.
The two readers agree for every key and pair of input tables, including
the recursive size query, the class-one test and the returned table.
The proof uses the table lengths for both recursive budgets and
requires no assumption about previously cached sizes.

For a non-struct row the [source](../tests/guarded_steps/FlatScanSkip.bend)
and [checked rule](../tests/guarded_steps/FlatScanSkipChecks.bend)
bypass the recursive size query. For a struct with a valid size graph,
the [classification proof](../tests/guarded_steps/FlatScanClassify.bend)
covers class zero and class two. In all three cases the lowered model,
captured expression and checked rule agree under exact evaluation for
an in-range key that fits the signed 32-bit cast. The
[setter](../tests/guarded_steps/FlatScanWrite.bend) writes false to
the rows returned by the guard, preserving any size updates. Changing
the kind test from 8 to 9 or restoring the old receiver after the
query fails an independent kernel check.

A [class-one miss](../tests/guarded_steps/FlatScanPlain.bend) enters
the field scan using the rows returned by the size query. For a valid
size graph and in-range declaration and key, the captured expression,
lowered model and checked rule agree under exact evaluation when no
visited field requires a reference query. The key must also pass the
signed 32-bit cast. The [loop proof](../tests/guarded_steps/FlatScanWalk.bend)
uses induction on the visit budget. It follows padding and scalar
links, stops on a negative cursor or a rejecting field, and preserves
faults from bad indices or exhausted fuel. It imposes no conditions on
an unvisited suffix after a break. The [source block](../tests/guarded_steps/FlatScanRegion.bend)
checks the captured loop, including the first field lookup and both
exits. Changing the padding bit or the column holding the next link
fails a kernel check.

Under wrapping arithmetic, the [size case split](../tests/guarded_steps/FlatScanWrap.bend)
checks the same captured calls, including the setter on a negative
guard. The [class-one branch](../tests/guarded_steps/FlatScanPlainWrap.bend)
uses the returned type rows for the declaration and the final write.
With no reference query along the visited links, the scan preserves
both those rows and its initial false relative flag. A field fault
propagates without running the setter. These proofs establish
[agreement with the plain rule](../tests/guarded_steps/FlatScanWrapped.bend)
for every modulus. The wrapping rule does not need the checked
rule's size-graph condition or the exact signed conversion bound.

The [source proof](../tests/guarded_steps/FlatScanSource.bend) compares
the lowered model and the captured caller under exact evaluation for all
node rows, type rows and keys. Under wrapping arithmetic the plain flat
rule agrees with the captured caller for every modulus. Both statements
include faults. The [case split](../tests/guarded_steps/FlatScanPlainCases.bend)
checks the signed guard, the cast for the memo key, the cache and the
size reply. A missing declaration prevents the first field visit. A
failed child call or an exhausted visit budget prevents the final write.

For every successful reply of the checked flat rule, a [separate proof](../tests/guarded_steps/FlatScanAccepted.bend)
recovers the active conditions and relates both exact readers to that
reply. Both true and false answers count as success. The rule checks
the graph before each selected query. Failure of a graph check alone
does not imply a fault in the unguarded program.

On a [reference](../tests/guarded_steps/FlatScanArm.bend), the first
query asks if the element is an image. A true answer sets `relative`
and continues. Otherwise, lack of fixed storage or a nonzero region
width breaks the loop. A zero width leads to a comparison between
the frame size and column 7 of the element. The [trace](../tests/guarded_steps/FlatScanArmTrace.bend)
recovers each selected reply and preserves the number of rows. The
next call reads its element from the preceding call's returned rows.
A mismatch breaks the loop with `ok` false. Every completed path uses
the latest rows for the final cache write.

The [frame proof](../tests/guarded_steps/FlatScanFrame.bend) identifies
the captured call and the model's schedule. The checked rule tests the
frame graph at the call site. The test projects the frame example's
contracts onto the flat capture and checks the 14 nested call predicates
inside the frame body. It verifies the compiled predicates independently.
Substituting the complete list, including the frame call itself, must
fail. The kernel also rejects restoring the receiver from the earlier
size check and reversing the comparison with the frame result.

The [cold case](../tests/guarded_steps/FlatScanCold.bend) starts with
a cached size class and an empty flat memo. Declaration 2 names field
1, followed by field 0. Both point to the same leaf type. The checked
rule validates the size query's graph, including the unvisited field,
for any negative signed 32-bit link after field 0.
The size check succeeds, the first non-scalar field breaks the loop
and the setter records false. The memo word must change from 2 to 66,
preserving the size class. The rule, captured expression, lowered model
and linked Wasm each check the complete returned record.
The [source proof](../tests/guarded_steps/FlatScanColdSource.bend)
reconstructs the prepared tree, splits the size lookup at its cache hit
and follows the field from cursor 1 to 0. It checks the stop flag, the
cleared `ok` flag and the returned receiver. Execution leaves field 0's
successor arbitrary. The lowered model agrees with exact evaluation.
The linked Wasm agrees with wrapping evaluation for every modulus on
these inputs.

Leaving `ok` true on this break would still yield false because
`relative` is false. A mutation of the captured tree checks that the
intermediate state law detects the stale flag. A separate encoded
mutation changes the memo merge from `i32.or` to
`i32.and`. The kernel accepts the original writeback law and rejects
the changed one.

The [runtime test](../tests/guarded_layout.py) calls each fixture twice
on the same memory. A second call must preserve all writes from the
first. The test compares the full memory after each call and rejects
edits to the getter, the comparison and the setter.
The negative and reserved codes preserve a high flag bit, a negative
frame and a nonzero region width. A non-struct row with a stale tag
clears the old word and saves false while keeping its frame and region
width. Reversing the tag check fails this case. An uncached struct
writes class zero on two rows before publishing false. A comparison
with kind 9 still returns false but loses both size writes. A cached
class-two result skips the scan without clearing unrelated flags.
An empty field list and a padding field followed by a scalar both
reach the setter. Empty tables exercise both early returns with keys
`-1` and `0`. Changing the early result to true
fails at the zero boundary.

Two references to one four-byte scalar exercise the complete frame
path. The second visit preserves the first visit's image, fixed storage,
region, tail and frame results. A nonzero cached region skips the
frame call. In another case the first field sets `relative`, then the
second points to a different scalar whose cached frame width is five.
This break must clear `ok` and preserve the earlier writes. Reversing
the width comparison or leaving either flag stale fails a runtime
check. The flat tests exercise 60 calls and reject 14 edits.

Rechecking the eight historical flat callers from the [survey](../tests/guarded_callers.py)
on the raw `-O2` archive gave one Python projection, one Goose
projection and one decoded target. All three are `cc_flat_relative_image`.
Neither source reader projects any of the other seven.

The [compiler plan](../examples/compiler.json) checks this caller
with five known layout helpers. The proof preserves every answer
reached by the source across translation and compiled execution.
It also proves that the caller gives an answer on every input admitted
by its [entry](../examples/known/cc_flat_relative_image.json).
The entry requires a valid key and admits memo hits and non-struct
misses. A struct miss also requires the size rank on the original
tables. The size query must leave the key in range on the updated
table and return a class other than one.

The [entry tests](../tests/flat_entries.py) compare the source and
model on twelve class-one scans and check that the entry excludes
each of them. The binding test covers the class-one scan too. It
checks all 14 linked bodies on the raw archive and proves that
the input check admits exactly the calls on which the checked rule
gives an answer. A compiler receipt for the linked result still
needs a generated contract and a proof connecting it to that input
check.

To repeat the projection count, use a raw directory with `Checked.json`,
`Stats.json` and `Module.wasm` from the same optimized archive.

```sh
python3 tests/guarded_callers.py "$raw" --first-stop cc_flat_relative_image
```

## Specify the return value

The automatic prover can check an exact Boolean or integer result using
[the expression forms below](#writing-a-condition). Here the lexer must
accept digits 48 through 57. The implementation uses an inclusive upper
bound. The specification states the equivalent half-open interval.

```sh
src=../goose-to-wasm/selfhost
./gooxedo verify "$src/main.goose" lex_digit --module "$src/lexer.goose" \
  --returns '["&&", ["<=", 48, "c"], ["<", "c", 58]]' --wasm -O2
```

Pass a JSON expression to `--returns` or put it in a batch entry under
`returns`. Use a JSON string for a parameter or an observed Boolean
module variable. A parameter with the same spelling takes precedence. Results can be `bool`,
`i32`, `i64`, `u8`, `u16`, `u32` or `u64`. Integer results denote bit
patterns. For tuples, cursor state or other result types, write Bend laws.

Boolean operands support `==` and `!=`. Both sides must be Boolean.
The [two flag comparisons](../examples/word_ops/words.goose) use the
same result expressions as their source. A comparison evaluates both
sides. An expression such as `false && test` can skip the second one.

The verifier generates two laws. `defined` rules out a fault. `returns`
equates the model with the expected expression evaluated in the original
parameter environment. Both quantify over the same inputs and any
entry precondition. The ordinary translation and compilation obligations
still apply. Replay rebuilds the expression in BendTT syntax from the
receipt and verifies the exact statement of each law.

The automatic proof for one table and a signed row index can include
up to two Boolean module inputs. It splits the flag values independently
of the signed comparisons and the row bounds check. For example, the
[`cg_raw_append_type` contract](../examples/compiler.json) requires
a 48-byte header when `cg_wide` holds and a 24-byte header otherwise.

For a small Boolean signature the proof may enumerate its cases. For
one integer input it can reduce a finite prefix, then prove a single
universal case for the entire remaining range. A wrong result at even
one point prevents a verdict. Incomplete proof search can also fail
on correct functions.

### Naming a repeated result expression

Both `--returns` and the plan's `returns` field accept local definitions.
For example, the same digit law can be written as

```json
{
  "define": [
    ["between", ["value", "lo", "hi"],
      ["&&", ["<=", ["arg", "lo"], ["arg", "value"]],
             ["<", ["arg", "value"], ["arg", "hi"]]]]
  ],
  "result": ["use", "between", "c", 48, 58]
}
```

Each definition gives a name, its arguments and its expression. Use
`["arg", "value"]` for the supplied argument. A plain string still
names a Goose parameter or global. A definition can use any earlier
definition in the same list. Gooxedo rejects duplicate names, missing
or extra arguments, unbound names and recursion. Expansion is limited
to 100,000 expression visits.

The [plan reader](../proof_search.py) substitutes expressions before
proof generation. An unused branch still skips its reads. The receipt
records the expanded law, which you can inspect with
`jq '.returns' receipt.json`. Replay checks this law without loading
the plan. In the [compiler plan](../examples/compiler.json),
`life_kill_matches_root` shares its type comparison between three root
paths. `cg_terminal` applies a single definition of divergence to a
node and its two children.

### Returning a record

A function that returns a record needs one value for each field, by name
and in the order of the declaration:

```json
["record", ["from", 7], ["size", ["if", ["signed>", "a", "b"], "a", "b"]],
           ["tag", "tag"], ["open", false], ["last", ["==", "a", "b"]]]
```

A missing field, another order or a value of another type is refused. This
includes fields that the source fills with a default. `["i32.cast", x]`
narrows an i64 and faults outside the i32 range, as the cast does in the
source. Combine it with a `fits-i32` condition. With `"auto": true` and no
returned value, the proof states that the result is defined and that the
compiled function returns the same record. The [example](../examples/built_records/plan.json)
has both kinds.

A local copy can keep scalar bindings between record updates.
[`parse_rebase_node`](../examples/paths/parse_rebase_node.json) keeps
two signed 32-bit bases and four flags. Its eight calls of
`parse_rebase_index` preserve negative sentinels. An arithmetic shift
by 31 propagates the sign bit, so `base & ~(index >> 31)` contributes
zero for a negative index. Each call checks both the callee's entry
condition and the exact sum with this mask.

The `token` and `scope` fields use the token base. The child and
sibling links use the node base, except that `left` holds a token
for imports and deferred blocks. The entry checks overflow of
`integer` and `aux` only on paths that update them. The compiled
proof covers the complete record. The runtime test compares all 64
bytes, including the fields that keep their original values.

## Linked table queries

A guard can justify a second lookup using a column of the first row.
For example, the code generator's storage test reads a symbol's node ID.
A negative link means false. Otherwise the node must exist and its kind
must be variable (10), binding (48) or parameter (4). Both backends
have a separate proof of this specification.

```sh
src=../goose-to-wasm/selfhost
./gooxedo verify "$src/main.goose" cg_storage_binding \
  --module "$src/codegen.goose" --wasm -O2 --auto \
  --contracts examples/tables/links/cg_storage_binding.json
```

This checks definedness and compilation. The
[compiler batch](../examples/compiler.json) adds the exact `returns`
formula. The [entry condition](../examples/tables/links/cg_storage_binding.json)
uses the symbol ID to bound the first read and the stored link to bound
the second. A bound on the symbol ID alone cannot justify both reads.

For these queries, [proof search](../proof_paths.py) asks Bend to export
the interpreter definitions, then [partially evaluates](../proof_terms.py)
them on arbitrary inputs. It proposes a Bend helper for a comparison or
Boolean flag. Each helper abstracts that test in the goal and proves all
its cases. Repeated goals share a helper. This can handle branches ordered
differently by the optimizer. The target proof still covers inputs outside
the contract and checks agreement on faults as well as successful returns.

In [`life_root_class`](../examples/lifetimes/root-class/conditions.json)
the entry condition bounds both roots and any nonnegative type and
symbol IDs. This is sufficient even for paths that compare all the
fields. A flag mismatch skips the root reads entirely. The Wasm proof
covers these skipped reads even when an ID falls outside the condition.

When a comparison guards several reads, the generator can split on its
Boolean result before considering addresses. For the result law it can
also split on a pair of input flags. This lets the kernel check a direct
comparison against the conditional expression used to state the law.

For [`cg_value_array_receiver`](../examples/tables/links/cg_value_array_receiver.json)
the destination and node are both read before testing whether the node
is a call. Further bounds are conditional on the path through the symbol,
function and type tables. For a variable array result from a nonlocal
target, a growable destination is accepted only with the dynamic heap
disabled. For other destinations the result depends on the elements
flag or a difference in the two variable arrays' length storage.

The generator evaluates each unchanged subexpression once per search.
When a large expression occurs several times, it can also emit a named
Bend definition with explicit parameters for the inputs it uses. These
definitions expand during checking. They need no extra hypotheses.

Some accesses need no entry condition. For `opt_call_default`, a
nonnegative i32 symbol field is widened and compared as a signed
i64 with the length. The [sign extension theorem](../src/Bounds.bend)
lets a [guard lemma](../src/LinkedGuard.bend) exclude the case where
both signed comparisons pass and the unsigned bounds check fails.
The helper applies only when the index in all three tests agrees
after the specified sign extension.

The same library proves that comparing an i32 with zero gives the
same order after widening to i64. Search uses this fact only when the
two comparisons name the same expression. In `life_value_roots` the
caller checks the i32 and `life_is_ref` checks the i64. A negative ID
can skip both table reads and select the signed contents. The return
law also covers reference and slice rows, including a reference with
nonnegative length storage, which contributes no roots. In
`opt_key_unsigned_raw`, a negative symbol skips both reads. Otherwise
a negative field requires a valid symbol, and a nonnegative field
selects a node only if it is in range.

Run both lookups with their callees against the pinned checkout.

```sh
src=../goose-to-wasm/selfhost
./gooxedo batch "$src/main.goose" examples/compiler.json --wasm -O2 \
  --coverage "$src" --check-group --only life_value_roots --only life_is_ref \
  --only opt_key_unsigned_raw --only opt_type_unsigned
```

The proposed helpers have no authority over the laws. BendTT must check
them against the original terms, and the same independent receipt checks
apply. Kernel-only replay uses the saved proof and skips search. A limit
on reductions, proof size or branch depth can stop generation even when
a hand-written proof would work. Other relationships between comparisons
can require additional lemmas.

## Automatic proofs with preconditions

Combine `--contracts` with `--auto` or `--returns`. For example, the
[reference classifier](../examples/tables/refs/life_is_ref.json)
accepts a negative sentinel or a valid type index. On a negative input
the answer must be false. Otherwise it recognizes type kinds 7 and 6.

```sh
src=../goose-to-wasm/selfhost
./gooxedo verify "$src/main.goose" life_is_ref --module "$src/checker_lifetimes.goose" \
  --contracts examples/tables/refs/life_is_ref.json --wasm -O2 \
  --returns '["if", ["negative", "ty"], false,
              ["||", ["==", ["cell", ["field", "p", "types"], "ty", "kind"], 7],
                     ["==", ["cell", ["field", "p", "types"], "ty", "kind"], 6]]]'
```

[Assume.bend](../src/Assume.bend) proves that a guard can be removed
when the caller supplies the premise. Proof search can use this rule to
discard impossible branches. The final theorem still requires every
admitted input to return successfully. For a callee condition it also
checks that the instrumented calls agree with the original calls.

A separate existence proof rules out vacuous results. Bend evaluates the
actual condition on at most 48 candidate inputs, starting with zeros,
false flags and empty lists. The search also tries values near constants
and short lists of zeros or empty rows. These candidates serve only to
prove that at least one input is admitted. They never limit the universal
proof. A satisfiable condition can need a witness outside the search.
Use a proof directory to supply one.

## Finding a condition

A function without loops and recursion needs no condition written by hand:

```sh
python3 tools/find_condition.py --module checker_lifetimes.goose --out /tmp/conditions life_leaf_stamp
```

The tool follows the captured source to every fault and every broken
condition of a planned callee, and joins what excludes them. The file it
writes goes to `--contracts`. The result is a proposal: the proof has to
show that it is enough, and every caller has to meet it. Where a condition
cannot express a test of the function, the tool asks for more than
necessary and says so. Read the result for such a demand, or for one that
no caller meets.

The compiler functions [`cg_length_load`](../examples/step_writers/cg_length_load.json)
and [`cg_length_store`](../examples/step_writers/cg_length_store.json) both
read `p.types[id]` through [`cg_static_prefix`](../examples/tables/prefix/conditions.json).
Each requires `id < len(p.types)` at entry and proves the same condition
for the call. The comparison uses the unsigned bit pattern of `id`, so
a negative index cannot select a row in a Wasm32 table. The proofs split
on the signed tests `count < 65536` and `count <= 4294967295`. The
condition admits all counts in both address modes.

The query `cg_value_array_adaptation` needs no entry condition. It calls
`cg_owner` on both type indices before it reads either row. A failed
ownership test returns false. In particular, an empty table or an index
outside the table is a defined input.

### Emitting a span, a canonical address or a stack load

[`cg_forward_span`](../examples/step_writers/cg_forward_span.json)
can record three local reads. Each event stores a signed 32-bit operand
and the position in the code just before that read. A local read adds
one opcode and at most ten operand bytes, so the third position fits
when `len(f.code) + 22 < 2^31`. The three slot numbers must also fit.
These sufficient conditions apply even when the helper is absent or
recording is disabled.

[`cg_canonical_address`](../examples/step_writers/cg_canonical_address.json)
needs no restriction on the arguments. When it emits a constant,
the signed encoder supplies the ten bytes of scratch space required
by `wb_slice_s`. The proof checks that call in both address modes.

[`cg_sp_load64`](../examples/step_writers/cg_sp_load64.json)
delegates its two local reads and offset calculation to
[`cg_sp_slot_addr`](../examples/step_writers/cg_sp_slot_addr.json).
Both functions require the same bounds.
The slots must fit signed 32 bits and `len(f.code) + 11 < 2^31` leaves
room for the second event position. Neither the offset nor the final
load needs an event, even with 64-bit addresses.

The seven calls in `cg_sp_slot_addr` include two constant encoders.
Expanding the whole sequence in one proof exhausts memory. For a root
with more than six such calls, the procedure rule proves each call
separately. When `cg_sp_load64` calls the same function, it still uses
the nested instruction sequence. Both readings produce the same Goose
expression, including the two recorded events in their original order.

### Calling a span operation

[`cg_sp_call_2`](../examples/step_writers/cg_sp_call_2.json) takes the
two possible call targets as parameters.
[`cg_sp_call_delete`](../examples/step_writers/cg_sp_call_delete.json)
reads them from the module. Both functions append the reads to the
body in their original order. Checked calls add the read of slot 1
immediately after slot 0 and end with the read of `at` before the call.

The event recorder stores signed 32-bit slots and byte offsets.
A read appends one opcode and at most ten bytes of unsigned LEB128.
Before the last possible event, the two-operand version has made at
most four reads and the delete version at most five. Their conditions
therefore leave room for 44 and 55 bytes respectively before that
event. The final call has no event of its own. Its target can use the
full 64-bit encoding.

### Updating compiler tables

The [parameter-use entry](../examples/step_writers/cg_push_parameter_use.json)
requires a nonnegative used count that can increase by one. A spare row
is replaced. A count at or beyond the end appends just one row.
The [region-call entry](../examples/step_writers/cg_region_call.json)
has a different rule. Only equality with the length selects a push to
the active batch. A larger count would write past the end. A disabled
region, a negative callee or a call outside a batch needs no batch bound.

[`life_summary_seen`](../examples/step_writers/life_summary_seen.json)
needs the selected summary. It writes columns 6 through 9 from four
different fields of the effect. Each input is already i32.
[`life_summary_base_hash`](../examples/step_writers/life_summary_base_hash.json)
checks the signed additions before the unsigned products. The offsets
on the widened cell, type and field fit even at the i32 boundaries.
The site starts at i64, so its increment rules out the largest signed value.

[`wchk_commit_guses`](../examples/step_writers/wchk_commit_guses.json)
shortens four undo tables to the same length. None supplies a fill value.
The target must fit a u32 and cannot exceed the length of even the
shortest table. Once the range checks hold, the low 32 bits used by
each resize equal the requested length.

[`wchk_set_fn_syms`](../examples/step_writers/wchk_set_fn_syms.json)
ignores negative function IDs. Otherwise the two lengths must fit the
signed comparisons and the required length, one more than the ID, must
fit a u32. The [proof](../examples/checker/function-symbols/PROOF.bend)
allows different initial lengths. Each table grows only if necessary.
It fills gaps with `-1` for bases and zero for counts before writing
both fields at the selected index. The
[tests](../tests/record_entries.py) check every row of the resulting tables.

[`wchk_set_replay_key`](../examples/step_writers/wchk_set_replay_key.json)
also ignores negative function IDs. It grows just the replay-key array.
The [proof](../examples/checker/replay-key/PROOF.bend) gives the complete
result for any starting contents. It preserves existing entries outside
the selected index and fills missing entries before it with the all-ones
i32 sentinel. The guard checks the signed length and the increment,
then requires the resulting length to fit a u32.

### Looking up a local for an index expression

[`cg_index_simple_local`](../examples/known/cg_index_simple_local.json)
first reads the expression node. Its index must be in bounds. Only a
name with a nonnegative symbol needs the [slot lookup
condition](../examples/loops/cg_slot_at.json). The slot table must then
have a positive signed length, with room to subtract one.

For a nonnegative `slot_base`, subtracting the base from the symbol
must also fit. The last slot is the default for symbols outside the
dense interval. The entry condition checks the chosen index in either
case.

For a negative base, the search starts at the symbol masked by one less
than the table length. Each step increments the position and reapplies
the mask. The bounded search must reach a match or a negative key,
with each read in bounds and each increment safe. An unused slot
elsewhere in the table need not be reachable.

The first lookup checks the slot's `value` flag. If it is set and the
type is an integer with Wasm code `0x7e`, a second lookup reads the
local. All other paths return `-1`. The two inlined probes each start
with their own full visit bound. The proof uses
[`cg_wasm_type`](../examples/codegen/type/LAWS.bend) with the type
table, the node's type ID and the module's `cg_wide` flag. The
[tests](../tests/node_origins.py) include a function type, which also
uses the Wasm i64 code but fails the integer-kind test.

### Finding the last matching hoist

[`cg_hoist_find`](../examples/known/cg_hoist_find.json) returns `-1` for an
empty hoist table without reading a node. Otherwise, the search starts
at the table length and decrements the index before each read, including
the read of row zero. The last matching row wins.

The compiler calls
[`cg_hoist_unwrap`](../examples/tables/unwrap/cg_hoist_unwrap.json)
on the expression. A member with a nonnegative field number needs a
second call on its left operand. Each call follows `left` only through
unary dereferences. The visited nodes must exist and the walk must
reach a negative sentinel or a terminal row without repeating a node.
The terminal row's link can point back to itself.

The entry condition checks that each nonnegative answer used as a
node index is in bounds. A name selects its symbol and field `-1`.
A member selects its base name's symbol and the member's field number.
For each step of the reverse scan the condition checks that subtraction
is exact, the resulting row exists and the widened keys fit signed i32
when narrowed again. The last check matters because the model allows
arbitrary naturals in a row.

The [tests](../tests/node_origins.py) cover both calls, signed symbols,
oversized cells, missing rows and cycles. The [Wasm checks](../tests/loop_functions.mjs)
also compare duplicate matches with a search from the end of the table.

### Reading a type after a memo update

[`cg_image_owner`](../examples/known/cg_image_owner.json) first asks
[`cg_byte_record`](../examples/memo/byte_record/conditions.json) about a type.
A true answer returns immediately. On a miss, the caller keeps the node
table and uses the type table from that answer to check
[`cg_record_image`](../examples/memo/record_image/conditions.json). The latter
walks the tails of records, checking the field lists and declarations it
needs. A cycle that prevents the walk from terminating fails this check.

The entry and callee use different local slots for the same record and
cursor. Induction on the remaining visits preserves agreement at those
slots. The [examples](../tests/image_owner.py) also change just the table
between the calls. A bad tail in the returned table is irrelevant when the
first answer is true.

### Determining whether a value uses a region

[`cg_region_value`](../examples/known/cg_region_value.json) can return
immediately for an owning array. The condition also covers the longer
path. It checks [the frame walk](../examples/memo/frame_owner/conditions.json)
on the original type table, then checks the image query on the table
returned by a negative frame answer. A positive byte record answer
skips the record walk. If the record test also fails, the enum query
reads the most recent table.

The first walk is used twice. Preparing the next loop bound evaluates
it under wrapping arithmetic, while checking the actual call evaluates
it with exact arithmetic. The checked increment in this walk asks
whether adding one is safe. The same Boolean is returned under both
policies. Induction on the remaining visits gives the same answer for
the two walks despite their different local slots. The
[tests](../tests/image_owner.py) check all four answers and every
resulting table, including cases with a bad link behind a successful
test.

### Emitting a leaf of a simple while condition

[`cc_emit_simple_while_leaf`](../examples/known/cc_emit_simple_while_leaf.json)
requires a valid node index. A name prints `g_s` and the signed symbol
number. Any other node prints a cast to `g_t` followed by its signed
type ID, then wraps the integer's 64 bits in `UINT64_C(...)`. For
example, an integer of −1 prints as `18446744073709551615`.

The two column reads sign-extend from i32 to i64. The integer takes a
different path through an explicit wrapping conversion to u64.
[The tests](../tests/channel_entries.py) use a separate answer map for
each decimal writer and check the prefix and number at every call.
[The engine test](../tests/step_writers.mjs) runs the compiled writers,
including both extremes of the signed 32-bit columns.

### Printing an export type or parameter name

[`cc_export_c_type`](../examples/known/cc_export_c_type.json) reads one
type row. Its index must be in bounds. The row selects the spelling of
an integer, float, slice, reference or another exported type. Both
options for a slice matter. A return value uses a pointer even when
the caller is writing a header.

[`cc_param`](../examples/known/cc_param.json) uses the same node-chain
condition as [its symbol lookup](../examples/loops/cc_param_symbol.json).
It requires a valid function row and a bounded chain of valid parameter
rows ending at a negative link. This condition checks the whole chain
even when the lookup returns early. A missing ordinal prints `g_s-1`.

Both functions append to an existing buffer. Each call to `cc_number`
must use the prefix already written and the signed value computed by the
caller. The [examples](../tests/numbered_output.py) check these arguments
with a distinctive reply, then the [Wasm tests](../tests/numbered_output.mjs)
run the actual decimal writer and compare memory.

### Writing a channel target and leaving stages

The [target writer](../examples/known/cc_channel_target.json) needs one
more serial number. Its bounded channel scan increments the index
safely. Only a matching address with a negative run capability selects
the channel expression. All other paths emit a field offset.

The [stage writer](../examples/known/cc_stage_leave.json) walks backward
in steps of five. Each step reads its depth first. It needs the previous
word only if that depth exceeds the exit depth. A negative mark leaves
the output alone. A partial leading group is safe when all the words
actually read are present.

The [tests](../tests/channel_entries.py) supply a different byte buffer
for each exact prefix and number sent to the decimal writer. The next
call must use that answer, including its embedded zero. Separate engine
tests compare the compiled writers with ordinary decimal formatting.

### Attaching a return statement

[`operation_return`](../examples/known/operation_return.json) first checks
that the token fits a signed 32-bit field. It calls
[`new_node`](../examples/row_push/node/new_node.json) with kind 33, then
checks [`append_child`](../examples/links/child/conditions.json) on the
returned node table. A negative value adds no child. Otherwise the child
chain must terminate after updating the first child or the previous tail.

The second attachment uses the table returned by the first one. It
attaches the return node to the block and checks that chain on the
updated links. The proof covers arbitrary answers of the callees'
declared shapes whenever these checks succeed. A separate witness builds
a block, a Boolean value and a return node. The
[tests](../tests/operation_entries.py) also change just the intermediate
links to distinguish the two versions of the table.

### Building a conditional rejection and a variant arm

[`operation_reject_if`](../examples/known/operation_reject_if.json)
builds an if node, a rejection block and the return of a Boolean literal.
The two child stores on the if node and the two links inside its block
all precede the final check on the supplied body. Each check uses the
node table returned by the preceding call, with the intervening field
writes applied. A bad link first introduced in that table still matters.

[`operation_variant_arm`](../examples/known/operation_variant_arm.json)
constructs the arm and its pattern, then attaches the identifier. A
nonnegative binding name adds a binding and checks that its index fits
the left field. Only a reference binding reads and updates its flags.
Both branches check the final write to the arm's right field.

To witness these conditions, the generator supplies explicit answer
maps for the helpers. The kernel checks each local binding and then
their composition against the original entry. This avoids evaluating
all the earlier table updates anew at every step. The general proofs
still take arbitrary answer maps.

### Rewinding parser nodes

[`parse_rewind`](../examples/loops/parse_rewind.json) takes a nonnegative
signed count. The number of nodes must also fit in a nonnegative signed
64-bit word. Every index visited lies between the count and the last
node. Incrementing that index can reach the table length without overflowing.

The loop leaves the table length and the prefix before the count intact.
It overwrites each remaining row with an empty node, clearing the integer
and flags, setting the kind to `N_EMPTY` and resetting the eleven 32-bit
references to `-1`. A count at or beyond the end leaves every row intact.

### Advancing a token cursor

[`parse_refresh`](../examples/loops/parse_refresh.json) reads the current
token only before the exclusive end. While the kind is invalid (255)
and the next position is still before the end, the loop checks that
the next token exists. It advances the position first and reads the
kind at that new position. A valid token stops the loop even if the
advertised end is beyond the table.

[`parse_next`](../examples/loops/parse_next.json) checks that the signed
increment fits. It returns the old position, clears the half-angle
flag and refreshes from the next position if it is before the end.
At the end it refreshes from the **old** position.
[`parse_accept`](../examples/loops/parse_accept.json) needs these checks
only for a match. With a half-angle pending it compares the requested
kind with 40, the kind of `>`. A mismatch leaves every field unchanged,
even at the largest signed position.

The optimizer can inline these helpers. The source proofs still check
their calls. `parse_next` proves the entry condition for `parse_refresh`
on the cursor it actually passes. `parse_accept` checks both that nested
call and the call to `parse_next` on a match. The
[cursor tests](../tests/parse_entries.py) check the guard, the result
and the entire projected cursor.

### Reading a source path

[`cc_split_source_path`](../examples/known/cc_split_source_path.json)
returns the empty string for a negative or past-end token or a past-end
source ID. These branches need no valid path. On the other branch the
token and its source must be in bounds. The signed i64 addition of
`path_start` and `path_len` must succeed, and the interval must lie
inside the program text. An empty path can start at the end of the text.

The compiled result carries an offset and a length. The
[tests](../tests/source_path.py) check the offset, the length and the
backing text, including a zero-length slice of a nonempty buffer.

### Skipping the body of a declaration

[`lex_skip_body`](../examples/loops/skip-body) starts just after the
opening brace. Its [entry condition](../examples/loops/skip-body/conditions.json)
requires `start <= end <= p.text.len` as unsigned values, a nonnegative
signed end and room to add three. This covers lookahead, the steps past
a quote or escape, and the increases in brace and comment depth.

The [proof](../examples/loops/skip-body/PROOF.bend) carries the cursor
and depth bounds through the outer loop and each inner scan. Every
continuing step advances the cursor. A short string, a trailing escape,
an unclosed comment or a missing closing brace can return `-1` under
the same condition as a successful scan. The [runtime tests](../tests/skip_body.mjs)
vary the end independently of the size of the backing text so a byte just
outside the interval cannot complete a comment or a quotation.

### Finding a token's column

[`token_column`](../examples/loops/token_column.json) first needs the token
and source rows and a signed sum for the end of the source. When the token
ends beyond that boundary, a binary search checks the midpoint arithmetic
and the rows it visits. A matching row supplies a signed column directly,
even if the token's position is outside the text. The proof follows the
comparisons on the given rows and needs no sortedness assumption.

On a miss, or when the token ends within the source, the search starts at
the token's first byte. For an EOF token it starts at the end instead.
The backward scan stops at the source start or a newline. Each preceding
byte read must be in bounds, including the newline that stops the scan.
The final difference plus one must fit a signed 64-bit word. The
[tests](../tests/token_column.py) cover both paths and check the optimized
body against a [separate lookup](../tests/token_column.mjs).

### Locating a library token

[`location_token`](../examples/loops/location_token.json) returns the literal
`-1` for a missing node. An empty inline table or a node before its first
row uses the node's signed token directly. The proof enforces the
[`library_token` condition](../examples/loops/library_token.json) at the
inlined call. Only an in-range token that reaches the library check
needs a valid source index.

For a library node the condition follows the binary search, bounded by
the number of inline rows plus a final test. It checks the signed sum,
division, midpoint index and increment. It saves the midpoint before
updating either endpoint so both decisions use the old interval. On
exit, a positive lower bound requires a valid row at `low - 1`. Its
exclusive end decides whether the result is that row's call site or
the original token. The [lookup tests](../tests/location_lookup.py)
cover duplicate starts, gaps, unsorted rows and changes to both
branches of the optimized search.

### Finding the nearest recursive frame

[`life_nearest_recursive`](../examples/lifetimes/nearest/conditions.json)
returns zero for a nonpositive start. A positive start first checks the
recursive flag and then the cached epoch. Either hit leaves the table
unchanged. A miss takes the same guarded walk as the slow helper.
The [call proof](../src/NearestCalls.bend) transports the original
condition to the helper's argument slots. The [shared proof](../src/Nearest.bend)
checks each search and fill round with either a row or a borrowed index.

[`life_nearest_recursive_slow`](../examples/loops/life_nearest_recursive_slow.json)
starts at the supplied frame. Each positive index it reaches must name a
row. The walk stops at a recursive call, at a cached answer for the current
epoch, or at a nonpositive parent. The recursive flag takes priority over
the cache. A stop needs no valid parent link. A cycle without a stop runs
out of rounds and fails the guard.

The [proof](../examples/lifetimes/nearest-recursive/PROOF.bend) carries
the path found by the search into the second walk. Both cache writes
preserve every remaining parent link, so the fill reaches the same
stopping frame and leaves that frame untouched. The
[preservation theorem](../examples/lifetimes/nearest-recursive/LAWS.bend)
keeps the epoch, row count and every column except `chain_epoch` and
`chain_recursive`. The [tests](../tests/nearest_frames.py) compare the
answer and all returned rows.

### Decoding a set of lifetime alternatives

[`life_isl_can_decode_set`](../examples/loops/life_isl_can_decode_set.json)
treats set zero as empty. A negative or missing set index returns false.
For a stored set, the first row and count select alternatives in a second
module table. Each visited row needs a valid index. The row checks its
root, then its source, then the type and component maps. A failed check
returns false without reading the remaining fields.

The [tests](../tests/decode_sets.py) include a negative count, roots in
the globals table, a failure before a missing map entry and a count that
extends past the end of the alternatives. The entry guard can exclude
a later bad row even if an earlier row already returns false.

### Following an assignment to its destination

[`life_cycle_destination`](../examples/loops/life_cycle_destination.json)
can return before reading any root. A negative node, a statement other
than an assignment, a negative path or an array type ends the search.
On the remaining paths it needs a root. Only an exact root with a
negative source needs a class row. The frame read also depends on the
parent and on the sign of the frame index.

When the destination reads a slot, the guard follows member, index,
slice and unary expressions from the assignment's left operand.
It checks the symbol and type rows only when a name resolves to a
nonnegative symbol. Only a reference reads the element type. A second
test at that same call site supplies the exact acyclicity condition
of [`check_place_root`](../examples/tables/place/conditions.json).
The [tests](../tests/cycle_destination.py) include cycles, missing rows
and a name whose outgoing link would loop if followed.

### Finding the first equal class key

[`life_class_frame`](../examples/loops/life_class_frame.json) returns
−1 for an empty bucket table. Otherwise it selects a bucket with
`hash & (class_heads.len - 1)` and follows its frame links. Each
nonnegative index reached must name a frame. A different hash or key
length skips the key comparison.

When both match, the guard compares the stored key with the scratch
key one cell at a time. Only an equal prefix requires another cell.
For a nonpositive length the comparison reads no cells. A match ends
the walk immediately, even when its successor is invalid or cyclic.
A chain that cycles without matching exhausts the frame bound and fails
the guard. The [tests](../tests/class_frames.py) cover both cases.

### Rebuilding lifetime read buckets

[`life_reads_rehash`](../examples/lifetimes/reads-rehash/conditions.json)
requires fewer than `2^31` reads. This keeps the scan indices within
signed 32-bit links. The original heads and links may be stale.
The sizing loop starts at 1,024 and doubles while twice its value
fits in the number of reads. The [proof](../src/ReadCapacity.bend)
keeps the result positive and within a u32.

Every call to [`life_read_bucket`](../examples/buckets/read_index/conditions.json)
has a positive count. The [trace](../src/ReadBuckets.bend) records
the bucket for each row, the old head stored in its link and the new
head. Reads sharing a bucket are linked newest first.
The [theorem](../examples/lifetimes/reads-rehash/LAWS.bend) determines
both resulting tables, including the empty heads.

### Rebuilding lifetime list slots

For [`life_list_rehash`](../examples/lifetimes/list-rehash/conditions.json),
let `N` be the original number of slots and `c` the saved list count.
The guard requires `N < 2^32`, `c ≤ N` and `c + 1 < 2^30`. The
[sizing loop](../src/ListCapacity.bend) doubles from 1,024 until the
size exceeds `2 * (c + 1)`. The guard also bounds the number of rows
with a nonnegative `set` by `max(1024, 2 * (c + 1))`. This is a
sufficient bound and can exclude some tables that would fit after
rounding the size up to a power of two.

The count need not match the number of live rows. For example, 1,025
old slots with a zero count fit if at least one slot is vacant. The
[copy proof](../src/ListCopy.bend) counts visits and writes separately.
Each write increases the number of occupied slots in any
[circular interval](../src/ListWindow.bend) of at most one revolution
by at most one. After `j` writes, the next live row finds room in its
first `j + 1` probes. This also fits the original scan's loop budget.
The [result](../examples/lifetimes/list-rehash/LAWS.bend) gives the
entire table and preserves the saved count.

### Rebuilding lifetime span and typed slots

[`life_span_rehash`](../examples/lifetimes/span-rehash/conditions.json)
and [`life_typed_rehash`](../examples/lifetimes/typed-rehash/conditions.json)
use the same count and length bounds as the list rebuild. They start
with 256 and 128 slots respectively. The marker is `start` for span
rows and `root` for typed rows. The number of rows with a nonnegative
marker must be at most the larger of that initial size and twice the
incremented count. The old count need not match that number.

The [probe](../src/ListProbe.bend) sign-extends each of the first two
i32 fields, mixes their products with the two hash constants, then masks
the result. The [call proof](../src/ListCalls.bend) derives the signed
range of every hash mask from the final table size and follows its
binding through the whole scan. All three fields of an unused row are
all ones. The result specifies each row in scan and linear probe order,
including colliding keys and the saved count.

### Reserving lifetime summary slots

For [`life_summary_reserve`](../examples/lifetimes/summary-reserve/conditions.json),
the original slot count `N` fits u32, the saved count `c` is at most `N`
and `c + 1 < 2^30`. The [result](../examples/lifetimes/summary-reserve/LAWS.bend)
distinguishes the two outcomes. If `N > 2 * (c + 1)`, the entire record
is unchanged. At equality or below, the new array starts at 2,048 slots
and doubles until it exceeds the threshold.

The rebuild copies all rows with a nonnegative `index`, preserving their
keys, indices and frames. Each probe starts at the masked key and wraps
to the beginning on a collision at the end. Every empty row has three
all-ones fields. The saved count stays unchanged. There is no separate
occupancy condition because the rebuild branch has room for every row
of the original table.

### Comparing two node paths

[`life_same_path`](../examples/loops/life_same_path.json) follows unary
wrappers on the left before reading the right node. When it sees a
matching pair of plain members it advances both sides. The guard saves
the old left cursor because the right update depends on which step the
left side took. A matching pair of names with a nonnegative symbol
needs a symbol row. The [life_is_ref condition](../examples/tables/refs/life_is_ref.json)
requires a type row only for a nonnegative type ID.

The source and guard allow one round per node plus the final test.
With a name and two unary wrappers, both cursors starting at the outer
wrapper need four advances and then a fifth round to compare names.
This acyclic case exhausts the limit with three rows. Adding an unused
fourth row admits it. The [examples](../tests/paired_paths.py) check
both cases, short-circuit stops, bad links and cycles. The
[Wasm comparisons](../tests/loop_functions.mjs) also check that the
optimized function returns true on both lengths.

### Comparing root sets

[`life_root_relation`](../examples/known/life_root_relation.json) starts
from the first alternative of set `a` and follows `next` while the link
is nonnegative. Every visited alternative must exist. At each visit the
walk checks the [entry condition](../examples/tables/interval/conditions.json)
of `life_find` for set `b`. A nonnegative answer increments the shared
count and requires the increment to fit. A cycle exhausts the walk.

An empty walk still compares the shared count with `a.count`. Only a
match there reads `b.count`, so a missing second set need not cause a
fault. The [examples](../tests/root_relations.py) check all three results
and show how enforcing the call condition rules out invalid intervals
even when an answer is supplied. This is a proof about a caller with a
table of answers. A missing numeric answer defaults to zero. The
[Wasm comparisons](../tests/loop_functions.mjs) use the actual callee and
also reach the binary search in `life_find` with eight sorted alternatives
spanning the signed 32-bit range.

### Recording a summary and a depth

[`life_summary_insert`](../examples/loops/life_summary_insert.json)
uses two masks. The main table uses its length minus one. The guard
follows the same masked probes until the signed index of a slot is
negative. With three slots the mask is 2. A search starting at slot
zero can repeat that slot forever even if slot one is empty. The
second mask selects a row in a separate table. Both writes use the
same signed 32-bit index and frame. The count must have room for one
more entry.

[`life_depth_note`](../examples/loops/life_depth_note.json) ignores a
nonpositive depth. For a positive one, the length must fit an unsigned
32-bit word and the starting index must lie between zero and the
length, inclusive. Starting at the length appends immediately. Finding
an equal depth leaves the table unchanged. Otherwise the
[insertion proof](../examples/lifetimes/depth-note/PROOF.bend) shows
that copying from right to left preserves every unread source row
and puts the supplied depth into the vacated slot.
The [lifetime tests](../tests/lifetime_entries.py) compare the complete
tables in each case.

### Restoring saved flags

[`ws_restore_pre_cg_flags`](../examples/loops/ws_restore_pre_cg_flags.json)
and [`ws_apply_post_cg_flags`](../examples/loops/ws_apply_post_cg_flags.json)
walk the saved symbol IDs and then the saved node IDs. For either list,
an ID at least as large as the destination table is skipped. A skipped
ID still occupies a position in the list. For example, with two symbols
and IDs `[2, 1]`, the write to symbol 1 reads the second saved flag.

Each guard checks that the destination ID and the position in the
selected snapshot are in bounds whenever a write occurs. A negative
ID passes the source's signed comparison with the table length but
cannot index the table. The unsigned bound excludes it. The
[tests](../tests/watch_flags.py) cover repeated IDs, skipped trailing
entries and overwrites in both columns.

### Saving a local and reading it again

[`ws_pack`](../examples/step_writers/ws_pack.json) saves the count in
a new local when it packs a wide slice. The local number is
`f.params + len(f.locals)` before the push. First the sum must fit in
a signed 64-bit word. Only then can the next test ask whether the
result fits the signed 32-bit operand of the event. The save emits at
most eleven bytes. Two more bytes precede the read, so
`len(f.code) + 13 < 2^31` covers both event positions. The contract
uses the same bounds for narrow slices, which need no local.

[`cg_mark_regions`](../examples/step_writers/cg_mark_regions.json)
always saves one mark. With a dynamic heap it saves another after the
first push. The proof uses the length of the extended table to justify
the second slot, `f.params + (len(f.locals) + 1)`. The contract bounds
the old length below `2^31`, checks each addition and requires both slot
numbers to fit signed 32 bits. Two two-byte global reads and the first
save can precede the last event, so the bound is
`len(f.code) + 15 < 2^31`. These conditions suffice even when an event
is skipped or the second mark is unused.

### Updating a variable's flow facts

[`check_flow_set`](../examples/known/check_flow_set.json) first needs a
variable at the given index. Only a change from a negative narrowing to a
nonnegative one calls [`check_narrowed_add`](../examples/ready/check-narrowed-add.json).
On that path the count must not exceed the length of the narrowed list
and adding one must fit a signed i64. Equality appends an index. A
smaller count reuses the next free slot.

[`check_set_narrowed`](../examples/known/check_set_narrowed.json) keeps
the assignment flags and checks the same transition.
[`check_set_assigned`](../examples/known/check_set_assigned.json) passes
the old narrowing unchanged, so it only requires the variable index.

[`check_flow_set_full`](../examples/known/check_flow_set_full.json)
also writes the linear state, empty mask, claim and location. Changing
any one of them can append an undo row even when both flags and the
narrowing stay the same. The same negative-to-nonnegative transition
controls access to the narrowed list.

[`lin_set`](../examples/known/lin_set.json) reads the old flags and
narrowing at the variable index and passes them through unchanged. It
can therefore accept a count beyond the end of the narrowed list. Its
call condition is the full setter's condition on the actual arguments.

The [tests](../tests/flow_entries.py) check the entire result, including
the undo record for a changed variable born before the mark. The two
Boolean fields are written as zero or one. The signed byte for the old
linear state is copied unchanged. A condition cannot use that byte in a
`cell` expression.

### Updating a cell's reference count

The [entry condition for `life_set_refs`](../examples/lifetimes/set-refs.json)
requires `refs` to fit a signed i32 and `cell` to index the cells table.
An unchanged count needs no key or frame, even when every counter is
already at its signed limit.

A change requires a nonnegative cell index that fits an i32, a key at
that index and room to increment the cell clock. The read-activity
lookup has its own bounds test. A global key also needs room for both
epoch increments. Only a parameter needs a valid frame whose version
can be incremented. The call proof establishes the
[dirty-list helper's condition](../examples/lifetimes/dirty-cell/conditions.json)
after the count has changed. Its comparison with the live count uses the
new value. The [closed examples](../tests/step_entries.py) check all
eleven fields on success and each of the four possible counter overflows.

### Walking the variables of a checker

[`lin_clear_empties`](../examples/loops/lin_clear_empties.json) returns
immediately when no linear value has been used. Otherwise it clears
nonzero masks for linear variables and borrows.
[`lin_release_scope_claims`](../examples/loops/lin_release_scope_claims.json)
consumes a claimed linear variable only if its claim matches this
scope. Both loops take the end index from the initial table. The proof
follows the setters through their actual writes. Each iteration
preserves the number of variables, even when it also appends an undo
row. The loop bound must fit a nonnegative signed word.

[`check_logical_apply`](../examples/loops/check_logical_apply.json)
visits a separate table of pending kills with the same bound on its
length. A kill for another node or an absent symbol needs no variable.
A nonnegative result of a lookup for this node must index a variable.
The setter clears its narrowing, so it cannot add that variable to the
list of newly narrowed variables. Repeating the same kill leaves the
second update with nothing to log.

The [tests](../tests/flow_scans.py) check every projected field after
the scan, including the order of the undo rows and the original signed
bytes. They also check an out-of-range lookup on a path that skips it
and on one that reaches it.

### Appending a row

[`check_note_literal_use`](../examples/step_writers/check_note_literal_use.json)
scans the table for an exact pair of symbol and type. Each checked i64
increment happens strictly below the length, so the length must be
nonnegative as a signed i64. A match can stop the scan at any row.
Only a miss needs space for one more row. No bound on either stored
word is needed.

[`cg_ws_push_ext_line`](../examples/step_writers/cg_ws_push_ext_line.json)
scans the module variable `cg_ws_ext_lines`. A matching token returns
immediately, even if its line or source ID differs. A miss appends all
three i32 fields in order. The only source precondition is that the
length is nonnegative as a signed i64. Each checked increment starts
strictly below that length, so even the last increment fits. The u32
length of a valid Wasm table satisfies this condition. Tokens need not
be unique. The Wasm call also needs
[space for a row and scratch](trust.md#reading-and-writing-module-variables).

[`life_fp_map_clear`](../examples/step_writers/life_fp_map_clear.json)
uses only the first `touched_len` entries of `touched`. Each must exist
and name a slot in `keys`. The comparison widens the signed i32 index
before comparing it as an unsigned word to the length, so a negative
index fails for every Wasm32 array. Two entries may name the same slot.
A nonpositive count clears the counters without indexing either table.
There is no condition on the unused suffix or the old count of live keys.

[`cg_abort_helper`](../examples/step_writers/cg_abort_helper.json) looks
up an address and length. A match returns `abort_base + i`. Otherwise it
appends the pair and returns `abort_base` plus the old length. The
base must be nonnegative, as checked by `cg_abort`. The table
length must fit a signed i64 and the mathematical sum of the base and
length must be at most 2⁶³ − 1. This covers any earlier match too, since
[`Countdown.offset`](../src/Countdown.bend) uses the loop's strict index
bound. The sum in this condition never wraps.

[`check_binding_push`](../examples/step_writers/check_binding_push.json)
and [`check_interval_push`](../examples/step_writers/check_interval_push.json)
increment `list.count` and append to the corresponding work table. The
count must have room for one more in a signed i64. A negative `list.last`
starts a list. Otherwise it must name a row **before** the push. The
[`retained` lemma](../src/RowEdit.bend) proves that the old index still
works when the checker links its row to the new one. An index equal to
the old length could write a self-link, so the condition excludes it.

[`check_push_function`](../examples/step_writers/check_push_function.json)
writes a seven-column row at `c.checking_count`. At the end it appends,
otherwise it replaces the row at that position. The unsigned count must
be at most the table length, and its increment must fit a signed i64.
The first condition guards the indexed store. The second guards the
increment on both paths. The stored node and all six fields of the flow
mark are unrestricted.

[`check_push_type_chain`](../examples/step_writers/check_push_type_chain.json)
uses the new length minus one as the index. Its condition bounds the
mathematical sum `1 + len(c.integer_work)` by the largest signed i64.
[`Appended.last`](../src/Appended.bend) proves that the subtraction
cannot overflow. The previous chain head is copied without following it.

[`opt_watch_dependency`](../examples/step_writers/opt_watch_dependency.json)
first indexes `cache.watch_heads` by `node`. The head at that position
must be negative or name a row of `cache.watches`. No other head needs
to be valid. This covers both an early return for a matching summary
and installing a new watch.

## Writing a condition

Use a nonempty JSON list. Each rule must identify one declaration
within the selected function and its captured callees. Specify the
optional comma-separated `params` to distinguish overloads. A missing
or ambiguous match, duplicate rule or ill-typed expression stops the check.
Use source parameter names as strings. Each expression is a literal,
a parameter or a JSON array with the operation first.

| Form | Meaning |
| --- | --- |
| `true`, `false`, `0` through `8191` | Boolean or small natural literal |
| `68719476736` and other powers of two up to `2^62` | A single bit, for example the mask for `F_DIVERGES`. Write the integer in decimal. |
| `-1` and other `-2^k` for `0 ≤ k ≤ 63` | Signed i64 boundary literals. Write the integer in decimal. |
| `4294967295` and other `2^k - 1` up to `k = 63` | Exact width limits. Write the integer in decimal. The model represents large limits symbolically. |
| `["!", a]`, `["&&", a, b]`, `["||", a, b]` | Boolean operations with short-circuit evaluation |
| `["if", test, yes, no]` | Evaluate the selected arm. Both arms must be Boolean or both must be words. |
| `["fits-i32", x]` | An i64 is unchanged by truncation to 32 bits followed by sign extension |
| `["widen", x]` | Sign-extend an i16 to i32 or an i32 to i64 |
| `["after", [writer, buffer, ...], test]` | Evaluate `test` with the byte field set to the returned buffer. The answer key includes the entire old buffer. A buffer writer takes no result name |
| `["after-row-push", table, [[column, value], ...], test]` | Append one row to an observed record field and check `test` on the updated record. The table must be a dynamic field that the captured function appends to on its written record. Name every column in declaration order. Values for `i32` columns are checked conversions from `i64` or nonnegative integer literals that fit. Values for `u8` columns are unsigned and must fit eight bits. No other column types are supported |
| `["after-push", buffer, byte, ..., test]` | Append one or more unsigned bytes to the named byte field, then check `test` on the updated record. Each computed byte must fit eight bits. The other fields keep their values |
| `["ordered", x]` | An f64 is not a NaN. Finite values and infinities are ordered |
| `["+", a, b]` | Addition of natural magnitudes without truncation |
| `["add-safe", x, y]`, `["sub-safe", x, y]`, `["mul-safe", x, y]` | Whether the mathematical signed result is representable in i64 |
| `["signed", x]` | An unsigned argument, cell or byte read as a signed i64. A `u8`, `u16` or `u32` keeps its value. Use it for the unsigned operand of an i64 sum, as in `["add-safe", a, ["signed", b]]` |
| `["unsigned", x]` | An i64 with its bits read as an unsigned word, as in `x as! u64` |
| `["u64.cast", x]`, `["i64.cast", x]` | The checked casts `x as u64` of an i64 and `x as i64` of an unsigned word. A number outside the new type is a fault, and then the condition is not met |
| `["u64.add", x, y]` | The low 64 bits of an unsigned sum |
| `["u64.mul", x, n]` | The low 64 bits of the product of an unsigned word and a constant from 1 to 2^64 − 1, as a hash multiplies. `signed` also accepts this product, such a sum, a cast and the shifts of an unsigned word |
| `["i32", n]` | A negative i32 constant, from −2^31 to −1. It is allowed only on the right of `==`, `!=` or a signed comparison whose left operand is an i32 |
| `["i32.shr", x, count]` | Arithmetic right shift of an i32 with a literal count from 0 through 31 |
| `["i32.not", x]`, `["i32.and", x, y]` | Bitwise complement or intersection of signed 32-bit values |
| `["i32.add", x, y]`, `["i32.sub", x, y]`, `["i32.mul", x, y]` | Signed i32 sum, difference or product, checked for overflow under the exact policy. One operand may be a nonnegative literal |
| `["defined", x]` | A checked i32 or i64 expression has a value, so nothing in it overflows. For example, `["defined", ["i32.sub", 0, "a"]]` excludes the i32 that cannot be negated |
| `["div-safe", x, y]` | Whether y is nonzero and the operands avoid −2^63 divided by −1 |
| `["i64.div", x, y]` | Signed quotient truncated toward zero, checked under both arithmetic policies |
| `["i64.rem", x, y]` | Nonnegative remainder less than the magnitude of the nonzero divisor |
| `["u64.div", x, y]`, `["u64.rem", x, y]` | Unsigned quotient or remainder for nonzero y |
| `["i64.add", x, y]`, `["i64.sub", x, y]`, `["i64.mul", x, y]` | Signed sum, difference or product, checked for overflow under the exact policy |
| `["u64.shl", x, n]`, `["u64.shr", x, n]` | Logical shift of an unsigned word by a constant or signed i64 expression in 0 through 63. A left operand of −1 denotes all ones for `u64.shl` |
| `["u64.ctz", x]` | Index of the first set bit from the low end, or 64 for zero. See the [bitmap examples](wasm.md#masked-shifts-and-trailing-zeros) |
| `["i64.shl", x, n]` | Left shift of an i64 by a constant from 0 to 63, retaining the low 64 bits |
| `["i64.shr", x, n]` | Arithmetic right shift of an i64 by a constant from 0 to 63 |
| `["i64.or", x, y]` | Bitwise OR with an i64 result |
| `["i64.xor", x, y]` | Bitwise exclusive OR with an i64 result |
| `["i64.and", x, y]` | Bitwise AND with an i64 result, usable in signed arithmetic |
| `["mask", width, a, b]` | Bitwise AND of the two words truncated to 8, 16, 32 or 64 bits |
| `["<=", a, b]` and `<`, `>`, `>=`, `==`, `!=` | Compare natural magnitudes. Equality and inequality also accept two Booleans. |
| `["negative", x]`, `["positive", x]` | Strict signed comparison of an i32 or i64 with zero |
| `["with-key", key, cell, predicate]` | Read an observed i64 column indexed by the i64 parameter `key`, then [rebind that parameter](#guarded-field-scans) only inside the Boolean predicate |
| `["linear-table", slots, rows]` | The [slot array](../examples/tables/probe) has a power-of-two length below 2^63, contains a zero, and every entry is a nonnegative i32 no larger than the row count |
| `["probe", slots, rows, column, key, start, free, found]` | [A search of hash slots](#a-search-of-hash-slots) from i64 slot `start` that ends at a free slot or at the row with this key |
| `["bitmap", data, summary, after]` | [Consistent bitmap arrays and a valid signed cursor](#bitmap-scans) |
| `["visits", table, start, depth, last, routes]` | [Every row on the routes](#recursion-with-a-depth-limit) from a start row exists, down to the last depth. The depth is a parameter or `0` |
| `["visits", table, start, depth, last, routes, [other, more]]` | Each return to the first table costs one level. Each list in the second table must end within its row count |
| `["ends", table, start, routes]` | [Every path on the routes](#recursion-bounded-by-the-rows) from a start row finds its rows and comes to an end |
| `["ends", table, start, routes, [other, routes]]` | The same for [paths through two tables](#recursion-bounded-by-the-rows), such as types and their fields |
| `["earlier", table, column]` | Every signed link is negative or points to a strictly earlier row |
| `["below", table, column, limit]` | Every signed entry of the column is negative or smaller than the i64 limit. The limit counts as unsigned, so a negative one allows every entry. See the [hash index](../examples/tables/type-index) |
| `["short-cells", table, column]` | Every cell of the signed i32 column is a 32-bit pattern. Tables in memory always satisfy this |
| `["single-cells", table]` | Every row of an array of numbers is one cell. Tables in memory always satisfy this |
| `["negatives", table, column]` | Number of rows whose i32 cell is negative, usable as i64 in signed comparisons. See the [node extras](../examples/tables/node-extras) |
| `["rows-within", table, column, target]` | [Every signed link](#rows-in-a-second-table) is negative or names a row of the target table |
| `["valid-runs", table, first, count, target]` | Each row names an empty run or a [run of rows](#runs-of-rows) inside the target table |
| `["child-lists", table, first, next, [column, ...]]` | Every row has a finite list of children, and each other child is negative or a row |
| `["along", key, table, test, check, step]` | [Each step of a walk](#a-condition-on-every-step-of-a-walk) that starts at the key meets `check` while `test` holds |
| `["along", key, table, test, check, step, start]` | The same for a new key that [starts at an i64 expression](#a-condition-on-every-step-of-a-walk) |
| `["each", key, table, start, end, check]` | [Every index in a range](#a-condition-on-every-round-of-a-loop) from `start` up to `end` meets `check` |
| `["while", keys, table, starts, test, steps, check]` | [Every round of a loop](#a-condition-on-every-round-of-a-loop) with one or more changing values meets `check`. An eighth argument is a condition on the last values |
| `["acyclic", table, column, start, test]` | [The selected path](#paths-in-either-direction) stays in bounds and never repeats |
| `["follow", table, column, start, test]` | Signed i64 endpoint for a [row test](#paths-in-either-direction). A missing row or a continuing cycle faults. |
| `["ranked-layout", types, nodes, key, containers, links, padding]` | Bounded [recursive field and type paths](#ranked-layouts), independent of memo contents. |
| `["ranked-prefix", types, nodes, key, containers, links, padding, arrays]` | [Recursive member paths](#ranked-prefix-queries) with the layout and image ranks of each member. |
| `["ranked-storage", types, nodes, key, containers, links, padding, arrays, tuple, fixed]` | [Fixed-storage search](#ranked-fixed-storage) through array elements and fields, stopping at open arrays. |
| `["ranked-region", types, nodes, key, containers, links, padding, arrays, tuple, memo]` | [Recursive widths](#ranked-region-widths) with the layout and image ranks and an i32 cache bound. |
| `["ranked-storage", types, nodes, key, containers, links, padding, arrays, tuple, fixed]` | Bounded [paths through closed arrays, records and tuples](#relative-field-layout) with i32 keys. An open array ends its path. |
| `["ranked-tail", types, nodes, key, containers, links, padding, arrays, tuple, fixed, memo, tail]` | [Records that end in a growing array](#ranked-tail-records), with the storage and width ranks of the fields before it. |
| `["ranked-frame", types, nodes, key, containers, links, padding, arrays, tuple, fixed, memo, tail, frame]` | [Frames of nested types](#ranked-frames), with the ranks of the tail query and a bound on every signed sum. |
| `["signed<", x, y]` and `signed<=`, `signed>`, `signed>=` | Signed comparisons of two i32 or two i64 expressions. One operand may be a small literal. |
| `["field", "p", "name"]` | Observed scalar or table member of a record parameter |
| `["cell", table, index, "column"]` | Read an observed column (`value` for scalar elements) of a table field or a [slice parameter](trust.md#read-only-slices-of-records) at an i32 or i64 index. An i32 index is sign-extended. |
| `["view", xs, index]` | Select a byte slice in a table of type `u8[:][:]`. An i32 index is sign-extended. Check the index against `["len", xs]` first, as in [the socket option](../examples/lists/daemon-sock/conditions.json). |
| `["len", xs]` | Length of a byte slice, another slice parameter or a table, usable as i64 in signed comparisons |
| `["data", r]`, `["position", r]` | Slice and position of a cursor reference |

Ordinary comparisons use the natural magnitudes of integer bit patterns.
The supported integer arguments are `u8`, `u16`, `u32`, `u64`, `i16`, `i32` and `i64`.
Widen signed i16 inputs before using them in comparisons. For example, `-1` in an i64 argument has magnitude
2^64 − 1. The [parser cursor contract](../examples/parser/fatal/conditions.json)
uses a signed comparison to decide whether the code will load a token,
then compares the index magnitude with the slice length. For example,
`at = -1` and `end = 0` would trigger the load, so the contract excludes
this input. Check the resulting domain carefully. Proving it nonempty
does not establish that it includes all the inputs you intended.

## Proof obligations

- An entry condition becomes an explicit premise of `Safety.total` and
  `certified`. For a handwritten proof supply `Safety.satisfiable` in
  `PROOF.bend` with witnesses for
  every input and a proof that the condition holds. The witness is in
  the modeled domain. The calling convention and memory assumptions
  remain separate.
- A callee condition creates `Safety.calls`. The [instrumentation](../src/Contracts.bend)
  inserts a guard after argument binding and before the callee body.
  A failed guard produces a fault. The theorem requires the checked copy
  of the program to return the same result as the original under exact
  evaluation. Totality rules out two matching faults. The proof covers
  nested calls and follows the original short-circuit control flow.
  Supply this proof in `CALLS.bend` or `PROOF.bend` if reduction alone
  cannot establish it.
- A rule for a recursive callee can say `"checked": "entry"`. The guard then
  stands only where another function calls it, not at the calls inside its
  body. No receipt proves the condition at those inner calls. The callee's
  own receipt proves that its whole recursion succeeds from the condition,
  so use this only for a planned function. `--check-calls` and
  `--check-group` require that receipt. The [tail query](#ranked-tail-records) uses it for three of its
  callees. It can't be combined with `"returns"`.
- A scalar callee rule can also specify `"returns"` in the same expression
  language as a batch plan. For example, the caller of `relay` uses
  `{"function":"relay","requires":"enabled","returns":"enabled"}`.
  The rule refers to the callee's formal parameters. The substituted
  tree keeps argument evaluation and binding, checks the guard, then
  evaluates the return expression in place of the body.
  `Safety.summaries` proves that this tree gives the original result.
  The original `Safety.calls` proof still traverses nested bodies.
  With an automatic caller postcondition, Gooxedo proves the result on
  the substituted tree and transports it back using this agreement.
  A handwritten caller can supply `Safety.summaries` in its proof files.
- Use `--check-calls` on batch and replay for independent callee proofs.
  A standalone proof establishes substitution only in the caller's
  context. The module check also requires the same return expression
  in the callee's own verified plan entry. It checks declaration IDs
  across the shared IR, including overloads. See [gate](../examples/gate).
- A [cursor rule](../examples/advance/conditions.json) can give both
  the Boolean result and the final record. The expression
  `["cursor-result","ok","r","ok","size"]` returns the parameter `ok`
  and advances `r` by `size` only when `ok` holds. Its four operands
  are a Boolean result parameter, the borrowed cursor, the update
  condition, and the increment. An update outside the slice fails.
  The original view and all its bytes remain in the returned state.
  On the callee, `Safety.effect` proves the expression under the
  entry condition. On the caller, `Safety.summaries` checks the same
  expression with the caller's argument bindings. Both definitions
  and theorem statements are checked again during replay.
  This form covers one cursor and scalar arguments. Shared writable
  arrays, multiple cursors, and indirect targets remain outside it.
- The unmodified IR tree still determines translation, preservation
  and Wasm execution. Contracts add no runtime instructions. Calls from
  outside the selected program require their own checks. Gooxedo does
  not discover contracts from other invocations.

## Nested fields

`make helpers` verifies the six private binary decoders. Compare the
following two uses of the same [contract file](../examples/binary/helpers/u64be.json).

```sh
lib=../goose-to-wasm/build/bin/stdlib/binary.goose
rules=examples/binary/helpers/u64be.json
./gooxedo verify "$lib" u64be examples/binary/helpers --contracts "$rules" --wasm -O2
./gooxedo verify "$lib" read_u64be examples/binary/u64be --params 'const u8[:],i64' --contracts "$rules" --wasm -O2
```

In the first proof, the caller must supply eight bytes starting at
`at`. The two four-byte reads and their two-byte reads each have a
checked requirement. In the second proof, the public function checks
the range before it invokes the decoder. Its receipt has no entry
precondition. Both proofs use induction on the offset, with separate
cases for the list prefixes that affect the result.

## Conditional calls

The [small Boolean example](../examples/guard) shows why call checks
matter. Both `flag && identity(flag)` and `identity(flag)` return the
input. Only the first respects a requirement that `identity` receive
`true`. Run the example with

```sh
d=examples/guard
./gooxedo verify "$d/guard.goose" guarded --contracts "$d/contracts.json" --returns '"flag"' --wasm
```

Use `--check-calls` on batch and replay to check the whole module.
For example, the [reader plans](../examples/cursors.json) supply the
bounds required by each integer helper and the [effect of advance](../examples/advance/conditions.json).
The [caller proofs](../examples/binary/cursor/CALLS.bend) check those
requirements under the guards on the path to each call. The module
checker matches each supplied summary with a member proof after
identifying the exact overload. It reports entry requirements for
direct calls from outside the checked code.

Use [`--check-group`](../GUIDE.md#check-a-compiler-edit) on batch and
replay to check a subset of a large module. Every captured descendant
needs a member proof in that selection, with the same checks on
preconditions, return summaries and cursor effects. Calls into the
selection from elsewhere remain obligations of their callers. Repeat
the flag on replay to check the connections between member receipts.

Summary substitution checks the result after binding the actual arguments.
The original callee bodies remain in the capture and are checked too.
This covers direct calls with known targets. Dispatch and unresolved
targets are rejected. The pinned compiler specializes function arguments
at compile time.

## Receipt review

A receipt with contracts includes the matched entry and callee conditions.
Explicit contracts have been supported since format 5.
The verifier copies the exact JSON, the translated expressions and
any additional proof module into the proof directory. Both replay modes
check the expressions in the exported BendTT definitions and the full
signatures of the added obligations. Full replay also reads the original
contract file and reproduces the compilation.
