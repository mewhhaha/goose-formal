# What a Wasm proof covers

Run `make wasm` to verify the standard library's `binary.range_ok` in a
direct Wasm32 library at `-O2`. For an exported three-argument function
you can run the following command.

```sh
./gooxedo verify examples/select/select.goose select examples/select --wasm -O0
```

The optional `-O` takes 0, 1 or 2 and defaults to 2. A new compilation
requires a new proof. If the function uses an unsupported instruction
or the proof cannot close, the command fails without a receipt.

## Selfhost startup and exit

```sh
src=../goose-to-wasm/selfhost
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-entry -O2
# Set receipt to the printed entry.json path.
./gooxedo replay "$receipt"
../goose-to-wasm/build/bin/goosew --library -O2 "$src/main.goose" -o build/entry.wasm
node tests/entry.mjs "$receipt" build/entry.wasm
python3 tests/entry.py "$receipt" build/entry.wasm
```

[The startup checker](../trusted/startup.py) requires a validated
module with no implicit start function. It applies the active data
segments in order and reads the initial mutable globals. It decodes
the exported `_start` through the call to `main`, also checking the
frame restoration instructions that follow. It checks all 2,047
earlier call sites including untaken branches. The four abort helpers
must use the expected diagnostics and host import. The two address
helpers have pinned bodies and signatures. Their shortcuts assume
the alias list stays empty, checked via global 11.

On the pinned compiler at both `-O0` and `-O2`, the initializer has
49,165 instructions. The successful path grows memory from 16 to
77 pages, performs 18 copies and 263 fills, and reserves a 648-byte
frame with the default 256-page maximum. The
[self-build profile](platform.md#wasm-self-build) reaches 4,521 pages
at driver entry. The checker uses a zero-initialized memory mapping and
exposes additional pages only after a successful grow.

Node instantiates each build with test driver bodies, leaving
startup and main unchanged. It compares all 12 globals and the SHA-256
of the full memory image before startup and at driver entry. The two
builds have different static data layouts.

[The entry projection](../trusted/entry.py) checks the source tokens,
call bindings and ABI of `exit(driver_main())`. [Bend](../src/Entry.bend)
checks the exact wrapper bytes against a template and proves separately
that reducing a returned word modulo a power of two preserves its low
bits. Use width 32 at the host exit call. A trap or divergence in the
driver prevents that call. A returning exit host reaches `unreachable`.

The concrete initializer, template interpretation, source projection,
validation and host behavior are trusted. Successful memory growth is
assumed. This result excludes the behavior of `driver_main` and the
correctness of the initialized contents relative to Goose declarations.
It adds no complete body to the compiler plan.

## From bytes to behavior

The output directory includes `Module.wasm`, the complete library from
`goosew`. The `wasm` field of the receipt gives the function index, public
names (if any), signature, local groups and the file offsets of the
instruction bytes. The end offset is exclusive. A private function such as
`range_ok` has no public name in the Wasm export table.

For new builds and module replay, [the section reader](../trusted/layout.py)
counts function imports. Gooxedo assigns the following slots in checked
node order to reachable, checked functions, excluding externs and generic
templates. Each function symbol must point back to its declaration.
The compiler's statistics are checked for missing or duplicate entries
and for name, file and line disagreements. They no longer determine
the indices of the selected function or its callees. This still assumes
the compiler's collection order and IR flags. A standalone member
receipt lacks the entire checked IR and cannot reconstruct this order.

[Target generation](../trusted/wasm.py) reads the module and writes
`Target.bend`. The generated file contains the following obligations.

1. `encoding` proves that the [Bend encoder](../src/Encode.bend) applied to
   the quoted code produces exactly the original instruction bytes,
   including the terminating `end`. During verification and replay,
   [the receipt auditor](../trusted/kernel.py) reconstructs the literal
   byte list in the kernel statement directly from `Module.wasm`.
   Direct callees each get their own encoding theorem.
   For bodies over 2,048 bytes, the generator splits the proof to stay
   within BendTT's evaluation budget. It selects a block suffix near
   half the body's encoded length. One lemma proves the surrounding
   code's encoding for an arbitrary suffix. Another proves the chosen
   suffix's bytes, including the continuation after its block. Joining
   the lemmas yields the same whole-body theorem. The 2,487-byte
   [coroutine parser](../examples/row_push/state_field) uses this path.
2. `linkage` connects every direct call's index and arity to the exact
   body the interpreter executes. The auditor reconstructs this list from
   the receipt and checks each callee's bytes against the module.
3. `execution` proves that the [Wasm interpreter](../src/Wasm.bend)
   running this code equals the [Goose interpreter](../src/Goose.bend)
   running the independently captured function with wrapping arithmetic.
   The proof quantifies over input values and slice addresses. Both
   interpreters fix the modulus of `i64.sub` at 2^64. Their signatures
   still accept `m` so existing proof scripts can bind it. Earlier receipts
   that used `m` as the modulus require `m = 2^64` at the Wasm ABI.
4. `compiled` uses that equality and the [arithmetic refinement](../src/Refine.bend).
   If the model returns `Some{b}` or `S.Good{answer}`, the Wasm observation
   must agree. For example, the signed range law supplies this premise
   for every pair of signed arguments and every valid length.

The Wasm interpreter tracks locals, the operand stack, branches and the
incoming stack pointer. A result requires the expected stack shape and
global 1 restored to its incoming value. A fork
retains two alternatives through the rest of the block. The test selects
one at observation, so only faults on that path count. The interpreter
supports single-counter scans and bounded writer loops. It excludes
calls into the host.
Each supported mutable input has a separate memory profile. Unknown
addresses and accesses outside that profile produce a fault.

## Comparing single instructions with an engine

[A test](../tests/wasm_rules.py) runs the [Wasm interpreter](../src/Wasm.bend)
and Node on the same instruction. It covers 59 numeric instructions:
integer arithmetic, bitwise operations, shifts, comparisons, width
changes, and conversions between floats and their bits. The model's own
encoder supplies the bytes for the engine, so a wrong opcode is found too.

The interpreter has several forms for one value, such as a flag, a byte
or a power of two. The test states which number each form stands for and
gives every operand in all its forms, including the words around each
power of two that it samples. Of the 11 million cases the interpreter
answers 1,268,986 in 430 combinations of forms, all with the engine's
result. It refuses the rest, which can stop a proof but not make a wrong
one. It must refuse divisions that trap.

The comparison found one wrong rule. `i32.shl` by a constant of 32 or
more, applied to a wrapped i64, gave zero instead of reducing the count
modulo 32. Goose emits such a shift for a byte count, as in
`((a as! i32) << b) as i64`. The interpreter now refuses these counts.

The samples are finite, and the engine is assumed to follow the
standard. The compiled interpreter is rewritten to use unbounded
integers, with shortcuts for three functions that count down by one or
two. The test does not cover:

- `select`, and the rules that join a literal with the next instruction
- the symbolic forms for addresses, and any form of an operand that the
  test does not list

The next test covers memory, locals, control flow, calls and constants.

## Comparing whole functions with an engine

[Another test](../tests/wasm_functions.py) runs whole functions in the
interpreter and in Node. It takes all functions of the
[compiler plan](../examples/compiler.json), over 200 small functions of
the [examples](../examples), and the loops that once [deceived](../tests/private_loops.py)
the interpreter. Each is decoded as for a proof, with its own runner. The test

1. draws random inputs,
2. lays them out in linear memory, with random bytes around them,
3. runs the interpreter, whose answer says how memory must look afterwards,
4. runs the engine, and compares the results, the memory that holds the
   inputs, the constant data, the stack pointers and the writes to the
   host.

In half of the runs the inputs lie at or just below the address 2^31,
where an i32 becomes negative, so that many of them cross it. The inputs
of many writers promise room: a number of free bytes in a buffer or of
free rows in a table. In half of the runs there is exactly that much, and
an answer that needs more fails the test. Writers without such a promise
check the room themselves.

Proofs only need the interpreter to be right about code that the compiler
emits, but a wrong rule can hide there until some function reaches it. So
the test also changes the functions at random: it moves, copies and
deletes statements and expressions, and replaces instructions and their
operands. The interpreter may refuse a changed function. It must not give
an answer that differs from the engine's. A change that the interpreter
accepts is a start for further changes.

Changes of a long function seldom reach a wrong rule. Five wrong
shortcuts for loops and array updates that earlier reviews found all fail
this test on the small loops, but not on the compiler functions alone. A
new kind of runner or input should come with a small example.

One run takes about two minutes on four cores. After a change of
`src/Wasm.bend`, search longer and with other random numbers. The three
rounds are visits of each unchanged function, changes of each compiler
function and changes of each small one:

```sh
python3 tests/wasm_functions.py path/to/selfhost --rounds 6 100 2500 --seed 2
```

The test lists functions with a kind of input that it does not know yet
as `NOT COMPARED`. It fails when these are more than two in a hundred, and
for any unknown kind of answer.
Teach [its layout](../tests/wasm_functions.mjs) the new kind.

The compiled interpreter is rewritten as in the test above. For the long
compiler functions it also takes only the side of a fork whose condition
holds. The small functions and the loops keep all rules for forks.

The test is a random search, so passing it is no proof that a rule is
right. We planted wrong rules to see what it finds:

- The normal run found exchanged sides of a fork, a wrong number of
  results, missing room in a lent array, too many new rows in a table and
  a wrong value of a new row.
- Only a much longer search of the few functions that reach these rules
  found a skipped length update after a push and ignored offsets of stores
  to a row.
- Even such a search did not find `>` for `>=` between a number and a
  length, or a recursive call without its body. The normal run also misses
  a sign extension of a pointer above 2^31, an emission procedure that may
  use nine bytes more than promised, and an update by a called function
  that no longer refuses a record without tables. Some of these
  may only make the interpreter refuse more, which this test cannot see.

It does not cover:

- inputs that break the memory layout which the contracts require, such as
  overlapping records or an array without its control block
- the contents of the frames and of free room in arrays, which may hold
  anything after the call
- closed channels of the data stack, the other global variables of the
  runtime, and memory far from the inputs
- changed operands of the instructions that open a local array
- growth of memory, since enough pages exist from the start
- limits that a runner takes as an argument, such as the bytes of stack of an
  emission procedure
- the bit patterns of NaN results, and calls into the host other than writes

## Integer bounds

The signed i64 literal decoder recognizes small positive values,
positive and negative powers of two, and positive masks. The [encoder](../src/Encode.bend)
constructs the signed LEB128 bytes for the latter forms in groups of seven
bits, including the final sign bit. The byte theorem checks that encoding
against the instruction span. For the [lower limit](../examples/checker/min)
the numerical proof adds the magnitude to the decoded answer. The sum
is exactly 2^64 for a signed type. For the [upper limit](../examples/checker/max)
the successor is the corresponding power of two. Both queries fall
back to the signed 64-bit bounds outside the integer type IDs.

For the [static prefix](../examples/tables/prefix) the signed comparisons
with 65536 and 4294967295 select a two- or four-byte length field. The
[threshold proofs](../src/Signed.bend) show that for a nonnegative right
operand, `x < 2^k` and `x <= 2^k - 1` both hold exactly when the sign bit
of `x` is set or shifting out its low `k` bits leaves zero. The decoder
keeps the positive power and mask distinct. The proof follows the
bounds check on the first type access and all repeated loads, including
the branches where no length field is stored.

## Hash arithmetic

[`bytes_hash`](../examples/iterate/hash/LAWS.bend) computes FNV-1a
using the [32-bit parameters in RFC 9923](https://www.rfc-editor.org/rfc/rfc9923.html#section-5).
It starts with `0x811c9dc5`. For each byte it XORs the byte with the
current hash, multiplies by `0x01000193`, and takes the residue modulo
2^32. The result is zero-extended to i64.

The [arithmetic proof](../src/Hash.bend) checks the two constants
against their octets. It relates the interpreter's XOR to pairing
corresponding bits and proves that decoding the stored accumulator
after a multiplication gives the mathematical residue. The input
sequence can be split at any position. An induction over the first
piece proves the concatenation law for any seed, multiplier and width.

The [source translation](../examples/iterate/hash/PROOF.bend) checks
the strict initializer, assignment and return against the captured
loop. The [instruction proof](../examples/iterate/hash/BACKEND.bend)
tracks the remaining input and the accumulator in Wasm local 6.
Both use the same representation theorem and the same readable
slice and empty forwarding channel assumptions as [slice iteration](#slice-iteration).

Wasm uses signed LEB128 for `i32.const`. The top four bits of the
unsigned initial value encode as the last payload of a five-group
signed immediate, with the three unused bits set to the sign bit.
The [encoder](../src/Encode.bend) reconstructs those bits, including
the final byte `0x78` for the offset basis. A negative test changes
both the high group and the quoted byte. Encoding still succeeds
and the loop entry proof fails.

[`life_hash_step`](../examples/lifetimes/hash/LAWS.bend) XORs two
64-bit patterns, multiplies modulo 2^64 by `0x100000001b3`, then
XORs the product with itself shifted right by 29 bits. Its second
argument is a signed i64 whose wrapping cast preserves the bits.

[`life_hash_finish`](../examples/lifetimes/finish/LAWS.bend) first XORs
a word with its upper bits shifted down by 29, then multiplies by the
same prime, XORs with a 31-bit shift and discards the low bit. Its proof
checks the successive assignments against the current local and shows
that the result fits below 2^63. The width argument applies to a final
XOR on words of any positive width.
The theorem concerns this one update, including the final logical
shift. Neither proof makes a claim about collision resistance.

[`life_alt_hash_step`](../examples/lifetimes/alternative/LAWS.bend)
packs a lifetime alternative into three words. The first pairs the root
and origin, the second pairs the target and bound, and the third puts
the exact, slot-read and byte-view flags above the component. The proof
covers all eight flag combinations and any incoming accumulator.
[`life_atom_hash`](../examples/lifetimes/atom/LAWS.bend) starts with
the fixed seed, applies this update and finishes the result. Its law
also proves the final word lies below 2^63. Both backend proofs check
the packed loads and branches against the optimized code.

[Mix.from_seed](../src/Mix.bend) proves that a sequence of one or more
hash steps followed by a single right shift fits the signed range.
The [two-component hash](../examples/buckets/mix) starts with
`1469598103934665603`. Its first XOR reads that constant one bit at
a time. [Hash.seeded](../src/Hash.bend) proves this gives the same
word as XOR with the integer value of the bit list, for any width and
list length. Further components use the ordinary word operation.
The checker sees the two calls in the unoptimized body and their
inlined arithmetic in the optimized body.

`Hash.seeded` also covers a 64-bit constant on the right, as in the
marker that [`life_fpw_hash_type`](../examples/lifetimes/hash_type) absorbs
for an invalid type.

[TypeHash.sound](../src/TypeHash.bend) applies that same fold to the
kind, element, count, flags and declaration in [`type_hash`](../examples/buckets/type).
For arrays (kind 5) the last component is always the 64-bit pattern of
`-1`. The Wasm branch skips this substitution when the kind differs
from 5. [Bits.xor_boundary](../src/Bits.bend) justifies delaying expansion
of the negative constant until the left operand is available.

The [table lookup](../examples/buckets/type_of) requires the unsigned
index to be below the type count. Its source law also covers bad
indices, for which the lookup faults. The proof follows the address
calculation with stride 180 and the five 64-bit loads at offsets 0,
8, 16, 40 and 24, in that order. It executes the linked hash body.

## Hash buckets

[`node_extra_bucket`](../examples/buckets/extra) multiplies the id by
`0x9e3779b97f4a7c15` modulo 2^64, XORs the product with its upper half
and applies the full mask. The [effect](../examples/buckets/effect) and
[root](../examples/buckets/root) lookups shift by 31 and 29 bits
respectively. The latter uses `0x100000001b3` as its multiplier.
[Frame, span, walk and typed hashes](../examples/buckets/pair) combine
two products by XOR. The second multiplier is `0xc2b2ae3d27d4eb4f`.

Only the first function reinterprets the signed result with a wrapping
cast. For the other six, a clear high bit on the mask suffices for the
checked cast. [Bucket.limited](../src/Bucket.bend) proves by induction
that applying any such mask gives a value below the sign weight.
This does not require the mask to be a contiguous run of low ones.

The [pair](../examples/buckets/pair_index) and
[read](../examples/buckets/read_index) lookups construct a mask from
`count - 1`. The latter also XORs in a third product before the shift.
[BucketIndex.index](../src/BucketIndex.bend) proves that a positive
signed count suffices for the subtraction, the conversion and the
strict bound on the resulting index. Its induction proves that a bitwise
AND is at most the mask. For a count of 6, for instance, the mask is 5,
so only indices 0, 1, 4 and 5 are possible. The bound makes no assumption
about how evenly those indices are used.

The source parser checks the full unsigned integer against the signed
64-bit field used in checked IR. The upper half of the unsigned range
appears in Wasm as a negative i64 immediate. The [encoder](../src/Encode.bend)
fills the high group with sign bits and omits redundant groups of ones
only when the last retained group has its sign bit set. The proofs
compare the multiplier bit lists with eight independent bytes and
check the resulting instruction bytes against the original module.

## Unsigned rotations

The [32-bit right rotation](../examples/cache/rotr32) and
[64-bit left rotation](../examples/cache/rotl64) take word inputs and
need no additional source preconditions. For width `w`, the effective
counts are `n mod w` and `(w - (n mod w)) mod w`. At multiples of
`w` both are zero. The result combines two copies of the input with
bitwise OR, so the original word survives.

The captured Goose expressions use unsigned subtraction modulo 2^w.
[Arithmetic.subtract](../src/Arithmetic.bend) accounts for a borrow.
[Shift.opposite](../src/Shift.bend) proves that restricting the wrapped
difference to the low five or six bits produces the complementary count
for every representable argument. This general theorem is part of
`--prove-shifts`. The two body receipts check the shift, subtraction
and OR expressions directly against the instruction streams. The
interpreter delays a 64-bit left shift until its consumer distinguishes
a word operation from construction of a packed slice. A packed slice
still requires the exact count 32.

A 32-bit left shift of a known small word or of a comparison result gives
the shifted bits directly, with the count taken modulo 32. The optimizer
emits this when it selects a two-bit memo code and moves it into place,
as in [the prefix query](../examples/memo/prefix_frame).

[Runtime checks](../tests/wasm.mjs) rotate strings of binary digits
independently of the modeled operations. Each optimization level passed
2,412 right rotations and 8,908 left rotations, including every single
set bit, two complete count periods and the largest unsigned count.
Changing either subtraction constant by one and updating the encoded
bytes caused the corresponding execution proof to fail.

## Masked shifts and trailing zeros

```sh
./gooxedo batch examples/bitmap/math.goose examples/bitmap/plan.json --wasm -O2 --check-group
```

The [bitmap examples](../examples/bitmap/math.goose) use the signed
count `cell & 63` to shift an unsigned word. The exact source checks
that the count lies in 0 through 63 before executing the shift. Wasm
uses only the low six bits. [Trailing.bend](../src/Trailing.bend)
proves the range for every signed cell, including negative values.
It also proves that complementing zero gives all ones and shifting
those ones left leaves the high bits set. The optimized sequence
stores zero in the temporary before pushing the complement.

The `gs_ctz` link must have signature `(u64) -> i64`.
`Trailing.scan` equates its result to the index of the first true
bit in a least-significant-first list. An empty search consumes the
entire list, so `ctz(0)` returns 64. The single-word `first_from`
example returns −1 on an empty masked word. The compiler scans
continue to later words in this case.

The [compiler check](../tests/compiler.py) re-encodes all three
lifetime scan bodies, including their nine `i64.ctz` instructions
(`0x7a`). Calls in that encoding test are opaque. The [separate
execution proof](../examples/bitmap/scan/BACKEND.bend) follows the
linked address resolver in each optimized body.

## Lifetime bitmap scans

With the [pinned tools](../CONTINUE.MD#start-here), run `make bitmap-test`.
To repeat the full checks on a saved batch, use
`python3 tests/bitmap.py --module path/to/module.json`.

| Function | Data words | Nonempty-word summary |
| --- | --- | --- |
| `life_next_live` | `live_bits` | `live_words` |
| `life_next_holder` | `live_holder_bits` | `live_holder_words` |
| `life_next_local_holder` | `local_holder_bits` | `local_holder_words` |

The [specification](../src/BitmapSpec.bend) searches the data bits in
ascending order strictly after the cursor. It uses the summary length
as a recursion budget and derives eligible positions from the data.
Under the [entry condition](contracts.md#bitmap-scans), each selected
word is nonempty and in bounds. Its index fits u32, so the returned
cell is below 2³⁸. The [mask proof](../src/BitmapMask.bend) preserves
the entire eligible suffix. Each empty suffix advances the group by
one and consumes one visit. The [loop invariant](../src/BitmapSafety.bend)
keeps the group plus remaining visits at least the summary length,
so exhaustion of the table returns −1 before the visit budget can fail.

The [prefix](../src/BitmapPrefix.bend) and [loop](../src/BitmapWasm.bend)
converge on the same result as the [wrapping source](../src/BitmapModulo.bend)
even without the bitmap condition. The Wasm proof retains the checked
inline array headers, both payloads, bounds checks and the empty
forwarding list assumption (global 11 is zero). A shifted integer fed
to `i64.add` uses the low 64 bits of the shift before addition.

The [Node test](../tests/bitmap.mjs) exposes the private functions in
the compiled module. It compares each result with a sorted list of set
cells at two memory layouts, including transitions 63/64 and 4095/4096,
partial groups, skipped groups and the maximum valid cursor. Additional
checks redirect header reads, alter source and IR rows, and supply stale
summaries. For each [changed load index](../tests/bitmap_loads.py), Node
validates the changed module and BendTT checks the new encoding before
rejecting the original execution lemma.

## Signed addition and subtraction

[Goose §6.2](https://github.com/aardappel/goose/blob/052dc6ff8d749decc0346ee1bb73dc2772385115/docs/goose_spec.md#62-integer-semantics)
checks signed overflow in debug builds and wraps in release builds.
Gooxedo requires each evaluated operation to fit under the exact policy.
For an ordinary scalar, Wasm `i64.add`, `i64.sub` and `i64.mul` use the residue
modulo 2^64. The execution theorem compares wrapping evaluation on both
sides. The totality proof rules out overflow on the admitted inputs.
Slice offsets and loop counters retain their stronger bounds.

The [signed order proof](../src/SignedOrder.bend) assigns each word of
width `k + 1` its position in signed order. Write `H = 2^k`. The rank
of the minimum is zero, the rank of zero is H, and a rank u denotes
the signed integer u − H. For ranks u and v, the mathematical sum has
rank u + v − H. The difference has rank u + H − v. Both tests compare
natural sums before subtracting and require a rank in [0, 2H).

[SignedMath.sound](../src/SignedMath.bend) proves that a passing check
makes the machine result satisfy the corresponding integer equation.
`SignedMath.complete` proves that any candidate rank in range satisfying
the equation makes the interval test pass. `SignedMath.correct` connects
that test to cheaper checks. Adding or subtracting zero always fits.
For two nonnegative operands, `SignedMath.small_sum` cancels the shared
rank offsets and tests whether the natural sum is below H. This lets
the [paged lookup](../examples/tables/paged) check a concrete nonzero
offset and slot without constructing the 64-bit sign weight.
Subtracting two nonnegative operands also fits because their difference
lies between 1 − H and H − 1. This lets the [hexadecimal decoder
proof](../examples/lexer/hex) evaluate the digit cases without computing
a 64-bit rank for each one. The proof uses
[congruence and uniqueness of residues](../src/Residue.bend), the
[borrow law](../src/Arithmetic.bend), and the correspondence of rank
order with signed comparison. Check all widths with
`bend src/SignedMath.bend --verdict`.

When the captured graph uses general signed arithmetic, standalone i64
arguments enter the model and machine through their low 64 bits. Values
read from memory still rely on the documented ABI bounds. The arithmetic
library is included in these receipts. The contract still determines
which specific property of the program was proved.

## Updates to signed locals

```sh
./gooxedo batch examples/updates/math.goose examples/updates/plan.json --wasm -O2 --check-group
```

The [local updates](../examples/updates/math.goose) use the latest
binding on the left of `+=`, `-=` or `|=`. The first two need the
same signed overflow checks as ordinary addition and subtraction.
`optional_advance` requires a safe sum only on the active path.
`pack_flags` reads each preceding update before adding the next
flag. All eight outcomes follow from the three Booleans alone.
The [execution tests](../tests/wasm.mjs) also check the machine's
wrapping behavior on inputs excluded by the source conditions.

## Signed products

The [product proof](../src/Product.bend) compares the magnitude of the
mathematical product with the signed i64 limit. With opposite signs, the
magnitude can equal 2^63. With equal signs, it must be smaller. The
machine multiplies the original bit patterns modulo 2^64. A compact
power-of-two stride can stay symbolic until the other factor is known.
`Product.factor` proves that the zero shortcut preserves both the overflow
test and the residue. `Product.shifted` proves that multiplication by
2^k gives the same low bits as a left shift by k. `Product.shifted_factor`
uses Wasm's low six count bits for i64. The captured stride calculations
in these examples use actual `i64.mul` instructions.

Four uses in the compiler illustrate how the entry conditions compose.

- [Word offsets](../examples/emission/word-count) multiply by the result
  of a call. The inlined Wasm reads the target width flag to select 4 or 8.
- [Vector offsets](../examples/emission/vector-offset) multiply by 16
  and test the end of the chunk. Only a partial chunk requires checking
  the subtraction from the buffer size.
- [Assumption hashes](../examples/lifetime/assume_hash) build a signed
  key from twice the query and a flag bit, then mix four unsigned
  products. A separate law bounds the result below 2^63.
- [Leaf stamps](../examples/lifetime/leaf-offered-in) compare a table
  entry with the activation times 2^32 plus the epoch. The
  [caller](../examples/lifetime/leaf-offered) proves that the current
  frame and leaf exist and that the actual arguments satisfy both
  arithmetic guards. This allows overlapping stamp ranges when an epoch
  falls outside the unsigned 32-bit range. The result establishes the
  equality test and makes no uniqueness claim.

## Signed division

[Divide.bend](../src/Divide.bend) proves that the two trap predicates
detect zero and the pair (−2^63, −1). It relates successful division
to the quotient of the magnitudes with the sign restored. In particular,
a negative fraction between −1 and 0 truncates to 0. Both trap cases
remain faults under the modulo policy. The Wasm execution proof checks
the branches leading to each abort and the operands of `i64.div_s`.
The encoding proof binds each abort to its original target. The trap
model does not describe the handler's diagnostics or side effects.

The compiler's [check_align contract](../examples/checker/align.json)
leaves the input unchanged when the signed alignment is at most 1.
Otherwise, the verified expression is
`((value + align - 1) / align) * align`. Its conditions check each
intermediate result, including the addition before subtracting 1.
For nonnegative inputs and a positive divisor `1 + m`,
`Divide.alignment` proves that this mathematical expression is a
multiple of the divisor between `value` and `value + m`, inclusive.
This works for arbitrary positive alignments. Negative inputs retain
the compiler's truncation rule.

## Signed remainder

The [remainder proof](../src/Remainder.bend) connects the actual word
operations in the interpreter to the Euclidean result in
[Division.bend](../src/Division.bend). For a nonzero divisor `d`, the
result `r` satisfies `0 <= r < abs(d)` and `r - value` is a multiple of
`d`. In particular, −7 % −3 gives 2 and −2^63 % −1 gives 0. Only a
zero divisor traps.

Wasm's `i64.rem_s` keeps the dividend's sign. For negative residues
the compiler adds the absolute divisor. Both negating −2^63 and adding
it to a negative residue use the low 64 bits. The proof accounts for
the wrap and the special case of a zero residue. The [examples](../examples/division/plan.json)
check the variable-divisor branch and the `select` used for 10 and 26.
A signed operation that the optimizer lowers to unsigned instructions
also needs the dividend's sign established on that path.

## Unsigned division and guarded decimal digits

[Unsigned.bend](../src/Unsigned.bend) connects `i64.div_u` and
`i64.rem_u` to division of natural numbers. The quotient and remainder
are defined for every nonzero unsigned divisor. A high sign bit has no
special meaning.

The optimizer can use these instructions for signed operations too.
The proof generator looks for a comparison of the same dividend against
a nonnegative lower bound. On the lower branch it retains the unsigned
operation. On the upper branch `Unsigned.guarded` proves that the signed
and unsigned results coincide for the positive divisor. The entire
branch and expression must still agree. A comparison that does not
protect the operation cannot discharge that obligation.

The [two-digit examples](../examples/division/unsigned.goose) use the
same 10 through 99 check as the compiler's decimal writer. One compares
the tens and units in a single body. The [byte examples](../examples/division/digits.goose)
cover adding the digits and converting each digit to an ASCII byte.
[Decimal.two](../src/Decimal.bend) proves that a number below the
square of a positive radix has a single-digit quotient and remainder.
[DecimalGuard.agreement](../src/DecimalGuard.bend) uses the sign and
upper bound to justify the checked sum, the byte conversion and both
Wasm truncations. The four functions have no entry preconditions.

```sh
./gooxedo batch examples/division/digits.goose examples/division/digits.json --complete --wasm -O2
```

### Decimal writers

The optimized `cc_u64` and `cc_number` bodies append exactly the decimal
text of every 64-bit input. With an empty alias list, a direct call
needs room after the last byte for the actual text, including a minus
sign when present. The `capacity` theorem checks the emitted body with
that many bytes plus any extra space, including zero extra bytes.
The receipt checker reconstructs the theorem from the two parameter
types. Callers that use a fixed reservation can still rely on the
execution theorem for 20 bytes.

A signed value needs at most 19 magnitude digits and a sign. [DecimalMagnitude](../src/DecimalMagnitude.bend)
proves that even the magnitude of the minimum i64 is below `10^19`.
The [engine checks](../tests/decimal_writer.mjs) also exercise every
length from one to twenty with exactly that much space. With a byte
missing the compiled code calls `abort`. The output can grow up to
the region boundary. Extending an exhausted region is outside the
theorem. Deferred calls retain their
64-byte reservation. [Three callers](#appends-through-an-output-field)
of `cc_number` are proved so far. The
[source proofs](../examples/emission/decimal) and the compiled proofs
end at the same bytes, so the two agree. For `cc_number` this includes
the signed minimum.

[DecimalSite](../src/DecimalSite.bend) finds the digit loop in the quoted
body. It names the locals and frame at the head of the loop, and the
code that follows the loop. [DecimalCall](../src/DecimalCall.bend)
proves one turn: the zero test, the checked position, the remainder,
the stored byte and the quotient. With `k` places left the remaining
magnitude is below `10^k`, so the loop ends within the 20-byte array.
The copy after the loop is checked for each length from 0 to 20. Both
writers contain this loop. The proofs read its sizes from the frame.

[DecimalUnsigned](../src/DecimalUnsigned.bend) adds the one-digit branch
of `cc_u64`. [DecimalNumber](../src/DecimalNumber.bend) follows the
branches of `cc_number`. Values from 0 to 99 are pushed byte by byte,
larger ones use the loop above, and negative ones use the inlined
`format`. [DecimalMinus](../src/DecimalMinus.bend) proves that last
part. Its loop writes the magnitude from the end of a second array and
stores a digit before it tests the quotient. A minus sign follows, and
a runtime helper appends the text. The quoted helper can also read the
length field of a packed record. The model has no such record, so
running that load is a fault.

The model gained unsigned arithmetic and comparisons on a full 64-bit
word, and address arithmetic inside the frame. Three rules are special:

- The compiler emits two forms of the loop that clears a byte array.
  The model matches either sequence and writes that many zeros, but
  only when the last byte is inside the frame.
- A digit loop may take 21 rounds instead of the usual ten. A twenty
  digit value needs 20 turns and one test. Any further turn is a fault.
- An address computed from an index must stay inside the current frame.

The proofs treat the round limit as a parameter and fix it only in the
last step. With a fixed limit the kernel would try to run the whole
loop on an unknown word.

[The test](../tests/decimal_compiled.py) checks both writers against
`BigInt.toString(10)` in Node. It then changes one instruction at a
time, such as a guard, the divisor, the array length, the minus sign or
the order of two steps. Each change must break a named lemma.

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json --only cc_u64 --only cc_number --wasm -O2
python3 tests/decimal_compiled.py path/to/cc_u64-folder path/to/cc_number-folder
```

[The signed test](../tests/signed_decimal.py) runs the same outputs on
the compiler profile module as well. It covers 117 inputs, each after an
empty prefix and after 17 earlier bytes.

```sh
python3 tests/signed_decimal.py path/to/default-coverage --page-wasm path/to/compiler/Module.wasm
```

### Inlined signed decimal fields

`cache_append_int_field` appends the tag, an equals sign, the signed
decimal value and a newline. This includes zero and the most negative
`i64`. The output must have room for the tag and 66 further bytes.
The compiled function needs 48 bytes of stack space, including its
helpers. The prefix of the buffer and the input tag stay unchanged.

`cache_append_field` writes `tag=length:value` followed by a newline.
The decimal length counts bytes. The two slices can contain zeros,
delimiters and arbitrary non-text bytes. The compiled writer reserves
48 bytes of stack and the two slice lengths plus 67 output bytes.
The proof keeps the value slice through formatting, copies it after
the colon, and checks both buffer counters before adding the newline.

`cc_thread_emit_image` writes five numbers between six literals.
It prints the type twice, the packet once and the value twice.
`cc_stage_caught` reads `stage_marks` from its record twice and writes
the count in the two generated C loops. The two writers require 405
and 542 free output bytes, respectively, and 160 and 64 stack bytes.
Each number uses its own 32-byte slot. The literal bytes must keep
their original values throughout the call.

`ci_emit_type_decls` writes five C declarations for the size, skip, write,
unpack and read functions of one type. It prints the same signed type ID
five times, each time between a different pair of literals. The proof
requires 582 free output bytes and five 32-byte stack slots.

[`cc_storage_type`](../examples/emission/storage-type) first checks the
type ID against the signed length of the type table. Negative and past
IDs, other type kinds and negative storage lengths all produce `g_t`
followed by the signed ID. A relative cell with storage length zero
produces `GVarRelative`. A positive length selects `uint`, the length
in bits and `_t`. Only this last case requires the multiplication by
eight to fit in signed 64 bits. Both copies of the inlined lookup use
the same input table. The two number sites use different halves of
the 64-byte frame. The writer needs 70 free output bytes.

[`ci_array_args`](../examples/emission/array-args) appends three signed
decimal fields separated by commas. The first is the array kind, with
the slice override. The second is the count in the saved type row.
The last is the result of `cc_prefix`, which uses the original stored
array kind even for slices. The initial `p.types[id]` access must be
in bounds. The same index and table reach both `cc_array_kind` and
`cc_prefix`, so that first access establishes the entry conditions
of both helpers. An invalid subscript traps before the first append.
The writer needs 194 free bytes and 280 stack bytes.
Its input table, output and frame must occupy separate memory.

The [frame proof](../src/ArrayArgsFrame.bend) keeps the 180-byte copy
at the base of the frame while the first number is written. Reloading
the count requires the eight bytes at offset 16 to be intact. A byte
store in this interval invalidates the load. The [machine tests](../tests/writer_row.bend)
check overlap, incomplete copies, misalignment and frame bounds.

[The proof search](../proof_format.py) finds the loop at instruction
boundaries. It quotes the code that computes the magnitude, writes the
digits backwards, stores an optional minus sign and calls the append
helper. [The loop proof](../src/InlineDigits.bend) uses induction on the
remaining turns. Each step stores one remainder and divides by ten.
[The copy proof](../src/InlineFormat.bend) reads the actual bytes from
the frame and appends them to the previous contents. It also establishes
which locals still hold their old values. For repeated fields,
[the composition proof](../src/InlineText.bend) carries the output,
scratch memory and remaining inputs from each append to the next.
The proof of the whole writer checks that the reassembled code is the
body of the selected function.

The [runtime test](../tests/inline_digits.mjs) compares the whole memory,
including the scratch bytes, on 702 tagged writes, 234 calls to each of
the thread, stage and declaration writers, and 478 type names. The type cases also
check how the machine wraps products outside the source condition.
The [array test](../tests/array_args.mjs)
checks 320 calls, including the copied row and all three scratch slots,
and checks that four invalid indices fail before writing memory.
The compiler tests also re-encode changes
to the quotient, remainder, digit position, sign, input and frame slot.
Each must fail at the link between the quoted code and the writer.

Run `python3 tests/inline_digits.py` to check the individual fragments
in `cache_append_int_field`, `cache_append_field`, `cc_stage_caught`, `cc_storage_type`,
`ci_array_args`, `ci_emit_type_decls` and
`cc_thread_emit_image`. The 19 sites use the same proof with different
local numbers and source lines. This test keeps the byte encodings in
sync with deliberate changes to the quotient, remainder and position.
The kernel must reject each change at the loop itself. A fragment proof
leaves the surrounding instructions and their preconditions to its caller.

### Appends through an output field

`cc_region_argument`, `cc_restore` and `cc_emit_local_field_store`
return nothing. They append C text to the `out` field of their record,
as literals, as names that the caller passes and as calls of
`cc_number`. The proof covers the exact bytes in order for every input,
including both arms of each condition and the early return.

- `cc_restore` subtracts two saved positions. Its
  [conditions file](../examples/emission/field/restore/conditions.json)
  requires that the difference fits in an `i64`, unless the function
  returns first. The compiled proof does not need this.
- `cc_emit_local_field_store` takes its name as a slice of any length.
  Its output has room for the fixed text, 64 bytes for every number and
  two copies of the name.

As for the other writers, the free space is an assumption and the
output has no active alias list.

`cc_region_call` appends one row to another field of the same record,
and only for a known function. The machine starts from the reserved
table, so the target puts that table before the record's other fields.
[region_call.py](../tests/region_call.py) compares all of memory in Node
and rejects changed instructions.

`W.field_writer` runs the quoted body and appends literals directly. At
a call of `cc_number` it reserves 64 bytes and records the argument, the
header and the bytes so far. It does not run the call. The recorded
calls run afterwards, each in a fresh frame, and their bytes are joined
in order. An append that is not finished before a call is a fault.

Lengths and addresses are relative to the last call, so none may survive
one. The caller drops them from its locals. A call below a condition or
a loop is a fault, and so are operands below a block. A helper may call a
number writer itself. Its callers then drop their lengths and addresses
too, and may hold no operand. The same holds for the source: the
captured record keeps the bytes it had on entry, so both extractors
reject a condition or an argument that reads the output field. See
[field_order.py](../tests/field_order.py).

[DecimalField](../src/DecimalField.bend) proves the joined bytes
with the called body as a variable. [DecimalCaller](../src/DecimalCaller.bend)
supplies the proof of `cc_number`, so its loop is not run again for each
call. [DecimalParts](../src/DecimalParts.bend) proves the same bytes for
the source, from a list of literals, names, numbers and optional parts.

The captured tree contains a copy of `cc_number` for every call. An
evaluation of the whole tree repeats the earlier copies for every later
one, and the kernel then needs many minutes. Two devices avoid this:

- The called bodies are variables while the tree is cut into its
  appends. [AppendSteps](../src/AppendSteps.bend) joins any number
  of appends, each with its own proof, into the text of the whole body.
  `cc_emit_local_field_store` uses it for its two lists of appends. A
  new caller needs its list of steps and one fact per step.
- The reduction of an argument to 64 bits is done once. `Steps.moved`
  and `Caller.moved` compare the inputs of two runs and never run them.

Each proof also supplies its own `translation`. The full check of
`cc_restore` fell from 11.6 to 2.7 minutes. The one of
`cc_emit_local_field_store` takes 2.4 minutes. Before, it ran out of
memory.

[The test](../tests/field_writers.py) runs the bodies in Node and
compares the text, the header, the pool and the memory outside the
released frame. It then changes one instruction at a time, such as a
literal's address, an argument or a condition. Each change gives other
output in Node and must break a named lemma.

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json --only cc_region_argument --only cc_restore --only cc_emit_local_field_store --wasm -O2
python3 tests/field_writers.py path/to/each-proof-folder
```

`cc_id`, `cc_type` and `cc_undef` append a name and a number to their own
output argument, and `cc_fixed` appends a whole declaration to it. `W.buffer_writer` runs them by the same rules, with the
bytes already in that argument kept out of the state. A target may use
static views here, for the fixed text. `DecimalName.bend` holds the
shared proof of the tests, the call and the last byte.
[buffer_writers.py](../tests/buffer_writers.py) compares all of memory in
Node and rejects changed instructions.

#### Writers that print numbers of a table

[`cc_relative_origin`](../examples/emission/pool-origin/LAWS.bend) and
[`cc_alias_symbol`](../examples/emission/alias-symbol/LAWS.bend) also read
the compiler's record. `W.beside_writer` runs them. The byte array may
stand at any position, and records are read-only as in
[the other writers beside a record](trust.md#appending-bytes-while-reading-a-record).

The model holds a table cell as an unbounded number. The source prints
that number and the machine prints its 64 bits, so the two agree only for
a cell that fits. The function's entry condition says so, with
`["==", ["i64.add", cell, 0], cell]`. `Target.execution` and
`Target.compiled` therefore take that condition as a premise. The kernel
derives the premise from the archived condition, and only for these
writers. All others are still compared with the source for every input.
[StoredNumber](../src/StoredNumber.bend) gets the two facts out of the
condition.

`cc_alias_symbol` calls `cc_undef`, which calls `cc_number`. A call that is
set aside restarts the relative lengths, so `W.undeferred` makes each
caller on the way back forget the lengths and addresses that it read
before. A caller that still holds an operand makes the result a fault.
[DeferredCalls](../tests/DeferredCalls.bend) has a refused body for each
rule.

[TextCalls](../src/TextCalls.bend) compares a chain of calls with the
model by induction, one callee at a time. [TextRoom](../src/TextRoom.bend)
settles all tests of the free space at once. In both, give a text the same
name on each side. The kernel evaluates two terms in full as soon as they
are spelled differently. [text_writers.py](../tests/text_writers.py) runs
the bodies in Node and rejects changed instructions, statements and
evidence.

### The text of a source location

[`format_token_location`](../examples/driver/location/LAWS.bend) appends
the place of a token to a byte buffer: `<unknown>` for a token number
outside the table, `<source>` for a file number outside the table, and
otherwise the path, the line and the column. It counts the last two in a
loop over the program's text. The [law](../src/LocationText.bend) states
these numbers directly from the bytes before the token.

Its [conditions file](../examples/driver/location/conditions.json)
requires nothing for an unknown token or file. A known file must have its
path inside the text, and its first byte must be neither negative nor
behind the token, which lies in the text. A token in front of its file
would print line 1 and column 1, but the theorem leaves it out. The compiled proof does not
need this. It covers every record, token and buffer, also when an
unchecked sum wraps or an access traps.

Both extractors read the loop as a pass over a pair of counters. The
entry `turns` in the evidence names the field whose length
bounds the visits, and the runner allows that length plus eleven. The
function reads the text after it has written bytes. `W.Apart` marks an
output that is disjoint from all tables of the record, which is an
assumption about the caller. No other output allows a read of byte
texts after a write.

The end of the slice `text[a..a + n]` is an unchecked sum. In a function
whose slices have signed bounds, both extractors turn it into a sum of 64
bits, exact in the source model and wrapping in the comparison with
Wasm. A mathematical sum would make the comparison false for sums from
2^64 on. The bounds count as signed if the function has a loop over a
signed range, which may stand inside a branch or a block.

For a query whose first argument is a projected record and whose sole
result is a byte slice, a sum at the upper bound also uses signed i64
arithmetic. The Wasm comparison checks the wrapped endpoint even for
inputs outside the entry condition. [ReturnedSlice](../src/ReturnedSlice.bend)
proves that the two bounds checks and the returned offset and length
give the same answer as the slice operation. Its ordered difference
lemmas also serve the location formatter.

The proof runs the loop for a variable number of visits.
[LocationLoop](../src/LocationLoop.bend) covers one visit,
[LocationFuel](../src/LocationFuel.bend) shows that more visits than bytes
change nothing, and [LocationCases](../src/LocationCases.bend) joins all
paths. [LocationExact](../src/LocationExact.bend) shows that no counter
overflows. [location_text.py](../tests/location_text.py) compares all of
memory in Node and rejects changed instructions and declarations.

### Writers that count up a serial number

`cc_ref_temp` and `cc_ref_start` save `CcBody.serial`, add one to it,
append a declaration through `CcBody.out` and return the old number.
Their [laws](../examples/emission/field/ref-temp/LAWS.bend) give the
answer, the bytes and the final record together. The condition is that
the counter fits after the addition. The compiled code wraps instead of
testing it, so the proof replaces the checked sum by a wrapping one.

`field_counter` in the [Wasm model](../src/Wasm.bend) runs these bodies.
A store to the counter gives the record in parameter 0 the new number
and forgets every other local that holds the record. A store to another
field makes the result a fault. The kernel audit takes the counted field
from the declaration: it must be the only `i64` field that the function
observes beside the byte array. Room for the text is assumed as in the
other writers.

A store can only stand where the record has no copy out of sight. It may
not be under an arm or in a loop, nor in a block that keeps operands
below it. A callee that gets the record may not store at all. The rules
for lengths around number calls are those of `W.field_writer`.
[CountedStores](../tests/CountedStores.bend) has one refused body for
each rule.

[CounterCall](../src/CounterCall.bend) keeps the called bodies closed
while it joins the source to the result. Otherwise the independent
kernel runs out of steps.

#### A search before the counter

`cc_temporary_ref` first looks for the value in a table of the same
record. It returns a stored address that is not negative. In every other
case it calls `cc_ref_start`, prints the value and returns the new
number. `search_counter` splits the body at the test of the result. The
search runs on the borrowed record under the rules for scans, with one
visit more than the table has rows. The rest runs under the rules above,
and the call of the inner writer gives the record back with its new
counter.

The two parts agree on the frame and on the local that holds the result.
The search must not write a local that holds an argument, which the model
checks on the code (`keeps`). A search that
branches past the writes has no result. The writes may not read or move
the stack pointer before the epilogue, because the model runs them with
their frame at zero. The rest starts from the arguments and
those two locals alone. Reading anything else that the search left behind
makes the result a fault. A search without a hit gives the exact
constant -1. The kernel audit takes the
searched table from the declaration, and it must be the only field
observed beside the byte array and the counter.

[CountedMachine](../src/CountedMachine.bend) proves that the writes can
run in stages, and [SearchCounterRun](../src/SearchCounterRun.bend)
states the machine after each append. Each stage takes the kernel about
a second. In one piece the same run does not finish.

#### A query that selects the writer

`cc_array_value_ref` first asks `cc_image_type` about the type, which can
change the cache in the program record. An array that is kept as an image
gets a new reference, its declaration and an assignment. Any other value
goes to `cc_temporary_ref`. `queried_counter` cuts the body after the
query. The query runs on the first record under the rules for recursive
queries, and one of the two writers then runs on the second record under
the rules above. The answer holds both final records.

- Only reads of arguments may stand before the query, because both
  writers start from the locals at entry.
- The query never gets the second record. A writer never gets the first
  one, not even to read it.
- The first writer keeps its record in local one. The model renames that
  to local zero, and the writer may not assign either of the two.
- The first writer has to leave through its own branch. Falling into the
  second one makes the result a fault.
- The second writer has to be one call whose number is the answer.

[ArrayRefQuery](../src/ArrayRefQuery.bend) proves the query,
[ArrayRefRun](../src/ArrayRefRun.bend) the stages of the first writer and
[ArrayRefMachine](../src/ArrayRefMachine.bend) joins them. The proof of
the second writer is the one of `cc_temporary_ref`, with the slots, texts
and room of the caller in `BINDINGS.bend`.

[The test](../tests/field_counters.py) runs the bodies in Node and
compares the answer, the text and the other fields. It then changes the
checked IR, the audited declaration and single instructions. Each change
of an instruction must break a named lemma.

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json --only cc_ref_temp --only cc_ref_start --only cc_temporary_ref --only cc_array_value_ref --wasm -O2
python3 tests/field_counters.py path/to/each-proof-folder
```

## Optimizer overflow checks

The [optimizer contracts](../examples/optimizer/overflow/laws) use the
same signed interval for addition and subtraction. They include
all pairs of inputs, even when the arithmetic the compiler is considering
would overflow. For example, `opt_sub_safe(0, INT64_MIN)` must return
false. The optimizer can decide this without negating `INT64_MIN`.

[Threshold.bend](../src/Threshold.bend) proves that a nonnegative
increment needs only the upper bound check. A nonpositive increment
needs only the lower bound. [Edges.bend](../src/Edges.bend) proves that
computing the threshold with the inverse operation is safe on the
chosen branch. [Overflow.bend](../src/Overflow.bend) connects the
signed comparison with zero, the compressed i64 literals and the
conditional returns to the interval test. A separate [execution
proof](../examples/optimizer/overflow/BACKEND.bend) covers the reversed
branch tests emitted by both Wasm builds. Changing `<=` to `<` in the
positive branch of the addition check fails the source proof.

The compiler plan checks `opt_mul_safe(a, b)` against
`["mul-safe", "a", "b"]` for every pair of i64 inputs.
[DivideBound.bend](../src/DivideBound.bend) relates the unsigned
magnitude of a product to a quotient comparison with a nonzero factor.
[MulLimit.bend](../src/MulLimit.bend) applies that comparison to each
sign combination. A negative product can have magnitude 2^63. A
nonnegative product can reach only 2^63 − 1. The proof follows the
early returns for zero and −1, so it also establishes that the
optimized guard never evaluates a trapping division. This checks the
decision to allow a multiplication. Checking the resulting write to
the syntax tree in `opt_fold_binary` is separate work.

## Flag tests

The [bitwise proof](../src/Bits.bend) relates the finite AND operation
to the intersection of two bit lists. It proves that masking with
`2^k` and testing for a nonzero result selects bit `k` at any width
greater than `k`. The interpreter can therefore represent large masks
by their bit position without materializing a unary numeral. The
[node flags proof](../examples/tables/refs/laws/cg_nonlocal_target.bend)
uses bit 61. The [parser](../examples/parser/fatal) loads byte fields
at offsets 30 and 31 of a 32-byte token, zero-extends the kind for
comparison with an i64 and tests the low bit of the flags.

For a composite mask, the compiler may fold multiple OR operations
into a single `i64.const`. In `cc_thread_function` the named bits
16, 8 and 13 become 73984. The decoder quotes positive composite
constants as seven-bit payloads, least significant first. The encoder
reconstructs the exact signed LEB, including a final zero sign byte
when the top payload is at least 64. The captured OR operations still
have to reduce to the same bits as those payloads.

Three [general theorems](../src/Bits.bend) justify the representation.
`unit_value` assigns a single bit its power-of-two weight.
`expand_value` proves that at any sufficient width the expanded
pattern has the base-128 value of the payloads. `matches_value`
proves the compact comparison equivalent to numeric equality even
when the input has extra high bits. A proof of an equality or mask
test does not imply support for every operator on large literals.

The [standalone example](../examples/masks) tests a mask with bit 62
set and compares a word with 9223372036854775806. Both constants need
ten signed LEB bytes.

```sh
./gooxedo batch examples/masks/masks.goose examples/masks/plan.json --complete --wasm -O2
```

For [`cg_zero_default_scalar`](../examples/tables/links/cg_zero_default_scalar.json),
the compiler checks whether clearing the sign bit of a floating-point
literal leaves zero. [`low_mask` and `signed_zero`](../src/Mask.bend)
prove that a mask of the low `n` bits is truncation and the result
is zero exactly when the low `n+1` bits are zero or `2^n`. The proof
uses the stored bit pattern, so it covers both signs of zero without
a floating-point conversion. The receipt includes both statements.

## Module flags

A proof can depend on the current value of a module-level Boolean
variable. For example, [choose](../examples/flags/flags.goose) reads
one flag and calls a helper that reads another.

```sh
./gooxedo verify examples/flags/flags.goose choose --wasm -O0 \
  --returns '["if", "override", "enabled", "fallback"]'
```

The Goose extractor passes each flag read by the call graph to the
generated functions. Independently, the capture binds each flag to a
distinct interpreter slot. The receipt lists these inputs in symbol
order after the ordinary arguments. The proof covers every assignment,
even if the initializer was a literal. The compiler can fold a flag
with no writers to its initializer. Such a constant body fails a proof
that requires both states to be observable.

The Wasm32 layout check starts at byte 1024. It uses the preceding
module declarations in symbol order, their sizes and their alignments.
For a root owner, the components occupy the frame directly. Fixed arrays
use the size and alignment of their elements. This profile assumes the
compiler's ordinary allocation order and no component aliases. The
checked rows include the types and symbols needed to repeat this calculation.

`FlagAt` binds a canonical Boolean byte at the resulting address,
independently of Wasm locals. Nested calls inherit the bindings. The
encoder checks the actual address digits and the interpreter traps
on a load with no matching binding. The receipt requires the flag bytes
to stay disjoint from all writes, including scratch writes. The
[example test](../tests/check.py) calls an exported setter to check
both addresses and both values. It also checks that changing one load
to the other flag and updating its encoded bytes breaks the execution
proof. The setter itself has no proof.

## Packed records

For [scalar field reads](../examples/records) the source interpreter keys
fields by declaration ordinal. The Wasm interpreter uses the byte offset
from the actual address calculation. The checker walks *all* fields to
verify the layout, including fields omitted from the proof inputs. The
kernel audit reconstructs the source environment and Wasm frame separately.
An offset with no corresponding field, a different access width or a store
through this read-only reference faults. For example, `cg_raw_value` uses
an eight-byte little-endian load at offset 289.

The incoming record must be live, stable and correctly typed. Its full
extent must fit in linear memory. A mutable reference used by this profile
still requires exclusive access. The [linear_load proof](../src/Records.bend)
assumes the selected cell contains the value represented at the field start
and relates an interpreter step to decoding bytes at the *absolute* address.
It quantifies over arbitrary bytes before the record and on both sides of
the field. Canonical booleans occupy one byte. Alignment is unnecessary for
Wasm integer loads.

A function can have several record references, between and behind its
other parameters. Each has
a separate Wasm local and a symbolic base address. The proof of a load
uses the fields of the record that produced its address. The [example](../examples/records/overlap)
checks both direct and inlined calls with two same-typed arguments.
The ABI proof inputs include each address independently of how many
fields are observed. If the caller aliases shared references, their
descriptions of the same memory must agree.

The inputs of the model always list the fields of all records first and
the other parameters after them. The locals and the arguments of a call
keep the declared order. The [examples](../examples/record_positions/records.goose)
read, update and forward records in such positions, and their
[tests](../tests/record_positions.py) compare real memory and move the
records to other parameters. Updates of a table, except beside a second
written record, and an update that is bounded by the length of a byte
slice still need the record as the first parameter. The compiler's
`cg_inline_array_receiver` reads a second record behind an `i64`. Its
proof covers the exact answer for every type table and both type IDs.

A function with a result can also take a record by value. The compiler
passes the address of a complete record, as it does for a `const`
reference, and that address can be the caller's own row. A copy and the
original can't be told apart as long as nothing writes, so the capture and
the kernel refuse every write beside such a parameter, in the function
and in its callees. The rule that reads one statement at a time is the
exception: there the receipt asks for a copy that lies apart from the
written record, the value can become a whole row, and no such function
hands it on. A [record that is appended](../examples/row_push/arguments)
has its own profile. The [examples](../examples/record_values/records.goose) and
[tests](../tests/record_values.py) cover values before and behind a
reference, two values at the same address, and forged receipts. A
function that hands its value on to another function copies it into its
frame first. The interpreter has no rule for that copy, so such a proof
does not close. The compiler's `life_place_holds`, `life_is_global_bound`
and `check_constant_fits` take their record this way.

A block can also end without a return. The model then repeats the
statements behind the block in both arms, after the assignments of the
block. A local of the block is not visible there. The repeated part may
hold at most 16,384 characters and no loop, and the function may not
update a table. The [examples](../examples/fall_through/branches.goose)
nest such blocks, and the compiler's `cg_numeric_opcode` picks both
bases of its opcode table in one.

## Record tables

An observed table field in a record is a packed slice, a 24-byte dynamic
array header or a pointer to such a header. For a dynamic array, the 32-bit tag at
offset 20 must be zero. The first eight bytes contain the base and length,
each a u32, length high. The path for a different tag contains a runtime
call. Its body is outside this profile. Executing that call faults in the
interpreter, so every successful proof must show the branch is skipped.

A local row borrow keeps the address produced by the checked index
operation. The Wasm interpreter uses the same record field map for
all reads through that address. The [independent layout audit](../trusted/kernel.py)
traces each field access back through the let binding and the checked
index to the table declaration. The [automatic proof](../src/PathSearch.bend)
checks the guard and the shared load before proving the remaining
predicate on a row. A failed load prevents the whole body from running.

An integer array uses 4-byte or 8-byte rows with a single column at
offset zero. The [input audit](../trusted/kernel.py) checks element
kind, signedness and width against the archived type and recomputes
whether the function observes that column. A length-only lookup such
as `life_index_bucket` receives no column. Both embedded array headers
and headers reached through a pointer are covered by the compiler proofs.

For record arrays each row is a packed, non-root Goose record. Its declared fields
determine the row stride. The [kernel audit](../trusted/kernel.py) checks
the entire row layout before binding each observed column's declaration
ordinal, byte offset and width to the inputs. For `Program.types` the
reference is at offset 20 and the stride is 180. The type kind occupies
the first eight bytes of each row. Projected data must describe the
corresponding little-endian bit patterns in the live allocation.

A by-value binding can instead use `memory.copy`. For
`cc_physical_cell_width` and `ci_index_global` the prologue reserves
184 bytes at global 0. These bodies copy to the frame base.
The copy must fit and span exactly one complete 180-byte type row.
The machine keeps the observed fields of that row until it restores
the stack pointer. It faults on a load before the copy, an unknown
field or a partial copy. The [`copied_load` theorem](../src/Tables.bend)
relates a load after this copy to decoding the original bytes at the
row address plus the field offset. As with other frames, scratch space
must be writable, disjoint from inputs and below both global 10 and
the memory limit. Runtime checks compare the full row and check the
four unused bytes separately.

[`source_embed_literal`](../examples/paths/embed-literal.json) can copy
a 64-byte node, a 112-byte symbol and a 64-byte declaration into one
240-byte frame. The destinations start at offsets 0, 64 and 176.
`W.copy_row` checks that the destination is eight-byte aligned and
the whole row fits in the frame. [`shifted_lookup`](../src/Tables.bend)
proves that each projected column appears at the destination offset
plus its original byte offset. The depth test permits at most 130 active
calls, requiring 31,200 bytes of scratch space for the full bound.

When an immutable row is copied to a positive frame offset `base`,
`W.row_prefix` also keeps earlier `Full32` cells at offsets `at` with
`at + 4 <= base`. In `cc_queue_type` the 64-byte node precedes the
112-byte symbol. The node's `first` and `left` indices at offsets 24
and 36 therefore remain readable after copying the symbol at 64.
An earlier four-byte cell starting at 61 would overlap by one byte.
It is discarded even when the new row has no observed column there.
The machine discards earlier pointers, other widths and any suffix of
the old row. A copy to offset zero still replaces the entire projection.
Mixed mutable-row staging keeps its separate replacement rule because
the first cell determines its next write offset.

[`CopyCases.bend`](../tests/CopyCases.bend) proves that the filter
preserves a disjoint projected i32 and cannot change a lookup at or
beyond the new base. It checks both loads in the node example, the
symbol loads, and the behavior of overlapping and failed transfers.

The [entry condition for `cc_queue_type`](../examples/loops/cc_queue_type.json)
requires the input node to exist. It requires a symbol row only for a
call with a nonnegative symbol index. Builtin 10 follows `first`, then
the type's `element` links while the kind is 7. The condition rules out
cycles and missing rows along that path. Builtins 11 through 13 follow
`left` and then `first`, without reading the type table. Negative node
links permit the early return of −1 on either path.

For [life_alt_type](../examples/lifetimes/alt-type), `Lifetimes.roots`
uses a header embedded at byte 64 of a 5048-byte root frame. Its type
ID is at byte 12 of a 63-byte row. `Program.nodes` uses a header pointer
at byte 16 and the ID at byte 48 of a 64-byte row. Both paths use
`i64.extend_i32_s` on the index and the result. The
[sign extension proof](../src/Bits.bend) relates the extended bit pattern
to the input by adding the difference between the two powers of two
exactly when the sign bit is set. [Bounds.bend](../src/Bounds.bend)
proves that the output fits the wider word, has the same sign bit and
denotes the same signed value for every input width and extension size.

[Lifetime depth](../examples/lifetimes/alt-depth) also uses the embedded
root table. Its signed 16-bit column starts at byte 60. The load proof
reads exactly two little-endian bytes. The interpreter retains their raw
bits through `i32.load16_s` and the redundant `i32.extend16_s`, then
sign-extends them for the comparison and the returned i64. The runtime
check covers every signed 16-bit depth, including unaligned rows.

[Cycle detection](../examples/lifetimes/cyclic) reads a Boolean byte
at offset 253 of a 704-byte frame. When false it reads the function
index in the same frame and checks bit 4 of the function node flags.
Optimized Wasm can reuse the first bounds check. The proof covers both
forms. [Cell visibility](../examples/lifetimes/visible) uses a Boolean
at offset 20 of a 21-byte key to decide whether to follow a signed
32-bit frame link. Both require canonical Boolean bytes, 0 or 1.

The [optimizer facts](../examples/tables/facts/laws) use an inline
slice of 16-byte rows. An `i32.load` reads exactly four bytes at the
start of each row. The [load proof](../src/Records.bend) decodes these
bytes as a little-endian word. Substituting an eight-byte load would
also read the call counter. The verifier rejects that change even if
a subsequent mask discards the extra bits.

For an i32 index, the optimizer may cancel the i64 sign extension and
the i32 wrap in the address calculation. The interpreter retains the
sign-extended index for its row check. The
[`wrapped_index` theorem](../src/Tables.bend) proves that narrowing
the extended value recovers the original bits for every input width and
extension size, assuming the input fits. Replay checks the exact theorem
statement for table proofs that use this interpreter.

The interpreter carries the original i64 index through address calculation.
Before treating the resulting pointer as a row, it checks that the scale
matches the declared stride and that the index is in bounds. These checks
are required even after optimization. [Tables.bend](../src/Tables.bend)
proves that a successful source read uses an in-range index, that every
addressed byte in a valid row fits when the entire table fits, and that
the resulting field load agrees with its representation in linear memory.
The execution theorem takes the record base, header address and table
base as separate arguments where applicable. These are symbolic pointers.
The caller supplies the live regions and valid typed contents.

The [shared predicate proof](../src/Query.bend) handles short-circuit
combinations of cell comparisons. It represents the result as true,
false or a failed access. Induction on the predicate relates both the
source expression and the compiled branches to this result. A repeated
read may reuse a previous bounds check. The proof counts explicit
checks in the body and still checks the address for every access.
The [examples](../examples/tables/refs) specialize this theorem to
the actual expressions and instruction sequences. Their caller must
establish the documented upper bound on nonnegative IDs.

The [type query proof](../src/TypeQuery.bend) also covers predicates
that call a guarded lookup. For example, `cg_relative_type` checks that
the result denotes a reference before reading `length_storage`. The
lookup returns zero for a missing ID, so the second access is skipped.
Each rule must prove the zero case and the correspondence of the real
instruction stream, including when a helper call disappears.

## Scalar field updates

A void function taking an exclusive record may update projected fields.
A Boolean function may do the same and return its answer with the record.
Exactly one of its record references is writable.
Its position follows the parameter list. For example, the watch session
is the second parameter in both [save](../examples/records/save)
and [restore](../examples/records/restore), and writable only in save.
All pointers derived from the writable borrow refer to one evolving map. Each
entry carries its byte offset, declaration ordinal and typed value.
Callees share the map, so a pointer saved before a call sees subsequent
writes. An unrecognized address, incompatible type or partial store
produces a fault. A normal return requires an empty operand stack and
a restored stack pointer. It exposes the map in declaration order.

[RecordWrite.bend](../src/RecordWrite.bend) checks two facts for the
effective address. `current_load` relates a load through any such alias
to decoding the current bytes. `linear_store` relates a typed store to
replacing the corresponding byte or eight little-endian bytes in flat
memory. It preserves every other projected cell and all surrounding
bytes. The proof assumes a live, correctly laid out, exclusive record
with valid scalar representations, disjoint from other inputs. Address
arithmetic may use an explicit `i32.add` or the memory instruction's
static offset. The [snapshot example](../examples/records/snapshot)
exercises both encodings and checks the caller after a helper returns.

The [validation reset](../examples/records/reset) uses i64 field
addition and stores the sentinel `-1` in six words. A signed `+=`
uses the same checked source arithmetic as `+`. The entry condition
rules out overflow of the epoch. The target uses modular addition.
For a word store, `Limit{True{}, 0n}` represents the exact constant
`-1`. The `Reset` case of `linear_store` writes eight bytes of `0xff`
in place of a word. The final snapshot retains the compact constant.
Subsequent loads or overwrites of this compact slot remain unsupported.
The tests compare every byte of the 704-byte frame at an unaligned base
and at the end of memory.

## Root owners

A Goose `root struct` owns separately stored components. Its checked
layout reserves a pointer for each field. In the emitted Wasm32 frame the
components themselves appear in declaration order with natural alignment.
For example, the lifetime checker's destination fields have checked offsets
656 and 660. The actual loads are at offsets 2792 and 2800 in a 5048-byte
frame.

[Capture](../trusted/capture.py) computes the second layout from component
types and includes those entries in `capture.json`. [Replay](../trusted/kernel.py)
reconstructs the aligned offsets before matching the Wasm inputs. The
supported components are primitive scalars, byte slices, ordinary four-byte
references, dynamic arrays with 24-byte control blocks and ordinary fixed
packed records. The program can observe the same scalar field types as in
the packed profile. Every other component contributes to the layout only.
The relationship between this frame model and the Wasm32 ABI is assumed.
The encoding and execution theorems check the actual function against it.

## Byte loads and calls

`make read` checks `read_u8` and its call to `range_ok`. A call consumes
its arguments from the top of the stack and starts a fresh frame.
Returning restores the caller's locals and places the results above
any saved operands. Void blocks and guards also preserve operands below
their inputs. A call to an error handler followed by `unreachable` is modeled
as a fault. A successful result therefore excludes that path.

The compiler's [path predicates](../examples/paths) use fixed byte
offsets. Each access still has to land inside its own slice. The
compiler build also emits a call to a runtime address resolver before
each load. The receipt includes that helper's actual bytes and assumes
no active forwarding channels (global 11 is zero). The interpreter
follows the two loop exits in the helper. Any taken back edge there
faults. The proof therefore checks that the helper returns the address
that the load needs.

Inlined lookups can also save global 11 to a local and restore it on
each return path. The table profile accepts a restore only when the
value is still zero. This maintains the premise across successive
helper calls. The encoder checks both global instructions and signed
line number immediates through 16383, including the extra zero group
needed to represent positive values above 8191.

Smaller programs can use a separate, single-argument resolver for a
page-indexed forwarding table. In [this example](../examples/linked)
the interpreter executes the helper's actual unsigned range test.
Global 6, the exclusive upper endpoint, is zero on entry. Every
unsigned address is at least zero, so the disjunction holds regardless
of the lower endpoint in global 7. The helper returns its argument
before reading the buckets. An early return skips the rest of the
helper body and returns the value to the caller's stack. The saved
forwarding mark in global 8 must also be zero. Table updates and a
nonzero restore fault in this profile.

The decoder includes the helper's complete body in the linkage and
encoding proofs. Replay checks its signature and the constant zero
initializers of globals 6 and 8. The receipt's `empty_pages` assumption
also selects the initial Wasm locals in the kernel statement. The
initializer check covers instantiation. The caller must establish the
two zero values at the time of each call.

Scalar functions in a library that uses arrays can save both the stack
pointer and the page mark without calling the resolver. The decoder and
replay check this prologue at the start of the actual instruction stream.
It selects the same two zero globals. Neither path permits a start
function to change the initial values. The [high bit check](../examples/layout_flags/high_valid)
exercises this path. Its execution proof includes the cleanup branch.

Direct calls support indices below 16384. Both seven-bit groups of
each index appear in the linkage theorem. The [auditor](../trusted/kernel.py)
reconstructs those groups from the function index independently. The
[encoder](../src/Encode.bend) emits a continuation bit only with a
nonzero high group. This avoids repeated division of large unary
indices when checking a call-heavy body.

The same target checks `read_i8`. At `-O0` the module calls `read_u8`,
which in turn calls `range_ok`. At `-O2` the first call is inlined.
The source capture is independent of this decision. The Wasm proof
compares the two implementations with their respective compiled code,
requiring the signed result to come from `i32.extend8_s`. The interpreter
represents that signed value by the low byte and an explicit signed tag.

### A byte comparison inside a table search

The [namespace alias search](../examples/parser/ns-alias/LAWS.bend)
returns the scope of the first matching alias or `-1`. Its
[entry condition](../examples/parser/ns-alias/conditions.json) accepts
a disabled search or a negative root immediately. Otherwise it requires
an existing root, an acyclic chain through the first child and next
links, and valid token spans. `valid-views` checks two signed i32
columns against a byte field in the same record. Every row must satisfy
`0 <= start <= end <= length` after widening. A malformed token can therefore exclude a
search that would never inspect that token.

The outer loop copies one 64-byte node into an allocated frame. The
[interpreter](../src/Wasm.bend) permits reads of initialized fields
within the reservation. At a comparison call with a record and two
indices, it checks that the quoted body and all nested callees cannot
access the frame or store through memory. It runs that body with its
own counted byte loops. Returning requires a Boolean and a restored
stack pointer. Only then can the caller inspect the copied scope or
advance to the next row. The [comparison proof](../src/NameExecution.bend)
also checks the standalone `same_name` body.

[Native checks](../tests/ns_alias.mjs) compare the returned scope,
the last copied row and the bytes outside the frame. The
[mutation checks](../tests/ns_alias.py) cover the copy width, kind,
flag, token, scope, next link, interned key and both byte-loop bounds.

### Writes after a search

[`check_resolve_component`](../examples/checker/resolve-component/LAWS.bend)
calls the same comparison in a loop, then writes to the symbol table.
A walk that ends with a `break` runs in
[`search_framed`](../src/Wasm.bend). In a loop over an i32 cursor, a
call with the record and two indices gets its own counted byte loops
and a view of the record without the table that the function can change.
A callee that reads that table traps, so the proof cannot rely on rows
from before a write. Its body may not store to memory. The caller keeps
its locals and its revised rows.

Rows can name tokens of any length. The [source evaluator](../src/Goose.bend)
therefore expands the visits of a walk first. It then sizes each loop
in a callee in the scope of that visit, including a second walk in the
exit test. A walk whose only inner loops are plain walks over the rows of
a record keeps one size for all visits. A loop inside an iteration over a slice or a range is still
sized before the first element. If its length changes, the evaluation
faults and no totality proof can go through. The same holds for more
than 15 loops of this kind, whether nested or one after another.

The [machine lemmas](../src/ResolveMachine.bend) cover the code before
the loop, one visit, and the writes after the exit. The
[induction](../src/ResolveSteps.bend) joins them and also covers a chain
that runs out of visits. [Native checks](../tests/resolve_component.mjs)
predict every byte of memory after each call. The
[mutation checks](../tests/resolve_component.py) change the exit, the
compared token, each written column and both flags.

### Recursion under a depth cutoff

[`validation_contains_binding`](../examples/tables/nested/LAWS.bend) has
a loop with a recursive call in each iteration and three more recursive
calls after it. Its first statement returns once the last argument, the
depth, is above 128. A call at depth zero can therefore nest 129 times
below itself, whatever the table holds.

[`nested_calls`](../src/Wasm.bend) runs the whole body with that many
nested copies. Each copy gets a full set of loop iterations, one more
than the table has rows, because every call starts a new list of
siblings. The number of nested copies and of iterations are separate, so
a cycle of siblings traps only the call that runs it. The statement
names the cutoff, the number of arguments and the table, and the
[auditor](../trusted/kernel.py) compares all three with the source. All
four calls must target the function itself, one of them inside the loop.

In the source this is [`Deep`](../src/Goose.bend). A negative
depth can need more copies than this. The extra call then faults in the
source and traps in the Wasm, although the compiled function may answer.
The entry condition excludes negative depths, and the totality proof
shows that no admitted call faults.
[`paced`](../src/Semantics.bend) returns the cutoff after it has read
past the rows. A proof about an unknown table then keeps 130 folded.

The function must return a `bool` and take one table record followed by
at least two `i64` arguments. The cutoff must compare the last argument
with a literal of at most 1024, on its own or in an `||`. Two or more
recursive calls must pass the same record, at least one of them in the
loop and at least one outside it. The latter can come before or after
the loop, also in the test of an `if`.

The [step lemmas](../src/NestStep.bend) cover one iteration with an
unknown result for the nested call. The [tail lemmas](../src/NestTail.bend)
do the same for the final expression, and the
[induction](../src/NestWasm.bend) runs over the depth and the remaining
siblings. [Native checks](../tests/nested_calls.mjs) compare 10,904 calls
with a separate search, including chains at the cutoff. The
[mutation checks](../tests/nested_calls.py) change each kind of child,
the depth, the early answer and the cutoff.

[`cg_heap_expr_mentions_sym`](../examples/tables/heap_sym/LAWS.bend)
makes three of its calls before the loop, each behind the test of a
link. The [operand lemmas](../src/HeapKids.bend) prove one such call from
an unknown answer and an unknown rest of the function, and apply it three
times. The [induction](../src/HeapWasm.bend) covers whole calls and
started walks in one statement. [Native checks](../tests/heap_search.mjs)
compare 11,358 calls with a separate search.

[`validation_fresh_local`](../examples/tables/fresh/LAWS.bend) starts
this search from its last `return` and has no loop of its own. Its
statement uses [`nested_entry`](../src/Wasm.bend), which gives that one
call the same nested copies and loop iterations as a direct call. That
includes a call made by a helper function. A loop in the caller itself
would trap at once. The auditor finds the search in the caller's checked
source. It compares the cutoff, the number of arguments and the loop's
table with the statement, and the number of recursive calls with the
Wasm. A caller can enter only one such search function. It must return a
`bool` or an `i64`, and it cannot write.

Both proofs share the [source](../src/NestSource.bend) and
[instruction](../src/NestWasm.bend) lemmas of the search. A
[small file](../examples/tables/fresh/BINDINGS.bend) in each proof names
its copy of the search and the slots of its arguments. The
[guards before the call](../src/FreshMachine.bend) are a separate proof.
[Native checks](../tests/nested_entry.mjs) compare 10,049 calls with a
separate reading of the source, and the
[mutation checks](../tests/nested_entry.py) change each guard and argument.

### A walk inside a walk

[`life_effect_recursive`](../examples/tables/effect/LAWS.bend) follows a
chain of alternatives. For an alternative whose root belongs to the
given frame, it walks that frame's cells and looks the root up in the
set of each cell. The lookup,
[`life_find`](../examples/tables/interval/LAWS.bend), counts through a
run of fewer than eight rows and halves a longer one.

[`nested_loops`](../src/Wasm.bend) gives the outer loop one more visit
than its table has rows. The inner loop gets the same for its own table
each time the outer loop enters it. A loop nested deeper than that traps
at once. A direct callee that loops over integers is listed by its function index
and gets 65 rounds on each call, enough to halve any `i64` range. A
longer count runs out of rounds and traps, and in the source it faults,
so the totality proof fails. Loops in other callees, such as the address
resolver, keep the budget they had before. So does a loop over integers
that is only reached through another callee.

The [capture](../trusted/capture.py) takes the outer budget from the row
read at the outer cursor and the inner one from the row read at the
inner cursor. The inner walk can only end or reach one `return`, and it
cannot assign a local of the outer walk. The outer cursor can move
before the tests of a visit. Reads after that use the new cursor, and a
row borrowed before it stays the old row. The auditor compares both
budgets and the listed callees with the statement.

The [inner walk](../src/EffectInner.bend) is proved for any code in place
of the lookup's, so checking one visit does not open its loops. Each walk
is an induction that returns the locals of the visit where it stopped.
[Native checks](../tests/nested_scans.mjs) compare 9,655 lookups and
16,902 walks with a separate reading of the source. The
[mutation checks](../tests/nested_scans.py) change both cursors, the
searched set and root, each bound of the lookup and every answer.

A `continue` gives a loop a second place to go back from.
[`check_in_defer_body`](../examples/tables/defer_body/LAWS.bend) reads
the open loops from the last one down, skips those that are no defer
with a `continue`, and walks the enclosing function values for each of
the others. Such a loop cannot be cut at its last instruction, so
[`restarts`](../src/Wasm.bend) puts every visit into a block that takes
the place of the loop's label. A branch back leaves the block and starts
the next visit, and a branch outwards crosses as many labels as before.
This applies only if the body ends with an unconditional branch back.
Otherwise the loop traps, so no reachable code after the loop is left
out of a proof.

The function also copies each entry into its stack frame, which has 120
bytes. `nested_loops` therefore allows the frame that the code itself
reserves, and the receipt includes a proof of that size. The
[native checks](../tests/defer_body.mjs) compare 6,734 calls with a separate
reading of the source, and for 855 of them also all memory outside the
frame. The [mutation checks](../tests/defer_body.py) change both walks,
the copied entry, the skip and both answers.

### A limit for each loop

[`looped`](../src/Wasm.bend) runs a function with any nesting and order
of loops, which either only reads or writes the fields of one record. The capture lists the loops in source order, each with
the number of rounds that it may start. This number depends only on the
inputs: one more than the rows of a table or the length of a slice, a
literal of at most 65, or a sum of these. [`loops.py`](../trusted/loops.py)
checks the list and writes the limits for the theorem. Decoding refuses a
function whose compiled loops are nested or ordered in another way than
the loops in the source.

Every round is a copy of the loop body in a block that takes the place of
the loop's label, as in `restarts`. Before each round the runner writes
down the current value of every local and forgets the assignments that
led to it, so that all rounds start from locals of the same form. A proof
can then use one statement for any number of rounds that are left. A loop
that needs more rounds than its limit traps, and so does a loop without a
limit. A wrong limit therefore can only lose an answer.

A called function can have limits of its own. The loops of other callees
run under the rules for [other loops](#loops), as before. The compiler can
copy a small callee into its caller. The capture therefore also lists the
calls of functions with loops, and a copied loop is treated in the same
way as it would be in the callee.
The [examples](../tests/loop_limits.py) run compiled nested, sequential
and called loops and check that a limit with one round too few faults.

`looped_calling` also allows calls of queries that call themselves up to
a limit. Such a query keeps the rules it has under `limited`: each entry
has its number of calls, and each call its number of rounds. The capture lists no limit for its loop. The
caller names one table for the rounds. A wrong choice can again only lose
an answer. The [examples](../tests/loop_calls.py) compare the source and
the compiled code of three such callers with native runs.

### Growing local arrays

A query with loops can keep one local array of `i64` that grows, such as
the list of types that a search still has to visit. The capture treats it
as a value: a table with one column, which every `push` binds again to the
table with one more row. `len`, an index and `for` over the array are the
ordinary reads of a table.

The compiled code takes a channel of the data stack and puts a header in
the frame of the function. The runner `listing` in
[Wasm.bend](../src/Wasm.bend) keeps the array beside the state of all
other instructions. [`wasm.py`](../trusted/wasm.py) quotes the long opening
sequence as `OpenList` and its end as `ListReady`.
[Encode.bend](../src/Encode.bend) writes out all their bytes, and the
theorem `encoding` compares these with the emitted function. The audit
requires different locals for the values that the rules follow separately.

* A push stores the element, then the length and the cursor. Between these
  steps the array cannot be read.
* The cursor and the length that the code loaded before a push do not count
  as current after it. A round of a loop forgets both, so neither may wait
  on the operand stack below a block that contains a loop. A loop in an arm
  of a guard, or in a callee with limits, has no rule.
* No other instruction may write memory. After the channel is returned, the
  code may not read memory either.
* The run must return the channel that it took, or return before it takes
  one, and the answer must be a number or a flag.
* A second array, a removal, or an array that leaves the function has no rule.

The rules assume that a channel is free, that it does not overlap the
frame or the inputs, and that a push finds room. Otherwise the program
stops with an error, it does not return another answer. The receipt lists
this assumption. The model never runs the branches that grow the memory or
stop because it is full, so it does not notice a mistake there.

[WorkList.bend](../src/WorkList.bend) has the invariant for loops that stop
at the end of such an array: its elements are different rows of a table, so
it never has more rows than that table. [WorkSearch.bend](../src/WorkSearch.bend)
describes a loop that looks for a number in the array.

The [lifetime query](../examples/lists/holds) returns false for a negative
type index without consulting a table. For a nonnegative index the entry
requires a type row. A slice, a reference or a scalar gives a direct
answer. Only the array, struct, enum and tuple cases require the bounds
for the [work-list traversal](../examples/lists/holds_walk). The proof
covers the two inlined walks in the optimized caller. While a walk
searches the list for an element, it keeps the current field in range
for the subsequent read of the next field. A cached answer can end this
search early. It does not relax the bounds in the entry condition.

The [type flag query](../examples/lists/flags) reads bit 1 only when
the flags are prepared and the index is in range. A negative index
returns false. On a miss it calls `life_holds` with the original program
and type. Its proof accepts any table of Boolean replies and proves the
callee's entry condition on that path. The module check matches this
call to the separate traversal proof. It also checks that the caller
retains the callee's 48 bytes of stack, forwarding restrictions and
requirement for a free channel with room for each push. The callee
runs its own bounded loops. The caller does not run them under a new
loop limit.

The [nested reference query](../examples/lists/nested_ref) starts with
an empty list of syntax nodes. Its outer loop follows aliases. Each round
first scans the list, returning false on a repeated node, then pushes the
fresh node. When the test of the outer loop does not read the list, the
two readers can still give the scan the same limit as the outer loop.
Both limits count one more round than the number of nodes. Exhaustion
faults. The proof shows that each miss consumes one unused node, so even
a cyclic chain finishes. The [entry condition](../examples/lists/nested_ref/conditions.json)
bounds the starting index and links through nodes, types and symbols,
allowing negative sentinels. Only type names need a valid symbol index.

A manual proof for a query with a local list or a loop that updates
table cells without calling other functions can import
`./LoopAgreement.bend` and forward `translation` to it. A conditional
resize after the scan uses the same loop proof as the cell writes. The
[generator](../proof_loops.py) supplies the induction for agreement of
the source and model, and the machine proof if no `BACKEND.bend` was
provided. The manual proof still supplies totality and an input
satisfying the entry condition. Full replay regenerates the helper and
any derived backend, and compares their hashes.

### Loops that write a record

A record that a loop writes is one more value that changes from round to
round. The [generator](../proof_loops.py) finds the statement about the
remaining rounds, as for a query. A field that a loop counts down needs a
fact beside it. The index of the table is always below the rounds that are
left, so its last value is never read, and any other counter may pass zero,
because it cannot reach the least signed word in the rounds that are left.
[`Falling.bend`](../src/Falling.bend) proves both. The entry condition must
say that the counters start at zero or above.

A loop may also store into fields of existing table rows. The changed table
is then a new value in every round. The generator keeps the fact that its
number of rows stays the same, because later bounds checks depend on it.
[`RowEdit.bend`](../src/RowEdit.bend) proves this for each store.
The 32-bit arguments of such a function are words of 32 bits, as in other
functions that [store rows](trust.md#updates-of-one-record-in-any-order).
A loop that never uses its counter as the index of a table and a push in a
loop are not supported.

Such a function may read other records beside the one that it writes, in any
order of the parameters. Each record has a type of its own, and the proof
assumes that they lie apart in memory. So a caller must not pass a row of the
written table as a `const Row&`. The function may also return one
number or Boolean. The model then gives a pair of that answer and the record,
and `looped_answer` in [`Wasm.bend`](../src/Wasm.bend) reads both from the
last state: the number from the stack and the fields from the memory that the
code left. A name for a row, as in `let row: const Row& = g.rows[i]`, is
refused if a statement behind it in the same block changes the written record,
because the model reads the row only once. This also refuses some programs
that change another field or table.
`life_nearest_recursive_slow` marks the rows of a chain and returns its end.

A loop may remove a row by lowering the used length and copying the last
used row over the removed one, as in `n--; xs[i] = xs[n]`. For a table of
numbers this is one load and one store. For a table of rows the compiler
emits `memory.copy`. The interpreter accepts it only between two rows of the
same table whose addresses were made with a bounds check, only for exactly
one stride, and only if the columns that the proof lists fill the whole
stride. A row with padding or with a column that the proof leaves out is
refused, because the copy would change bytes that the model doesn't show.
The source model reads every column of the copied row from the table as it
was before the store, and then stores them one by one. The replay check lists
every column of such a table and compares both sides of the assignment with
the table's field. A copy of a row between two tables is refused, and so is
a copy through a name for a row. For a table of numbers the replay check
looks at the field on the left side and the type of the right side. Which
value the right side reads is checked by the second capture of the recorded
rows, as everywhere. Both rules hold only if the function, or one that it calls
for its effect, has a loop.

When a function has several loops, the source model gives the record
behind each loop a value of its own, which the later statements read. The
limits of later loops come from the record as it was at the start of the
function. As above, a limit that is too small can only lose an answer.
`opt_kill_sym_only` has five loops of this kind.

A function may also call another function whose loops write the same
record, before, between or behind loops of its own. The called function is
read again from its own source and code. Its later loops, too, take their
limits from an earlier version of the record: the one at the start of the
caller if the call passes the record that the caller writes, else the one at
the call. The tables keep their rows in all these loops, so both have the
same number of rows. A loop of the called function that moves through a table
of another record names the input that it comes from. The caller may also
copy a row behind the call.
`opt_kill_ref_indices` calls a function with loops behind its own loop.

If the called function has an entry condition, the caller's proof shows that
it holds at the call. For a call behind loops the generator keeps the rest of
the program behind each loop as a variable, because the kernel would
otherwise run a round of every loop to compare two programs.
`life_body_or_globals` in the [compiler plan](../examples/compiler.json) sets
bits of a table in this way, and `opt_mark_guard_pos` marks the rows of a
symbol. The
[examples](../tests/loop_writers.py) run each function on concrete records,
and its compiled code with one changed instruction. They also change the
recorded source of a row copy and check that the replay refuses it.

### Rounds with several parts

`looped_run` in [`Wasm.bend`](../src/Wasm.bend) runs a function that is read one
statement at a time. The plan step `Turns` lets each round of a loop open several
parts of the record. `Round` marks the point between two rounds. There the machine takes the
next copy of the body from its list and starts to count its own steps again, so only
the number of copies limits the rounds. `settled_round` drops what the locals showed
of the last part.

The [generator](../proof_loops.py) proves a law about the rounds that are left. The
compiled code and the source program stand in this law as variables, each with an
equation that says what it is. A proof about one round then compares only what the
round changed, and never runs the rest of the function.

A power of two of 64 bits that is compared at once is a number for the decoder,
even if it has the form of the address of an empty view.

[Small functions](../examples/loop_writers/turns.goose) add a row in the last round,
follow a chain, and change a table and a field in every round. The
[tests](../tests/loop_turns.py) run them on random records and change the compiled
code and the recorded numbers of new rows.

### Several written records

A function that is read one statement at a time may write several records,
such as `check_binding_push(c: Checker&, list: CheckList&, value)`, which adds a
row to one record and stores its place in the other. Each statement
updates the record that it names, and the model gives all written records, in
the order of the parameters, after the returned number if there is one.

`run_joined` in [`Wasm.bend`](../src/Wasm.bend) keeps the machine for one record.
Its list of fields holds the written records one after the other. The fields
of a later record start behind the last byte of the ones before it, both in
their offsets and in their numbers, and its local starts at that offset.
`split_records` takes the result apart again. [kernel.py](../trusted/kernel.py)
takes each field's offset and the length of each record from the archived
declarations.

In this list an address that runs over the end of one record reaches the next
one, which doesn't have to stand there in memory. [reach.py](../trusted/reach.py)
therefore follows every record address through the compiled code, also into
the helpers that the machine enters. The address may be moved by a constant,
loaded from, stored to, compared for equality, copied, and passed on. Every move and
every access has to stay in the bytes of its record. All other uses are refused.
The compiler and each replay run this check. [Its test](../tests/reach.py)
compares it with a separate model on random bodies.

Each record has a type of its own, and the proof assumes that they lie apart in
memory, with all their arrays. A caller must not pass a row of one written
record as another record.

The function may call others that write some of these records. The model
of the called one gives the records that it writes, and they take their places
among those of the caller. A record can't be handed on twice, or once to
write and once to read. A loop may only change locals there. `run_joined_looped` runs
such a body with a limit for each loop. The walk of `reach.py` takes the page
resolver as a function that gives back its argument, if the receipt assumes that
no page is mapped. A loop that changes a record is refused beside several
written records.

One byte buffer of the written records is open for more bytes, and it may lie
in any of them. The receipt numbers it like every other field, behind the
fields of the records before its own.

A called function can be inlined or stay a call. In a real call the machine
passes on the address of the record, also when it is a later one of the joined
records. A scalar may precede the record that a writer gets. For example,
`called` passes the new count first and the book second to `save`. Both
calls to `save` disappear at `-O2`, but the code still saves and restores
the list of forwarded addresses. The verifier checks that global 11 starts
at zero and the receipt assumes an empty list on entry. A function that
is known by its own proof can only get the first record, or the text
of any of them.
[Small functions](../examples/two_writers/pairs.goose) let an array of either record
grow, exchange numbers between two arrays, return a number, call a
function that is too large to be inlined, and write a text that belongs to the
second record. The
[tests](../tests/two_writers.py) change the compiled code and the places of the
records.

## Integer reads

`make words` checks the compiled integer readers against a
[bytewise specification](../src/Endian.bend). A 16-bit read must load
two bytes in bounds, shift the high byte by eight and OR it with the
low byte. Either evaluation order is supported. A signed 16-bit result
uses `i32.extend16_s`. For 32- and 64-bit integers the ABI directly
carries the bit pattern.

The evaluator retains the width of an unsigned value and recognizes
only the matching half-width shift, disjoint OR, and redundant masks.
[Bits.bend](../src/Bits.bend) proves the arithmetic used for those
operations under the usual input width assumptions. The runtime tests
call the captured body at unaligned addresses and at the end of memory,
compare the result with JavaScript's `DataView` and check all memory.

A longer chain such as `a | b << 8 | c << 16 | d << 24` is a sequence of
disjoint joins when every operand is widened from a narrower unsigned
type and every shift equals the number of bits already gathered. The
source capture checks those widths and counts. The Wasm evaluator tracks
the same bounds on the partly assembled word. Two `u32` halves of a `u64`
may also be written with the upper one first, as in
`(high as u64) << 32 | (low as u64)`. Any other shift stays an
ordinary OR in the source, or has no rule in the evaluator.

## Floating-point payloads

The binary readers use `gs_f32_from_bits` and `gs_f64_from_bits`.
The IR capture checks the literal external symbol, argument and result
types. The Wasm proof tracks the width and payload through
`f32.reinterpret_i32` or `f64.reinterpret_i64`, both in calls and after
inlining. It requires the exact payload on return, even for NaNs.

The [runtime comparison](../tests/wasm.mjs) imports the compiled reader
into a small second Wasm module. It converts the result back to integer
bits there, before a JavaScript conversion could change a NaN.
The cases include negative zero, infinities, a subnormal value and
quiet and signaling NaNs with nonzero payloads.

## Addressing memory

The [memory proofs](../src/Memory.bend) cover a packed slice and an i64
index. The interpreter retains the slice and the full index when it sees
the two `i32.wrap_i64` instructions, `i32.add` and `i32.load8_u`. It
requires the load to be in the original slice. This is stronger than
the engine's check against the end of linear memory.

- `absolute_load` proves that the sequence agrees with indexing the
  full memory at the base address plus the index, with that same slice
  check, for arbitrary bytes before and after the slice.
- `load_in_bounds` and `effective_address` show that a successful load is
  within the slice and that its address is below the memory limit.
  At a limit of 2^32 this excludes truncation and wrapping on that path.
- The ABI assumes the supplied bytes occupy the specified immutable
  memory range and the base address plus length is at most 2^32.

## Records as bytes

[FlatMemory](../src/FlatMemory.bend) states what the Wasm standard says
about loads and stores. Memory is a list of bytes, a number is stored
modulo its width with its low byte first, and an access that ends after
the last byte traps and writes nothing. It proves that a load returns
what was stored at its address and that a store leaves every load outside
its range unchanged.

[RecordMemory](../src/RecordMemory.bend) relates the model's records to
such bytes. A record at `base` is `Placed` in memory if every number and
Boolean fits its width and a load at `base + offset` returns it. A pointer
to a dynamic array header is the number of its address. A packed slice is
two 32-bit words, its address and its length. An array header inside the
record starts with the same words, and its tag at offset 20 must be zero.
`Placed` says nothing about its other words or about the elements.

- `current` and `fixed` give the exact result of the model's `i64.load`
  and `i32.load8_u` steps on a mutable and a constant record, and
  `current_part` and `fixed_part` that of its 16-bit and 32-bit loads. A
  number is pushed only by the load of its own width. `find` proves that
  memory holds the same number at that address, for a pointer equal to
  `base`.
- `write` gives the exact result of the model's `i64.store` and
  `i32.store8` steps. `store` proves that if the model doesn't trap, the
  store at `base + offset` doesn't either, and the next record is placed
  in the new memory. The fields must not overlap, which `separate`
  computes from the layout.
- `current_field`, `fixed_field`, `fixed_part_field`, `write_field` and
  `write_next` say the same about instructions with a static offset.
- `alike` shows that a store keeps the layout, and `grow` that a record
  stays placed when bytes are appended to memory. The other effects of
  `memory.grow`, such as its result and its limit, aren't described.

These laws cover a record of the machine state `Editing` or a constant
record without an array that is being appended to. They assume that the
list holds bytes, so its elements are below 256, and that addresses fit
u32, which holds for every address inside a 32-bit memory. `gooxedo bytes`
below uses the laws about loads from constant records. Not covered yet:

- the words of an array header inside the record that `i32.load` reads,
  other than its tag (`fixed_tag`, `current_tag`);
- 16-bit and 32-bit stores;
- 32-bit loads with a static offset from a mutable record, and from a
  constant record for offsets above 16 or while a buffer or table is
  being written;
- 64-bit accesses with a different alignment hint;
- records that end in a single word (`Position`) or contain host writes,
  several writable records, and calls;
- a field after -1 was stored in it, which the model can't load or replace.

[FrameMemory](../src/FrameMemory.bend) describes the bytes that a function
which builds text keeps in its stack frame. The model records them as a
chain of writes at offsets from the outermost function's incoming stack
pointer `base`, and `replay` applies these writes to memory.

- `write` gives the exact result of the stores listed in `Save`, which are
  `i32.store8`, `i32.store16` and `memory.fill`. `copy` does so for a
  `memory.copy` within the frame.
- `replayed` proves that the new chain describes memory after the same
  bytes are stored at `base + offset`, and `reserved` that this doesn't
  trap. `engine` shows that a numeric store in an engine writes the same
  bytes if they are the number's digits, so for bytes below 256.
- `read` gives the exact result of a load of two or eight bytes, which is
  a fault if one of them was never written. `loaded` proves that memory
  holds the bytes that a load or copy reads.
- `resized` shows that moving the stack pointer changes no byte.

These laws assume that `base` plus the frame's size is inside memory,
which the emitted stack check enforces, and that nothing else writes to
the frame, also not to a part that was freed and allocated again. Every
store stays inside the frame, so by `frame` in FlatMemory the rest of
memory keeps its bytes. Not covered yet are copies of a string constant,
`i64.store` and the clearing loop, and frames that hold rows, records or
table columns. The output buffer isn't described either.

[TableMemory](../src/TableMemory.bend) describes a read-only table as rows
that lie one stride apart, each with the bytes of its observed columns,
and a byte slice as consecutive bytes. The assumptions on bytes and
addresses are the same.

- `indexed` gives the exact result of the step that adds a scaled index to
  the base of a table. It fails unless the scale is the stride and the
  index is in range, and otherwise points to `base + index * stride`.
  `indexed_byte` does so for rows of one byte. `select` proves that memory
  holds the row with that index there.
- `column`, `column_field`, `column_part` and `column_part_field` give the
  exact results of loads from a row. By `find` in RecordMemory, memory
  holds the same number. A Boolean column must hold 0 or 1.
- `byte` and `byte_first` give the exact result of loading a byte of a
  slice, and `character` proves that memory holds it.

Not covered yet:

- tables that the function writes, and pointers into other tables while it
  writes a table or a buffer;
- the narrowing of a signed index;
- the header behind a pointer to a dynamic array;
- a law that joins a descriptor's address and length with the table or
  bytes at that address.

[The test](../tests/flat_memory.py) compares loads and stores of the
byte memory with Node's engine, checks an example and breaks the definitions.

```sh
python3 tests/flat_memory.py
```

### Function results on bytes

A receipt says that a function's Wasm body gives the source's result when
it runs in the model, where a record is a list of fields. `gooxedo bytes`
adds that the same body gives that result on a memory of bytes.

```sh
./gooxedo bytes build/proof-abc/receipt.json
```

It takes Wasm receipts, or a module receipt for all of its functions. For
each one it checks the archive, proves the theorem `on_bytes` beside the
archived proof and rechecks everything with the kernel. It writes no new
receipt. Functions that it doesn't cover are listed with the first reason,
which is `a proof` if the body can be written down but its proof fails.
That is normally because the checker below refuses the body.

[ByteMachine](../src/ByteMachine.bend) is a second interpreter of the same
instruction terms, whose encoding the receipt compares with the compiled
module. Its operands are plain i32 and i64 numbers and its memory is a list
of bytes, so it knows nothing about records or pointers. An instruction
without a rule makes the result `Unknown`, never a value or a trap.

[ByteModel](../src/ByteModel.bend) proves once, for every body made of its
instructions, that both machines agree. `follows` says that its own
interpreter gives the model's result, and `carries` that the byte machine
stays in the matching state. `refined` combines them with a receipt's
execution theorem, for a body whose paths all have a meaning on bytes.
[ByteCheck](../src/ByteCheck.bend) decides that. It goes through a body
with a kind for each local and operand, and `accepted` proves that it never
accepts a body with another path. For a loop it looks for kinds that hold
at the start of every round, and gives up after four attempts. `proved` uses both, so a new receipt
needs no proof of its own. For a function it states:

- if every record, array and slice argument is in memory, with the headers
  and rows behind the record's array pointers, and memory has at most 2^32
  bytes, and the source gives a value at the receipt's modulus, then the
  byte machine returns that value and leaves memory and the stack pointer
  unchanged;
- the byte machine may start each loop as often as the model may, which is
  ten times or once more than the receipt's table has rows, or more often;
- if the source faults, nothing. The receipt separately proves that the
  source function doesn't, under its preconditions if it has any.

It assumes, as the receipts do, that the list of moved arrays (global 11)
is empty. [byte_machine.py](../trusted/byte_machine.py) writes the body and
its arguments in the terms of ByteModel. The kernel compares them with the
receipt's own `Target.bend`, and the command compares the whole statement
in the kernel's input with one built from the receipt's execution law. A
second statement, `same_arguments`, says that the arguments in the premise
about memory are the ones in the receipt.

A header holds the address of the rows, their number and a zero in its last
word. For the rows, only the columns that the receipt names are described,
but in every row, also in those that the call never reads. The byte of a
Boolean has to be 0 or 1.
The proof shows that a row's address doesn't wrap, because the row is in
memory. That needs at least one described column.

Not covered yet are loops inside loops, loops whose limit isn't one of the
two above, recursion, functions without a result, stores and
records that the function writes, slices of bytes, arrays inside a record,
16-bit fields, tables whose rows are one byte wide, and several
instructions, such as 64-bit addition, 64-bit shifts to the left and
division. At -O2, 73 of the planned compiler functions pass so far, and
10 of them have loops.

[The test](../tests/byte_machine.py) compares 3,000 seeded programs on the
byte machine and in Node's Wasm engine, including loops and calls. It
checks traps and, on returns, the operand stack, stack pointer and that
the machine kept the same memory list. A test copy of the compiled model
uses [BigInt arithmetic](../tests/wasm_rules.py) so the comparison includes
wrapping subtraction and negative i64 results. It compares all 64 bits
even when a JavaScript Number would lose the low bits.

The test also runs the original evaluator on the same inputs. Bend's
compiled Nats stop at 2^48 − 1, so this second comparison covers only
the programs that fit. It checks sign extension at smaller widths too.
Both evaluators use shortcuts for halving, the lowest bit, subtraction
and the length of memory. These finite engine comparisons leave the
general correspondence to standard Wasm open.

The test also breaks definitions and proves seven receipts on bytes. Five are functions
of the compiler (`SELFHOST` must be set), and three of those have loops.
For one receipt it also gives a concrete memory that meets all premises and
derives the returned number.

```sh
python3 tests/byte_machine.py
```

## A mutable record

The `Reader&` overload takes a Wasm32 address. The verifier checks the
compiler's field offsets and sizes. It expects a 16-byte record with the
packed slice at offset 0 and the i64 position at offset 8. The caller must
supply a valid, exclusive record disjoint from the slice. The interpreter
tracks the position as a cell shared by nested calls. It recognizes the
typed field loads, addition and store, and includes the final cell and
byte buffer in its observation. An addition beyond the length faults
before its result can be used or stored.

The [execution proof](../examples/reader/BACKEND.bend) keeps the success
and failure states abstract while proving the branch conditions by
induction. It then uses the source contract to show that both the result
and the final record agree. The kernel checks that these branches are
exactly the behavior of the quoted instructions. At `-O0` this includes
calls to `read_u8` and `advance`. At `-O2` both are inlined.

The record model assumes the specified layout and interpretation of
64-bit memory operations. The runtime test compares every byte of linear
memory with the expected post-state, including unaligned records and
records at the end of memory.

### A mutable word

The [cache readers](../examples/cache/get) update an i64 through its
address. The evaluator keeps the cell separate from the byte slice, and
its address is an arbitrary variable in the theorem. Every load and
store has to use offset zero of that address. The observed result pairs
the returned values with the final word, on early returns too. The
caller must supply a cell disjoint from the slice. The
[runtime test](../tests/byte_cursor.mjs) reads each input again through a
`DataView`, with unaligned cells and inputs, and compares all bytes around both.

[`cache_expect`](../examples/cache/expect/BACKEND.bend) compares a slice at
that word with a second slice in an inlined loop, then stores the moved
word. Each exit of the loop runs the rest of the function, so the theorem
for one trip already ends in the function's two results.

In [`cache_parse_uint`](../examples/cache/parse/BACKEND.bend) the word also
drives a loop. The evaluator allows one trip per byte of the slice plus
one, and faults if the loop needs more. [`driver_number`](../examples/driver/number/BACKEND.bend)
keeps the word in its own eight-byte stack frame, with the reader inlined.
A full-width store at offset zero of such a frame is accepted while the
frame holds nothing else. The frame must be released before the result
is observed. The [runtime test](../tests/decimal_text.mjs) decides each
number with unbounded integers and compares the surrounding bytes.

[`driver_size`](../examples/driver/size/BACKEND.bend) inlines both readers.
Its loop walks over the subslice. The evaluator takes the trip limit
from the whole text that enters the function, since a subslice is never
longer. The source capture carries that limit up through each caller
that passes the text on. The range check shifts the largest i64
right by 0, 10, 20, 30 or 40. The evaluator keeps such a value as a
limit with fewer bits, never as a written-out number.

### Bytes of a floating-point value

[`float_bits`](../examples/floats/bits/BACKEND.bend) stores an f64 in its
own stack frame and reads it back byte by byte. The evaluator for such a
function keeps the frame apart from any record. The frame holds a list of
bytes, starts empty and must be released before the result is observed.
`f32.store` and `f64.store` write the bytes of the bit pattern, and a
load or store outside the frame faults. A loop over the bytes gets 17
rounds, one more than the longest loop the source capture accepts. The
[runtime test](../tests/float_bits.mjs) passes 1,171 bit patterns through
a Wasm adapter, with NaN payloads, and checks that the memory below the
stack pointer does not change.

The [setters](../examples/floats/setter/BACKEND.bend) of tokens and nodes
inline that function and store the bits in an integer field. One proof
covers both. Their test checks the 248 bytes on
either side of the field.

The writers of [f64](../examples/floats/double/BACKEND.bend) and
[f32](../examples/floats/single/BACKEND.bend) constants copy the frame to
the output buffer after an opcode. Their evaluator keeps the frame and
the output in one state, as for other writers. The reservation counts the
four or eight bytes of the array. The f32 writer converts its argument
first, so its theorem requires a number that is not a NaN.

### Whole blocks and a tail

[`cache_sp_bytes`](../examples/cache/bytes/BACKEND.bend) mixes a byte
slice into a five-word record. The compiled code keeps the record in
locals while it reads whole blocks of eight bytes, stores the five words
back, and then packs the remaining bytes in a second loop. Each load in
a trip has its own bounds check. The evaluator allows one trip per byte
plus one for each loop. The cursor may wrap in Wasm, so the proof tracks
it as eight times the number of trips, modulo 2^64.

The proof cuts the code into short parts at points where the operand
stack is empty. Each value that a part computes is a variable in the
next part, so no step repeats earlier arithmetic
([`SpongeStage`](../src/SpongeStage.bend) joins the parts). The
[runtime test](../tests/cache_round.mjs) covers lengths 0 to 17 and
longer texts at unaligned addresses, with a word counter that wraps.

## Linking a row and changing the endpoints

[`W.run_links`](../src/Wasm.bend) executes the quoted control flow with
separate storage for one table and the list endpoints. It resolves
endpoint loads against the latest stores, checks the scaled index and
requires a full-width store at an observed column. It accepts a single
row edit and rejects another edit, an unknown column, a mismatched
stride or an unsupported access. The append path must publish one
complete row, advance the cursor and restore the stack. A live loop
backedge is outside this rule.

The [source and backend laws](../examples/links) also run on a small
Goose library. Its node stride is 32 bytes and its link offset is 24.
The compiler's node stride is 64 bytes and its link offset is 32.
Both use ordinal six. Run the following to rebuild the example and
test a changed field store against the original laws.

```sh
python3 tests/list_links.py
```

Pass the compiler's `module.json` path to the same test to exercise
both compiler bodies. It checks the complete memory page outside
scratch and requires the proof to reject changed IR and re-encoded
Wasm bodies.

## Appending beside a mutable slice

[`W.run_append`](../src/Wasm.bend) covers a record that owns one growing
array and one fixed mutable slice. It keeps the record fields and the
array's reservation in two separate states. An address computed from the
receiver or the slice can only reach the first. The [reserved
row](#record-tables) can only reach the second. The array accepts one
complete row per path and then its new length. Any other store into it
fails.

The [prescan edge writers](../examples/codegen/scan-edge) choose between
the two effects with a worker flag. A worker records a patch and leaves
the array alone. The main thread appends an edge and leaves the patches,
the counters and the overflow flag alone. An edge is either one
narrowed `i32` of four bytes or a [24-byte record](../examples/codegen/scan-capture-edge)
copied from the frame. The capture edge ends with a default cursor of -1.

The entry reserves the row. A caller cannot nest this effect yet, since
that needs a reservation for every call. [Live tests](../tests/scan_edge.mjs)
compare the whole page for arrays with no spare row, one spare row and
the last row in use. Without space the body aborts before it changes
the record or either array.

## Errors reported to an unproved function

Many functions end by passing an error to `diagnose`, whose body has no
proof yet. [`W.run_reported`](../src/Wasm.bend) runs such a body up to
that call. The decoder quotes the call as `DeadCall`. This runner accepts
it once, with the leading record as the first operand, no open frame and
no pending store. It records the token
and the bytes of the message. The unproved function can change any memory, so
only constants, locals and branches may follow. A later load, store, loop or
call of an unproved function faults.

The source model lists the same event. Its result is the pair of token and
message followed by `True`, or `True` alone when nothing is reported. A
function with an `i64` result returns it beside that trace. The result has to
be a constant or a local when an error is reported. The caller itself only
reads its record.

The path search proves the agreement of source and target on its own, also
beside a manual proof of the source laws. [`region_sum`](../examples/reports/region_sum)
needs such a proof: its guard `left > MAX - right` excludes the overflow of
`left + right`.

A caller can build one local `u8[>..]` from an empty initializer and a
sequence of borrowed byte slices. The readers keep the local out of scope
while reading those slices. An `if` can test the current length and append
more slices in either arm. Each guard binds the prefix once, so nested
guards and statements after a branch see the text produced on that path.
Only the final report can borrow the whole text as a slice. It can also
use the length as the token. In
[`diag_tok_err`](../examples/reports/diag_tok_err) the message consists of
the prefix, the bytes of `token_text(p, name_tok)` and the suffix. A missing
name contributes no bytes. For a present name, the
[entry condition](../examples/reports/diag_tok_err/entry.json) requires
ordered offsets within the source text.

[`validation_extern_diagnostic`](../examples/reports/validation_extern_diagnostic)
appends the function name and adds a parameter name only when the
parameter index is nonnegative. It then appends the reason and reports
the function's token. The
[entry condition](../examples/reports/validation_extern_diagnostic/entry.json)
checks the function node on every path and the parameter node only on
the selected path. In each lookup, a missing token contributes an empty
name. A present token needs a valid span. The borrowed `u8[:]` reason can
view the record's data because the only writes build the private text.

[`W.run_text_report`](../src/Wasm.bend) keeps the 24-byte header in a
private frame. The usual minimum scratch reservation is 48 bytes. The
caller also supplies a separate free channel with enough space for every
appended byte and its 16-byte control block. As for local arrays,
`OpenList` and `ListReady` check initialization. Each `AppendText` quotes
the inline checks for a contiguous array, length overflow, channel bounds
and page capacity, the byte copy from the same packed slice, and the two
stores publishing the cursor and length. The encoding proof covers those
instructions and the failure paths. They cannot fail under the caller
conditions. Even an empty `memory.copy` checks its source address. The
decoder and the independent kernel audit both check empty literal addresses
against the initial memory size. A packed message from before the last
append cannot stand for the final text. The trace takes the message while
the channel is live. If the reporter returns, the epilogue must restore
the channel and frame without reading memory again.

Such a theorem says when an error is reported, for which token and with which
message. It says nothing about the effect of `diagnose`, so it is incomplete.
Its receipt names the open call under `assumes`, and so must its plan entry.
[`examples/open_calls.json`](../examples/open_calls.json) lists these
functions apart from the compiler plan:

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/open_calls.json \
  --coverage "$SELFHOST" --wasm -O2
```

- A request without `"assumes": "diagnose"` is refused, and a batch cannot
  hold both complete and incomplete proofs.
- The batch counts them apart, as proofs for inputs that reach no unproved call.
- `--check-group`, `--check-calls` and the coverage manifest refuse them.

[Its test](../tests/open_calls.py) checks each of these, and rejects changes
to the source, the receipt, the target and the compiled body. Once `diagnose`
and its callees are proved, their callers need a proof with its real effect.

## Printing beside a record update

[`W.run_traced`](../src/Wasm.bend) runs a record update whose body also
calls a stream import. Each `WriteBytes` appends its import index and
byte view below the last observed field. No address of a field reaches
these entries. The result is the usual record of observed fields with
the trace as one more field. A body with an unread view or an unknown
import index faults, and `W.run` faults on any trace.

The [option setters](../examples/options) compare a text with up to
nine static names, each through an inlined copy of `same_bytes`.
[`RecordCompare`](../src/RecordCompare.bend) proves this copy with a
mutable record in local zero, and the store and diagnostic arms.
[`OptionChain`](../src/OptionChain.bend) proves any chain of such names
by induction. [`OptionSource`](../src/OptionSource.bend) does the same
for the source. A setter supplies its list of names, addresses and
values. [Live tests](../tests/option_setters.mjs) read these from the
source text. They compare all memory after each call, including every
other option, and check that the option is still unchanged when
the message is written.

## Returning a record

[`reader`](../examples/reader_init) either returns two i64 values or
writes both fields into a caller-provided record and returns its address.
The checked Wasm signature determines which convention applies.
An indirect result needs 16 writable bytes disjoint from all inputs.
Both words start uninitialized in the model. Observation requires the
original result address and both fields.

Other functions return a [record with any number of scalar fields](../examples/built_records/records.goose).
The caller supplies its address as the last argument. `run_built` starts
with every field unset. A field keeps its declared offset and width until
its first store, and a store with another width, into the middle of a
field or outside the record fails. The result must be the same address,
and a field that was never stored makes the answer a fault.

`looped_built` runs the bounded loops of a query with that same result
address. A whole-row return copies a row of the input table to the
unset result. Both addresses must point to the start of their records.
The byte count must equal the row stride and span every field in order,
with matching offsets and widths. The [machine tests](../tests/FitCases.bend)
cover short and long copies, misplaced addresses and missing fields.

A function can also copy a record into its frame, change the copy and
return it. The frame then starts with that record. `run_drafted` gives
the frame the same unset layout, checks that the record fits, and moves
whole records only by a `memory.copy` of exactly the record's size. A
load or store in the frame must meet a field at its offset and width. The
frame must be released before the function returns. All locals of the body
exist from the start with an unknown value, so a branch that skips an
assignment leaves the same list of locals as one that makes it.

The capture accepts one such local. Every statement of the function
changes it, or is an `if` that does, and the last one returns it. Loops,
calls, a second local record, nested records and 16-bit fields are
refused, and so is every write to anything else. The proof has one short
lemma for each statement, with the code and the program behind it left
open, so its size grows with the number of statements and not with the
number of paths. [`proof_drafts.py`](../proof_drafts.py) writes these
lemmas, and [Drafts.bend](../src/Drafts.bend) joins them. The compiler's
`life_isl_make_alt`, `life_merged` and `life_isl_shift_val` are proved this
way. The [tests](../tests/built_records.py) forge layouts, change the
compiled code and call every function in a real engine. See the
[assumptions about the result address](trust.md#the-address-of-a-returned-record).

[`subreader`](../examples/subreader/BACKEND.bend) also returns a success
flag and updates a parent cursor. In the tested builds the compiler
uses 32 bytes of temporary storage at `-O0` and 48 at `-O2`. The interpreter
represents addresses relative to the incoming value of global 0.
The caller supplies 48 disjoint writable bytes from that address, ending
at or below global 10 and within the current memory. Memory must have
fewer than 65,536 pages so its size in bytes fits in a u32. These bounds
justify the comparisons in the prologue. A path that needs
`memory.grow` faults in this model.

Every store and 16-byte `memory.copy` must fit in the active frame or
output record. A copy reads both initialized words before writing either.
The proof checks restoration of global 0 and leaves scratch contents
unspecified. Runtime checks prefill the output with nonzero bytes,
read the actual global before and after each call, and compare all
linear memory outside the reserved area.

## An exclusive record and an i64 slice

The [event writer](../examples/lists/prep-event/BACKEND.bend) passes
the record address and a packed slice. The low 32 bits of the slice
give its base address and the high 32 bits give its length in words.
`W.run_loan` keeps independent state for each argument. The record
pointer selects its projected fields. The slice pointer selects one
table with eight bytes per element. A return must restore the stack
and supply both values, including the complete table on an overflow
path. An unsigned bounds failure on the store is a fault, even when
the signed source comparison allowed the store to be attempted.

Call `checkWritableSlice(receipt, memory, record, slice)` from
[receiver.mjs](../tools/receiver.mjs) with the actual Wasm arguments
before calling a verified function. It checks that both ranges fit
and that no live row overlaps any byte of the record. An empty slice
uses no bytes. The caller must also establish exclusive access and
meet the function's entry condition.

## Updating several slices of one record

`run_mixed` runs a function that writes scalar fields and rows of several
slices of one record, such as
[`opt_collect_fact`](../examples/optimizer/collect-fact). The record, its
slices and a scratch frame under the stack pointer are separate places.
The function can build a row in that frame and copy it over an existing
row. The copy is accepted only if the cells written before it fill the
row without a gap. One loop at the top level can search a table of slots,
with at most one visit for each row and one more. A run that needs
more visits is a fault. A normal return requires the restored stack
pointer and an empty operand stack.

[`opt_collect_dep_val`](../examples/step_writers/opt_collect_dep_val.json)
updates the dependency list in the same collector. The procedure runner
projects `slots` for its length alone. A repeated value leaves the
projection unchanged. For a new value the collector records `last_dep`.
With no slots it appends to `dep_edges_vec` and reads the new length
back into `dep_used`. Otherwise it sets `overflow` on a full slice or
stores at `dep_used` and increments it. Only this last path requires a
valid index and a safe increment.

The packed slice `dep_edges` stays at its original address and length.
Its `SliceAt` marker points to the current rows in the open record.
The vector has a separate header and arena with space for one more i32.
The record, both slices, vector rows, free space and arena metadata
must be disjoint. The [runtime test](../tests/step_writers.mjs) compares
all memory after calls on each of the four paths.

The compiler inlines this update in
[`opt_collect_name_owner`](../examples/step_writers/opt_collect_name_owner.json).
The caller returns early for a missing symbol, the current owner, or a
negative or out-of-range owner. A negative entry in the owner's
`fn_to_idx` map also leaves the collector unchanged. For a nonnegative
entry `oi` the writer receives `-1 - oi`. The condition checks the
subtraction and i32 conversion on that path only. The map, symbol
table and writable storage must be separate.

The compiled comparison with `last_dep` has the i32 load above the
wrapped i64 expression on the stack. For `i32.eq` and `i32.ne` the
interpreter compares the loaded word with the low 32 bits of that
expression in either operand order. The [tests](../tests/collect_name_owner.py)
check both orders with nonzero high bits.

[`opt_collect_name`](../examples/known/opt_collect_name.json) keeps a
reference to `nodes[node]` while the inlined dependency code can change
the record. Its packed read-only slices are disjoint from all written
storage. The interpreter marks their row pointers `ReadOnly` when it
opens the record for editing. A change of part preserves those pointers
and discards old pointers to mutable rows. The
[tests](../tests/collect_name.py) check both outcomes.

The caller can visit the dependency code, the fact collector, both
or neither. It passes the symbol, both written flags and a zero call
increment to `opt_collect_fact` only for a linear move with a
nonnegative symbol outside a dependency-only pass. The
[call check](trust.md#calls-that-use-the-called-functions-own-proof)
needs the separate proof of that body in the same archive.

## Updating an existing byte

[`life_mark_set`](../examples/lifetimes/mark) takes an exclusive
`u8[>..]&` and an i64 index. The [law](../examples/lifetimes/mark/LAWS.bend)
allows a store only for a positive index strictly below the length.
It writes one even if the old byte was nonzero. The unoptimized body
also checks the unsigned bound. The [execution proof](../examples/lifetimes/mark/BACKEND.bend)
handles that extra branch and its elimination at `-O2`.

The live, unaliased 24-byte header contains the data pointer and inline
u32 length at offsets 0 and 4, with a zero length tag at 20. The
initialized bytes must fit in linear memory without address wrap and
be disjoint from the header. Each element represents a byte. These
are Wasm entry assumptions. No allocation or free space is required.

The machine exposes the packed header only when the writer has zero
reserved growth. It retains the full index across `i32.wrap_i64` until
the store checks it against the u32 length. Thus a large index cannot
silently alias a smaller one. In [Store.bend](../src/Store.bend),
`indexed_store` relates this step to a single byte replacement at
`base + index` in flat memory for arbitrary surrounding bytes.
`same_size` proves that the length stays fixed. The runtime tests compare
the complete memory after each call, including at the last byte of
memory. The proof does not cover changing the allocation or storing
through a live alias.

## Appending bytes

The [binary writers](../examples/write.json) mutate an ordinary
`u8[>..]&` array. The sole observable result is the post-state. The
Wasm interpreter starts with the same arbitrary prefix as the source.
It tracks three changes independently, the bytes added, the increase in
the array's length and the advance of the allocator cursor. A successful
return requires an empty operand stack and exact agreement of all three.

The Wasm32 entry conditions for these functions are as follows.

* The header occupies 24 bytes. Its length is inline at offset 4, its
  arena pointer at 8 and its length tag at 20 is zero.
* The arena cursor at offset 0 of the control block points just past the
  original bytes. It is at or above the arena floor at offset 8.
  The region has at least `spare_bytes` writable bytes before the control
  block. For the library writers it equals the width of the field.
  A writer that appends a slice additionally needs the length of each
  parameter listed in `spare_lengths`, once per occurrence. Both parts
  of the reservation are checked in the kernel input.
* The header, payload reservation and control block are disjoint, live
  and inside the current memory of fewer than 65,536 pages. The explicit
  address arithmetic checks apply to every prefix satisfying these bounds.
* There are no active header publication channels. Global 11 is zero.
  Gooxedo quotes the compiler-supplied publication helper and follows its
  actual nested loop exit. A taken back edge in that helper faults.

The model admits a payload store only at the next unused byte within
the reservation. [Store.bend](../src/Store.bend) proves that a step there
corresponds to replacing one byte at its absolute index in a flat memory
list, preserving the original prefix and arbitrary surrounding bytes.
The [runtime comparison](../tests/wasm.mjs) checks the whole memory,
including header and arena metadata. Each destination byte is initialized
with the complement of the expected result to expose missing stores.
For floats the test uses a Wasm adapter to pass the exact payload bits.

### Growing a byte buffer in reserved space

The Goose fallback `gp_grow_u8` pushes zero until the length reaches
the requested size. [Growth.bend](../src/Growth.bend) proves the
following for a given shortfall of `n` bytes in an exclusive arena.

* Each iteration executes the machine's byte store, cursor store and
  length store in that order. With room for at least `n` bytes,
  `reserved` proves by induction that both counters advance with the
  payload and any spare capacity beyond the request remains available.
* `agreement` equates the observed result with `n` Goose pushes.
  `memory` gives the entire payload image with arbitrary surrounding
  bytes and exactly the requested interval zeroed. The header and
  cursor are modeled separately from that image.
* `one_past` proves that one additional push faults after exhausting
  the reservation. A test deliberately leaves the cursor stale and
  requires Bend to reject the first step.

[The Wasm test](../tests/growth.goose) calls the original function at
`-O0` and `-O2`. It checks a separate live array, the old bytes, the
new zeroes and repeated equal or smaller requests through 131,091 bytes.
The induction assumes the iteration count and the operands of the
three stores. It does not derive them from the emitted control flow,
prove relocation or model an allocator failure. The compiler plan
therefore still lists `gp_grow_u8` as unproved. The
[native provider contract](platform.md#platform-declarations) does
not promise zeroed bytes.

### Variable-length integers

The [`wb_u` proof](../examples/emission/uleb/BACKEND.bend) extracts the
loop body from the same instruction tree used by the encoding theorem.
It proves what one pass through that body does for an arbitrary input,
previously written bytes, locals and remaining iteration count. Induction
then gives the complete suffix. The two fast paths use separate proofs
for one and two bytes. A signed shift appears on the two-byte path.
Its guard ensures that the sign bit is clear.

The [`wb_s` proof](../examples/emission/sleb/BACKEND.bend) also covers
both paths through each signed range check. In the loop the compiler
short circuits its test with nested `if` blocks. The
[signed loop proof](../src/SignedMachine.bend) shows that the selected
flag agrees with the sign bit of the last group and the arithmetic
quotient. Returning requires either zero with bit 6 clear or minus one
with bit 6 set. Otherwise the writer sets bit 7 and continues with the
quotient. The proof includes the feedback of the resulting locals and
the incremented length and cursor into the next iteration.

The machine follows branches to the loop header with ten iterations
available. Trying to begin an eleventh iteration traps. The length,
arena cursor and payload must agree at the final return. The
[loop lemmas](../src/LebMachine.bend) prove that moving the current
values of frequently read locals to the front of the lookup list
preserves every lookup. They also show that all ten writes fit in the
reservation and that taking the exit bypasses `unreachable`.

The array needs ten spare bytes even for smaller arguments. The
two-byte fast path uses the scratch frame described below. The compiled
test calls both functions with boundary cases for all ten lengths
and compares memory outside the scratch area, including any unused
reservation. Separate tests flip `i64.ne` to `i64.eq` in the unsigned
back edge and the signed termination flag, adjust the encoding theorem
and check that each step proof fails.

The [size helpers](../src/WidthMachine.bend) also use the ten-iteration
machine. Each proof matches the fast paths and the exact loop from its
own body to the common traversal. The traversal tracks both live locals,
checks the signed counter addition, proves that branching out restores
the saved stack pointer and equates exhaustion with a source fault.
The [source laws](../src/Width.bend) establish that every input finishes
and connect the returned count to the encodings used by the writers.
The runtime checks compare the result against the smallest payload
width that can hold the input, including both sides of each length
transition. Replacing the arithmetic shift on the signed back edge
with a logical shift and changing its encoded byte fails the proof.

### Writing a signed or unsigned immediate at an offset

[wb_slice_s](../examples/emission/slice-signed) and
[wb_slice_u](../examples/emission/slice-unsigned) take a mutable slice,
a separate mutable offset cell and a 64-bit input. Both require
`9 + at < len(out)`, using mathematical addition. A negative offset
has a large unsigned bit pattern and fails the check. The cell and
the slice must be disjoint, writable and in memory. The Wasm resolver
requires an empty forwarding list.

The result pairs the complete slice with the new offset. The
[update proof](../src/CursorGroups.bend) shows that the prefix stays
intact, exactly the encoded bytes replace the old window and the
suffix is unchanged. Decoding the bytes between the original and new
offsets recovers all 64 bits. The signed proof includes the minimum
signed value.

The two extractors check the guarded stores, casts, updates and shifts.
The specialized [Wasm rules](../src/Wasm.bend) match the bounds checks,
addresses, resolver bodies and control flow, then execute a store and
advance for each group. They track negative words as `-1 - magnitude`.
The [machine proof](../src/CursorMachine.bend) rules out an eleventh
store and connects the loop to the source result. The guarantee
covers a ten-byte reservation even when the value fits in fewer bytes.
A shorter slice may work for a specific word or trap after a partial
write.

```sh
./gooxedo batch ../goose-to-wasm/selfhost/main.goose examples/compiler.json \
  --only wb_slice_s --only wb_slice_u --wasm -O2 --check-group
```

### Fixed writer sequences

The compiler emits five of its helper bodies with a fixed list of writer
calls. After optimization each body has 9 to 19 kB of instructions. Most
appends are inlined, and the rest call outlined writers whose frames are
live together with the caller's.

```sh
./gooxedo batch ../goose-to-wasm/selfhost/main.goose examples/emission/fixed/plan.json --wasm -O2
```

`W.fixed_writer` runs such a body with the audited peak of all nested
frames as its budget. The ordinary allowance covers one frame and traps
at the first nested call. The same interpreter also computes on constant
operands of the signed encoder, in two's complement bits, when the
ordinary rules reject them. Constants of 512 or more use bits from
the start. It checks the operand width and keeps every
frame access inside the reservation. Capture selects it for a writer
with no value argument and more than 16 statements. The receipt audit
requires that statement for exactly those writers.

A single evaluation of a whole body exceeds the kernel's step limit. The
[generator](../proof_machine.py) cuts the body after each nested block or
call, runs the pieces in Bend once, and writes each intermediate state
into `MachineTrace.bend`. For any buffer, header address and modulus the
kernel then checks

- each piece from its stated state to the next one,
- [the composition](../src/FixedMachine.bend) of all pieces into `Target.code()`,
- the reservation, and
- the restored stack pointer and exact bytes at the end, for both address widths.

The generator is not trusted. A wrong state, byte or budget fails in one
of these lemmas. [Rejection checks](../tests/fixed_writers.py) change the
length, the pool end, the store address, a branch, the width test, an
operand and the frame. [Node](../tests/fixed_writers.mjs) runs the
compiled bodies and compares them with separately assembled Wasm. It
also validates the emitted text as Wasm. What the emitted instructions
compute remains [open](https://github.com/mewhhaha/goose-formal/issues/13).

### A long record update

[`life_set_live`](../examples/lifetimes/set-live) changes six numbers,
four tables, three bitmaps with their summaries and two lists. One run
of the whole body is out of reach of the kernel. For an update of more
than four arrays the receipt states `W.run_steady`. It
differs from `W.run` in one step. Before a local or an inlined call is read
on an empty stack, it writes the current value of the first 18 locals
again. Two paths that meet then hold their values in the same order.
No lookup changes its result, by `prefix_preserves` in
[Backedge](../src/Backedge.bend).

[Stages](../src/Stages.bend) joins the proof of the body from 34 pieces.
Each lemma runs its piece from any state that can reach it. It shows
what every leaf holds and that the same step of the source model gives
this value. The continuation is a
variable in these lemmas, so the kernel never opens the rest of the body.
[SteadyJoin](../src/SteadyJoin.bend) joins two pieces for this machine.
The files of the example were written by scripts that ran the pieces in
Bend. The scripts are not part of the proof. A wrong state or a wrong
leaf fails in one of the lemmas.

The [same proof](../examples/lifetimes/set-live/BACKEND.bend) checks
both builds. At `-O0` the first length goes to local 10. At `-O2` it
goes to local 12. This instruction selects the four 64-bit locals and
the boundary between the two dirty updates. The proof checks each cut
against the actual code. The last two pieces include the two calls at
`-O0` and their inlined bodies at `-O2`. Each helper compares two
columns of the same row. The separate helper checks the row index twice,
while the inlined body omits the second trap. The lemmas `cell_guard`
and `root_guard` split on the index comparison to show that both paths
give the same answer.

After the first dirty update the caller needs only the record and cell
arguments. The lemmas `cell_end` and `parent_end` check those two locals
and the entire state against the source paths. An unexpected jump,
return or nonempty stack remains distinct from a trap. The proof of
`end_leaves` rules out such outcomes on every reachable path before
`end_bare` discards the locals.

[The laws](../examples/lifetimes/set-live/LAWS.bend) make two claims. The
first gives the whole final record. It follows the statements of the
source, so it restates the function rather than explaining it. The second
is independent of the code: the check of the three scans on the bitmaps
still passes after the call if it passed before. No law says that a
bitmap agrees with the flags of the cells. Only the test checks that. The
scan proofs keep their own statements.

The function calls `life_mark_dirty_gcell` and `life_mark_dirty_groot`, which
have entry conditions of their own. A third law shows that each call meets
them. [LiveCalls](../src/LiveCalls.bend) follows the same paths with these
two checks added.

The theorem covers the body at `-O0` and `-O2` for every modulus of the word policy.
The [entry condition](../examples/lifetimes/set-live/conditions.json)
asks for more than each path reads, also for a call that changes nothing:

- a row for the cell in every table, and rows for its root, its symbol and the current island,
- counters that can still go up, `global_live_epoch` twice,
- a cell index and a root index that fit in 32 bits, and
- tables that are already long enough, so [no growth loop runs](trust.md#growth-loops-that-must-not-run).

The count of visible live cells has to be at least one only when the call
clears such a cell. The receipt also assumes a free row in both dirty
lists, as for [any list with a free row](trust.md#appending-to-a-list-with-a-free-row).
[The test](../tests/pair_writes.mjs) compares all of memory with a model
that keeps sets of cells. Run `make set-live-test` to check both proofs
and omit each of the 32 stores outside the growth loops, one at a time.
At `-O0` eight of those stores are in the two callees. For each of the
three summaries, the test must reject both a set and a clear that leave
just that summary word unchanged.

### Signed opcode and immediate

[`wb_signed_op`](../examples/emission/signed-op) appends its opcode
and two immediate groups for every signed value from −8,192 through
8,191. For example, zero after opcode `0x42` produces `42 80 00`.
Outside that range it fills a local array and appends the opcode
followed by the canonical signed LEB128 representation.

The [source proof](../src/SignedOp.bend) starts the cursor at one in
an eleven-byte array. This establishes the ten-byte reservation for
`wb_slice_s` without an extra source entry condition. The proof
allows an arbitrary suffix after the written prefix. None of those
bytes enter the output.

The [execution proof](../src/SignedOpMachine.bend) follows the
optimized branch instructions and the stack address calculations.
The interpreter checks the counted initializer, the inlined loop
and the final append against their instruction sequences. It reads
the opcode and offset from disjoint regions of the 48-byte frame
and checks that the copy, pool cursor and output length all use the
same endpoint. The array needs eleven spare bytes and the usual
empty alias list. This proof covers the emitted instruction bytes
and frame restoration. The validity of an arbitrary opcode is up
to its caller.

### Composite writers

[Names](../examples/emission/name), [sections](../examples/emission/section)
and [signatures](../examples/emission/signature) combine length prefixes
and whole slices. [Imports](../examples/emission/import) and
[exports](../examples/emission/export) also include tags and indices.
A signature reserves 21 bytes plus both slice lengths. One byte is for
the tag and at most ten are for each length. The
[field proof](../src/Fields.bend) establishes by induction that enough
space remains for the next field, including when a length takes a
single byte. The [mask proof](../src/Octet.bend) justifies the compact
i64 tag representation across a mask and wrap.

The [machine](../src/Wasm.bend) gives a two-argument loop writer its
own segment at the current end. Both counters must equal the number of
bytes already written and ten bytes must be available. The instruction
tree selects this calling convention, irrespective of the function's
name. The callee gets a fresh relative offset and can only append.
The [loop proof](../src/LebCall.bend) runs the linked instructions.
The [caller](../examples/emission/signature/BACKEND.bend) proves that
these are the instructions executed at each call site.

The callee must restore the stack, return no operands and leave both
counters at the end of its segment. Only the actual bytes advance the
caller's counters. The [store theorems](../src/Store.bend) relate this
return to a block replacement in flat memory at the base address plus
the original length plus the preceding fields. Bytes outside the
replacement are unchanged. The segment accepts no static data.

### Counted section headers

[`wb_counted_section_header`](../examples/emission/counted) appends the
low byte of the kind, the unsigned LEB128 encoding of the section length,
then the unsigned LEB128 encoding of the count. The length includes the
encoded count and excludes the kind and the length field itself. For
example, a count of 128 occupies two bytes, so a payload of 126 bytes
needs the two-byte length `80 01`.

The [entry condition](../examples/emission/counted/conditions.json) leaves
space for a ten-byte count in a 32-bit length. This conservative bound
excludes some larger payloads that would fit with a short count. The
[sum proof](../src/Positive.bend) shows that adding the actual width
succeeds as a signed i64 operation and gives the mathematical length.
The law covers the header in isolation. It says nothing about whether
a later payload has that length or that many entries.

The [execution proof](../examples/emission/counted/BACKEND.bend) handles
both the call to `wb_u_width` and its inlined loop. At every exit it
relates the remaining operations to two calls of the proved unsigned
writer. The loop bound for a call stays symbolic until the composition
step, which instantiates both bounds at ten. The wrapping equality also
covers payloads outside the entry condition. The output needs 21 free
bytes, regardless of the size of the subsequent payload.

### Choosing address instructions

The [address opcode proof](../examples/emission/op) follows a mutable
local through a nested conditional. The source readers require one
assignment per branch to the same live local. A skipped branch keeps
the previous value. The proof uses the upper bound in each range to
show that the selected addition cannot overflow a signed i64.

On a narrow target `wa_op` emits the low byte unchanged. On a wide
target the inclusive ranges 0x45–0x4f and 0x67–0x78 map to 0x50–0x5a
and 0x79–0x8a respectively. Comparisons use the entire signed input
before the final mask. The Wasm proof checks the inverted branches,
local assignments and byte store, including the preserved prefix.

### Writing instructions with immediates

The [opcode](../examples/emission/instruction) and [memory](../examples/emission/memory)
writers have fixed-array fast paths. The [source proof](../src/Immediate.bend)
shows exactly when the argument fits in seven or fourteen bits.
The [machine proof](../src/ImmediateMachine.bend) accounts for reversed
branch tests, the mask on each output byte and calls to the loop
writer on the remaining path. The clauses specify byte sequences for
every argument, including invalid opcodes and alignments.

The [load and store proofs](../examples/emission/memarg) quantify over
the module flag `cg_wide` and every 64-bit offset. Each prefix below
is in hexadecimal and ends with the alignment exponent. The
[byte specification](../src/Memarg.bend) appends the shortest unsigned
LEB128 encoding of the offset after that prefix.

| Writer | Narrow target | Wide target |
| --- | --- | --- |
| `wa_load` | `28 02` | `29 03` |
| `wa_store` | `36 02` | `37 03` |
| `ws_load` | `29 03` | `fd 00 03` |
| `ws_store` | `37 03` | `fd 0b 03` |

The [control word writers](../examples/emission/control) `wc_load` and
`wc_store` use the same prefixes as `wa_load` and `wa_store`. They
multiply the word index by the address width. For narrow targets the
unsigned index must be below 2³⁰, so the four-byte offset fits a u32.
For wide targets it must be below 2⁶⁰, so multiplication by eight fits
a nonnegative i64. Both bounds exclude negative bit patterns.

The two source readers independently restrict this multiplication
to a plain i64 name and a stride of four or eight. Checked evaluation
requires room below the sign bit. The Wasm machine uses the actual
operand of `i64.mul` and computes the low 64 bits. Both paths use the
same [encoding proof](../src/MemargMachine.bend) as the unscaled
offset writers. The [runtime tests](../tests/wasm.mjs) cover the
largest admitted indices and both sides of each LEB128 length change.

The entry reservation is conservative. Address instructions need room
for 12 bytes. Slice instructions reserve 31 bytes because the call
analysis budgets ten bytes for each unsigned field, even when its
value is constant. The proof follows the actual linked and inlined
implementations, sharing the same module flag with each callee.

A caller can hold a live scratch frame across one of these calls.
An optimized body allocates 16 bytes before the call. The callee
has 32 bytes left of the original 48. Its scratch addresses are
relative to that boundary. The machine subtracts the active allocation,
checks each new frame address and allocation against the remaining
space, and restores the caller's top on return. It forgets temporary
contents, so any later read must first initialize those bytes. A
repeated loop pass cannot allocate new scratch. The
[`scratch_bound` theorem](../src/Store.bend) shows that the two checks
are equivalent to bounding the sum of the frame sizes.

The [encoder](../src/Encode.bend) traverses the actual instruction
tree and all linked bodies to determine whether any use global zero.
The `scratch` theorem binds the resulting reservation to the module
on both creation and replay. It includes uses in untaken branches.
The reservation for a framed body is at least 48 bytes and grows to
the allocation size in the entry prologue for larger temporaries.
For a frameless block wrapper, the decoder and Bend follow nested
blocks, branches and linked calls in code order up to the first frame
access. This finds the 64-byte `new_node` prologue even after a table
lookup or inside a branch. Every executed path must fit the same
reservation. A larger allocation on a later path would fail the proof.

### Appending a whole input slice

The [slice writers](../examples/emission/slice) accept `const u8[:]` or
`u8[:]`. Only the output buffer can change. Each input must be readable
for its full length and disjoint from the writable regions. The
interpreter checks the length of the copy against the source, the
capacity and the number of bytes appended. The [proof](../examples/emission/slice/BACKEND.bend)
uses induction on the slice length to discharge these comparisons for
every size. The Wasm32 entry conditions still require the buffer and
reservation to fit in memory.

### Fixed byte arrays

A local fixed array is a fresh sequence with an empty prefix. Its
initializer must supply a byte for every element. The two projections
check the array type and bind the local once. A later `out.append(bytes)`
copies the sequence in order. The source write count determines the
Wasm reservation even if the optimizer makes extra temporary stores.

For the [pair](../examples/emission/pair), [triplet](../examples/emission/triplet)
and [instruction](../examples/emission/bulk) writers, global 0 starts
a disjoint 48-byte writable scratch area ending at or below global 10
and the current memory limit. The machine checks every access against
the portion currently allocated. It tracks individual bytes including
zero initialization by `memory.fill`, and the two bytes of an unaligned
`i32.load16_u` or `i32.store16`. Reads of uninitialized bytes fault.
The stack top must be restored. Scratch contents are unspecified on return.

The machine snapshots a `memory.copy` source before changing any
destination byte. The `absolute_copy` theorem in
[Store.bend](../src/Store.bend) proves that a payload copy replaces
exactly its span in a flat byte list. It applies for arbitrary prefixes,
previous writes and surrounding memory, given a source snapshot and
enough space. It covers the payload operation. The frame, length and
arena cursor have separate checks.

The `wb_copy` example reads a four-byte constant from linear memory.
The [layout reader](../trusted/layout.py) replays the active data segments
in order, including overlaps. The audit checks the initialized bytes and
their address against the module and the exact BendTT input. The code
proof checks that the instruction uses this address and length. At
entry these bytes must still hold the initialized values and be disjoint
from the writable regions. The current profile accepts one such literal
at a positive three-group signed LEB address.

Paths that grow memory, use a variable-length header or call an
unmodeled runtime helper cannot succeed in this proof. Their call
instructions are included in the encoding check. The interpreter treats
them as faults and the execution proof must establish that they are skipped.

## Returning a slice

The [offset reader](../examples/read_bytes/BACKEND.bend) and
[mutable reader](../examples/reader_bytes/BACKEND.bend) compile to
functions returning an i64 and an i32 success flag. These readers have exactly one input buffer, which
supplies the base address for their returned view.
The interpreter tracks the original base and the displacement through
`i32.wrap_i64`, `i32.add` and `i64.extend_i32_u`. It also tracks the
length through `i64.sub` and `i64.shl`. Combining the two halves with
`i64.or` requires the entire view to fit the backing buffer.

The [daemon socket option](../examples/lists/daemon-sock/LAWS.bend)
borrows a view from an argument of type `u8[:][:]`. The outer slice
points to a table of eight-byte headers. Each header packs a byte
address in the low word and a length in the high word. The first
number in a model row is that address. The remaining numbers are the
bytes it points to. An empty row represents an empty slice at address
zero. Read-only arguments may share bytes if their contents agree.

`AsSlice` reads this descriptor only for an indexed element. A local
text, such as a diagnostic message, already holds a buffer. Taking
its slice preserves every byte, including the first one. The
[source cases](../tests/daemon_sock.py) check both forms and reject
a bare row used as a local buffer.

A negative option index returns an empty view without consulting
the table. Otherwise the index must select a header. When the option
includes the equals sign, the selected slice must have at least 14
bytes. The result then starts 14 bytes into that slice and can be
empty. Without the flag the result spans the whole selected slice.
The [execution proof](../examples/lists/daemon-sock/BACKEND.bend)
checks the optimized loads and the returned view. The [runtime
test](../tests/daemon_sock.mjs) also compares the packed address and
length and checks that memory stays unchanged.

[Packing.bend](../src/Packing.bend) proves that the range check, the
two unsigned comparisons and the subtraction give the expected view.
The `pointer_fits` and `length_fits` lemmas cover the address and
packing sequence. For a returned view, require base + input length
**strictly below** 2^32. An empty view at the end can have a one-past
pointer, even though no byte would be loaded there. The split into
pointer and length and the meaning of the shift remain ABI assumptions.

The runtime test invokes each compiled overload with empty, exact-fit,
negative and oversized requests, including both i64 extremes. It compares
the whole packed word, flag and linear memory on every call.

### Token text

The [token accessors](../examples/tokens/text) return a single packed
i64. The input record contains two dynamic arrays. The text header
supplies a byte list and the token header supplies 32-byte rows.
The quoted loads at offsets 8 and 12 read the two signed i32 indices.
[TokenMachine.bend](../src/TokenMachine.bend) proves that the unsigned
bounds checks after sign extension admit exactly an ordered interval
within the text. On this path the i64 subtraction gives its mathematical
length and adding the length to the offset recovers the upper endpoint.
[Token.bend](../src/Token.bend) relates the result to the complete backing
list, the exact offset and the length. It also covers rejected intervals.

An out-of-range token ID takes a different path. The quoted three-group
i64 literal has both continuation payloads below 128 and its last payload
below 64. Its length half is zero. The interpreter retains the three
payloads in locals and materializes the pointer on `i32.wrap_i64`.
The `empty_slice` law checks that this representation gives the same
pointer, length, bounds and return values as an eagerly packed empty
slice. No byte at that address is read. The empty literal's address
is unobservable in the result theorem.
A valid empty interval still retains its offset in the program text,
including at the one-past address. The source declaration of `token_text`
says `u8[:]` and its checked function type marks the result read-only.
Both projections preserve the value of the slice for reads. The proof
does not transfer write permission.

## Slice iteration

[`same_bytes`](../examples/iterate/same) operates on two packed
slices. Both ranges must be live and readable, and overlapping
positions must agree. The proof permits shared storage. The resolver
profile assumes no active forwarding channels (global 11 is zero).
These ABI conditions apply even though the source contract needs no
extra precondition.

The [source interpreter](../src/Goose.bend) first checks which
expressions need expansion. It visits call frames and both sides of
branches. Only table walks, bounded loops and slice iterations need
unrolling. Trees without any of those constructs execute directly,
including primitive bounded scans. This avoids rebuilding a chain
of local bindings just to prepare an expression that has no loop
budget to compute.

The interpreter expands a `for` over a parameter into one checked
read per element, with an explicit continuation for normal completion.
Each step either returns early or passes a value and the next index
to its successor. A failed read propagates a fault.
The [translation proof](../examples/iterate/same/PROOF.bend)
relates that expansion to a direct recursive model for every input
length, including zero.

The Wasm interpreter gives an unsigned counter loop one pass per
element plus a final test. It executes the quoted body on each
backedge, including the resolver calls, and traps on exhaustion.
[Backedge.bend](../src/Backedge.bend) proves that bringing the first
nine locals to the front of the assignment history preserves every
local lookup. The history still contains all higher indices.

The [invariant](../src/Sequence.bend) relates the index to the
unconsumed suffix of each list. [Iteration.bend](../src/Iteration.bend)
proves that a nonempty suffix makes the load and increment safe and
that the load returns its head. An empty suffix forces the exit test.
The [execution proof](../examples/iterate/same/BACKEND.bend) uses
these facts for both loads, the extra second-slice check at `-O0`,
the mismatch branch, and the final return. The result agrees with
elementwise list equality. The compiler plan checks the selected
top-level body, with no claim about inlined copies at other sites.

[`token_is`](../examples/tokens/is/BACKEND.bend) checks two such
comparisons inside a caller. A negative or out-of-range token selects
an empty slice. Otherwise the program borrows the interval between
the token's start and end offsets. The source contract requires a
well-formed interval only on this second path. The execution proof
also relates invalid intervals to a fault.

At `-O0` both branches invoke linked bodies. At `-O2` both are
inlined. For the empty slice, the initial length and exit tests
settle the result. For the borrowed interval, the interpreter can
use the packed length as a bound once it has observed a zero initial
counter. It checks every increment and keeps a prefix of at least
nine locals through the register holding the bound. The
[loop proof](../src/WindowMachine.bend) tracks each slice's base
and relative index separately. It supplies both bounds for each
pair of loads, including the explicit check on the second slice
in the linked code. [TokenCompare.bend](../src/TokenCompare.bend)
combines those results with the token lookup and the slice checks.

[`validation_c_identifier`](../examples/iterate/identifier/BACKEND.bend)
uses the same suffix witness with an implicit index. It checks the
empty path before reading the initial character. Subsequent branches
join at the increment if any character class matches. For each range
the proof relates the lower-bound branch and inclusive upper test to
one conjunction, then combines the alternatives. This proves the
[ASCII predicate](../src/Identifier.bend) including its endpoints.

### Comparing names

[`same_name`](../examples/tokens/same/LAWS.bend) has two shortcuts.
Equal indices return true, even when both are out of range. Two
present identifiers with positive `text_start` fields compare their
keys. A zero or negative key, or a token of another kind, requires
the text comparison. The [safety proof](../examples/tokens/same/PROOF.bend)
shows that the entry condition is necessary and sufficient for
a boolean result. In particular a malformed span on an existing row
causes a fault exactly when this call needs to read it.

The [execution proof](../examples/tokens/same/BACKEND.bend) splits the
quoted program into blocks. It proves a prefix for arbitrary remaining
instructions and checks that putting the suffix back reconstructs the
actual program. In each proof the input to the next block includes the
operand stack and the history of local assignments. This keeps the
checker from expanding the entire decision tree at each step.

- If either index is missing, two lookups each return a literal empty
  slice or a checked interval. [NameMachine.bend](../src/NameMachine.bend)
  passes each result to the next operation and propagates faults.
  The branch condition rules out the case of two present tokens here.
  If only the second is missing, a positive first length exits on the
  length test. Zero length exits at the first loop guard.
- For two present tokens, the execution proof checks both row addresses,
  the token kinds at offset 30 and both signed keys at offset 16.
  A failed key test leads to two interval checks and possibly a loop.
  [CompareMachine.bend](../src/CompareMachine.bend) supplies the register
  layouts used by this comparison and by `token_is`. The two intervals
  can overlap. Their respective starting offsets are kept throughout
  the induction over the emitted loop body.

These results apply even if the table has inconsistent keys. To infer
equality of byte lists from a successful key comparison, the separate
`spelling` law requires readable texts and the
[`Interned` invariant](../src/Names.bend) on the input table.

## Loops

The [pure](../examples/read_name/BACKEND.bend) and
[stateful](../examples/reader_name/BACKEND.bend) name readers use an
actual Wasm `loop` inside a `block`. A `br 0` repeats the loop. A
`br_if 1` exits the enclosing block. The encoder includes both branch
depths in the byte theorem.

The [interpreter](../src/Wasm.bend) reads the first two locals in the
loop header as a zero-initialized counter and a packed view or its
length. It resolves other locals to their fixed values. Only the
counter can change. Instructions in the loop use the same `step` as
the rest of the function. An explicit error block traps on its taken
path. Calls, nested loops, global access, stores and other local writes
inside the loop fall outside this profile.

The counter and length are both bounded by a u32 slice length, so
the `i64.ge_s` test agrees with a comparison of naturals. The interpreter
allows at most that many back edges and one final exit test. Another
back edge faults. The [loop proof](../src/Loop.bend) checks both exits
against the instructions, then proves by induction that the returned
counter is the length of the longest nonzero prefix. Its `stuck` law
shows that an unconditional back edge never returns at any budget.

At `-O0` the loop extracts the length twice per iteration and can abort
on the second test. At `-O2` the address and length are already in locals.
The proof uses the emitted code to choose a candidate layout. Kernel
conversion requires the candidate to agree with the loop actually
executed. The final packed length comes from that counter. The cursor
store uses the full field width.

## Table walks

For a cursor following table links, the capture identifies the exact
record slot and field used by the assignment. The kernel checks that
`W.walk` receives the corresponding row list. The source and machine
each allow one visit per row plus one for the final guard.
`G.prepare` unfolds the source walk into conditionals and bindings.
`W.rounds` consumes a visit on each jump to the loop header. Running
out of visits faults. The [path theorem](../src/Links.bend) rules out
exhaustion for the admitted scope tables.

The [place lookup proof](../examples/tables/place/BACKEND.bend) tracks
a row borrowed inside the loop. The load checks the current ID against
the length before computing the address with a 64-byte stride. The
branches read the tag at offset 16, follow the signed link at 36 or
return the signed symbol at 52. The negative and non-place exits both
produce −2. The proof covers all instruction paths, including the
short-circuited comparisons and the jump to the common epilogue.

The [linear probe proof](../examples/tables/probe/BACKEND.bend) follows
an i64 cursor that wraps by masking. It loads a signed i32 entry from
the slots array. Zero bypasses the second bounds check and read. Other
entries are decremented at i32 width, sign-extended and used to index
32-byte node records. The two arrays use pointers at offsets 24 and 32.
The proof checks the direct and inlined hash computations, including
the exchanged roles of locals 3 and 4. The `budget` lemma relates
execution to the source loop for any visit limit, even on faulty inputs.
The [source law](../examples/tables/probe/LAWS.bend) proves that a single
pass suffices under the table condition.

The [ancestor proof](../examples/tables/ancestors/BACKEND.bend) follows
the actual branches, including the early return before the parent load.
It checks the table descriptor at offset 68, the row stride of 120 bytes
and the parent field at offset zero. On re-entry the machine caches the
first nine locals. [Backedge](../src/Backedge.bend) proves that each
lookup still returns the same value. [Iteration](../src/Iteration.bend)
connects the loop exits to the enclosing blocks and return instructions.

The [reference type proof](../src/PathMachine.bend) checks a different
shape. An i64 cursor in local 3 drives two separate loads from a dynamic
array. Each has a bounds check. A negative cursor skips both loads and
a non-reference tag skips the second. The proof follows the captured
instructions for each branch and for the exhausted budget. The
[selector theorem](../src/Chains.bend) identifies the first non-reference
or sentinel once the path condition holds. When a cycle violates that
condition, the bounded interpreters can fault while the actual Wasm
continues running. No termination claim applies on that path.

The [syntax-tree proofs](../examples/tables/unwrap) add a second
condition on the same row. The optimizer and code generator read
the operator at offset zero. The linearity checker tests bit 34 of
the flags at offset eight. The proofs check that the kind and left
link are signed 32-bit loads, including the sign extension when a
link is negative.

The frame walk uses an inline descriptor at offset 256. Its cycle
field is an unaligned i64 at offset 270 in a 704-byte row. The same
proof checks all three reads and the leading signed comparison with
zero. A positive index test skips the first row
entirely.

[Exit lookup](../examples/tables/exit/BACKEND.bend) reads the first
ID from the frame table, then switches to the descriptor at offset
336. It checks the initial frame read separately from each node and
link load in the 53-byte exit rows. The number of exits determines
the loop budget, regardless of how many frames there are.

[The symbol lookup](../examples/tables/cursor-symbol/BACKEND.bend) and
[the array type walk](../examples/tables/array-walk/BACKEND.bend) keep
executing after the loop. Each failed loop test leaves a different set
of cached table registers. The `stop` and `step` equalities run the
code after the loop from each of those states, so the final reads use
the cursor in local 3. The symbol lookup checks its bounds again. The
array type walk only does so for its first kind test.
[WalkFinish](../src/WalkFinish.bend) relates the captured continuation
to the extracted model.

A read-only function without recursion can also walk inside a branch.
Where the block runs on after the walk, each way out of the loop goes
on with the statements behind the branch. The capture and the extractor
repeat them there, and the extractor refuses a walk that makes the model
too large.
[The storage type](../examples/tables/storage_type/BACKEND.bend) walks
references in one of four branches. An index may load the header of the
symbol table before it gets there or not, so `enter` starts the walk
from two sets of locals. `simulate` covers both, because it holds for
any locals behind the ones that the loop reads.

### Any finite number of visits

The [machine proof](../src/PathMachine.bend) runs the recorded code
with an arbitrary visit budget via `W.run_with`. The `budget` lemma
compares that execution to the same walk specification as the source
at the same budget. The `cutoff` lemma combines this with
[the count of available rows](../src/PathBound.bend). A shorter run
can exhaust its budget early, but any returned value agrees with the
standard model. Every budget larger than the row count gives the same
outcome, even for an invalid path. The usual execution theorem uses
this result at exactly one visit more than the row count.
[Exit lookup](../examples/tables/exit/BACKEND.bend) proves the same
statements with an initial frame read.

[The ancestor searches](../examples/tables/ancestors/BACKEND.bend)
also agree between source and machine at each budget. Their cutoff
argument assumes descending parent links and a valid start, using
the full parent path as a bound even for a successful early return.
These are statements about finite interpreter runs. The Wasm binary
has no budget counter.

### Looking for an unconditional push

`opt_for_unconditional_push_sym` keeps the block's statement index in
local 14 and tests a separate candidate in local 15. When the statement
is an expression statement, the candidate becomes its left child. The
kind, symbol, builtin bit, builtin number and first argument tests must
all refer to the candidate. A failed test advances from the statement.

Run `python3 tests/push_cursor.py path/to/module.json` on an `-O2`
compiler archive. [The step proofs](../tests/push_cursor) use the checked
loop body and slices of the linked Wasm. They compare the block check,
initial index, conditional assignment, short-circuit guard and next link
for arbitrary node and symbol rows, including bad indices. One prefix
executes the assignment and all guard tests together. The successful
guard passes the candidate's first argument to the inlined receiver walk.
The backedge proof still works after `W.forgotten` erases every local
assigned earlier in that loop body, including in the inlined receiver
walk and array fill.

The quoted machine treats the recursive call as a fault. The source
projection stops at the local `i64[16]` used by
`opt_for_body_clean_for_push`. There is no whole-function receipt or
proof of that recursive call.

A witness separates three indices. Statement 1 contains expression 2
and points to statement 3, while expression 2 points to 0. The Wasm
backedge normally reuses local 15 for a table header. Moving the header
to local 16 preserves the result. With that change in place, loading the
next link via local 15 now reads a valid row and produces the wrong
answer. [The engine test](../tests/push_cursor.mjs) also runs the complete
caller, including cases where one candidate fails and a later one wins.
It checks that unreachable invalid indices are skipped and that reaching
an invalid index aborts.

### Searching an updated table

[`type_link`](../examples/tables/type-link/BACKEND.bend) searches a chain
after its first store, with one cursor for the current row and one for
the row before it. `W.walk` runs the loop with one visit for each row and
one for the exit test. A row address refers to a field of the record, not
to a copy of the table, so each load sees the stores before it.

[`TypeLinkMachine`](../src/TypeLinkMachine.bend) splits the body at the
loop. The proof first runs the code in front of it, then shows by
induction that each pass is one step of `S.trail_from`, then runs the
last two stores from the row where the search ended. The optimized body
writes the sentinel -1 as a word of 64 ones. [Live tests](../tests/type_link.mjs)
link five rows in every order, with one to sixteen buckets, and compare
the whole page after each call.

### Rebuilding an index

[`type_index_sync`](../examples/tables/type-index/BACKEND.bend) runs under
`W.run_index`. One table is read, one is cleared, enlarged and refilled, and
one gains rows. A nested call to `type_link` runs the callee's own
body on the two updated tables. The number of types plus one bounds the
visits of each loop, and the proof shows that no loop reaches this bound.

[`TypeIndexMachine`](../src/TypeIndexMachine.bend) cuts the body into
the three loops and the code between them. Each loop has a lemma for one
visit, stated for symbolic tables, and an induction over the visits. The
proof keeps the hash as an opaque value: its four numbers are arguments
with an equality, so that the kernel never expands a product of 64 bits.
[Live tests](../tests/type_index.mjs) rebuild and extend indexes in real
memory, with colliding, empty and already synchronized sets, and compare
every row. [Changed bodies](../tests/type_index.py) fail at the lemma for
the changed bound, hash or link.

[`type_find`](../examples/tables/type-find/BACKEND.bend) calls the rebuild
and then reads the head of one bucket. The rebuild has its proof in the
library [`TypeSyncMachine`](../src/TypeSyncMachine.bend), for the code in
[`TypeSyncCode`](../src/TypeSyncCode.bend), and `type_index_sync` itself uses
the same proof. A caller shows that its own copy of the callee is that code.
[`TypeSyncShape`](../src/TypeSyncShape.bend) shows that the rebuild faults or
leaves a record with the same types, two tables and a count, which is all
that the code behind the call needs. The lemmas that join both parts take
the code and the hash as arguments. Otherwise the kernel runs the body
again for every step.

### Entering row numbers in index arrays

[`node_extra_index`](../examples/tables/node-extras/BACKEND.bend) runs under
`W.run_placed`. The body has 1,905 instructions and six loops, one of them a
nested call to `node_extra_slot`. [`NodeExtraMachine`](../src/NodeExtraMachine.bend)
cuts it into the loops and the code between them. The files named
`NodeExtra*.bend` follow one path each: a known entry, a longer direct array,
a negative id with a free slot, and a rebuild that doubles the hash table or
creates the first 32 slots. [`NodeExtraRun`](../src/NodeExtraRun.bend) joins them.

[`Trek`](../src/Trek.bend) states that a run follows a route: the list of
the branches it takes. A path has one lemma for its route, with the
code as an opaque argument, so the kernel never compares two copies
of the body. The hash stays opaque as well.

[Live tests](../tests/node_extras.mjs) run the function on real memory for
known, new, colliding and rebuilt entries and compare every byte.
[Changed bodies](../tests/node_extras.py) are interpreted on small records. An
entry without its offset, a second offset, or a counter that stays gives a
wrong answer, so its statement is false. A partial fill, a copy past the
filled chunk and a partial row read unknown bytes and fault.

## Assumptions and limits

- Both initial verification and standalone replay read the saved module's
  type, import, function, export and code sections. The [section reader](../trusted/layout.py)
  checks the recorded body and instruction offsets against the selected
  function index. The [kernel audit](../trusted/kernel.py) checks the
  exact input definitions, including argument order, slot types, address
  arguments and the expansion of a cursor reference into slice and position.
  Even a pointer that the function never uses must occupy its ABI slot.
- A valid instance is already available. Node.js checks module validity with
  `WebAssembly.validate` after compilation. [Two readers](../trusted/binary.py)
  parse the sections separately and must agree on imports, function types and
  exports, globals, data, memory limits and the bytes of each body. Every body
  that a proof or check reads is typed first with the validation algorithm of
  the specification, also in a `--kernel-only` replay. [A test](../tests/binary.py) compares this
  with Node on damaged modules. Both readers are Python and stay trusted, and
  so does associating the selected function with its body. Gooxedo uses the compiler's reached
  function IDs in the [order used by cg_collect](https://github.com/mewhhaha/goose-to-wasm/blob/v2026.6-2/selfhost/codegen.goose).
  For receipts with archived source (format 7 onward), both replay
  modes read the declaration's `export` modifier independently and
  compare its visibility and default name with the actual Wasm export
  section. This covers the entry point and ordinary direct callees
  still present after inlining. A callee with conflicting export lists
  among matching source signatures is rejected. Custom export names
  are unsupported. Two private bodies can have the same signature,
  visibility and bytes. The export check alone cannot distinguish
  them. Private symbol selection relies on collection order. Module and
  coverage receipts [compare the calls between all bodies](manifest.md#calls-between-functions)
  with the source, so a wrong order shows in the callers. A standalone
  member receipt has no other bodies to compare. Runtime helper
  identification still relies on the ABI profile.
- Booleans are canonical i32 values 0 or 1. Bytes are i32 values in
  0 through 255. Masking either with 255 leaves it unchanged. The byte
  classifiers use unsigned i32 comparisons. For a single u8 input
  the generated execution proof splits all 256 cases and also checks
  the symbolic tail in the Nat model. The low 32 bits of a packed slice are the
  address and the high 32 bits are its length. Shifting that word right
  by 32 yields the length. These are explicit ABI abstractions.
- The [instruction model](../src/Wasm.bend) and its
  [encoding](../src/Encode.bend) are the reference for this proof.
  Their fidelity to the WebAssembly specification
  ([execution](https://webassembly.github.io/spec/core/exec/instructions.html),
  [binary format](https://webassembly.github.io/spec/core/binary/instructions.html))
  is an assumption. Validation checks a particular compiled body. It
  does not prove a general theorem about `goosew`, the rest of the module,
  the runtime, native C or the machine executing the module.

## How to inspect and reproduce a result

```sh
wasm-objdump -d path/to/Module.wasm
./gooxedo replay path/to/receipt.json
```

The differential test calls the exported `select` directly. For the private
range helper it adds a test-only name to a copy of the export section.
The code section stays byte-for-byte unchanged. It calls that helper with
two different slice addresses for each boundary case and checks both
against an independent signed specification. The byte reader is also
called on slices at zero, at an unaligned address and ending exactly
at the end of linear memory. An invalid read at the end would trap.
