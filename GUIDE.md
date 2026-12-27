# Gooxedo

Gooxedo verifies Goose functions with Bend. A Goose program reads checked
IR from `goosew --check --dump-ir` and generates a Bend model of the selected
function. An [independent parser](trusted/syntax.py) compares the source
of each captured function with the checked IR. BendTT checks the user's
proofs, requires a defined result for every admitted input and checks
agreement with a [Goose interpreter in Bend](src/Goose.bend).
By default every input is admitted.
With `--wasm` it also proves that the selected compiled Wasm32 body preserves
the answer for the supported instruction subset.

To check your local **goose-to-wasm compiler** and run the checked build
on a program, start with [the compiler check](#verify-parts-of-the-compiler).
Use `./gooxedo compiler --all-planned --self-compile` to run the full
proof plan and require the compiler to reproduce its own Wasm binary.
See [CONTINUE.MD](CONTINUE.MD) for the latest replay, open checks and
the next compiler proofs.

## Write a law in Bend

With the [tools below](#prove-a-standard-library-function) installed, give
Gooxedo a Goose file, a function name and a Bend file. For example,
[weekday](examples/calendar/calendar.goose) accepts days 1 through 5.
The [law](examples/calendar/weekday.bend) expresses that as a half-open interval.

```python
import Base
import ./Model.bend as Model

law monday_to_friday:
  for +day: Nat
  {Model.run(day) == Some{Bool.and(Nat.is_le(1n, day), Nat.is_lt(day, 6n))} : Maybe<&2, Bool>}
```

```sh
d=examples/calendar
./gooxedo verify "$d/calendar.goose" weekday "$d/weekday.bend" --wasm -O2
```

Gooxedo generates the model and tries to prove the law, totality and
agreement with the emitted Wasm. BendTT checks the proof. The final line
gives the receipt path. The [calendar walkthrough](examples/calendar)
also covers module replay, a false claim and an unsupported program.

To inspect or edit the proofs first, run
`./gooxedo goals "$d/calendar.goose" weekday "$d/weekday.bend" --wasm`.
It prints a new directory of unchecked candidates. Pass that directory to
`verify` in place of the law file. The [contract guide](docs/contracts.md)
covers preconditions, effects, loop invariants and termination. The
[slice comparison example](docs/contracts.md#compare-two-slices) shows
how to draft and replay a loop proof for a Goose program. The
[output example](docs/contracts.md#check-ordered-output) proves the
exact sequence of stdout and stderr writes for every input message.

## Check the source of a Boolean predicate

For the calendar example above, pass the printed receipt path to

```sh
./gooxedo predicate build/proof-.../receipt.json --wasm
```

This rechecks the archived receipt and uses [a Bend theorem](src/Predicate.bend)
to relate the independently parsed return expression to the captured IR.
It checks both the exact expression tree and its Boolean result for every
input. With `--wasm`, Bend also proves that the modeled execution of
the emitted body returns that Boolean. Omit the option for a source-only
receipt. For example, replacing `day <= 5` with `day < 6` in the capture
preserves the answer but fails the tree check.

The [predicate grammar](docs/predicates.md) covers comparisons on one
`u8` or `i64` parameter, Boolean literals, `&&` and `||`. The command runs
a separate check and leaves the original receipt unchanged.

## Get a proof without a script

With the [tools below](#prove-a-standard-library-function) installed, try

```sh
./gooxedo verify examples/select/select.goose select --auto --wasm -O2
```

`--auto` asks Bend to prove that every admitted input produces a defined
answer. With `--wasm` it must also prove the emitted code returns that
same answer. The receipt calls this law `defined`. It leaves the intended
answer unspecified.

Use `--returns` for a specific result. This proves that the Goose
conditional agrees with a Boolean formula for every input and that
the compiled Wasm body returns the same answer.

```sh
./gooxedo verify examples/select/select.goose select --wasm -O2 \
  --returns '["||", ["&&", "condition", "yes"], ["&&", ["!", "condition"], "no"]]'
```

[Twelve compiler examples](examples/contracts.json) use the same
[expression language](docs/contracts.md#specify-the-return-value).
Run `make contracts` to check them together. For more general laws and
inductive proofs, supply a [proof directory](#verify-a-function).

Run `make arithmetic` to verify [signed addition and subtraction](examples/arithmetic).
The proof covers every pair of i64 inputs whose mathematical result fits
the signed interval. The execution proof also covers overflowing pairs
under wrapping arithmetic. See the [contract operators](docs/contracts.md#signed-arithmetic)
and [arithmetic proof](docs/wasm.md#signed-addition-and-subtraction).

[Auto.bend](src/Auto.bend) builds a decision tree from the captured
program. It proves by induction that negation, short-circuit operators
and conditional branches on total leaves always give a result. The
kernel must also establish that evaluating this tree is exactly the
model computation. For example, an unused local initialized with an
out-of-bounds read cannot disappear from the proof.

For a projected table and an i64 index, the search also tries to prove
that all reached reads are in bounds. For example, from a checkout
next to `goose-to-wasm`, run

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose cg_scalar_type \
  --module ../goose-to-wasm/selfhost/codegen.goose --auto --wasm -O2
```

[Guard.bend](src/Guard.bend) proves that passing both signed bounds
tests implies the unsigned row check. The search considers the outcomes
of each test and can use a helper's fallback value to rule out a later
read. BendTT checks that specializing these cases to the actual index
and length reproduces the model. A check on one index cannot justify
a read at another by substituting the same abstract test.

For queries that follow links between tables, a
[proof generator](proof_paths.py) tries case splits directly on the
two interpreters. It can prove different reads unreachable on different
branches. See [linked table queries](docs/contracts.md#linked-table-queries)
for the scope of the search and a runnable example.

To check a [standalone query](examples/linked/lookup.goose) with two
dynamic arrays, run

```sh
./gooxedo batch examples/linked/lookup.goose examples/linked/plan.json --complete --wasm -O2
```

The [precondition](examples/linked/conditions.json) requires a valid
first index. The second index may be negative, in which case the
function returns false without accessing the second array. The proof
covers the [runtime address resolver](docs/wasm.md#byte-loads-and-calls)
included in this module.

Run `make automatic` to check [the automatic cases](examples/automatic.json)
through optimized Wasm. They are a subset of [the compiler checks](examples/compiler.json).
The automatic run proves totality and compilation agreement. Five cases
require [entry conditions](docs/contracts.md#automatic-proofs-with-preconditions).
The handwritten proofs in `make compiler` also specify what each function should compute.

[PathSearch.bend](src/PathSearch.bend) builds a candidate decision tree
for the machine code. A conditional jump can reverse a comparison, and
inlining can remove a repeated bounds check. The candidate must still
match both the captured function and the machine interpreter's result
on the exact instruction bytes.

Some correct programs still require custom proofs, particularly for
dependent indices and Wasm control flow. An unsuccessful attempt leaves
the generated goals in its proof directory. It issues no receipt.

## Prove a standard library function

Use [goosew v2026.6-2](https://github.com/mewhhaha/goose-to-wasm),
[Bend 2.0.41](https://github.com/bendlang/bend), Python 3.10+, Make and Clang on Linux.
With a sibling goose-to-wasm checkout built, run `make range`. For another
installation, run `make range GOOSEW=/path/to/bin/goosew`. Set `BINARY` to
the path of the library file if it is outside the adjacent stdlib directory.

With Node.js installed, `make binary` checks the [whole binary module](#check-a-whole-module)
in one compilation. The pinned library has 69 implemented top-level
functions, including overloaded and private functions.

The [two laws](examples/range/LAWS.bend) for
[binary.range_ok](https://github.com/mewhhaha/goose-to-wasm/blob/main/stdlib/binary.goose)
cover both representations of the input.

- `range_exact` proves that the guard accepts exactly when the mathematical
  sum of the unsigned offset and size fits in the slice. No evaluated
  subtraction underflows.
- `signed_range` proves the equivalent signed contract. Both arguments must
  be nonnegative and their sum must fit. The proof splits each word into its
  sign bit and low bits. It works for any sign bit weight above the slice
  length, including 2^63 for valid i64 lengths.

### How the extractor is built

On Linux x86-64, Goosew compiles the extractor to Wasm and wtime-aot
compiles that module to a native executable. Every command builds it on
demand, so there is nothing to select. The build takes about a second,
plus a download of about 7 MB the first time.

[The build script](tools/wtime-extractor.sh) uses the Linux releases of
[Goosew v2026.6-18](https://github.com/mewhhaha/goose-to-wasm/releases/tag/v2026.6-18)
and [wtime v0.18.39](https://github.com/mewhhaha/wtime/releases/tag/v0.18.39).
It checks pinned SHA-256 digests for both archives and both tools, then
writes `build/extract-wtime.wasm` and `build/extract-wtime`.

These pins build our tools only. The compiler being proved stays at
`2ac92981326333b71a1e6b3c911c69171c149cca`. Use its matching `GOOSEW`
and `SELFHOST`. Updating the tool pins does not move that target.

Two settings let the extractor read a full compiler dump of about 275 MB.

- `--wasm-fixed-regions` is required. Without it, programs built by
  Goosew v2026.6-18 read zeros for most of a large stdin input. The
  layout needs a 256 GiB virtual address range, which stays sparse.
- `--output-limit` is set to the size of each checked input, because the
  host counts stdin against its 256 MiB default.

Other platforms build the extractor with Goosew's C output and Clang.
Select that build on Linux with `GOOXEDO_EXTRACTOR=clang`. Each receipt
records its extractor digest, so switching builds requires fresh receipts
for full replay.

`make compare-extractors` builds both and compares every planned compiler
model, single-name selection and a rejection. CI runs it on every full
proof gate. The compiler bootstrap, Node-hosted Wasm checks, Clang oracles
and BendTT kernel do not use this pipeline.

## Prove a byte reader

Run `make read` to check the unmodified offset overloads of
`binary.read_u8` and `binary.read_i8`. To select just one, run

```sh
./gooxedo verify ../goose-to-wasm/build/bin/stdlib/binary.goose read_u8 \
  examples/read_u8 --params "const u8[:],i64" --wasm -O2
```

The [specification](examples/read_u8/LAWS.bend) walks the input list at
the requested position. It returns the byte and `true` if present, or
zero and `false` if absent. The [proof](examples/read_u8/PROOF.bend)
proceeds by induction on the list and the offset. A second theorem covers
every negative i64 offset on a valid slice. Both require a successful
return. An out-of-bounds load produces a fault and cannot satisfy them.

The extractor follows the checked call into `range_ok` and uses its actual
body. The independent capture resolves the same symbol and records a
frame of argument bindings and the callee body. This proof includes the
early return, the two result values and a read from an immutable buffer.
On Wasm, it also checks the instructions of both functions, the call
binding and the result of the byte load. [Memory.bend](src/Memory.bend)
proves that this load agrees with absolute indexing in linear memory.

The [signed reader](examples/read_i8) calls the unsigned reader, unpacks
both results and reinterprets the byte as an i8. Its contract preserves the
eight bits with a signed tag. The Wasm proof tracks `i32.extend8_s` and
the runtime test checks every signed result from −128 through 127.

## Prove an endian conversion

`make words` verifies the signed and unsigned 16-, 32- and 64-bit offset
readers in both byte orders. For example, `read_u16le` must return the low
byte plus 256 times the next byte. It must return `(0, false)` whenever
either byte is missing. The [specification](src/Endian.bend) slices
the list, orders the digits from low to high and interprets them in
base 256. The [proof](examples/binary/u16le) covers every list and offset.
The [64-bit reader](examples/binary/u64be) calls two 32-bit readers.
A regrouping lemma proves that its nested shifts still implement that
same byte-by-byte interpretation.

`make helpers` also verifies the six internal decoders such as
[`u64be`](examples/binary/helpers/laws/u64be.bend). Each expects enough
bytes for one complete field. Its [preconditions](examples/binary/helpers/u64be.json)
also specify how many bytes the nested calls need. The public offset
readers prove those requirements themselves and accept every offset.

The [bit proofs](src/Bits.bend) explain when a shifted OR has that
arithmetic meaning. They prove that a bounded integer can be recovered
from its bits, that the two fields are disjoint, and that joining two
`n`-bit values fits in `2n` bits. See the [Wasm checks](docs/wasm.md#integer-reads)
for how this applies to the emitted instructions.

The [unsigned LEB128 proofs](src/Leb.bend) cover arbitrary bit widths.
Given enough output space, a strict decoder recovers the original number.
The length is positive, fits the byte budget and cannot be shortened by
one byte. Ten bytes suffice for all 64-bit patterns. Run
`bend src/Leb.bend --verdict` to check the arithmetic independently.

The [signed LEB128 proofs](src/Sleb.bend) reserve the high bit of the
last group for the sign. They cover both extremes of `i64` and show
that the shortest encoding decodes to the original 64-bit pattern.
The [complement lemmas](src/Complement.bend) represent a negative value
as `-1 - x` and prove how its magnitude changes under arithmetic right
shift. Run `bend src/Sleb.bend --verdict` for the signed arithmetic.

`make cursors` checks the same integer formats through `Reader&` and
also checks the signed byte overload. Each [contract](examples/binary/cursor/laws)
specifies the byte order, width and any narrow signed extension.
The [source proof](examples/binary/cursor/PROOF.bend) shows that the
offset reader returned exactly the field requested. A complete field
advances the position by its entire width. An incomplete field returns
zero and leaves the original position intact. The proof checks the
[condition on each call](examples/binary/cursor/CALLS.bend) to `advance`.
The [Wasm proof](examples/binary/cursor/BACKEND.bend) compares the return
values and the full cursor, including the original byte list.

`make floats` covers the eight binary32 and binary64 offset and cursor
readers in both byte orders. Their [contracts](examples/binary/offset/laws)
specify the exact bits of the result, including signed zeros and NaN
payloads. The source interpretation recognizes only the declared bit
reinterpretation intrinsics with matching signatures. The compiled proof
checks the actual Wasm reinterpretation instructions. Floating-point
arithmetic is outside this fragment.

## Prove a byte writer

`make write` checks [all 18 binary writers](examples/write.json) and
their Wasm bodies. Each function takes a leading exclusive `u8[>..]&`
and returns no Goose value. The proof observes the final buffer instead.
For example, to check a big-endian float writer, run

```sh
./gooxedo verify ../goose-to-wasm/build/bin/stdlib/binary.goose write_f64be \
  examples/binary/write --wasm -O2
```

The [laws](examples/binary/write/laws/write_f64be.bend) keep the original
byte list intact and specify the exact suffix in address order.
The [round-trip proof](src/Write.bend) then applies the
[reader specification](src/Endian.bend) at the old length. It recovers
the entire payload for every input that fits its declared width,
including the bits of signed integers and floating-point values.
This proof uses the specification of the offset reader. It does not
execute a second Goose function. The [compiled proof](docs/wasm.md#appending-bytes)
requires a contiguous buffer with room for the append in its arena,
an inline length and no active header publication channels. It proves
that the payload, length and arena cursor agree on return.

A writer can also bind a fully initialized local array and append it,
for example `let bytes: u8[2] = [first, second]; out.append(bytes);`.
The [compiled array examples](examples/emission) use 48 bytes of
reserved scratch space. Verify one directly with

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose wb_copy examples/emission/bulk \
  --module ../goose-to-wasm/selfhost/wasm.goose --wasm -O2
```

A terminal `if` in a writer may select between blocks of byte appends
and direct calls. For example, [`wb_op`](examples/emission/instruction)
uses two or three bytes for a small immediate and calls the shared
integer writer for larger values. The [memory instruction writer](examples/emission/memory)
also writes an alignment byte. Their laws cover every input, including
the two boundaries where the implementations change.

```sh
s=../goose-to-wasm/selfhost
./gooxedo verify "$s/main.goose" wb_mem examples/emission/memory \
  --module "$s/wasm.goose" --wasm -O2
```

### Long sequences of writer calls

The [fixed writer examples](examples/emission/fixed) check the compiler's
allocator, floating conversion, header publication, prefix mapping and
address resolver body writers. Each source law preserves an arbitrary existing prefix
and specifies the bytes appended by each call. The allocator emits
72 bytes for 32-bit addresses and 73 for 64-bit addresses. The float
writer emits 114 bytes. The resolver emits 130 or 131 bytes, with a
different page mask and shift for each address size. These laws describe the emitted instructions.
Correctness of the arithmetic when those instructions run is a separate
obligation.

```sh
s=../goose-to-wasm/selfhost
./gooxedo batch "$s/main.goose" examples/emission/fixed/plan.json --coverage "$s"
```

For this source proof, `PROOF.bend` imports `./WriterTrace.bend`. The
[generator](proof_writers.py) takes one literal byte list per call from
`narrow()` and, for writers with a Boolean width flag, `wide()`.
Use `Nil{}` when a call emits nothing. The current proof handles a
sequence of direct calls on the leading output buffer with fixed loop
bounds in the callees. Constant locals may come first, including ones
chosen by the width flag. The bytes and constants of each mode are then
checked at every call. It requires at least one such loop and no
input-dependent traversal. [Bend checks](src/FixedWriter.bend) each
intermediate buffer, the whole captured call tree, and the same tree
with any callee conditions inserted. Full replay regenerates the proof.
[Compact signed groups](src/CompactGroups.bend) agree with the integer
encoder for every input bit list.

Add `--wasm -O2` to check the optimized bodies as well. Then `BACKEND.bend`
imports `./MachineTrace.bend`, which [another generator](proof_machine.py)
derives from the quoted instructions. The [Wasm notes](docs/wasm.md#fixed-writer-sequences)
describe the proof and its limits.

### Decimal digits

The [unsigned writer](examples/emission/decimal) fills a zeroed local
array from its end, then appends the written suffix. The captured loop
carries the array, the signed position and the remaining `u64`. Its
budget is one test more than the array length. The [proof](src/DecimalWrite.bend)
gives the exact bytes for every input, and shows that they read back as
the word in base ten, take at most twenty digits and have no leading
zero, except for zero itself.

The signed writer handles one digit, two digits and larger values in
separate branches, and gives negative values to the builtin `format`.
Its [proof](src/DecimalSigned.bend) covers every `i64`: a negative value
is a minus sign and the digits of its magnitude, including the signed
minimum. The meaning of `format` on an `i64` is `signed_digits` in
[Semantics](src/Semantics.bend). It is part of the source semantics, not
something these proofs derive.

Both also have [proofs of their compiled code](docs/wasm.md#decimal-writers),
for a buffer with enough free space.

A separate plan covers one small caller that writes a cache field. It is
a source proof only.

```sh
s=../goose-to-wasm/selfhost
./gooxedo batch "$s/main.goose" examples/emission/decimal/plan.json --coverage "$s"
python3 tests/decimal_writer.py
```

### Variable-length integers

The [unsigned LEB128 writer](examples/emission/uleb) treats all 64 bits
of its signed argument as an unsigned number. The [proof](src/LebWrite.bend)
checks the one-byte and two-byte fast paths and the loop. It shows
that the appended bytes decode to that pattern, have the shortest
possible length and take at most ten bytes. To check both the Goose
source and the emitted Wasm, run

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose wb_u examples/emission/uleb \
  --module ../goose-to-wasm/selfhost/wasm.goose --wasm -O2
```

[Composite writers](src/Parts.bend) use the integer proof at any
position in an output buffer. The source and Wasm proofs cover a
[length-prefixed name](examples/emission/name), a
[section](examples/emission/section), a
[counted section header](examples/emission/counted), a
[function signature](examples/emission/signature) and
[import](examples/emission/import) and [export](examples/emission/export)
entries. Each law specifies the complete appended byte sequence, including
the order of lengths, payloads, tags and indices. The lengths and indices
are encoded as their low 64 bits. The laws describe what the compiler
emits for arbitrary inputs. They do not require the result to be a
well-formed Wasm module or the names to be valid UTF-8.

```sh
s=../goose-to-wasm/selfhost
./gooxedo verify "$s/main.goose" wb_signature examples/emission/signature \
  --module "$s/wasm.goose" --wasm -O2
```

For example, the signature proof follows two calls to the actual compiled
length encoder. It proves that the result list starts after the parameter
list, even when either is empty or a length uses multiple bytes. The
[Wasm proof](docs/wasm.md#composite-writers) reserves ten bytes for
each integer and uses only the space needed for its shortest encoding.
Use `--library` in place of `--wasm -O2` for the source proof alone.

When a call replaces the writer's output, the interpreter binds the
returned buffer once. [The strict binding proof](src/Refine.bend)
shows this agrees with substituting the call at every later use,
including the case where the call failed.

For [signed LEB128](examples/emission/sleb), the [source proof](src/SignedWrite.bend)
checks the two fast paths from −64 through 63 and from −8192 through
8191. It also checks the loop's arithmetic shift and sign-dependent
exit. The [codec](src/Sleb.bend) proves that the shortest encoding
decodes back to all 64 input bits, including the minimum signed integer.

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose wb_s examples/emission/sleb \
  --module ../goose-to-wasm/selfhost/wasm.goose --wasm -O2
```

A final `loop` in a byte writer can carry the output and one mutable
local into its next iteration. The translator generates a recursive
function on a ten-step budget. The [interpreter](src/Goose.bend)
independently expands the captured loop and binds both values again
after each step. An early return completes the write. Reaching the
end of the tenth iteration without returning faults, so acceptance
requires a proof that every admitted input terminates within the bound.
For these writers the model maps each i64 or u64 input to its low
64 bits at the function boundary.

The [machine proof](docs/wasm.md#variable-length-integers) checks the
actual loop bodies for both encodings. At `-O0` it follows a call to
`wb_pair`. At `-O2` it checks the inlined two-byte write and restores the
scratch frame. Both require ten spare bytes in the destination.

The [size proofs](src/Width.bend) tie `wb_u_width` and `wb_s_width`
to the exact number of bytes each writer appends for the same argument.
For a nonnegative local index, `wb_local_len` counts one opcode plus
the unsigned encoding of the index. It returns two on negative inputs.

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose wb_s_width examples/emission/signed-width \
  --module ../goose-to-wasm/selfhost/wasm.goose --wasm -O2
```

These functions end with a `while` loop that increments a counter and
right-shifts another local by a constant. The extractor checks that
the counter starts at an integer literal from 0 to 255. Ten evaluations
of the guard allow at most nine increments before a successful return.
The proofs establish that this budget suffices for all 64-bit inputs.

## Prove a state transition

`make read` checks [`reader`](examples/reader_init), including the exact
input buffer and zero initial position. Gooxedo recognizes both the
optimized two-value return and the unoptimized writes through a separate
result pointer. It checks which convention the module actually uses.

`make read` checks [`subreader`](examples/subreader) as well. On success
the child starts at position zero over the requested region of the
original buffer. The parent advances by that region's size. On failure
the parent stays put and the child starts at zero over the empty prefix.
The [compiled proof](docs/wasm.md#returning-a-record) assumes a writable
output record and 48 disjoint bytes of scratch space.

`make read` verifies [`skip`](examples/skip) for arbitrary positions and
sizes. It checks the complete range before changing the cursor. Skipping
zero bytes at the end succeeds. Skipping past the end returns false and
leaves the cursor unchanged.

`make read` also verifies the [stateful overload](examples/reader) of
`binary.read_u8`. Select it by its reference type.

```sh
./gooxedo verify ../goose-to-wasm/build/bin/stdlib/binary.goose read_u8 \
  examples/reader --params 'Reader&' --wasm -O2 \
  --contracts examples/advance/conditions.json
```

The proof covers every initial byte list and position. A successful read
advances the position by exactly one, including when the byte is zero.
An unsuccessful read leaves the position unchanged. Both paths preserve
the entire byte buffer. [Bounds.bend](src/Bounds.bend) proves that a
successful increment fits in a signed word if the slice length does.

The reference profile accepts one leading exclusive reference to an
ordinary record with fields `const u8[:]` and `i64` in that order. The
model takes the initial bytes and position as separate arguments. The
result pairs the function's return values with the final record. The
extractor supports field reads, a guarded `+=` on the position and a
direct reborrow by the last call in a return. It rejects escaping references
and additional reference parameters. Liveness, exclusivity and stability
of the backing buffer are caller obligations. The [compiled proof](examples/reader/BACKEND.bend)
includes the store to the position field and the final record.

The helper [`advance`](examples/advance) takes a success flag and size
from its caller. When the flag is true, the new position must fit in the
buffer. The [caller proof](examples/reader/CALLS.bend) shows that the
reader always meets that requirement. The reader has no entry condition.
See [preconditions and calls](docs/contracts.md) for running these checks
independently or supplying another contract.

## Prove a borrowed slice

`make read` checks the [offset](examples/read_bytes) and
[stateful](examples/reader_bytes) overloads of `binary.read_bytes`.
On success the returned view has the requested offset and length in
the original input. Every index inside it reads the corresponding byte
in that input. On failure it is the empty prefix, even if the offset
was past the end. The cursor moves by the requested size on success
and stays put on failure. An empty read at the end succeeds.

The model represents `data[lo..hi]` by retaining the whole backing list
and adjusting the view's starting offset and length. It checks both
bounds and admits an i64 addition as the upper endpoint only. The
[endpoint proof](src/Slices.bend) shows that the mathematical sum fits
the signed type whenever the slice succeeds and the input length is
valid. A missing lower bound is zero.

The [Wasm proof](docs/wasm.md#returning-a-slice) also checks the packed
pointer and length. It requires a single input buffer, with an end
address representable in 32 bits.

## Prove a loop

`make read` checks the [offset](examples/read_name) and
[stateful](examples/reader_name) overloads of `binary.read_name`.
The function validates an entire fixed-width field and returns the
bytes before its first zero, or the whole field if there is no zero.
The cursor consumes the **field width** even if the returned name is
empty. An invalid field leaves the position unchanged.

[Scan.bend](src/Scan.bend) specifies the name by dropping the bytes
before the field and counting its nonzero prefix. The proof relates
this list operation to the actual indexed loop by induction on the
remaining field width. The invariant keeps the absolute position at
`at + i`, with `i` bytes visited and `width - i` left. It proves that
the length check stops the scan before the first invalid index. A
separate lemma bounds each enabled increment in signed arithmetic.

The supported statement form is `var i = 0;` followed by
`while i < field.len && field[i] != 0 { i++; }`. Other byte comparison
operators and byte constants also work. Both inputs to the scan must
be local slice names. The index must be the same symbol at the bound,
load and increment. The model executes the guard again when the budget
of `field.len` increments runs out. A still-true guard faults, so a
successful proof covers all iterations for every input length.

With `--wasm` the [instruction proof](src/Loop.bend) runs the quoted
loop for that same input width. It covers both the repeated bounds
check at `-O0` and the cached pointer and length at `-O2`. See the
[Wasm loop model](docs/wasm.md#loops) for the restrictions.

### Iterate over a byte slice

The compiler's [`same_bytes`](examples/iterate/same) compares two
`u8[:]` parameters. Its contract says the result is true exactly when
the lists are equal. A different length or the first unequal byte
ends the comparison, and two empty inputs compare equal.

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose same_bytes \
  examples/iterate/same --module ../goose-to-wasm/selfhost/model.goose --wasm -O2
```

A final `for c, i in a` or `for c in a` followed by a return can
contain a single guarded return. The [source proof](examples/iterate/same/PROOF.bend)
supplies a `translation` lemma for the generated recursion. Gooxedo fixes
its statement and checks it against the captured program. The
[Wasm proof](examples/iterate/same/BACKEND.bend) uses the same suffix
invariant with the actual byte loads and branches. See the
[iteration argument](docs/wasm.md#slice-iteration).

Callees can traverse a slice computed by the caller. The source verifier
computes its length after binding the actual arguments and checks the
length again at loop entry. The [`token_is` proof](examples/tokens/is)
uses two specializations of `same_bytes`. One compares an empty literal
for a missing token, the other compares the token's interval within
`Program.text`. [The comparison theorem](src/Window.bend) proves equality
of the selected byte lists for arbitrary valid offsets and lengths,
including overlapping slices. A failed range check remains a fault.
The [Wasm proof](examples/tokens/is/BACKEND.bend) covers the linked
comparisons at `-O0` and both inlined loops at `-O2`.

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose token_is \
  examples/tokens/is --module ../goose-to-wasm/selfhost/model.goose \
  --wasm -O2 --contracts examples/tokens/is/conditions.json
```

[`same_name`](examples/tokens/same/LAWS.bend) compares two token
indices. Equal indices return true immediately. Two present identifiers
with positive `text_start` fields compare those keys. All other pairs
compare their spelling, treating a missing token as empty. The
[entry contract](examples/tokens/same/conditions.json) requires valid
spans only for the tokens whose text is needed. The `necessary` law
and totality proof show that this condition characterizes exactly
when the source model returns a boolean.

The `extended` law proves that appending any bytes to the source text
preserves every previously defined comparison with the token table
unchanged. It covers the index and key shortcuts, even when the unused
spans are invalid. The [proof](src/Names.bend) shows that each byte
read by the slow path lies in the old prefix. In both Wasm builds
the [test](tests/wasm.mjs) moves the text, appends 257 bytes, overwrites
the old storage and checks all 520 previously defined pairs again.
The law assumes prefix preservation. It does not prove that the allocator
copies the bytes or updates all references.

The `spelling` law gives byte equality when both texts can be read and
[the interner's keys](src/Names.bend) agree exactly when spellings agree.
The `interned` law derives that invariant from an
[executable insertion audit](src/Intern.bend). Supply a history of token
IDs, newest first, and a probe plan. For each identifier with a positive
key, the audit checks the key against the result at its last insertion.
No pairwise comparison of stored keys is required.

The proof starts with an empty table. An insertion reuses the first
matching representative or takes the first vacancy, storing the token
ID plus one. It preserves all earlier successful lookups. A full table
can still reuse a key. The `collisions` example inserts `a`, `b`, `a`
into two slots with a common starting bucket and checks three failures.
`Masked` uses FNV-1a and linear probing. With correct stored hashes,
the `filtered` law justifies comparing hash and length before bytes.

The [`inserted` law](examples/tokens/same/LAWS.bend) compares a newly
interned token with a different token whose ID was valid before the
insertion. It covers both a new slot and a duplicate hit. The
[token update](src/Intern.bend) writes the supplied hash and issued ID
to columns 0 and 3. It proves that all spellings, the earlier token's
entire row and its lookup survive the update. Given a writable target
row, a successful issuance and valid text ranges, `same_name` on the
updated rows returns byte equality. The lookup model compares bytes
directly. Matching the real hash filter requires the extra hash
consistency premise above.

[Rehash.bend](src/Rehash.bend) models the resize loop. It moves the old
representatives into an empty table, probing only for vacancies. The
`relocation` law shows why that shortcut works when each representative
has a distinct spelling. The executable `ready` condition checks that
property and a reachable vacancy at each move. Under this condition,
`retained` proves that every previously issued ID included in the move
still resolves to its original spelling and key. The new probe plan
and insertion order can differ from the originals. The `rehashed` law
for `same_name` needs only the two tokens' links to those representatives
and valid spans.

The [`resized` law](examples/tokens/same/LAWS.bend) derives those links
from the original insertion records. The scan visits buckets zero through
the old mask, skips vacant buckets and converts each positive entry
to its zero-based token ID. It builds the list in reverse so rebuilding
from the tail preserves the compiler's order. The `masked` proof bounds
the first hash and every subsequent probe, including wraparound. The
`gathered` proof shows that a successful lookup must therefore have its
representative in the collected list. Neither token has to be the
representative itself.

The [`enlarged` law](examples/tokens/same/LAWS.bend) derives `ready`
when the new capacity is a strictly larger power of two, its exponent
is below 63, and the moved representatives have distinct spellings.
[Vacancy.bend](src/Vacancy.bend) proves that a single write can occupy
at most one position along a path with no repeats.
[Relocation.bend](src/Relocation.bend) counts the old entries and proves
that masked probing reaches a free slot within one circuit. Even with
every old bucket occupied, at least one slot is free after relocation.
The `published` law follows the next insertion through both duplicate
and new spellings. It computes the one-based ID, updates both metadata
fields and proves that `same_name` compares the new token and an earlier
one by spelling. It requires a writable new row, valid spans, a prior
issuance for the earlier token and distinct spellings among the moved
representatives. The proof derives successful issuance for the new token.

The [capacity proof](src/Capacity.bend) starts an empty table with
16,384 slots. For an existing table the `interned_at_capacity` law
tests whether twice the pending count exceeds the current capacity.
It proves that the original table or its doubled replacement has a
vacancy and retains the earlier key. It computes the new token's FNV
hash and ID before comparing the two tokens. The old capacity must be
a power of two with exponent below 62. The [count proof](src/Occupancy.bend)
starts a blank table at one occupied slot after the first insertion.
Given an accurate stored `ident_count`, the same law shows the next
stored count equals occupancy. Collecting and relocating representatives
preserves the count. Only a vacancy increments it, even on a collision
or a resize triggered by a duplicate. This assumes distinct representative
spellings, a valid earlier lookup, separate token rows and valid spans.

The `producer` law accepts a [bucket array](src/Buckets.bend) whose
last write to each slot wins. Every in-range slot must represent its
abstract entry. Each occupied slot references a token whose stored
hash equals the FNV digest of its spelling. The producer starts from
these actual slot values, scans the array in index order when growing,
rehashes with saved hashes, and checks the hash, length and bytes on
lookup. Its write operation can overwrite an occupied slot. The proof
shows that every insertion is into a vacancy, and that unchanged and
new buckets keep their correct cached hashes after the token update.
The stored count, unchanged earlier token row, and exact equivalence
between equal IDs and equal spellings follow together. The consumer
law runs `same_name` on those updated rows.

Run the [producer checker](trusted/producer.py) on the pinned source.
The last line below repeats the source and IR checks, checks the
archived BendTT proof, and regenerates it from the current libraries.

```sh
./gooxedo frontend --source ../goose-to-wasm/selfhost/model.goose --prove-interner -O2
./gooxedo replay build/interner-<id>/interner.json
```

The checker matches the complete token stream of `intern_ident`, the
reviewed typed tree (including local bindings, loop targets and builtin
calls), token column order and the seven scalar stores. Its translation
to [Producer.run](src/Producer.bend) is trusted. Bend checks the following
claims about that model.

* `first` and `initialized` cover an empty table, with a separate proof
  that the initial capacity is 2¹⁴. A successful first insert occupies
  one slot. Failure to allocate leaves the table empty.
* `execute` accounts for scratch space one saved slot at a time and
  checks room for the replacement after clearing. On success it gives
  the bucket and ID guarantees above. On scratch exhaustion the old
  table, count and token rows survive. On resize exhaustion the table
  length is zero and the old count and rows survive.
* `retained` proves that looking up either token after a successful
  request retrieves its issued ID, including across relocation.

The storage contract requires valid byte spans in immutable text, a
fresh writable token row, correct incoming FNV hash, valid one-based
representatives and the count and lookup invariants above. The token,
text, scratch and table storage must be disjoint, with stable references
during the call. All offsets, lengths, IDs, counts and intermediate
arithmetic must fit their machine types. Space is measured in available
whole i32 slots, including any capacity the allocator can supply. The
model assumes array iteration in index order, zero-filled successful
resize and a host that stops on allocation failure. It observes live
array contents, lengths, count and token rows. Pool cursor arithmetic,
address validity and the implementation of the allocator remain
[separate obligations](https://github.com/mewhhaha/gooxedo/issues/7).
This projection does not add a whole-body Wasm replay for `intern_ident`.

[Direct Wasm tests](tests/interner.mjs) exercise two independent pool
limits with a duplicate and a distinct spelling with the same hash.
On the pinned builds, failing to save the old representative calls
`abort` with the original table intact. Failing to resize after
`clear()` calls `abort` with length zero, the cursor rewound and
the old count still present. The host stops execution at the call.
This second failure invalidates the count invariant. Discard that
state. These tests make no rollback guarantee.

The [runtime test](tests/interner.goose) exercises the actual `intern_ident`
and `same_name` functions with the default allocation and initial
capacities 1, 2, 4, 8, 16 and 32. It counts occupied slots after every
request, checks wraparound and distinct names with the same full hash,
and triggers a resize on a duplicate in both Wasm builds.
After inserting both colliding names, it appends 65,537 bytes to
the text and checks the old spellings, representatives and duplicate
lookups again.

The [`extend_text` proof](src/Intern.bend) checks every token's range
against the **old** text. It shows that the spelling at every occupied
slot stays the same across an append, so the complete probe chain still
reaches the original representative. The `grown` law uses two such
lookups to prove that `same_name` returns byte equality on the larger
text. It assumes a fixed token table, unchanged prefix and probe plan.

The [`issued_i32` law](src/Intern.bend) proves that a successful
one-based ID is positive as an i32, survives storage in 32 bits and
widens back to the same value. It requires the selected representative
to have a token row with the metadata fields and the packed array
of 32-byte tokens to occupy less than 2³² bytes. A new slot uses the
incoming row. A duplicate uses the old representative.

The comparison and safety proofs apply even to tables with inconsistent
keys. The [machine proof](docs/wasm.md#comparing-names)
checks the linked `-O0` and inlined `-O2` forms of both lookups and both
byte comparisons.

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose same_name \
  examples/tokens/same --module ../goose-to-wasm/selfhost/model.goose \
  --wasm -O2 --contracts examples/tokens/same/conditions.json
```

The same induction proves [`validation_c_identifier`](examples/iterate/identifier).
It accepts an ASCII letter or underscore followed by
zero or more ASCII letters, digits or underscores. The
[specification](src/Identifier.bend) treats keywords like any other
matching name. A separate compiler function checks for reserved words.

### Carry a hash through a loop

[`bytes_hash`](examples/iterate/hash) initializes an unsigned local,
assigns it once per byte, and returns it as an i64. Its
[contract](examples/iterate/hash/LAWS.bend) proves the 32-bit FNV-1a
result and an incremental law. Processing a suffix with the prefix
hash as its seed gives the same answer as processing the whole input.

Use `["fnv1a32", "bytes"]` in a condition to compute the same hash
of a byte slice parameter, zero-extended to i64. The
[`cg_signature_slot`](examples/loops/cg_signature_slot.json) and
[`cg_data_slot`](examples/loops/cg_data_slot.json) conditions use it
to start a bounded walk at the hash masked by the last slot index.
They require a nonempty slot table, safe arithmetic, valid byte spans
for the occupied rows on that walk and a reachable free slot. The
function may return earlier if it finds an exact byte match.

The lifetime checker's [`life_hash_step`](examples/lifetimes/hash)
uses a 64-bit multiplication and a final XOR with a logical right shift.
Its [finalizer](examples/lifetimes/finish) mixes the high bits twice and
returns a nonnegative signed value. The proofs share [word and bit
arithmetic](src/Hash.bend).
See [the hash argument](docs/wasm.md#hash-arithmetic) for the literal
encoding and the loop invariant.

### Follow parent links

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose lin_scope_is_inside \
  examples/tables/ancestors --module ../goose-to-wasm/selfhost/checker.goose \
  --contracts examples/tables/ancestors/lin.json --wasm -O1
```

The [ancestor theorem](examples/tables/ancestors/LAWS.bend) covers both
`lin_scope_is_inside` and `coro_scope_is_inside`. The answer is true
exactly when the requested scope appears on the complete parent path.
The starting scope counts. Negative IDs never match.

The starting ID must be negative or in bounds. Every parent must be
negative or point to an earlier row. [The termination proof](src/Links.bend)
constructs the path and proves its length is at most the number of rows.
Establishing [that ordering](docs/contracts.md#descending-links) at
each caller is a separate obligation.

### Resolve a reference type

`operation_value_type` follows `Type.element` while the type is a
reference. [The proof](examples/tables/resolve/LAWS.bend) identifies
each reference it follows and the exact result, either a negative
sentinel or the first type of another kind. The
[path condition](docs/contracts.md#paths-in-either-direction) admits
forward and backward links. Only the path from the given type matters.
The proof also establishes the converse. Every input for which the
model produces a value satisfies the condition.

Three [syntax-tree walks](examples/tables/unwrap) follow the same
path argument with signed 32-bit links. `cg_hoist_unwrap` and
`opt_unwrap_deref` skip unary dereferences. `lin_unwrap_synth` skips
unary nodes with the synthetic flag instead. Each proof identifies
the first node the function keeps, or the sign-extended sentinel.

[`life_cycle_head`](examples/tables/cycle) follows a frame's cycle
link while the current ID is positive and the link is nonnegative
and different from that ID. A self-link ends the walk at its own
frame. Zero ends it before a load, even for an empty table.

[`life_find_exit`](examples/tables/exit) reads the current frame to
find the start of an exit list. It returns the first matching exit
or a negative sentinel. The proof covers both tables. An unused
link after a match places no restriction on the call.

Two walks run more statements once the loop ends.
[`cc_cursor_symbol`](examples/tables/cursor-symbol) skips dereferences,
then reads the symbol of a name. [`validation_array_type`](examples/tables/array-walk)
follows references from a node's type and accepts an array or slice.
The statements after the loop may be immutable locals and guards with
a single return. They see the cursor where the loop stopped. Both laws
hold for every table and start, including a missing row or a cycle.

[`check_resolve_component`](examples/checker/resolve-component) stops
at a match with a `break`, then writes to a table. It looks for the
first field with the name of a component symbol. On a match it binds
the symbol to the field, copies the type and clears the mutable flag of
a constant field. The [law](examples/checker/resolve-component/LAWS.bend)
gives the answer and the complete program afterwards, so no other row
or column can change. It holds for every input, including those that
fault. The [entry condition](examples/checker/resolve-component/conditions.json)
rules out faults. For an owner of a structure type with a declaration,
the chain of fields must be acyclic and every token must have a valid
span, even if another check ends the call before the search.

After such a loop the function may assign i32, u32 and i64 columns of
one table, either directly or in a guard with no `else`. An i64 column
also accepts an i32 value or `&=` with a complemented mask.

[`validation_contains_binding`](examples/tables/nested) calls itself for
every sibling in a list of children, then for three more children in
its final `return`. It looks for a variable with a given symbol and
stops at nested functions and imports. The
[law](examples/tables/nested/LAWS.bend) covers every table, row, symbol
and depth, but it allows only 130 nested calls. A negative depth can
need more, and the law then promises no answer.
The function cuts off its own depth above 128. That bounds the nesting,
but a cycle of siblings can still run forever. The
[condition](examples/tables/nested/conditions.json) therefore asks for a
nonnegative depth and finite lists of children, and a
[separate proof](src/NestTotal.bend) shows that every such call answers.

[`validation_fresh_local`](examples/tables/fresh) checks a name's symbol
and type, then starts that search from another node. Its
[law](examples/tables/fresh/LAWS.bend) covers every input, and a missing
row is a fault. The [condition](examples/tables/fresh/conditions.json)
asks for the expression's row, an optional owner and finite lists of
children. Only a name needs its symbol and type rows.
It also proves that this call, and every recursive call below it,
meets the [condition of the search](src/NestGuard.bend).

[`cg_heap_expr_mentions_sym`](examples/tables/heap_sym) looks for a name
of a given symbol in an expression. It calls itself for up to three
operands, each behind a test of its link, and then for every child in a
list. It answers yes for a missing node or past a depth of 24, so a yes
can also mean that the search gave up. The
[law](examples/tables/heap_sym/LAWS.bend) covers every input but allows
only 26 nested calls. A negative depth can need more, and the law then
promises no answer. The
[condition](examples/tables/heap_sym/conditions.json) asks for a
nonnegative depth, a negative or valid node and finite lists of
children.

[`life_find`](examples/tables/interval) finds a root in one set. A set
is a run of rows in another table, sorted by root. The
[law](examples/tables/interval/LAWS.bend) describes the search that the
source makes, so it also covers a run that is not sorted, where halving
can miss a root. The [condition](examples/tables/interval/conditions.json)
asks for the set's row and a run inside the other table.

[`life_effect_recursive`](examples/tables/effect) follows the
alternatives of a place. For each one whose root belongs to the frame,
it walks the frame's cells and calls that search until one succeeds. The
[law](examples/tables/effect/LAWS.bend) covers every table and every
place and frame. The [condition](examples/tables/effect/conditions.json)
asks for both rows, two finite chains with valid links, and
[valid runs](docs/contracts.md#runs-of-rows) in all sets. It also proves
that each search meets its own condition. See
[a walk inside a walk](docs/wasm.md#a-walk-inside-a-walk) for the bounds
on both loops.

[`check_in_defer_body`](examples/tables/defer_body) tells whether a
`return` would leave the body of a `defer`. It looks at the open loops
from the last one down. For each `defer` among them it compares the
defer's function with the current function. If that is a function value,
it goes on with the function around it, and it stops after the first
function that is none, such as a nested function with a name. The
[law](examples/tables/defer_body/LAWS.bend) covers every table, count
and starting function. The
[condition](examples/tables/defer_body/conditions.json) asks for a valid
node in each open loop, and for a chain of functions that ends and stays
inside the tables. It asks for both even if an earlier match would end
the search.

### Check the iteration limit

Except for the last nine, the table walks above include a `cutoff` law.
With the stated input conditions, any finite run that returns a value agrees with the
verified result. Once the number of visits exceeds the number of rows,
all larger budgets also agree. The [counting proof](src/PathBound.bend)
uses the number of unvisited rows, so taking a forward link is safe.
The two parent walks use their decreasing row numbers instead.
See [the machine proof](docs/wasm.md#table-walks) for the corresponding
statement about the emitted instructions.

## Verify parts of the compiler

From a trusted checkout with the [tools above](#prove-a-standard-library-function)
and Node.js, run the following. The default checkout is `../goose-to-wasm`.
The command uses its `build/bin/goosew` unless you set `GOOSEW`. It also
executes the checkout's `scripts/run_wasm.mjs`.

```sh
./gooxedo compiler
./gooxedo compiler ../goose-to-wasm -O0
./gooxedo compiler ../goose-to-wasm --all-planned --self-compile
./gooxedo compiler ../goose-to-wasm --program examples/gate/gate.goose examples/gate/plan.json
```

The default run builds `selfhost/main.goose` as a Wasm32 library at
`-O2`. It runs concrete checks first, then proves 12 functions in that
build. The [six event emitters](examples/events.json) cover control
bytes, local access, allocation, and event recording. The other six
are `cg_local`, `wb_byte`, `wb_op`, `wb_pair`, `wb_triplet` and `wb_u`.
Gooxedo matches the entry requirements of `cg_local` and `cg_record`
against seven checked caller–callee pairs. Calls into the group from
elsewhere in the compiler still need their own proofs.

Gooxedo checks the [startup wrapper](docs/wasm.md#selfhost-startup-and-exit)
and uses that same Wasm library as a compiler. It proves the complete
[arithmetic example](examples/arithmetic/plan.json) with the native
compiler, then requires the Wasm compiler to reproduce its checked IR,
function bindings and Wasm bytes. Repeat `--program SOURCE PLAN` to check
your own libraries. Each [plan](#check-several-functions-together) must
cover every implemented top-level function in the entry module and pass
the [call checks](#check-a-whole-module).

Use `--all-planned` to verify every body in [the compiler plan](examples/compiler.json)
at `-O2`. Gooxedo checks all captured calls in the plan. For the two
generated variants of `same_bytes`, it additionally checks the declaration,
signature, Wasm bytes and complete Bend input and target terms against
the unconditional original. For the generated signed minimum, it
[checks a separate proof](trusted/min_i64.bend) of the concrete template
instance and the emitted body. The additional Wasm argument is arbitrary.
A missing proof or a different condition
fails the run. The linked module receipt lists the entry conditions
that callers outside the plan must still establish.

Add `--self-compile` to either run to check [a Wasm self-build](docs/platform.md#wasm-self-build).
The exact module whose bodies were checked must compile
`selfhost/main.goose` again and reproduce the native build's checked IR,
ordered function bindings and Wasm bytes. All runs use a pinned allocation
profile. The native compiler and the Wasm compiler read the same
standard library. A bug shared by both builds can still pass this
reproducibility check.

Set `GOOXEDO_JOBS` to adjust the default of four parallel checks. After
an interruption or a compiler edit, add `--resume SHA256` with the last
printed checkpoint from your own run. Gooxedo rebuilds the compiler,
regenerates each obligation and rechecks every reused proof in the kernel.

The last line on success names `compiler-check.json`. Pass that path
to `replay` to recheck the full run, including any self-build and
additional programs.

```sh
./gooxedo replay path/to/compiler-check.json --checkout ../goose-to-wasm
```

For [coverage by function and module](docs/manifest.md), the following
command runs the same full replay and writes a JSON report. Program
proofs and generated specializations add no compiler bodies to the count.

```sh
python3 tools/manifest.py path/to/compiler-check.json --replay full \
  --checkout ../goose-to-wasm > manifest.json
jq '.totals, .captured_calls' manifest.json
```

Keep the original receipts, sources and proof files in place. Replay
uses your local checkout (default `../goose-to-wasm`) to rebuild the
compiler and repeat the probes and output comparisons. It requires
current member receipts and the same compiler proof plan. After adding
plan entries, run `compiler` again to produce a new report. For offline
proof checking, use
`./gooxedo replay path/to/module.json --kernel-only --require-current`
on the linked compiler or program receipts.

The report's `interfaces` field counts declaration, call and ABI checks
across the tree. The `functions` field lists the compiler bodies with
proofs. The proofs apply to the
named bodies under the [storage assumptions](docs/trust.md#compiler-event-recording).
The byte comparisons apply to the supplied programs. Neither establishes
correctness of the entire compiler.

For a regression test, pass that report path to `python3 tests/compiler.py`.
It alters the report, removes a nested writer from the call check and
builds a temporary copy of the compiler that emits `local.set` instead of
`local.get`. For a full plan, it also removes rotate-right from the
wide opcode range and requires the Bend emission law to reject the edit.

### Check a compiler edit

For a quick check while editing code generation, select names from the
existing plan. This example proves the address opcode mapping and the
single-byte writer in an optimized library build.

```sh
tree=../goose-to-wasm/selfhost
./gooxedo batch "$tree/main.goose" examples/compiler.json \
  --only wa_op --only wb_byte --coverage "$tree" --wasm -O2
```

Add `--resume SHA256` with a trusted pin from a previous compiler or
batch run to recheck matching proofs. Each `--only` includes every
planned overload with that name. Unknown names fail before compilation.
The coverage receipt keeps the other bodies unproved. The usual
`--complete` and `--check-calls` requirements still apply if requested.
Use `compiler --all-planned --self-compile` to check the full plan,
startup and the compiler's own output.

To check a subsystem and its calls together, select every helper the
subsystem uses. For example, both lifetime mapping wrappers forward
embedded arrays to the [paged lookup](examples/tables/paged).

```sh
tree=../goose-to-wasm/selfhost
./gooxedo batch "$tree/main.goose" examples/compiler.json --wasm -O2 \
  --only life_par_sr_get --only life_par_ss_get --only life_paged_get --check-group
# Use the module.json path printed on the last line.
./gooxedo replay build/module-.../module.json --check-group --require-current
```

`--check-group` checks each captured callee against its own proof,
including the conditions on both calls. Omitting `life_paged_get` fails.
For a generated byte comparison, include the unconditional `same_bytes`
proof in the group. The checker verifies the exact source tree, type,
input bindings and compiled body of the generated predicate. Offline
replay uses the source files archived with the origin. For example,
select `--only source_shader_stage --only same_bytes --check-group`.
The report lists assumptions on incoming calls and counts uncovered
declarations under the source file's directory. Use `--coverage DIR` to
choose a different scope. The whole-module check still requires every
declaration in scope.

### Compare compiler releases

Before changing the compiler pin, bootstrap both checkouts with
`python3 scripts/bootstrap.py --verify` in each one. The first checkout
should match the current proof plans. With the candidate in a second
directory, run this from the proof repository.

```sh
python3 tools/compare_compilers.py ../goose-to-wasm ../candidate > changes.csv
```

The [comparison](tools/compare_compilers.py) builds each checkout's own
`selfhost/main.goose` as an optimized Wasm library with the same memory
settings. It matches planned functions by relative module path and
function name. The CSV lists full proofs, partial proofs and proofs up to an
error report separately. For each match it compares three things.

* The declaration from its modifiers through its closing brace, including
  comments and whitespace inside it.
* The Wasm parameter and result types.
* The bytes of the body, including local declarations and call indices.

A missing or ambiguous match needs manual review. A declaration without
a compiled body is marked `not emitted`. An incomplete baseline stops the
comparison. Record both checkout revisions alongside the CSV.

For the pinned compiler, the checked declarations determine the Wasm
indices. Newer compilers can omit bodies after reachability analysis.
When the compiler supports `--wasm-names`, the tool builds a second time
with names. It requires the complete first binary followed by just a name
section. It matches each body to a unique entry in the build statistics
and checks the node, file and line against the declaration in the IR.
Duplicate declarations and uncertain body identities are reported separately.
This extra lookup is confined to the comparison tool.

A renumbered call can change the bytes without changing the result.
Conversely, an unchanged body can call a changed function or use a new
record layout. Use the report to plan proof repairs. Changing the pin
still needs a full run with fresh proofs. See the [release comparison for
issue #411](docs/compiler-migration.md) for the 760 entries at `51356b0`.

### Measure the compiler plan separately

Run `make compiler` with the sibling checkout, or set `SELFHOST` to the
path to its `selfhost` directory. Gooxedo builds `selfhost/main.goose`
as one optimized Wasm library. At `c467524`, the [plan](examples/compiler.json)
proved 299 functions, including 291 compiler routines and eight
[platform fallbacks](examples/platform). The latter report a single job,
lack of native services or failure. They cover only the fallback bodies
linked into this library. Native providers have separate implementations.
See [bootstrap and platform assumptions](docs/platform.md) for the
two-generation comparison, 44 Wasm imports and 52 platform declarations.
The [coverage receipt](#measure-coverage-across-modules) lists the other
2,504 implemented top-level functions in that build as unproved.
This count depends on the checkout. Of the 299 proofs, 167 hold without
source entry preconditions and 132 require them. The [compiler results](docs/manifest.md#parser-and-guarded-table-lookups)
include linked node traversal, table writes, three address and control-word
writers, a saturating flag packer, type layout cache updates, paged index
lookups, literal byte comparisons and a self-build.

All 21 array growth helpers preserve the original prefix. For a signed
i64 request above the old length, the [seven scalar helpers](docs/manifest.md#scalar-array-growth)
append zeros and the [14 record helpers](docs/manifest.md#packed-record-growth)
append fully initialized records. The interpreter checks the byte cursor
and element count separately. See the [storage assumptions](docs/trust.md#growing-a-scalar-array).

The [list proofs](examples/links) check the table, previous tail and
endpoints together. `parse_link` handles a missing node or first
insertion. `check_list_push` appends a row, links the old tail and
increments the count. The same proofs apply to a small library with
different record sizes and offsets. Check all three library functions
with the compiler under test using

```sh
./gooxedo compiler --program examples/links/list.goose examples/links/plan.json
```

See the [entry conditions](docs/trust.md#updating-an-existing-list-tail)
and [runtime checks](docs/wasm.md#linking-a-row-and-changing-the-endpoints).

The [record-copy proofs](examples/row_push/arguments) cover
`parse_append_node` and `add_type`. Both return the old table length,
preserve all earlier rows and append every field of a record passed by
value. They assume an independent input copy and enough reserved space.
See the [replay results](docs/manifest.md#records-passed-by-value) and
[focused checks](docs/coverage-plan.md#turn-two-examples-into-a-family).

The [242-function replay](docs/manifest.md#static-byte-views) included two
[signed slice readers](examples/integer_slices), eight [lexer and parser
functions](examples/lookahead/plan.json) and three [byte-view results](examples/static_views).
For example, the `cg_host_name` law checks the exact text of every host
name and the fallback for an unknown ID.

Ten [node constructors](docs/implementation-plan.md#m1-callers) have
source and optimized Wasm proofs for the saved index and the entire
updated table. Six append a single row. [`operation_member`](examples/row_push/member)
and [`check_expansion_fixed`](examples/row_push/expansion) each append two
rows. [`operation_index`](examples/row_push/index) appends an index node
and two identifiers, links the first row to both identifiers and returns
the first row's index. [`parse_coro_state_field`](examples/row_push/state_field)
appends a name and two members. Each member links to its predecessor.
The parser returns the last index. The proofs require signed i32 bounds
on narrowed values and enough contiguous table space for all appended rows.
Run `make m1-callers` to check the original 29 callers.

To try the same rule without compiling the selfhost tree, use the
[packed row example](examples/row_push/packed). `revise_item` appends a row,
writes its key and value, and returns the old table length. The contract
requires the key to fit in an `i32`. From the repository root, verify the
optimized Wasm body, replay the receipt, and run the Node.js checks.

```sh
example=examples/row_push/packed
result=$(./gooxedo verify "$example/items.goose" revise_item "$example" \
  --contracts "$example/conditions.json" --wasm -O2) &&
receipt=$(printf '%s\n' "$result" | tail -n 1) &&
./gooxedo replay "$receipt" --require-current &&
node tests/wasm.mjs "$(dirname "$receipt")"
```

With a trusted selfhost checkout, run
`./gooxedo optimizer build/module-.../module.json` on a compiler module receipt
to [inspect the actual optimizer changes](docs/passes.md#checking-actual-optimizer-changes).
It builds and runs a temporary instrumented compiler. The local checks
cover 22,139 expression rewrites per build. At `-O2` they also match
the bodies, renamed locals and jumps in 14,295 inline copies before
caller-specific rewrites. Full pass preservation remains open.

With the same checkout, run `./gooxedo hoists ../goose-to-wasm/selfhost` to
[check every array load the compiler moves out of a loop](docs/passes.md#array-loads-moved-out-of-loops).

- [Returning a saved append index](examples/row_push) covers both node
  constructors, `life_new_set` and `cg_local`. The laws specify the saved
  result and the entire updated table. Each Wasm body requires one
  [reserved row](docs/trust.md#saved-indices-and-table-updates). Run
  `make m1-test` to check the proofs, short reservations, actual memory
  updates and deliberately changed instructions.
- [Lifetime mask membership](examples/lifetimes/mask) covers indices 0
  through 63. Ordinary masks use only the first 62 bits. The all-ones
  sentinel matches every index in the domain.
- [The signed cache writer](examples/emission/i32) accepts the entire
  signed i32 range, including negative values. It appends four
  little-endian bytes and proves readback of their bit pattern.
- [Saving](examples/records/save) copies thirteen scalar fields from
  Program into WatchSession. [Restoring](examples/records/restore)
  copies twelve back. Only save copies `type_indexed`. The two records
  have different field orders and offsets and must be disjoint.
  Tests compare the whole Wasm memory after each call, including the
  read-only source and bytes outside the copied fields.
- The [memo readers](examples/memo) read a pair of bits only on a
  matching type tag. Each requires a valid row. The two signed readers
  require an in-range shift. The C backend helper accepts any u32
  shift count and requires an index that fits a signed 32-bit word.
  [The narrowing proofs](src/Narrowing.bend) cover sign extension.
- The [cache rotation proofs](examples/cache) cover both complete
  function bodies, including counts equal to or above the word width.
  See [the shift and subtraction rules](docs/wasm.md#unsigned-rotations).
- [`life_mark_set`](examples/lifetimes/mark) changes only the byte at
  the requested set index to one. Zero is reserved. Negative and
  out-of-range indices leave the entire array unchanged. Both Wasm
  builds preserve the length and need no spare capacity. See the
  [memory assumptions](docs/wasm.md#updating-an-existing-byte).
- [`life_reset_validation`](examples/records/reset) clears four validation
  flags and six saved indices and increments the epoch. The epoch must
  have room for a signed i64 increment. The proof checks all eleven
  updates and tests cover both optimization levels.
- [`node_extra_slot`](examples/tables/probe) returns the first matching
  or vacant slot starting at the hashed position, even across wraparound.
  The proof requires a power-of-two capacity below the sign bit, a
  vacancy, and valid one-based references in occupied slots.
- [`token_text` and `token_text_ro`](examples/tokens/text) return an empty
  literal for a negative or past-the-end token ID. For an existing token
  they return a view of the original program text from `start` up to
  `end`. The [entry condition](examples/tokens/text/token_text.json)
  requires an ordered, in-bounds byte range only for the selected row.
  The proof covers reading the result. It makes no claim about writes
  through a returned slice.
- `opt_add_safe` and `opt_sub_safe` return true exactly when the signed
  mathematical result is representable in i64. Both
  [optimizer proofs](examples/optimizer/overflow) are unconditional and
  include safety of the threshold arithmetic itself. See the
  [endpoint argument](docs/wasm.md#optimizer-overflow-checks).
- `cg_binding_result_type` returns `-2 - first` whenever the subtraction
  [fits](examples/codegen/binding.json). `cg_align` returns the input for
  alignment at most one. Otherwise its [contract](examples/codegen/align.json)
  requires the intermediate signed arithmetic to fit. The proof specifies
  the resulting mask exactly for all such alignments, including values
  that are not powers of two.
- `cg_value_array_receiver` decides when a call can use an array
  destination. Its [contract](examples/tables/links/cg_value_array_receiver.json)
  follows links through the node, symbol, type and destination tables.
  It covers both values of the dynamic heap flag and the copy of the
  67-byte destination record into a 72-byte frame.
- `cg_zero_default_scalar` recognizes zero initializers for integers,
  booleans, floating-point values and empty slices. The
  [signed-zero proof](src/Mask.bend) shows why the compiler accepts
  both floating-point zeros. The default node needs to be in bounds
  only when its ID is nonnegative and the type can use that default.
- `cc_thread_function` checks the node kind, all three required flags,
  the absence of the generic flag and the function type. It only
  requires a valid type index when the preceding tests pass and
  the index is nonnegative. The [flag proofs](src/Bits.bend) let
  Bend compare the three source flags with the single folded mask
  in the Wasm instructions.
- `cc_physical_cell_width` and `ci_index_global` copy a complete type
  record into a local frame. The first selects a physical width and the
  second follows a checked pool index to test the global flag. Their
  [copy proof](src/Tables.bend) connects loads from the temporary to
  the original field bytes. Both require a valid type index.
- `opt_call_default` returns the auxiliary index for eligible calls
  to built-ins 33 and 34 and −1 otherwise. The
  [mixed-width guard](src/LinkedGuard.bend) proves that the signed
  comparisons on the symbol field and its widened value imply the
  unsigned table check. This proof has no entry precondition.
- The [table contracts](examples/tables/links) include `life_same`.
  Equal IDs agree without a read, even when both are negative. Distinct
  nonnegative IDs require two rows. Equality then depends on the type
  kind and its relevant fields, such as the declaration for structs
  and the width and signedness for integers. `life_elsewhere` follows a
  root into a lifetime frame only for positive frame numbers.
- `cg_result_channels` and `cg_fixed_result_channel` apply different
  dispatch rules to calls. `cg_emit_type` substitutes the void type
  for a missing type on a diverging node. Other proofs cover control
  flow expressions, built-in calls, empty values in the linearity
  checker and the length prefix for arrays in the C backend.
- Six other [linked-table contracts](examples/tables/links) cover storage
  bindings in both code generators, literal parameters, root structs,
  optional references and locally owned variables. For example,
  `check_own_local` follows a node to a symbol and then to a type. The
  [precondition](examples/tables/links/check_own_local.json) requires
  each index to be valid only on paths that use it.
- [Five contracts](examples/tables/borrow) cover addressable syntax,
  literal nodes, divergence in the C and Wasm generators and plain
  references or slices in the lifetime checker. Each predicate rejects
  negative IDs. A nonnegative ID must be in bounds. For example, a
  literal marked as diverging passes the C generator's test and fails
  the Wasm generator's test.
- The [branch proofs](src/PathSearch.bend) also cover the optimizer's
  recursive purity test for types (`opt_is_rec_pure_type`) and the
  Wasm generator's local slot eligibility test (`cg_local_slot_type`).
  Both return false for any out-of-bounds ID.
- [`cg_wasm_type`](examples/codegen/type) returns the specified Wasm
  type code for each kind, bit width and target. The [law](examples/codegen/type/LAWS.bend)
  distinguishes missing IDs, which yield zero, from unrecognized tags
  in an existing row, which yield `i32`. The [guard proof](src/TypeRow.bend)
  relates the signed ID tests to the unsigned bounds checks on reads.
- [`cg_size`](examples/codegen/size) and [`cg_slot_size`](examples/codegen/slot-size)
  prove the [storage rules](src/TypeSize.bend) for every ID and table.
  Owning arrays use 24 or 48 bytes, stored integers and function values
  use eight, and zero-sized user aggregates take one. A relative reference
  with zero length storage takes a ten-byte slot. Missing IDs give zero.
  Both proofs cover the compiler's size calculation. They leave checking
  how the compiler lays out a sequence of slots to a caller proof.
- [`cg_global_pool_stride`](examples/tables/pool-stride) returns zero
  for a disabled pool, missing symbol or negative node. A nonnegative
  link it follows must be in bounds. Reusable slices take 512 bytes
  even if the reusable object flag is clear. Other reusable objects
  take four or eight bytes depending on the target.
- The contracts for `cg_fixed_vectors` and `cg_raw_append_type` check
  when to emit vector operations and when a type is a growable byte
  array with an inline length. The latter handles invalid type IDs and
  checks for a 24-byte or 48-byte array header depending on the target.
- [Module flags](docs/wasm.md#module-flags) are quantified over both
  values. The return contracts check the address and slice type codes
  (`wa` and `ws`), their sizes and limits, `wB_control_offset` and the
  watch-mode query. Seven [address writers](examples/emission/address)
  append exactly the required opcodes for each mode, including the empty
  sequence when no conversion is needed. The compiler runs in Wasm32
  in both cases. The flag selects the target it is generating.
- [`wb_u`](examples/emission/uleb) and [`wb_s`](examples/emission/sleb)
  emit the shortest unsigned and signed LEB128 encodings for every 64-bit
  input. Both decoders recover all 64 bits, including the sign bit.
- [`wb_u_width`](examples/emission/unsigned-width) and
  [`wb_s_width`](examples/emission/signed-width) predict those exact
  lengths. [`wb_local_len`](examples/emission/local-width) also counts
  the opcode for a nonnegative local index.
- [`wb_op`](examples/emission/instruction) writes the low eight bits
  of the opcode and the shortest unsigned encoding of the immediate.
  [`wb_mem`](examples/emission/memory) places the low seven bits of
  the alignment between the opcode and encoded offset.
- The [address and slice load and store writers](examples/emission/memarg)
  choose the opcode, alignment and optional SIMD prefix for each target,
  then append the shortest unsigned encoding of the offset.
- [`wa_op`](examples/emission/op) maps the 11 i32 comparison opcodes and
  18 i32 integer operations to their i64 equivalents on a wide target.
  All other inputs retain their low byte. The proof covers every i64
  bit pattern.
- The [control word writers](examples/emission/control) `wc_load` and
  `wc_store` take a word index. They multiply it by four or eight
  before encoding the byte offset. Their [range proof](docs/wasm.md#writing-instructions-with-immediates)
  rules out negative indices and overflow.
- [Names](examples/emission/name), [sections](examples/emission/section),
  [signatures](examples/emission/signature), [imports](examples/emission/import)
  and [exports](examples/emission/export) append the specified fields
  in order, preserving the prefix across successive length encodings.
- [Counted section headers](examples/emission/counted) use the encoded
  width of the count when computing the section length. The
  [proof](docs/wasm.md#counted-section-headers) covers every count
  and payload sizes up to `2^32 - 11` inclusive.
- The [Wasm instruction and cache byte writers](examples/emission/byte)
  append exactly the low eight bits of an i64, preserving the original
  buffer. The [mask proof](src/Mask.bend) shows why the checked `as u8`
  always succeeds and why the emitted `i32.wrap_i64` and second mask
  preserve the byte.
- [Byte pairs](examples/emission/pair) and
  [triplets](examples/emission/triplet) preserve argument order.
  The [bulk instruction writers](examples/emission/bulk) emit exactly
  the [encoder's](src/Encode.bend) bytes for `memory.copy` and
  `memory.fill` on memory zero. These proofs include the local arrays,
  their initialization and the append. The compiled copy writer reads
  a literal from the module's data section.
- [Raw Wasm bytes and C text](examples/emission/slice) append the entire
  input slice. This holds for arbitrary byte lists including the empty
  list. The compiled proof requires that much space in the output arena
  and a readable input disjoint from all writable regions.
- [`driver_ansi`](examples/emission/ansi) preserves the output when color
  is disabled. Otherwise it appends the escape byte, `[`, the complete
  code slice and `m`. The proof checks that the header and arena cursor
  account for all three extra bytes as well as the slice.
- The [32-bit and 64-bit cache writers](examples/emission/cache) append
  four or eight bytes in little-endian order. Reading at the old end of
  the buffer recovers every input of the declared width. The
  [proof](src/MaskWrite.bend) covers both checked narrowing steps in
  the 64-bit writer and the two calls to the 32-bit writer.
- [Seven bucket calculations](examples/buckets) select bits of one or
  two 64-bit products after mixing in a right shift. `node_extra_bucket`
  accepts all masks. The checked conversions in the other six routines
  require the mask to fit below 2^63. Masks may have gaps.
  The [bucket index proofs](src/BucketIndex.bend) show that
  `life_pair_bucket` and `life_read_bucket` return a valid index for
  every positive signed count, including non-powers of two.
  [`check_name_bucket`](examples/buckets/name) and
  [`life_index_bucket`](examples/buckets/index) derive their masks
  from the lengths of integer arrays. Neither reads an element.
- The lifetime checker combines two inputs with [successive hash
  steps](examples/buckets/mix). Its [summary key](examples/buckets/summary)
  mixes a scaled frame ID with an existing hash. Both results
  fit in the nonnegative signed range.
- [Type hashing](examples/buckets/type) folds over five fields, using
  the all-ones word in place of the declaration ID for array types.
  [`type_hash_of`](examples/buckets/type_of) computes the same value
  from any in-bounds row of the compiler's type table.
- [Lifetime flags](examples/lifetimes/flags) pack the exact, slot-read
  and byte-view fields of a borrowed record into bits zero through two.
- [The lexer](examples/lexer) recognizes exactly the decimal digits.
  Its [hexadecimal decoder](examples/lexer/hex) returns the digit value
  for `0`–`9`, `A`–`F` and `a`–`f`, and −1 for every other byte.
- The [path predicates](examples/paths) recognize rooted paths and explicit
  current and parent directory paths. With a representable length, a leading
  slash or backslash suffices. A colon in byte two needs a third byte. That
  includes `C:x` and excludes `C:`. The spelling check also accepts `.` and
  `..` alone or followed by either separator. The proofs cover empty input,
  all byte values and the guard on every load. These are syntax checks.
  They make no claim about filesystem normalization or resolution.
- [Lifetime coverage](examples/lifetimes/covers) tests whether an
  existing alternative admits the incoming one for the same root.
  It is [reflexive and transitive](examples/lifetimes/covers/LAWS.bend).
  If A covers B and B covers C, the checker can retain A when C arrives.
  This result includes negative wildcard IDs and signed depth bounds.
  The root is chosen by the caller. The helper does not compare root IDs.
- [Future hash matching](examples/lifetimes/future) accepts the same
  hash or a compatible active sequence whose saved step is at least
  the new step. This property does not rule out hash collisions.
- [Specialization lookup](examples/checker/head) reads the head of
  the chain for an original function. Missing entries return `-1`.
- [Cycle detection](examples/lifetimes/cyclic) requires a positive frame
  and either a recursive call or bit 4 of the linked function's flags.
  A nonpositive frame needs no table entries. A recursive call needs no
  function node.
- [Cell visibility](examples/lifetimes/visible) holds for island zero,
  global cells and cells whose frame belongs to the current island.
  The proof covers missing keys, cells and frames on every branch.
- [Lifetime depth](examples/lifetimes/alt-depth) reads a signed
  16-bit depth. Outside an island it returns the signed maximum of
  that depth and the 32-bit bound. Inside it returns the depth alone.
- [Lifetime alternative types](examples/lifetimes/alt-type) come from
  a program node for a nonnegative component and a lifetime root otherwise.
  The [precondition](examples/lifetimes/alt-type/conditions.json) requires
  a valid row only on the selected path. The result preserves negative
  32-bit type IDs when widened to 64 bits.
- [Optimizer facts](examples/tables/facts/laws) identify an index
  variable by bit three of a 32-bit flags word. A symbol is immutable
  exactly when it has a valid entry and neither the direct-write nor
  the address-taken bit is set. Both predicates reject missing IDs.
  [Unsigned integer detection](examples/tables/unsigned) requires an
  integer kind and the low flag bit. The [Wasm generator](examples/tables/wasm-unsigned)
  also uses unsigned instructions for booleans and references, and
  otherwise checks the flag on any valid row. [Enum image storage](examples/tables/queries/laws/cg_enum_image.bend)
  requires the enum kind and flag bit 31.
- [Linearity](examples/tables/flags/laws/type_is_linear.bend) tests bit
  three of the type flags. Missing IDs return false. A [nonlocal target](examples/tables/refs/laws/cg_nonlocal_target.bend)
  has bit 61 of the node flags set. A negative function ID returns false
  and a nonnegative ID requires a valid node.
- [Fatal end of input](examples/parser/fatal) requires an active cursor,
  token kind zero and flag bit zero set. The [precondition](examples/parser/fatal/conditions.json)
  requires an in-range token only when the signed cursor precedes its
  end. Both token loads use the same borrowed slice.
- [Type table lookups](examples/tables/kind) in both code generators
  return the selected kind or `TY_UNKNOWN` for a negative or missing ID.
  The same proof covers the explicit index check at `-O0` and the
  optimized load that relies on the earlier guard at `-O2`.
- [Type queries](examples/tables/queries/laws) use that helper to
  classify aggregates, relative references and scalar types. All five
  return false on a missing ID. The C generator includes tuples among
  aggregates. The Wasm generator omits them and excludes IDs below 13.
  The [proof](src/TypeQuery.bend) connects the helper's result to the
  safety of subsequent reads even if the helper was inlined.
- [`opt_index_safe`](examples/optimizer/index) requires a nonnegative
  symbol number present in both the symbol table and the optimizer's
  bounds facts. It excludes globals, captured variables and variables
  whose address is taken. Both input lengths are arbitrary and can differ.
- [`opt_local_array_sym`](examples/optimizer/array) tests for a local
  array. [`opt_receiver_stable`](examples/optimizer/receiver) must
  satisfy the helper's [condition](docs/contracts.md#conditional-calls-through-symbol-and-type-tables)
  exactly when it calls it. Both proofs account for skipped reads,
  missing symbols, type numbers outside the table and flag masks.
- [The optimizer](examples/tables/contains) returns true for a missing
  type ID. On a valid row it returns true exactly for kinds 5 through 9.
  The proof shows the field read happens only after the guard. Whether
  that set of kinds is sufficient for every optimization is a separate
  question.
- [Type predicates](examples/tables/refs/laws) classify references and
  slices, plain references, varint storage and packed pool references.
  Each [entry condition](docs/contracts.md#indices-into-record-tables)
  permits all negative IDs, which return false without a read. For
  nonnegative IDs the caller must supply a valid row.
- [Scalar slots](examples/tables/slot) accept bool, float, and ordinary
  non-index integers with width 32 or 64. The C generator uses its
  [register representation](examples/tables/form) for relative references
  and integers with nonzero storage. Both proofs follow nested lookups
  through separate calls and through inlining.
- [Function result types](examples/tables/result) follow the node's
  symbol number to a type ID, then return that type's element. A negative
  function or symbol returns `TYPE_VOID`. The [C pool mode](examples/tables/pool-mode)
  follows a symbol to its node. Bits 17 and 18 determine whether the
  pool is absent, reusable, or reusable for slices. The [contracts](docs/contracts.md#following-table-links)
  check each link only when the function follows it.
- [Encoded scalars](examples/tables/encoded) have storage code 1 or are
  references with zero length storage. The [unforwarded type predicate](examples/tables/unforwarded)
  accepts scalars and fixed arrays whose element ID names a scalar.
  Its proof covers an arbitrary second lookup, including missing IDs
  and self-referential entries, with no validity premise on either ID.
- [Array ownership tests](examples/tables/owner) differ between the
  code generators. Both recognize growing and grow-shrink arrays.
  Wasm also recognizes variable arrays and runtime-limited arrays,
  and excludes primitive IDs. These proofs establish the two predicates
  under the table model. They do not prove the allocator correct.
- [C image prefixes](examples/tables/image_prefix) depend on the
  slice or array kind, the element count and the length width. The
  inner branch for a limited array with known count returns the
  positive width or one byte. The record index must be valid.
- [Static length prefixes](examples/tables/prefix) take 1, 2, 4 or 8
  bytes according to the signed count. An owner or a kind other than
  `A_LIMITED` uses zero bytes. The first field read requires a
  [valid type ID](examples/tables/prefix/conditions.json).
- [The C array kind query](examples/tables/array-kind) maps slices to
  `A_SLICE` and otherwise reads `array_kind`. Its fallback needs a valid
  row even for negative IDs, which the [contract](examples/tables/array-kind/conditions.json)
  excludes on all Wasm32 tables.
- [Construction destinations](examples/tables/destination) agree exactly
  when both IDs are nonnegative and both the stored type and header
  match. If either ID is negative, the other may be arbitrary. Otherwise
  the [caller](examples/tables/destination/conditions.json) must supply
  two valid indices.
- [Popping an instantiation](examples/records/pop) decrements the depth
  in `Program` by one if it is positive and leaves it alone otherwise.
  The compiled proof covers the conditional store to the unaligned field.
- [Record reads](examples/records) connect the parser's pending `>` to
  the current token kind, the bounds analysis stop flag to `needs_serial`
  and the code generator's raw-value test to equality with a nonnegative
  node number. The last condition rules out matching negative sentinels.
- The [parser](examples/assignment) and [code generator](examples/operator)
  share a [specification of assignments](src/Compiler.bend). For example,
  `+=` and `++` both use addition. Only the former is a binary assignment.
- [The type checker](examples/checker) classifies signed, unsigned, floating
  and numeric types, computes integer widths, and recognizes built-in array
  member IDs. The primitive table includes the result on other IDs. For
  instance, the width query returns 64 on non-integers. The
  [lower](examples/checker/min) and [upper](examples/checker/max) bounds
  also cover every type ID. The upper query returns an i64, so it caps
  the u64 answer at the largest signed i64. The proofs check the mathematical
  values after decoding the bit patterns. The [token conversion](examples/checker/token)
  maps the twelve primitive tokens to type IDs, including the shared ID
  for varint and i64, and returns -1 for every other token.
- [The lifetime checker](examples/checker/cautious) uses the false fallback
  exactly for query IDs 2 and 6. This law covers the choice of fallback.
  Whether that choice is safe in context remains open.
- [Lifetime state](examples/lifetimes) covers canonical ID equality, the
  condition for using the active destination, and the global epoch predicate.
  The latter accepts a dependency on the current epoch, or on a settled
  nonnegative epoch if the reference epoch and live count still agree
  with the snapshot. The proofs assume the supplied IDs and state. They
  do not establish that the interning and update algorithms maintain them.
- Both C backend [word tests](examples/word) recognize exactly the ASCII
  bytes in `[A-Za-z0-9_]`.

The [lexer proof](examples/lexer/PROOF.bend) uses induction on comparisons.
The [word proof](examples/word/PROOF.bend) and the standard library
[whitespace proof](examples/space) use a [Bend lemma](src/Finite.bend)
that evaluates a finite prefix and requires a proof for every remaining
natural number. The [signed interval proof](src/Intervals.bend) rules out
every other bit pattern, including negatives. The [execution proof](examples/checker/numeric/BACKEND.bend)
for `check_numeric` compares the short-circuit expression in the IR with
the nested branches that remain after inlining.

The same batch checks two comparison transformations. Run `make transforms`
for just these two proofs.

- [Operand reversal](examples/flip/LAWS.bend) proves that `opt_flip_cmp`
  preserves the branch decision when the two arguments trade places.
- [Branch negation](examples/invert/LAWS.bend) proves that
  `cg_invert_comparison` complements the decision.

Each proof covers all eight [comparison tokens](src/Comparison.bend)
and every less, equal and greater outcome. Separate laws cover the
returned token for **every** input, including unknown IDs. The order
reversal lemmas cover unsigned and signed integer comparisons. These
contracts assume the pinned token meanings and total ordering. They
exclude unordered floating-point comparisons. The checks cover the
two helpers. The decision to apply them at each call site remains open.

The `--module` option selects a declaration within the root's checked
imports. Both paths are recorded for replay. For example, from a
sibling checkout layout run

```sh
s=../goose-to-wasm/selfhost
./gooxedo verify "$s/main.goose" opt_flip_cmp examples/flip \
  --module "$s/optimizer.goose" --wasm -O2
```

Some functions are checked by Goose only in a library build.
Use `--library` on `model`, `verify`, `batch` or `survey` to select
that set of declarations. This still requires the checked flag on every
captured function. The source receipt records the compiler flags and
uses them again during full replay. `--wasm` already selects a library
build and adds the binary proof.

## Read fields of a borrowed record

For a leading `T&` or `const T&` used only for scalar reads, the value
parameters to `Model.run` start with the fields the function or a direct
callee reads, in declaration order. Other arguments follow. For example,

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose parse_kind examples/records/kind \
  --module ../goose-to-wasm/selfhost/parser.goose --wasm -O2
```

This checks `Model.run(kind, half_angle)`. The field `kind` is a byte and
`half_angle` a Boolean. When `half_angle` is true the answer is always the
token ID 40. Otherwise it is the unchanged value of `kind`. Inspect
`signature.projected.observed` in the receipt for the input names, field
ordinals, type IDs and byte offsets. The [memory proof](src/Records.bend)
relates these loads to reads of the corresponding bytes in linear memory.

### Pass a growing array

A leading `const T[>..]&` works like a record with one table field. The
model takes the elements as a list, followed by the other arguments:

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose life_set_kept examples/lifetimes/kept \
  --module ../goose-to-wasm/selfhost/checker_lifetimes.goose --wasm -O2
```

This checks `Model.run(marked, set)`. The array can be read and measured
but not changed. See [what the proof assumes](docs/trust.md#passing-a-growing-array).

### Append to a growing array

A void function may append numbers or records to one `T[>..]&`, alone or
beside records that it only reads. It may first search the array and return
at a match:

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose ws_push_unique_i32 examples/lists/push-unique \
  --module ../goose-to-wasm/selfhost/watch_session.goose --wasm -O2 \
  --contracts examples/lists/push-unique/conditions.json
```

This checks `Model.run(arr, v)`, whose result is the final array. A
condition names the array by its parameter, as in `["len", "arr"]`.
[ArraySearch.bend](src/ArraySearch.bend) relates the source and the compiled
loop of a search for one number to the same run. See [what the proof
assumes](docs/trust.md#pushing-numbers-to-an-array-beside-a-record).

Two shapes are read from the source but have no result in the compiled
model yet: a search over the records of an array, because `-O2` copies each
of them to the stack frame, and a push of a record of exactly eight bytes.

### Append bytes while reading a record

A void function may read any number of records and append to one
`u8[>..]&`, wherever that buffer stands in the parameter list:

```sh
./gooxedo verify ../goose-to-wasm/selfhost/main.goose cc_zero_initializer examples/emission/zero \
  --module ../goose-to-wasm/selfhost/codegen_c.goose --wasm -O2
```

This checks `Model.run(types, out, id)`. The model takes the observed
record fields first, then the other parameters in order. Its result is the
final buffer. A write to a record and a second buffer are rejected, and so
are a loop or a scratch array in the function itself. A helper that only
takes the buffer may still have them. See [what the proof
assumes](docs/trust.md#appending-bytes-while-reading-a-record).

A writer with many tests may be too large to run at once in the kernel
("out of fuel"). [Trail.bend](src/Trail.bend) follows one path at a time.
State the outcome of each test on the path with an equation, list the tests
in a route and prove `Trail.Reaches`. `Trail.reached` turns that into a
statement about the whole code. [The proof of
`cg_normalize`](examples/emission/normalize/BACKEND.bend) covers nine paths
this way.

A writer that appends several texts and numbers in a row can use
[TextCalls.bend](src/TextCalls.bend) for the source half and
[TextRoom.bend](src/TextRoom.bend) for the tests of the free space. [The
proof of `cc_emit_indirect_wrap`](examples/emission/decimal/indirect-wrap/PROOF.bend)
is the shortest use of the first and [the one of
`diag_append_did_you_mean`](examples/emission/did-you-mean/BACKEND.bend) of the
second. If a number comes from a table, the function needs an entry
condition that the cell fits in 64 bits. See [writers that print numbers of
a table](docs/wasm.md#writers-that-print-numbers-of-a-table).

### Pass several borrowed records

```sh
d=examples/records/overlap
./gooxedo verify "$d/intervals.goose" overlap "$d" --wasm -O2
```

The [interval example](examples/records/overlap) passes two records to
a helper, then passes them in reverse order. For nonempty half-open
intervals the predicate tests whether they intersect. The theorem
specifies the signed endpoint comparisons for all inputs.

Group the record arguments at the start of the signature. The model
takes each record's observed fields in turn. Here its arguments are
`a.start, a.end, b.start, b.end`. Two references to the same record type
share the list of observed fields. They have separate values and Wasm
base addresses. Every shared byte must have consistent contents, and
exclusive borrows must obey the Goose aliasing rules. Additional layouts
are listed in `signature.projected.others`. The [input audit](trusted/kernel.py)
checks each parameter's slot and address, including after inlining.

## Look up a field in a table

```sh
s=../goose-to-wasm/selfhost
./gooxedo verify "$s/main.goose" cg_type_kind examples/tables/kind \
  --module "$s/codegen.goose" --wasm -O2
```

Here `Model.run(rows, id)` takes a list of rows from `Program.types`.
Each row is a list of bit patterns indexed by declaration ordinal.
An omitted trailing field denotes zero. An index outside the table
faults if the lookup executes. The [law](examples/tables/kind/LAWS.bend)
gives the exact result for all IDs and lists, including empty tables.
The [address proof](src/Tables.bend) shows why the product of the
index and row stride, followed by a field offset, fits within a valid
allocation. The [Wasm profile](docs/wasm.md#record-tables) describes
the memory assumptions behind the proof.

An integer array has a single column named `value` at ordinal zero.
For example, `[[3n], [1n]]` represents two elements. Four checker
lookups and `cg_capture_row` return a negative sentinel on a missing
index, including when the table is empty. The automatic proofs for
`cg_capture_head` and `cg_capture_count` follow that result into a
second array only when it is nonnegative. Their
[entry conditions](examples/tables/integers) require a valid second
index on just that branch. The [sign proof](src/SignedGroups.bend)
checks how comparing a compact negative power of two with zero
relates to its 64-bit pattern.

An explicit `i32 as i64` preserves the sign. The [compiler plan](examples/compiler.json)
checks `cg_function` and `cg_elements_function` against both signed columns
of the function index, including the negative sentinel. The
[`cg_binding_head` condition](examples/tables/integers/cg_binding_head.json)
permits the start binding at the end of the function table. For a row
marked `elements` it requires a valid symbol and a valid linked row.

The [specialization hash proof](examples/checker/hash_head/LAWS.bend)
checks `check_spec_hash_head`. It returns -1 for an empty table and
otherwise sign-extends the entry at `hash & (length - 1)`. The
[proof](examples/checker/hash_head/PROOF.bend) establishes the index
bound for all positive signed lengths, including non-powers of two.
The [Wasm proof](examples/checker/hash_head/BACKEND.bend) covers the
additional bounds check in the unoptimized build.

A function can bind a read-only row before testing its fields.

```goose
if node < 0 { return false; }
let n: const Node& = p.nodes[node];
return n.kind == N_NAME || n.kind == N_INDEX || n.kind == N_MEMBER ||
    n.kind == N_UNARY && n.integer == T_MUL;
```

This is the body of `check_addressable`. Its [entry condition](examples/tables/borrow/check_addressable.json)
requires a valid node only after the early return. The [compiler plan](examples/compiler.json)
gives the exact return expression, including sign extension of the i32
node kind before comparison with i64 tags. The source verifier checks
the index at the binding site. Moving the guard after the binding
cannot make the read safe, even if the body never uses the row.
The [row_field law](src/Tables.bend) proves that a field read from
the bound row agrees with the direct lookup, including on failure.

## Update a borrowed record

```sh
./gooxedo verify examples/records/snapshot/record.goose set_depth \
  examples/records/snapshot --wasm -O2
```

A void function can use an exclusive leading record argument, assign
scalar fields, guard a write, and pass the record to a helper. The result
of `Model.run` is the final projection of every field read or written,
in declaration order. The [example](examples/records/snapshot) saves the
old depth through a helper, writes a new depth, then compares the two.
Its law specifies all three resulting fields. A fourth, unobserved byte
must be preserved. Run at `-O0` to check the separate call.

The [counter example](examples/records/pop) uses `-=`. A checked signed
decrement requires `0 <= amount <= current < 2^63` when executed.
The [refinement theorem](src/Refine.bend) proves that a successful
calculation agrees with modular subtraction. See the [record store
proof](src/RecordWrite.bend) for the corresponding memory operation.

## Verify a function

```sh
./gooxedo model examples/select/select.goose select
./gooxedo verify examples/select/select.goose select examples/select
```

The first command prints the generated Bend definition. To have Gooxedo try
a proof, pass a law file directly, for example
`./gooxedo verify examples/select/select.goose select examples/select/LAWS.bend --wasm`.
Use a separate line for each `for` binder. Gooxedo tries reduction,
case splits on up to six Boolean binders, or a split at small constants
for a single `Nat` binder. It leaves a universal case above the split.
Full replay checks the original law file and regenerates the proof.
A batch plan can use a law file path in its `proofs` field too.

For handwritten proofs, the second command above takes a directory containing [LAWS.bend](examples/select/LAWS.bend) and
[PROOF.bend](examples/select/PROOF.bend). To add a proof, import
`./Model.bend as Model` in your laws, declare each `law name:` using
`Model.run` directly, and fill the laws in your proof file. Parameters
follow the Goose declaration order. The CLI builds the extractor on demand.
Set `GOOSEW` to override the sibling compiler or the one on your PATH.
For proofs about calls, `Model.callee0`, `Model.callee1` and subsequent
aliases denote distinct direct callees in order of first use. These take
and return `S.Value` and keep the proof independent of compiler node IDs.

A family of functions can share the same `PROOF.bend`, `BACKEND.bend`
and `CALLS.bend`. If the directory has no `LAWS.bend`, Gooxedo looks
for `laws/FUNCTION.bend`. It copies the selected statement to
`LAWS.bend` in the proof directory and checks its hash again on replay.
For example, the [cursor batch](examples/cursors.json) uses one proof
script and a separate statement for each function.

A proof directory can include `BINDINGS.bend` for names that differ
between call sites. For example, the
[size query](examples/memo/size_class/BINDINGS.bend) and its
[caller](examples/memo/image_type/BINDINGS.bend) refer to different
local slots and helper names. The same [induction](src/SizeMeaning.bend)
uses each set of definitions. Bend checks the resulting equalities
against the generated terms. Gooxedo hashes these definitions per
function and compares the originals and the archived files on replay.

Every successful run must establish `Safety.total`. The verifier tries
reduction and small boolean case splits automatically. If that fails,
import `./Safety.bend as Safety` in your `PROOF.bend` and supply a witness.
For example, the reader proof reuses its universal contract.

```python
def Safety.total(xs, i):
  (Laws.read(xs, i), Laws.read_byte(xs, i))
```

The first component is the expected answer and the second proves that
the exact model returns it successfully. See the generated `Safety.bend`
for the required statement. Use [`--contracts`](docs/contracts.md) to
state a precondition explicitly or check the inputs to captured callees.

Each run of `verify` gets a new directory in `build/`. On success the last
line names a JSON receipt. It records input hashes, compiler flags, tool
versions, the BendTT statements and the assumptions. Beside it are the
Bend modules, a projection of the compiler tables in `capture.json` and
an export of the kernel input in `Proof.bendtt`. Recheck the combined
proof with `bend path/to/Verify.bend --verdict`.

**Proof directories include source code.** `Sources.json` contains complete
files that supplied tokens, including imports and unrelated declarations
in those files. Review them before sharing the directory.

## Check several functions together

```sh
./gooxedo batch ../goose-to-wasm/selfhost/main.goose examples/transforms.json --wasm -O2
```

Give `batch` one or more nonempty JSON lists of requests. Each request specifies
`function` and one of `proofs`, `returns` or `"auto": true`. Add `module` to select an import, or `params` to
choose an overload. The optional `contracts` field names a file of
preconditions for that request. Module paths are relative to the root
source's directory. Proof and contract paths are relative to the JSON file. See the
[compiler](examples/transforms.json) and [reader](examples/read.json) lists.

The compiler emits one checked IR dump and, with `--wasm`, one module.
The Goose extractor reads the tables once. Each function still has
its own independently checked proof and replayable receipt. If a
proof fails, the command exits unsuccessfully and earlier successful
receipts remain valid. No receipt is issued for the failed proof.

Set `GOOXEDO_JOBS` to a positive integer to run independent checks
concurrently, for example `GOOXEDO_JOBS=4 make compiler`. The default is
one job. Module replay uses the same setting. Each worker needs memory
for a separate checker. Results on standard output follow plan order,
although work directories on standard error may appear in any order.
On failure, jobs already running can finish and leave individual receipts.
The module receipt requires the entire batch to pass.

Bend failures identify the function and its checked IR root, including
during replay. For large Wasm bodies the CLI requests a 7 MiB JavaScript
stack in Bend's Bun runtime unless you set `BUN_JSC_maxPerThreadStackUsage`
(bytes). The operating system's stack limit still applies. The final
encoding theorem and kernel audit compare the full instruction bytes.

### Resume an interrupted batch

Add `--checkpoint` to print a SHA-256 pin on standard error after
each successful proof. Save the last pin, the proof directories and
`build/checkpoints/`. For example, from a checkout with the tools installed,

```sh
d=examples/calendar
mkdir -p build
./gooxedo batch "$d/calendar.goose" "$d/plan.json" --complete --wasm \
  --checkpoint 2>build/calendar-progress.log
pin=$(awk '/^Checkpoint / {v=$2} END {print v}' build/calendar-progress.log)
./gooxedo batch "$d/calendar.goose" "$d/plan.json" --complete --wasm --resume "$pin"
```

Use a pin from your own successful checks. It anchors the association
between the original Bend files and the kernel input. A pin supplied
by someone else would let them choose that association. Use full replay
to validate received proofs against your checkout.

Resume rebuilds the Goose input and the requested Wasm and generates fresh
obligations. If the Bend files and tools match the pinned index byte for
byte, Gooxedo copies the elaborated proof into a fresh directory and runs
BendTT and the receipt audits again. This can save time after editing an
unrelated function in the same module. A missing proof or a changed Bend
input triggers normal elaboration. A corrupt index or proof fails the run.
Only imports of Base and local files in the proof directory qualify.
If you lost the pin, start again with `--checkpoint`. See the
[measurements and limitations](docs/performance.md).

## Check a whole module

Use [`--check-calls`](examples/gate) on both batch and replay to require
a complete module and match each conditional callee's entry requirement
against the caller's checked rules, including nested calls. The example
proves an unconditional public result through two conditional helpers.
Each caller can supply a [return expression](docs/contracts.md#proof-obligations)
for a scalar call. Bend checks substitution after argument binding.
The module checker matches each expression to the callee's verified result.
For [cursor updates](examples/advance/conditions.json), the expression
also describes the position and bytes after the call.

```sh
make binary
# Use the module.json path printed on the last line.
./gooxedo replay build/module-.../module.json --kernel-only --check-calls
./gooxedo replay build/module-.../module.json --check-calls
```

The [Make target](Makefile) combines the reading, endian, cursor,
floating-point and writing plans with `batch --check-calls --wasm -O2`.
On the pinned library, this matches 92 conditional caller-callee pairs
and 18 cursor effects across 69 functions. Seven private helpers have
entry requirements if invoked independently. See the [call checks](docs/contracts.md#conditional-calls).
The [inventory check](trusted/modulecheck.py) walks the entry module's
checked declarations and requires one proof per implemented top-level
function. It rejects missing functions, duplicates and extra roots.
Imported and nested functions and declarations without bodies are
outside this count. Direct calls still have to satisfy the individual
function checks.

The module directory includes the checked IR, one subdirectory per
function and, for Wasm, the binary and compiler symbol data. Gooxedo
writes `module.json` only after every check succeeds. It lists each
declaration, its claims and any entry precondition. In `binary.goose`
the six private endian decoders and `advance` have entry preconditions.
The compiled proofs also depend on the memory and ABI assumptions in
each receipt. See the [Wasm profiles](docs/wasm.md).

Each member's checked rows must match the common checked IR, even
when a changed field would have no effect on the generated program.
Both replay modes rebuild the inventory from the archived IR, reproduce
the selected input trees and symbol mappings and check the individual
BendTT proofs. Full replay also regenerates all the receipts from one
fresh compilation. Keep the entire module directory together.

### Store a checkpoint

Each function directory includes its own copy of the Wasm module so
you can replay it separately. For storage, GNU tar and Zstandard can
compress repeated files together without changing any receipts. Set
`module` to the directory containing the printed `module.json`.

```sh
module=build/module-...
archive="$PWD/build/$(basename "$module").tar.zst"
parent=$(dirname "$module")
name=$(basename "$module")
tar --sort=name -C "$parent" -cf - "./$name" | zstd -T1 -3 --long=26 -o "$archive"
zstd -dc "$archive" | tar -C "$parent" --compare -f -
restore=$(mktemp -d "$parent/restore-XXXXXXXX")
tar --zstd -xf "$archive" -C "$restore"
./gooxedo replay "$restore/$name/module.json" --kernel-only
```

In the 198-function compiler run at `c9bc9fe`, the files totaled
3.53 GB and the compressed archive was 91.5 MB. Extraction still
needs space for the full files. To replay just one function, extract
its directory by adding `"./$name/function-ROOT_ID"` to the extraction
command and use that directory's `receipt.json` with `--kernel-only`.
Full replay needs the original source paths, proof inputs and toolchain.

## Reproduce a verified program with the compiler running in Wasm

```sh
./gooxedo batch examples/calendar/calendar.goose examples/calendar/plan.json --complete --wasm -O2
# Set module to the printed module.json path.
./gooxedo hosted ../goose-to-wasm "$module" -O2
```

Use a trusted compiler checkout. This runs its Node host and a fresh
Wasm build of its compiler. Gooxedo replays the original proofs and
requires identical checked IR, function bindings and output Wasm.
The compiler's optimization level is independent of the program's.
You can pass several module receipts together. See the [scope and
reproduction instructions](docs/passes.md#running-the-compiler-in-wasm).

## Measure coverage across modules

The [compiler manifest](docs/manifest.md) groups source projection, proof
and replay counts by module, record type, first failure and call dependency.
The [implementation plan](docs/implementation-plan.md) lists the compiler
functions, regression tests and replay thresholds for each milestone.
The [coverage plan](docs/coverage-plan.md) groups the next proofs and
shows how to rank the remaining functions from a full replay.

```sh
src=../goose-to-wasm/selfhost
make interfaces SELFHOST="$src"
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-abi --prove-layouts --prove-growth
./gooxedo survey "$src/main.goose" --tree "$src" -O2
./gooxedo batch "$src/main.goose" examples/compiler.json --coverage "$src" --wasm -O2
./gooxedo frontend --receipt build/module-.../module.json --prove-abi --prove-layouts --prove-growth --json
./gooxedo replay build/module-.../module.json
```

`frontend` checks declarations independently of whether Gooxedo can
interpret a body. It scans the loaded source files in scope, matches
top-level functions and records at their byte positions, and checks
parameter owners, types, result lists, default syntax and field offsets.
The [checker](trusted/frontend.py) covers the Wasm32 selfhost declaration
grammar, including generic type parameters, nested arrays, optional
references, packed records and pointer slots in root records. It rejects
unsupported declarations and ambiguous record names. The checked IR can
give a mutable slice result a read-only type. The report counts those
changes separately and assumes the lifetime analysis justified them.

The source mode requests checked IR with `--library -O2`. Receipt mode
uses the saved `Checked.json` and verifies the hashes of the original
files it reads, including imported record definitions. Both modes depend
on the compiler's loaded-file inventory. An omitted import, the meaning
of a default expression and the behavior of a function require further
evidence. These Python checks leave the Bend proof counts unchanged.

`make interfaces` checks both optimization levels and proves the
layouts once. With `--wasm`, Node validates the library. Gooxedo derives
function indices from the checked IR and compares parameter and result
slots with the module's type section. The [coverage report](docs/manifest.md)
gives results and limits for private functions and specializations.
Use `-O0`, `-O1` or `-O2` with `--source`. A saved module selects its
original build. The JSON report includes each selected instruction
span's hash so you can compare builds.

`--prove-abi` includes `--wasm` and asks [Bend](src/Abi.bend) to
derive the ordered parameter and result slots from each distinct
Goose signature shape. It proves equality with the actual slot lists
read from Wasm, including any extra destination pointers. The audit
checks both sides of each exported BendTT statement. `abi.json` maps
each proof to the IR nodes that share it. The comparison erases record
names and borrow qualifiers. A type-correct call can still pass a
wrong value or pointer.

With `--prove-layouts`, Bend also proves [bounds and field separation](src/Layout.bend)
for each record. For any field ordinal and any later ordinal, the first
field's end is at most the record size and at most the later field's
start. The [preservation theorem](src/FieldFrame.bend) proves that a
single byte replacement in either field leaves a read from the other
unchanged, at any base address in the linear list model. A root field
occupies a pointer slot. The pointed-to allocation needs a separate
proof. The checker compares the literal offsets, widths and size in
the BendTT input with the checked IR.

The printed `layouts.json` maps record names to the generated proofs
and records input and proof hashes. The same directory contains
`Verify.bend` and `Proof.bendtt`. Run the frontend command again to
recheck the association with the source and IR. The source and type
readers, Bend elaborator and kernel remain trusted. The layout theorem
is independent of the function execution proofs.

### Integer conversions

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-casts -O2
./gooxedo replay build/casts-.../casts.json
```

The [conversion checker](trusted/conversion.py) accounts for each
source `as` token, checks destination spelling and wrapping policy
against the IR, and includes implicit integer conversions at direct
calls. It reports floating conversions and untyped copies separately.

The [Bend model](src/Conversion.bend) represents inputs as nonnegative
`x` or negative `-1-x`. For every representable input, keeping the
low bits, sign-extending or zero-extending produces the target pattern.
The theorem compares a representability test with a guard using the
discarded bits. An ordinary `as` outside the target range gives
`None` in the checked model. An `as!` wraps. Widths have a common
symbolic padding parameter. Setting it to zero gives the literal
source and destination widths recorded in the receipt.

This proves conversion rules for the projected types. It assumes
the operand's type and value. It leaves the operand evaluation and
emitted instructions at each site to the execution proof. Debug
builds check ordinary cast failures in the runtime probes. There
is no release-mode guarantee for out-of-range ordinary casts.

### Rounding casts to floating point

```sh
src=../goose-to-wasm/selfhost
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-rounding -O2
# Set receipt to the printed rounding.json path.
./gooxedo replay "$receipt"
python3 tests/rounding.py "$receipt"
```

[The checker](trusted/rounding.py) uses the source and IR cast inventory
and direct call arguments. It finds a unique ordered match for conversion
opcodes within each corresponding Wasm function, recording extra
conversions separately. It checks full bodies for [simple exported
probes](tests/rounding.goose). The selfhost sites are embedded inside
larger expressions. Their opcode matches leave operand flow and control
flow unproved.

[Bend](src/Rounding.bend) proves that the first discarded bit, remaining
nonzero bits and parity of the retained significand implement rounding to
nearest with ties to even. For promotion from binary32 to binary64 it
checks that shifting the significand by 29 bits preserves its magnitude
when the exponent is adjusted. These are arithmetic laws on decoded
finite magnitudes. Decoding, signs, exponent selection, overflow, special
values and the mapping to Wasm are outside the laws. The runtime tests
also exercise signed zeros, infinities and NaNs without comparing NaN
payloads. Float-to-integer conversions are outside this projection.

### Integer division and remainder

```sh
./gooxedo frontend --source tests/division.goose --prove-division -O2
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-division -O2
./gooxedo replay build/division-.../division.json
```

[Goose integer semantics](https://github.com/aardappel/goose/blob/052dc6ff8d749decc0346ee1bb73dc2772385115/docs/goose_spec.md#62-integer-semantics)
give `-7 / 3 == -2` and `-7 % 3 == 2`. [Division.bend](src/Division.bend)
proves that magnitude division reconstructs the dividend from the quotient
and raw remainder. It separately proves that the corrected remainder
is less than the divisor magnitude and that a nonzero residue for a
negative dividend is the complement of the raw magnitude residue.
The signed Wasm model applies the correction only to negative results.
Zero divisors abort. With operands decoded as sign and magnitude and
the signed limit set to 2⁶³, the signed minimum divided by −1 aborts
and its remainder is zero. The normalization assumes the mathematical
interpretation of the machine sign tests and modular correction.

[The checker](trusted/division.py) found 147 typed 64-bit operations at
144 positions in selfhost, including compound assignments. It checks
operands' types, source operator and signedness. The integer models
exclude operand evaluation, compound stores and code generation at
those sites.

The [floating division projection](docs/passes.md#floating-division-in-the-optimizer)
checks the remaining site at both optimization levels. It binds the
guard, division and conversions in `opt_fold_binary` and its result
helpers. The binary32 proof derives midpoint separation from the
operand fields and the accuracy of the binary64 quotient. This local
result is separate from the compiler body count.

For direct exported wrappers of the form in [the probes](tests/division.goose)
the checker also matches the entire Wasm instruction sequence, including
the operand order, division or remainder opcode, sign correction, trap
guards, messages and host abort linkage. All four wrappers passed receipt
replay at both optimization levels. Each build passed 1,087 results and
69 aborts against the [BigInt oracle](tests/division.mjs). Flipping
signedness at each opcode caused rejection. The decoder, translation,
engine and host behavior remain trusted.

### Shift counts and finite words

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-shifts -O2
./gooxedo replay build/shifts-.../shifts.json
```

[Shift.bend](src/Shift.bend) proves that masking the shift count gives
the same result as reduction modulo the operand width, including for
negative counts represented in two's complement. The effective count
leaves at least one bit. A left shift keeps the low surviving bits and
fills with zeros. An unsigned right shift drops low bits. The signed
right shift replicates the sign and agrees with shifting the magnitude
in the `-1-x` representation. The complementary count proof also covers
unsigned subtraction underflow. Reducing the wrapped difference to
its low count bits gives the additive inverse modulo the word width.

The [projector](trusted/shift.py) covers 534 typed shift expressions and
updates at 532 positions, in 16 operand combinations. It excludes 12
untyped copies. This proof assumes the input bit patterns. It leaves
evaluation, assignment and instruction selection to body proofs.
[Goose probes](tests/wordops.mjs) for the actual type combinations passed
1,240 comparisons against BigInt shifts at each optimization level.

### Bitwise operations

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-bitwise -O2
./gooxedo replay build/bitwise-.../bitwise.json
```

[Bitwise.bend](src/Bitwise.bend) relates the truth table at each source
bit to the low bits of a 32-bit or 64-bit Wasm result. It covers AND,
OR, XOR and complement by XOR with an all-ones operand. Dropping the
unused high bits preserves the answer for every pair of input patterns.
[The checker](trusted/bitwise.py) matched 4,768 typed IR nodes at 4,763
positions, including compound assignments. The [mixed-width laws](src/MixedBits.bend)
cover signed i32 extension, zero extension of u8 and masks checked to fit
the destination. The source checker recomputes ten constant expressions.
Two updates through u32 references use the u32 OR proof. The 27 models
passed 1,272 [runtime comparisons](tests/wordops.mjs) per build. These
are operator proofs. General operand evaluation, reference storage and
instruction selection remain outside the claim.

The [copy check](trusted/detached.py) accounts for 37 untyped bitwise
rows and 12 untyped shifts at 41 source positions. These are isolated
trees from the checker's speculative loop copies. Each of the 24 blocks
has a corresponding checked loop reachable from a function body. The
checker rejects references into the copy and compares both operand
locations on 48 operators. For the other, it checks that the original
`~3` became the synthetic i32 literal `-4`. Run both flags with
`--json` for the node pairs in `detached`. Replay repeats the check
for the requested projection. Copies contribute no operator proofs.

### Source token streams and keyword lookup

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-lexer -O2
./gooxedo replay build/lexer-.../lexer.json
```

[The lexer checker](trusted/lexer.py) rescans every selected file from
bytes and compares spelling, token kind, line, byte column and consecutive
IDs through the final EOF. The 27 selfhost files had 1,129,745 source
rows including 378,599 identifiers, 25 floating literals and 27 EOFs.
The report lists 31 generated rows after EOF separately. It excludes
lazy standard-library bodies outside the tree. Tokenization here checks
spans and kinds, leaving literal decoding and diagnostic behavior open.

The checker compares the pinned keyword filter source, recomputes
FNV-1a and slot selection for all 46 reserved words and checks each
packed offset, length and parser kind against the independent vocabulary.
It requires distinct slots and empty unused entries. [Bend](src/Keyword.bend)
proves that filtering each candidate by hash and length before comparing
the bytes gives the exact spelling test for every query and every hash
function, including collisions. The source projection, tables and
mapping to kernel statements are trusted Python operations.

[The runtime test](tests/keywords.mjs) executes the Wasm global
initializers with the final driver call replaced by no-ops. It exposes
both compiled copies of `lex_keyword` and checks all 128 slots for
each keyword, short prefixes and equal-length mismatches. Each build
passed 11,960 comparisons. The checker also reconstructs all 640 entries
of the identifier, punctuation, equal-suffix and repeated-byte tables.
The compiled `lex_operator` passed 921,102 longest-match tests per
build. For the 14 starting bytes that trigger the helper, the test
covers every zero-, one- and two-byte suffix and compares both the
returned token kind and the final cursor position. This result is an
exhaustive test for those inputs with a fixed memory layout.

This stage leaves the lexer implementation,
parser behavior and compilation of the helpers outside body replay.

### Selfhost startup and exit

Run `make interfaces` to check the pinned compiler at both optimization
levels. [The entry checker](docs/wasm.md#selfhost-startup-and-exit)
computes the memory and globals at the call to `main`. Bend checks the
wrapper bytes and proves the status conversion for any driver result.
The driver itself remains a separate obligation.

### Integer literals in the lexer

```sh
src=../goose-to-wasm/selfhost
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-literals -O2
./gooxedo replay build/literals-.../literals.json
```

[The checker](trusted/literals.py) scans original source bytes and
checks the integer payload, high-bit marker and representable range
at every integer node linked to a decimal, hexadecimal or byte literal.
It checks each copy and requires at least one node per token. Untyped
rows have no range check against a destination type. Synthesized
integers with an operator token are counted separately.

[Bend](src/Literal.bend) proves that the pre-multiplication overflow
test is equivalent to checking the mathematical result. It also proves
by induction that repeated modular multiplication and addition on
decoded digits gives the mathematical value when every prefix fits.
The receipt specializes both laws to bases 10 and 16. The checker
matches the short decimal update and the general update in the
`lex_tokens` Wasm body. It trusts digit decoding, local assignment,
the control flow between these instruction sequences and the mapping
of the source and instructions to the arithmetic laws. The proofs
leave floating point, escape processing and whole-lexer behavior open.

To check the real token stream, pass the receipt and its matching
library build to both tests. Use `-O0` on both commands for the
unoptimized build.

```sh
goosew --library -O2 "$src/main.goose" -o build/lexer.wasm
python3 tests/literals.py "$receipt" build/lexer.wasm
node tests/literals.mjs "$receipt" build/lexer.wasm
```

### Binary operator precedence

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-precedence -O2
./gooxedo replay build/precedence-.../precedence.json
```

[The checker](trusted/precedence.py) derives precedence from the
[grammar in Appendix D](https://github.com/aardappel/goose/blob/052dc6ff8d749decc0346ee1bb73dc2772385115/docs/goose_spec.md)
and matches the 35 source entries for token kinds 19 through 53. It
recognizes the Wasm body of `parse_precedence`, follows the destination
of the load to a copy in `_start` and reads the initial bytes of its
source. [Bend](src/Precedence.bend) proves a guarded table lookup agrees
with the zero-padded source table for every signed token kind. No read
outside the table is needed. The projection assumes a clean address
resolver, normal startup, a stable table and equivalence of the
instruction sequence to the normalized comparisons and byte lookup.

The checker also relates binary nodes to operator spellings, token
kinds and source order. Without explicit grouping, the right operand
must have strictly higher precedence. A left operand can have the same
precedence. Each observed pair gets a checked rule. This checks local
relationships in the IR. It leaves completeness of the expression tree,
intervening parentheses, unary operators and the recursive parsing
algorithm open. See [measurements](docs/manifest.md#lexer-and-parser).

### Parser cursor call chain

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-cursor -O0
./gooxedo replay build/cursor-.../cursor.json
```

[The cursor checker](trusted/cursor.py) compares the four source
functions, the checked call graph and record offsets with the emitted
library. At `-O0`, `parse_accept` calls `parse_kind` and conditionally
calls `parse_next`, which can call `parse_refresh` at two sites.
At `-O2` the checker matches the inlined computations and the separate
function bodies, including the cached base and length in the loops.
It checks both branch depths and the identities of selected callees.

[The advancement proof](src/Cursor.bend) models the unconsumed suffix
of the token array. A pending half angle compares as `>`. A mismatch
returns false and leaves the cursor unchanged. Acceptance clears the
half angle and advances if there is another token. The scan skips
invalid rows but retains the last row, including a final invalid row.
An empty suffix yields EOF at the original position.

[The frame theorem](src/CursorFrame.bend) covers clearing byte 37 and
one or two pairs of stores at offsets 8 and 32. [The call theorem](src/CursorCall.bend)
relates those updates to the final little-endian index and kind. It
preserves arbitrary surrounding bytes, including the other fields and
the rest of linear memory. An intermediate pair may contain arbitrary
values before the refresh publishes the final pair.

The connection to Wasm assumes the trusted projection, Wasm validation,
normal private memory, little-endian integer operations, no aliases in
the resolver list and no concurrent writes. The disjoint 86-byte cursor
and 32-byte token rows must be valid at their supplied addresses, with
no wrap. The cursor holds a Boolean half-angle flag, byte kinds and
`0 <= at <= end <= tokens.len`. The interpreter does not follow a
failing bounds helper under those assumptions. Decoding the slice,
representing the input suffix, selecting the publication path and
matching the instruction sequences to the model remain trusted. This
is a specialized refinement check, outside the general body count.

[Runtime checks](tests/cursor.mjs) compare a whole page and selected
globals across 456 calls per build. They include unaligned cursors,
signed extremes and runs of up to 257 invalid tokens. [Mutations](tests/cursor.py)
substitute a callee of the same type, a branch depth, an equality test
and field offsets. Each altered module still validates as Wasm.

### Body expressions

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --bodies
```

The [body checker](trusted/bodies.py) parses each function body and global
variable from the source bytes and compares every expression with its node in the checked
tree, including order, operators and literals. It fails on a missing,
moved, repeated or added node. Only statements after an endless loop may
be missing. The compiler's own additions, such as
dereferences and default arguments, are accepted only in listed forms.
It also [checks the type](trusted/typed.py) of each node against its
operands, declarations and destination. A value may change type only
through the conversions listed in the manifest. The results of the checker's own analyses are not compared. This is a check in Python, without a Bend proof. See the
[counts and limits](docs/manifest.md#body-expressions).

### Module resolution

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-modules -O2
./gooxedo replay build/modules-.../modules.json
```

[The module checker](trusted/modules.py) scans plain `import name;`
declarations from disk, tries the program directory first, then
`GOOSE_STDLIB` or the compiler's adjacent `stdlib`. It matches the
resulting file paths, first discovery order, token positions and import
rows to the IR. It visits shared dependencies once and rejects missing,
extra, cyclic or redirected imports. Replay checks source hashes for
the entire graph, including files outside the selected tree.

For the pinned compiler this checked 101 imports in 29 Goose files.
[The proof](src/Modules.bend) checks every edge goes to an earlier
rank in a dependency-first order. Looking up the import list in that
prefix gives the same identities as looking it up in the full order,
for arbitrary module identities. The traversal and mapping to ranks
are trusted. Execution of global initializers and name selection within
a module are separate obligations. The checker excludes C headers,
packages, namespaces, dotted paths and symlinked modules.

### Lexical variable lookup

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-bindings -O2
./gooxedo replay build/bindings-.../bindings.json
```

The [binding checker](trusted/bindings.py) scans declarations and scope
boundaries in the source. It follows checked function trees to recover
their owners, including specialized copies. A local becomes visible
after its initializer. A loop variable is visible only in its body.
For each resolved variable use the checker collects declarations of that
name in lexical priority order, then requires the first visible one to
match the checked declaration, owner, symbol and type. Global names must
be unique across the selected files.

[Bend](src/Binding.bend) proves that a direct read of the selected slot
agrees with a lexical search for arbitrary values of the candidates.
The certificate uses the order of the declaration boundaries and use
position. Repeated patterns share a proof. Replay checks the mapping
from use nodes to owners, declarations and kernel statements.

This checks the variable occurrences present in the IR. Source scanning,
tree membership, ordering of candidates and compression of positions
are trusted. Calls, generated temporaries, uninstantiated templates,
initialization order of globals and pointer lifetimes are outside the
lookup proof. See the [coverage measurements](docs/manifest.md#lexical-variable-lookup).

### Non-null reference paths

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-presence -O2
./gooxedo replay build/presence-.../presence.json
python3 tests/presence.py
```

[The path checker](trusted/presence.py) repeats lexical resolution and
identifies immutable parameters and locals whose optional reference
type becomes non-optional at a use. It looks for a comparison of the
same binding with `null` on a required edge of the checked tree.
It handles a true conjunction, a false disjunction, the right operand
of a short-circuit expression, alternatives and an early return.
Facts from inside loops and branches stay local to those paths.

[The proof](src/Presence.bend) models a null pointer as zero. For
arbitrary pointer values and results of the other conditions, adding
a null check at a reached use leaves the selected value unchanged.
A skipped use has no result. The translation trusts the expression
tree and its evaluation order, short-circuit semantics and stability
of immutable references. A nonzero address alone says nothing about
the pointee's bounds, lifetime, contents or aliases.

### Statement control flow

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-control -O2
./gooxedo replay build/control-.../control.json
python3 tests/control.py build/control-.../control.json
```

The [control projector](trusted/control.py) takes statement trees from
the checked IR, checks loop and transfer keywords against the source,
and resolves successors backwards. Each `for` has an iterator setup and
a test that requests the next value. A `continue` skips the setup.
Both arms of an `if` share a continuation. A loop shadows the enclosing
break and continue destinations. A return exits even from a nested block.
Standalone calls to functions in scope use a per-procedure import table.

[Bend](src/Control.bend) independently lowers the source tree forwards
and proves equality with the quoted edges. A whole procedure can exceed
the kernel's reduction budget. The driver cuts only at statement entries,
records the join and enclosing loop destinations, and shares proofs under
one-to-one renaming of labels and callees. It reassembles every source
tree, scope and edge, checking that each site occurs exactly once. Replay
rebuilds the same graphs from the original sources and checked IR and
audits the entire kernel input. Projection and assembly remain trusted.

[Flow.bend](src/Flow.bend) supplies a common evaluator for branches,
multiple locals and recursive calls. The invariant rule applies to any
finite run, including a live state when fuel expires. A separate totality
rule needs a rank that decreases on the whole configuration, an invariant
and a proof that zero implies completion. This permits arguments to rise
provided the overall rank falls. Missing instructions produce an invalid
state. The [examples](tests/control.bend) check real compiler routes with
explicit abstract effects and a mutually recursive pair.

The graph abstracts expression evaluation, including embedded calls and
conditional expressions. External, builtin and unresolved calls remain
opaque actions. The control proof does not establish termination for every
compiler routine. Full expression and Wasm replay still uses the
specialized value interpreters for the functions they support.

### Nested field and array reads

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-reads -O2
./gooxedo replay build/reads-.../reads.json
```

`--prove-reads` projects scalar locations reachable from parameters by
member access, dereference and indexing. It supports multiple parameter
borrows, packed records, aligned root frames, slices, inline arrays and
contiguous dynamic arrays. A borrowed input starts at the pointee.
A nested reference requires a four-byte pointer load. The [projector](trusted/access.py)
keeps the checked slot and the Wasm32 frame offset separately for root
fields. A location can be the destination of a write. The claim is about
reading it in a given state.

[Access.bend](src/Access.bend) proves that a flat memory walk returns
the selected bytes, before any scalar extension or conversion. The
representation condition describes the preceding field bytes, equal-width
rows before each index, the pointer targets and the bytes at the leaf.
It requires valid headers, no dynamic extension and in-range indices.
It assumes a live, correctly represented object and mathematical address
arithmetic. Index evaluation, alias safety for writes and the lowering
of a complete function are outside this theorem.

`reads.json` maps each use to the enclosing function, parameter, checked
node sequence, types, field declarations and a shared proof. Replay needs
the original sources. It recompiles the checked IR, reconstructs the
layout and every path, audits the kernel terms, runs BendTT on the saved
proof and checks that regeneration gives the same proof hash.

### Scalar stores through parameters

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-writes -O2
./gooxedo replay build/writes-.../writes.json
```

The [assignment checker](trusted/updates.py) matches the target to a
parameter, follows the typed path, checks the final storage is writable
and records the operator and right-hand node when present. A const
record can contain a separate mutable reference. The receipt retains
the access modes at each boundary.

Given a valid represented location and an equal-width nonempty
replacement, the [store theorem](src/Update.bend) computes its absolute
address and proves the precise result of the [flat memory update](src/Store.bend).
Every byte outside that interval is unchanged. An alias of the same
interval observes the new bytes. As with reads, addresses are mathematical
and the memory must represent each selected row, header and reference.
This theorem concerns the instant of the store. It does not justify
ownership, index evaluation, right-hand effects, compound arithmetic,
address stability across allocation or the generated Wasm instructions.
See the [measured assignment coverage](docs/manifest.md#scalar-assignment-targets).

### A table store in emitted Wasm

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-stamp --prove-growth -O2
./gooxedo replay build/stamp-.../stamp.json
python3 tests/stamp.py build/growth-.../growth.json
```

`--prove-stamp` matches the entire body of `life_leaf_stamp`. The
[checker](trusted/stamp.py) derives four paths from the source and IR.
It extracts a second set from the actual Wasm function, checking the
local declarations, guards, scales, field offsets, arithmetic instructions,
helper identities on the admitted path and final store. The [Bend
statements](src/Stamp.bend) quote both sets of paths. They relate the
frame index, activation and epoch reads to their source selections.
The eight-byte table write at the machine address preserves every byte
before and after the source selection, for **any** eight-byte result.
The arithmetic value itself has runtime tests only. Replay recompiles
both the IR and the Wasm and compares the receipt and kernel proof.

This is conditional on the Python translation. The two headers are
contiguous and have no extension. Global 11 is zero, so the pinned
resolution helper returns its input. Both indices are nonnegative and
in range. Addresses, offsets and stride products fit in Wasm32 and all
accesses lie in live memory. The normalized model uses the low and high
halves of each little-endian header load as pointer and length. It
assumes the ordinary source layout, valid borrows and no intervening
mutation. It does not model the excluded error paths. This proof is
separate from whole-body replay.

At each optimization level the [runtime test](tests/stamp.mjs) compares
all 65,536 test bytes after 135 calls, including a disjoint destination,
full and partial overlap with the activation, and overlap with the epoch
or frame index. These alias cases test raw Wasm behavior only. The
[mutation checks](tests/stamp.py) change the index scale, store offset,
activation offset and multiply instruction while retaining Wasm validity.

### Four stores through a borrowed row

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-summary -O2
./gooxedo replay build/summary-.../summary.json
```

[Loan.bend](src/Loan.bend) proves a frame rule for passing a subrange to
a helper. A certificate relates the before and after contents of the
borrowed bytes. It preserves their width and applies for *any* surrounding
memory. A caller suspends its access until return and resumes with the
new contents. The same rules compose further calls and ordered stores,
including repeated writes to the same location. No borrowed pointer
escapes a call in this model.

The [summary checker](trusted/summary.py) compares the four reads and
four writes in `life_summary_seen` with both compiler builds. The [combined
proof](src/Summary.bend) places the four successive values at relative
offsets 0, 4, 8 and 12 in the borrowed block. Every other byte is preserved.
The trusted projection supplies the source selections and the four bytes
read at each step. The table header must stay live and separate from the
writes. Under the direct-header assumptions above, the first check at
`-O2` suffices for the three later uses of the same table and index.

Each build passed [65 whole-page comparisons](tests/summary.mjs) including
unaligned and overlapping inputs. The raw Wasm oracle observes earlier
writes when reading later fields. [Three valid Wasm changes](tests/summary.py)
to the source field, destination and index were rejected. These checks do
not establish that every caller satisfies the borrow or range requirements.

### Buffer ownership and append

```sh
./gooxedo frontend --source "$src/main.goose" --tree "$src" --prove-append -O2
./gooxedo replay build/append-.../append.json
```

[Buffer.bend](src/Buffer.bend) models a live allocation by owner identity,
generation and byte extent. A view names an owner, generation, offset and
width. A row is the interval starting at its checked index times the
element stride. A slice is a contiguous range in the same allocation.
The [selection proof](src/Access.bend) supplies the stride and layout
conditions when projecting an actual row. The following rules form a
conservative contract for using the memory proofs.

* Grant either shared readers or a single writer. Treat every alias of
  the allocation as the same owner. Count readers until their last use.
  While an exclusive loan is live, suspend the caller's access. Reborrow
  a contained interval using [Loan.reborrow](src/Loan.bend), sequence
  further effects there, and restore the caller's access on return.
  Separately writable owners must have disjoint backing storage. Inside
  one exclusive call, later reads see earlier writes.
* A grow request needs exclusive access with no outstanding loans.
  A saved range descriptor grants no access by itself. After an in-place
  append it can be checked again against the original owner. The
  `preserved` law reads the same bytes with any appended suffix.
* For moving growth, reserve a disjoint fresh block large enough for
  both old and new bytes. The `moved` proof composes copying the live
  prefix and appending the input slice. Publish the new block with
  incremented generation, then release the old allocation. The `retired`
  proof rejects every old descriptor, even if the allocator reuses its
  address. Freeing or clearing an arena similarly requires retiring the
  old generation. Owner IDs and generations must never wrap or be reused
  together.
* Model reservation in whole bytes. A conflict blocks the request.
  Exhaustion aborts before the copy. Success publishes the length,
  cursor, generation and memory effect. The allocator must grant the
  promised space and keep the input live through the copy. These rules
  apply to contiguous byte buffers. The interner clears its table
  before requesting a replacement, so its failure state differs.

The [append checker](trusted/append.py) recognizes the complete `cc_text`
body, including the host abort binding, in both Wasm builds. Its direct
pool contract requires an exclusive output with cursor at the live end,
valid pool bounds, a readable packed slice, a zero extension flag and
empty alias list. The header and pool metadata are separate from writes.
Lengths and addresses fit Wasm32 and all destination pages are present.
The normalized copy reads a snapshot of the slice. Bend checks its
source bytes, stride, reservation, publication and payload frame.
[Runtime checks](tests/append.mjs) compare full pages, including cursor
and header, after 50 copies and nine allocation failures per build.

The Python decoding and normalization are trusted. Moving allocation
is a separate general model. The emitted `cc_text` path uses pinned
storage. Its 2,476 direct checked IR calls are inventoried. Proving that
all those callers respect the contract, that the compiler implements
the lifetime rules, and that page growth or a moving allocator implements
its specification remain separate compiler obligations. Raw overlapping
Wasm copies test snapshot behavior outside the source permission claim.

### Constant-fill loops

`--prove-growth` checks the selfhost lowering of
`while arr.len < n { arr.push(value); }`. On this tree it covers 21
functions (7 scalar and 14 record initializers) at both optimization
levels. The [projector](trusted/resize.py) checks the source tokens,
checked loop and parameter bindings, field defaults and explicit values.
It independently reads the Wasm body, checks the guard, allocation,
publication and back edge, and evaluates the initializer stores and
copies. It recognizes the selfhost helper and frame conventions.
Small standalone programs can use a different lowering and be rejected.

The [row proof](src/ArrayGrow.bend) relates repeated single-row pushes
to the packed bytes at success and exhaustion. The [encoding proof](src/GrowCode.bend)
reconstructs all 8,767 instruction bytes across the 21 bodies. For the 14
record helpers, Bend also executes the initializer in a fresh frame and
compares its bytes with the source record. See the [function list and
scope](docs/manifest.md#reserved-growth).

The [scalar](examples/grow32/BACKEND.bend) and
[record](examples/grow_record/BACKEND.bend) execution proofs check one
pass of each actual loop and use induction to cover any number of passes
with enough reserved space. They also check the final exit. The record
proof covers construction, copying, cursor and length updates, and
frame restoration. See the [storage assumptions](docs/trust.md#growing-a-record-array).

The [Bend theorem](src/Resize.bend) compares a signed, guarded loop
with filling the nonnegative shortfall. Its observations include the
length, pool cursor, appended bytes and remaining slots. With enough
space the final payload is exactly the old bytes followed by one copy
of the initializer per missing element. The cursor advances by the
size of that suffix. The memory proof compares the whole payload
region with a single block replacement, preserving arbitrary bytes
on both sides. The allocator proof compares the unsigned byte budget
with one element width on each push. It allows a short tail. If the
request exceeds capacity, the length, cursor and bytes at exhaustion
include every completed push. The failed push leaves the payload
unchanged. A second frame proof covers this partial prefix.
Each generated statement quotes both payloads. `growth.json` links the source root, Wasm index, frame size,
static bytes and proof hashes. To check a printed report against Node,
run `python3 tests/resize.py build/growth-.../growth.json`. This runs
the original instructions with extra exports, checks sentinel memory
outside the scratch frame and exercises successful and exhausted pools.
It also checks that Bend rejects six loop mutations and three initializer
mutations independently of the Python matcher.

The connection to the executable depends on the Python projection and
the following preconditions.

- The header has no extension, global 11 has no aliases and the exclusive
  array ends at the pool cursor. The cursor is between the pool floor
  and the pool descriptor. The byte budget is the distance from that
  cursor to the descriptor. Only the success guarantee requires room
  for every append.
- The header, pool descriptor, payload storage and scratch frame are
  disjoint. They fit in existing memory, the frame is within global 10,
  and byte addresses, page counts in bytes and lengths fit in u32.
  Any recorded static initializer bytes retain their initial values
  and are outside the writes.
- The pinned address and mirror helpers take their empty-list exits.
  The checker validates the pool failure helper, the initialized
  diagnostic bytes and the signature and name of the `goose.abort`
  import. On exhaustion the observation stops on entry to that import,
  with the scratch frame still active. The host must stop execution.
  Pool page growth, relocation, malformed headers, host cleanup and
  reuse of a failed instance are outside the claim.

The 14 record functions have an additional [stack reservation proof](src/Pages.bend).
It starts after the unsigned addition and stack-limit guards, with the
incoming stack pointer at or below the old memory end. The checker
requires a single private memory with a maximum below 65,536 pages.
Each frame is smaller than one page. If it crosses the edge, the end
address is the old page count shifted left by 16 plus the spill.
Bend proves that the emitted shift, mask, round-up and subtraction
request exactly one page. An exact fit requests none.

The model follows the two outcomes of
[WebAssembly memory.grow](https://webassembly.github.io/spec/core/exec/instructions.html#exec-memory-grow).
Success appends a zero page to the existing bytes. Denial leaves them
unchanged and routes to the linear memory failure before publishing a
new stack pointer. The checker matches both this helper and the distinct
stack-limit failure to the imported abort and static diagnostic.
The arithmetic relating the stack pointer to the spill, the instruction
projection, engine behavior and host termination remain assumptions.
This entry proof is separate from the loop under its reserved pool
contract. It does not change how the general interpreter handles growth.

Each build passed 84 [page transition checks](tests/resize.mjs) on the
14 original functions with a zero-iteration request. Cases include
exact fit, crossing by one byte or a whole frame, engine denial at the
declared maximum, stack limit and pointer wrap. The test compares the
entire old memory, the new page when present and the stack pointer.
Changing the shift, failure helper or quoted frame width was rejected.

These are separate model proofs. They add no entries to the compiler
body replay count.

`survey` runs the source projection for each implemented top-level
function in the entry module. `--tree DIR` expands the scope to all
modules under DIR in this compilation. Add `--json` for names, paths,
lines, node IDs and the first diagnostic for each rejected function.
`-O2` uses the library build flags when asking for checked IR.
Acceptance means the projection could read the body and its callees
and the independent source parser agreed on their structure.
The survey runs neither the Goose model generator nor any proofs.

`batch --coverage DIR` uses the same tree scope and writes a replayable
`module.json`. Its `functions` list contains the proved declarations.
Its `unproved` list includes every other declaration in scope, even those
used as helpers without separate receipts. Add `--complete` to require
a proof of every such function. Both replay modes recompute the two lists
from the checked IR and member receipts. This inventory includes private
functions and overloads. Files outside the compilation, nested functions
and declarations without bodies are outside the count.

## Prove the compiled Wasm body

With Node.js available, use `make wasm` for `binary.range_ok` or run
the following command for the exported selection example.

```sh
./gooxedo verify examples/select/select.goose select examples/select --wasm -O2
```

The proof checks the instruction bytes in `Module.wasm`, the result of
the Wasm interpreter and the connection to the user's model. It targets
a particular compiled function. See [the Wasm proof boundary](docs/wasm.md)
for supported operations, ABI assumptions and inspection commands.

If automatic reduction does not prove execution equivalence, add
`BACKEND.bend` to the proof directory. Import `./Target.bend as Target`
and implement `def Target.execution(...)` against the generated law.
The verifier still generates the statement, checks its complete type
in the kernel export and includes the extra file in replay.

## Replay a receipt

See the [trust inventory and detached checker](docs/trust.md) to review a
single function offline with Python, BendTT and a previously approved certificate.

During `bend --verdict`, a [small adapter](trusted/record.py) saves
the kernel input as `Proof.bendtt` and runs the standalone BendTT kernel
on that file. For a large proof it only saves the input, and Gooxedo runs
BendTT once Bend has ended. Gooxedo requires the complete verdict and audits the
statements in those same bytes before issuing a receipt. A standard Bend installation builds the kernel
using Lean 4.34.0 on first use. Set `BENDTT` if you have a separate build.

```sh
./gooxedo replay path/to/receipt.json
./gooxedo replay path/to/receipt.json --kernel-only
```

Full replay audits the saved artifacts, sources and law files, then repeats
the build in a fresh directory. BendTT checks the regenerated proof once.
Gooxedo requires the saved and regenerated kernel inputs to have identical
SHA-256 digests and compares the entire receipts, including the original
paths, compiler versions and binary digests.
Kernel-only replay works on a copy of the proof directory with just
Python, Gooxedo and BendTT. It checks the artifact hashes, theorem
statements and proof terms. New receipts use format 8. Both replay modes
compare the kernel definitions of the interpreters and their dependencies
with [reference fingerprints](trusted/reference.json) shipped with
Gooxedo. Use a trusted copy of Gooxedo to replay a proof.

```sh
./gooxedo replay path/to/receipt.json --kernel-only --require-current
```

`--require-current` rejects older formats, including an older member
of a module archive. Without it, replay accepts supported earlier versions
with a notice about missing interpreter fingerprints. Since format 7,
both modes check the archived source files against their SHA-256 digests
and repeat the [syntax comparison](#check-the-source).

### Interpreter identity

An equality in a proof depends on the definitions on both sides. A
proof for a function with no Boolean literals, for example, can still
check if the evaluator reverses the meanings of `true` and `false`.
The [replay check](trusted/reference.py) compares the actual BendTT
definitions with a reference compiled without user proofs or generated
models. It checks the Goose evaluator, the Wasm machine and encoder
when used, and the contract transformation when used. Starting with
the machine for composite writers it also pins the [store model](src/Store.bend)
and its correspondence proofs when present. It checks the corresponding
archived Bend source files. The check establishes
which interpreter was used. Whether it faithfully models the language
remains a review question.

Bend numbers specializations of `S.apply` in first-use order. The
fingerprint assigns them stable names in order of reference from the
checked definitions, retaining every use, type and body. To review a
library change, run `python3 -m trusted.reference` and compare the
candidate entries with `trusted/reference.json`. Keep earlier entries
when adding a reviewed version so existing receipts remain replayable.
Remove them only when a flaw lets a proof describe other behavior, as for
the Wasm interpreters before the current one.

### Captured program and inputs

Since format 6 each proof directory contains `CheckedRows.json` with the nodes, tokens, types and symbols
read while capturing the root and its callees. Replay runs the
[projection](trusted/capture.py) again on those rows. It requires the
same rows, evidence and Bend program, including the control flow and
which symbols each name denotes.

For formats 4 and later, replay reconstructs the Goose and Wasm argument
bindings from the captured signature. It compares every constructor
and literal of the [captured program](trusted/kernel.py) with the BendTT
definition used by the interpreter, including direct and transitive
callees. It also locates each Wasm body in the saved module again,
checking the offsets, exports, local declarations and call signatures.
Format 4 requires totality on all inputs. Later versions can bind
explicit preconditions and check them against the kernel terms.
Kernel-only replay accepts version 3 receipts with a notice that they
predate totality.

Individual receipts establish agreement starting at the saved root.
A module archive additionally checks function selection and symbol
mapping against the complete saved tables. To check that those inputs
come from the original source files, use full replay.

Review the laws for strength. A tautology about `Model.run` could still
satisfy the user contract check. The independent totality obligation
rules out modeled faults on the admitted inputs even with a weak law.
Review the preconditions as well as the postconditions. Use trusted local
proof files and a stable checkout. Receipts are unsigned audit records.

## Scope

The input is a top-level function with one or two results, or a void
function that updates an exclusive record or appends to a byte array. Use `--params`
for overloaded names. Supported types are `bool`, signed and unsigned 8-,
16-, 32- and 64-bit integers as bit patterns, `f32` and `f64` payloads,
and `const u8[:]`. Slice arguments use a Nat length
when only the length is observed. When the call graph reads bytes or
returns a view, the model takes a `List<&2, Nat>` of bytes.
A leading record projection supports `bool`, `u8`, `i64` and
`u64` fields of ordinary packed records and supported Wasm32 root frames.
Read-only projections also support `i32` and `u32` fields. A record can
hold a dynamic array of packed records, a reference to one or a const
slice of them. Lookups use an `i32` or `i64` index and support `bool`, `u8`,
`i16`, `u16`, `i32`, `u32`, `i64` and `u64` fields of the rows.
A read-only local may borrow a row with an explicit `const T&` type or
copy it with an inferred `let`. Its fields can be read throughout the
binding's scope. A Wasm proof of a copy also requires the backend to
support its concrete storage, which may involve a scratch frame.
Leading read-only record parameters can be reborrowed by a helper
in any order. Reference types must match exactly.
Only void functions may update projected scalar fields. Supported updates
are assignment, `-=` and `--` on 64-bit counters, and direct calls.
A guarded branch can contain one such operation.
The two-field mutable cursor and dynamic output buffer have separate profiles.

An i64 constant of the form `-2^n` or a large i64 or u64 `2^n - 1` uses
`S.Limit{negative, n}`. This keeps literals such as the most negative
i64 compact in Bend. Use `S.decoded(value)` to obtain the unsigned bit
pattern as a word. The [negative power lemma](src/Bits.bend) proves that
adding the magnitude to the encoded negative value gives the modulus.
Large positive powers use `S.Power{n}`. The [signed threshold laws](src/Signed.bend)
cover comparisons against powers and their predecessors, and the
[bit laws](src/Bits.bend) cover one-bit masks. Unsupported arithmetic
on these constants faults and cannot meet the totality requirement.

The source fragment supports immutable lets, checked module constants
with integer literal initializers, reads of Boolean module variables,
unsigned and signed i64 comparisons, [checked i64 addition, subtraction,
multiplication, division and remainder](docs/contracts.md#signed-arithmetic),
wrapping u32 and u64 subtraction, same-width wrapping casts between signed and unsigned,
unsigned narrowing, checked casts from i64 or a wider unsigned word to
u8, u16 or u32, checked u64 to i64 conversion, unsigned multiplication,
[unsigned u64 division and remainder](docs/wasm.md#unsigned-division-and-guarded-decimal-digits),
bitwise AND, OR and XOR, masked shifts on u32 and u64 words,
constant logical right shifts, byte pushes,
joining disjoint unsigned halves, bounded offset sums, slice length and
indexing, bounded subslices, boolean logic, conditional expressions, direct acyclic calls,
pair destructuring, bounded byte scans and guards that return early.
Local assignments introduce fresh values. The previous value is
available on the right-hand side and survives a skipped update.
The supported forms include `=`, unsigned `^=`, `|=` and `*=`, and a
single update guarded by an `if`. A returning branch can introduce
locals, reassign them and contain more returning branches. Each branch
keeps its own bindings. A binding after a returning guard
runs only on fall-through. A terminal `while` loop can advance an
i64 cursor through a table column, with an optional early return.
An i32 link widens to i64 by sign extension. A terminal `loop` may load
an integer slot, test it for an early return, and advance the cursor.
Unsupported operations stop extraction. Wasm results can be boolean, `i64`, `u8`, `u16`, `u32`, `u64`, a number paired with a boolean
or `(const u8[:], bool)`. Two-field cursor returns, alone or with a
boolean, void field updates and byte writers are also covered in the
[supported instruction subset](docs/wasm.md).

## Check the source

The [source parser](trusted/syntax.py) tokenizes the original UTF-8 bytes
independently of the compiler, including nested comments, and checks
the spelling and location of each saved token. Starting at the captured
function name, it parses the signature and body with the
[Goose precedence rules](https://github.com/aardappel/goose/blob/052dc6ff8d749decc0346ee1bb73dc2772385115/docs/goose_spec.md#appendix-d-grammar-sketch-informative).
It compares statement order, branches, operand grouping, fields, indexing,
calls, casts, explicit binding types and literals with a source-level
view of the checked nodes.
It also checks which parameter or local a name denotes, the definitions
of module constants and the link names of bit reinterpretation intrinsics.

For example, inserting `!` into whitespace before a Boolean variable can
leave every recorded token at its original byte offset. The independent
parse finds an extra operation. The [replay tests](tests/check.py)
exercise this case and a variable use that points to the wrong parameter
of the same type, even after updating the file hashes. Changing the
hash accumulator from `u32` to `u64` leaves those offsets intact too.
The explicit annotation must agree with the checked local type.

The optional [predicate proof](docs/predicates.md) relates parsed
comparisons to the captured expression in Bend. The Python syntax
check still relies on the compiler for
function selection, type checking, overload resolution, implicit
conversions, layout and the meaning of language features outside this
grammar. It checks the captured declarations within their files. It
does not type-check the entire application.

## What is proved

The [trusted projection](trusted/capture.py) reads the compiler tables
independently of the [Goose generator](src/lower.goose). It writes
`Capture.bend` with syntax as data, preserving symbol references,
conversions and expression order. The two paths meet in `Verify.bend`.

1. **Translation.** For every input, the generated model equals evaluation
   of that tree under the exact arithmetic policy. This equality includes
   failures. It does not depend on the strength of the user's specification.
2. **Preservation.** Whenever the model answers `Some{b}` for a predicate
   or `S.Good{answer}` for any other signature, the interpreter under the
   wrapping policy returns the same answer. The underlying
   [inductive proof](src/Refine.bend) covers every expression and environment
   in this fragment. It handles eager lets and arguments, skipped operands,
   both arms of conditionals, indexing and pairs.
3. **Totality and agreement.** The `certified` theorem gives one successful
   answer for every admitted input and proves that both the model and the wrapping
   Goose interpreter return it. With `--wasm` the second equality concerns
   the compiled Wasm body. The separate execution proof relates that body
   to the Goose interpreter. The [auditor](trusted/kernel.py) reconstructs
   the full kernel statements for these obligations from the signature.

[Goose §6.2](https://github.com/aardappel/goose/blob/052dc6ff8d749decc0346ee1bb73dc2772385115/docs/goose_spec.md#62-integer-semantics)
defines unsigned subtraction modulo the word size. [Semantics.bend](src/Semantics.bend)
fixes the wrapping width at 64 bits for both u64 subtraction and Wasm
`i64.sub`. [Arithmetic.subtract](src/Arithmetic.bend) proves for any
width and in-range operands that adding the subtrahend back to the result
recovers the original pattern plus exactly one modulus if the operation
borrowed. `subtract_fits` proves that the result fits the same width.

The exact policy requires ordinary u64 differences to avoid underflow.
For example, the [slice guard](src/Slices.bend) must check the offset
before subtracting it from the length. An evaluated underflow fails
totality. A u64 difference used directly as the count of a u64 shift
uses wrapping arithmetic, since the shift takes only its low six bits.
This exception applies to the count expression itself. Subtractions
inside its operands still have their ordinary obligations. The u32
word model uses wrapping subtraction throughout.

The source proof trusts the remaining compiler frontend decisions, the
independent syntax check, the projection, the interpretation of Goose
operations and values, and Bend's elaboration and kernel. It
covers the selected function and its captured callees. Callers, optimization and generated machine
code remain outside this proof.

## Check the translation

Run `make test` with Node.js available. This verifies the examples,
checks receipt hashes and requires rejection of a changed comparison, a
missing subtraction guard, unsupported operations and an unrelated theorem.

The differential check runs the installed library on native C and direct
Wasm for 9,792 inputs per backend. The independent specification uses
signed offsets and sizes and an unbounded sum. The cases include empty
slices, exact fits and both i64 extremes. It also compares 6,800 of those
results directly to the Bend model through the JavaScript backend. That
subset uses nonnegative inputs below 2^48 so every unsigned magnitude fits
the host interface. The inductive proof covers all natural numbers.
For each of those same cases the suite checks the slice and name readers,
including the success flags, actual bytes and final cursor position.
For each multi-byte integer reader the suite compares the verified Wasm
body to `DataView` on 1,000 calls including truncation, all-ones input,
negative offsets and unaligned addresses. It also checks the entire memory.
