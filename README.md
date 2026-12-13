# Gooxedo

Gooxedo verifies Goose predicates with Bend. A Goose program reads checked
IR from `goosew --check --dump-ir` and generates a Bend model of the selected
function. A separate law states the intended behavior. Bend checks the proof
against the generated code and rechecks it with BendTT.

## Prove a standard library function

Use [goosew v2026.6-2](https://github.com/mewhhaha/goose-to-wasm),
[Bend 2.0.41](https://github.com/bendlang/bend), Python 3.10+, Make and Clang on Linux.
With a sibling goose-to-wasm checkout built, run `make range`. For another
installation, run `make range GOOSEW=/path/to/bin/goosew`. Set `BINARY` to
the path of the library file if it is outside the adjacent stdlib directory.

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

## Verify a function

```sh
./gooxedo model examples/select/select.goose select
./gooxedo verify examples/select/select.goose select examples/select
```

The first command prints the generated Bend definition. The second takes a
directory containing [LAWS.bend](examples/select/LAWS.bend) and
[PROOF.bend](examples/select/PROOF.bend). To add a proof, import
`./Model.bend as Model` in your laws, declare each `law name:` using
`Model.run` directly, and fill the laws in your proof file. Parameters
follow the Goose declaration order. The CLI builds the extractor on demand.
Set `GOOSEW` to override the sibling compiler or the one on your PATH.

Each run of `verify` gets a new directory in `build/`. On success the last
line names a JSON receipt. It records input hashes, compiler flags, tool
versions, the BendTT statements and the assumptions. Beside it are the four
Bend modules and a separate export of the kernel input, `Proof.bendtt`.
Recheck the modules with `bend path/to/PROOF.bend --verdict`.

Inspect both the law and the generated `Model.bend`. The CLI checks that the
kernel statement mentions the generated predicate, but a tautology can
satisfy that condition. Use trusted local proof files and a stable checkout.
The receipt is an audit record, not a signed attestation.

## Scope

The input must be a unique top-level function returning a single bool.
Parameters represent booleans, u64 magnitudes, i64 bit patterns interpreted
as unsigned values, or byte slice lengths. Supported operations include
immutable lets, unsigned comparisons and subtraction, conversion with
`as! u64`, slice length, boolean logic and conditional expressions.
Unsupported operations stop extraction.

[Semantics.bend](src/Semantics.bend) uses `None` for arithmetic outside
the model. A law requiring `Some` excludes this case. Short-circuiting can
skip an invalid operand. Eager lets always propagate failure.

This proof trusts the compiler frontend, extraction, modeling of Goose
values and operations, and Bend's translation to BendTT. It covers the
selected predicate, not callers, the compiler or generated machine code.

## Check the translation

Run `make test` with Node.js available. This verifies both examples,
checks receipt hashes and requires rejection of a changed comparison, a
missing subtraction guard, unsupported operations and an unrelated theorem.

The differential check runs the installed library on native C and direct
Wasm for 9,792 inputs per backend. The independent specification uses
signed offsets and sizes and an unbounded sum. The cases include empty
slices, exact fits and both i64 extremes. It also compares 6,800 of those
results directly to the Bend model through the JavaScript backend. That
subset uses nonnegative inputs below 2^48 so every unsigned magnitude fits
the host interface. The inductive proof covers all natural numbers.
