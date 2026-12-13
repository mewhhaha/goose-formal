# Gooxedo

Gooxedo verifies Goose predicates with Bend. A Goose program reads checked
IR from `goosew --check --dump-ir` and generates a Bend model of the selected
function. A separate law states the intended behavior. Bend checks the proof
against the generated code and rechecks it with BendTT.

## Prove a standard library function

Use [goosew v2026.6-2](https://github.com/mewhhaha/goose-to-wasm),
[Bend 2.0.41](https://github.com/bendlang/bend), Make and Clang on Linux.
With a sibling goose-to-wasm checkout built, run `make range`. For another
installation, run `make range GOOSEW=/path/to/bin/goosew`. Set `BINARY` to
the path of the library file if it is outside the adjacent stdlib directory.

The [law](examples/range/LAWS.bend) for
[binary.range_ok](https://github.com/mewhhaha/goose-to-wasm/blob/main/stdlib/binary.goose)
says the guard accepts exactly when the mathematical sum of the unsigned
offset and size fits in the slice. It also proves no evaluated subtraction
underflows. Negative i64 arguments become unsigned values larger than any
valid slice length. Inspect the generated `build/range/Model.bend`.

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
