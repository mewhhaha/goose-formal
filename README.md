# Gooxedo

Gooxedo uses Bend to prove properties of Goose functions. The first example
models [binary.range_ok](https://github.com/mewhhaha/goose-to-wasm/blob/main/stdlib/binary.goose).
It proves the guard accepts exactly when the mathematical sum of the unsigned
offset and size fits in the slice. It also proves no evaluated subtraction
underflows. Negative i64 arguments become unsigned values larger than any
valid slice length.

Run the standalone reference model with Bend 2.0.41.

```sh
mkdir -p build/range
cp src/Semantics.bend examples/range/*.bend build/range/
bend build/range/PROOF.bend --verdict
```

This first proof checks a handwritten model. It assumes the correspondence
between Goose values and their unsigned views. It does not check the compiler
or the generated machine code.
