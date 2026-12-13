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

## From bytes to behavior

The output directory includes `Module.wasm`, the complete library from
`goosew`. The `wasm` field of the receipt gives the function index, public
names (if any), signature, local groups and the file offsets of the
instruction bytes. The end offset is exclusive. A private function such as
`range_ok` has no public name in the Wasm export table.

[Target generation](../trusted/wasm.py) reads the module and writes
`Target.bend`. The generated file contains three independent obligations.

1. `encoding` proves that the [Bend encoder](../src/Encode.bend) applied to
   the quoted code produces exactly the original instruction bytes,
   including the terminating `end`. During verification and replay,
   [the receipt auditor](../trusted/kernel.py) reconstructs the literal
   byte list in the kernel statement directly from `Module.wasm`.
2. `execution` proves that the [Wasm interpreter](../src/Wasm.bend)
   running this code equals the [Goose interpreter](../src/Goose.bend)
   running the independently captured function with wrapping arithmetic.
   The proof quantifies over input values, slice addresses and modulus.
   At the Wasm ABI the modulus for i64 subtraction is 2^64.
3. `compiled` uses that equality and the [arithmetic refinement](../src/Refine.bend).
   If the model returns `Some{b}`, the Wasm observation must return that
   same `Some{b}`. For example, the signed range law supplies this premise
   for every pair of signed arguments and every valid length.

The Wasm interpreter tracks locals, the operand stack, branches and the
incoming stack pointer. It only returns a boolean if the final stack holds
one boolean and global 1 has been restored to its incoming value. A fork
retains two alternatives through the rest of the block. The test selects
one at observation, so only faults on that path count. The interpreter
has no loops, calls into the host or memory writes.

## Assumptions and limits

- A valid instance is already available. Node.js checks module validity with
  `WebAssembly.validate`. Parsing the sections and associating the selected
  function with its body stay trusted. Gooxedo uses the compiler's reached
  function IDs in the [order used by cg_collect](https://github.com/mewhhaha/goose-to-wasm/blob/v2026.6-2/selfhost/codegen.goose).
  For exports it cross-checks the default public name and index.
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
against an independent signed specification.
