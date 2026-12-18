# First and last matches in a compiler table

Run the searches on an optimized compiler build from the repository root.

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json --wasm -O2 --check-group \
  --only cc_channels_address --only cc_channels_place --only cc_run_capability \
  --only check_need_active --only opt_sym_has_guard --only opt_mapped_symbol \
  --only cg_named_prefix --only cg_receiving
```

The last line gives a module receipt. Run `./gooxedo replay path/to/module.json --require-current --check-group` to recheck it.

Each `LAWS.bend` defines the columns, filter, result and fallback. The `search` law compares the extracted function with the first eligible match in traversal order. The order matters if a key occurs more than once.

| Functions | Examined rows | Entry conditions |
| --- | --- | --- |
| `cc_channels_address`, `cc_channels_place`, `cc_run_capability` | All channels, from the front | Length fits a nonnegative signed i64 |
| `check_need_active`, `opt_sym_has_guard` | Only the active prefix | Count is nonnegative and at most the table length |
| `opt_mapped_symbol` | From `map_start` up to but excluding `maps_len` | Same count rule, plus a nonnegative start. A start at or beyond the limit returns the input symbol. |
| `cg_named_prefix`, `cg_receiving` | From the end, decrementing before each read | No entry condition. A length whose sign bit is set fails the positive test. |

The independent capture and the Wasm interpreter both check each read. For copied items, the proof tracks the initialized fields in a 24- or 40-byte temporary and the saved frame pointer. The execution equality also covers faults. The entry conditions above specify when the verifier guarantees a result. The ordinary Wasm memory and calling-convention assumptions still apply.
