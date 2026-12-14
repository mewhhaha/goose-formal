# Linear probing in node_extra_slot

The [source law](LAWS.bend) proves that the actual lookup returns the first
vacant slot or matching node. It includes a witness for every skipped
position. The [Wasm proof](BACKEND.bend) connects this result to both
the direct call at `-O0` and the inlined hash at `-O2`.

The [entry condition](requires.json) checks for a power-of-two capacity
below the i64 sign bit, a vacant slot, and nonnegative signed i32 entries
that are either zero or one-based references into the node table.

- [Ring](../../../src/Ring.bend) proves a forward scan reaches a chosen
  vacancy in fewer advances than the capacity, including across wraparound.
- [ProbeTable](../../../src/ProbeTable.bend) extracts the size, vacancy
  and reference bounds from the condition. [ProbeStep](../../../src/ProbeStep.bend)
  proves the signed increment and mask implement the circular step.
- [Probing](../../../src/Probing.bend) proves the abstract search finds
  the first empty or matching slot from the hashed starting position.
- [ProbeSource](../../../src/ProbeSource.bend) relates the generated model
  to the captured Goose interpreter. [ProbeExact](../../../src/ProbeExact.bend)
  proves the loaded entry and signed index calculation give the specified
  stop test.
- [ProbeResult](../../../src/ProbeResult.bend) connects the hash, mask,
  guard and step to the generated loop. If the first match follows
  `d` misses, any budget of at least `d + 1` visits returns that slot.
  Shorter budgets fault. Since `d` is strictly below capacity, one pass
  suffices.

From the repository root with the sibling compiler checkout, run

```sh
src=../goose-to-wasm/selfhost
proof=examples/tables/probe
./gooxedo verify "$src/main.goose" node_extra_slot "$proof" --wasm -O2 \
  --module "$src/model.goose" --contracts "$proof/requires.json"
```

Change `-O2` to `-O0` for the direct call. Use `./gooxedo replay` with the printed receipt path to reconstruct the
inputs and check the proof again. This contract does not establish that
a producer stored every key along its correct probe path. That stronger
property requires an invariant on insertion and resizing.
