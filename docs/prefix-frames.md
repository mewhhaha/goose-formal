# Scratch space for the prefix mapping writer

Run this opt-in [frame check](../tests/prefix_frames.py) from Formal with the
[pinned tools](../GUIDE.md) and a verified, default `-O2` selfhost coverage
archive. Use the original `module.json`, its member directories, `Checked.json`,
`Stats.json` and `Module.wasm` together. Set `GOOSE` to the goose-to-wasm
checkout at `2ac92981326333b71a1e6b3c911c69171c149cca` and `ARCHIVE` to
the archive directory. Supply the independently recorded digest of the
manifest when available.

```sh
python3 tests/prefix_frames.py "$ARCHIVE/module.json" --checkout "$GOOSE" \
  --expect-manifest "$MANIFEST_SHA256"
```

The check rebuilds the coverage inventory offline and verifies the input
hashes against the checkout. Original build paths are labels. It runs Node
on the same Wasm bytes and BendTT on the [selected transitions](../tests/PrefixFrames.bend)
in a temporary directory. It never recompiles the compiler or writes a
receipt.

| Selected operation | Fits | Fails |
| --- | ---: | ---: |
| First direct `wb_u(out, 1)` with 160 bytes live | 168 | 167 |
| First `wa_load` edge with narrow offset 12 supplied | 184 | 183 |
| Separate synthetic `wa_load(out, 128)` control reaching nested `wb_u` | 192 | 191 |

The static reservation includes both arms of `wa_load`. BendTT checks
160 + 24 + 8 bytes and the independent reservation audit rejects 191.
The actual fixed writer supplies offsets at most 24, so it skips the nested
call. [Node](../tests/prefix_frames.mjs) observes successful returns at 191
and 184 in both widths and checks the specific abort and live top at 183.

The proofs check the first direct call, the helper with supplied arguments
and the outer epilogue applied separately to the first post-call state.
Whole-writer replay remains open. The ordinary runner still selects 160.
Segment merge discards scratch contents, so preservation of arbitrary live
scratch remains open. The resolver requires an empty forwarding list.
Node checks global 11 on entry and successful return. These tests give no
guarantee for nonempty aliases.
