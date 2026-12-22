# Holder bit lookup

This isolated #14 proof covers `checker_lifetimes.goose` line 2460,
`life_is_holder_cell` (root 243098, Wasm function 1155). The caller must
supply a nonnegative signed i64 cell. The word need not exist. On a valid
table, `lookup` tests bit `cell % 64` in word `cell / 64`. The separate
`outside` law proves a successful false result past the last word,
including an empty table. The proof retains the signed length comparison
even for abstract lists larger than any Wasm32 array.

The only projected field is `Lifetimes.holder_bits` (ordinal 87, byte
1808 in the aligned 5048-byte frame). It has a 24-byte inline header,
zero tag and live read-only u64 rows. Normal Wasm memory bounds and the
empty forwarding chain apply. There is no summary table or Goose callee.
The optimized code uses seven calls to the two-argument resolver at 3069.

## Focused reproduction

Use the pinned sibling checkout and tools from the [guide](../../../GUIDE.md).
Run from the Gooxedo root with Bend 2.0.41, its BendTT kernel and Node on PATH.

```sh
export GOOSEW="$(realpath ../goose-to-wasm)/build/bin/goosew"
python3 tests/holder_cell.py
```

The opt-in test generates a fresh isolated receipt for each profile and
fully replays each through Gooxedo, including recompilation, source and
IR checks, Wasm encoding and linkage, reference fingerprints and BendTT.
Only a successful full replay earns isolated credit. The two profiles
cover a single declaration. This does not add a compiler plan entry,
change the coverage count, or verify callers.

Each profile also checks 152 read-only outcomes including cells 62, 63,
64, 65, 128 and the largest nonnegative i64. Changing the word shift
from 6 to 5 or the mask from 63 to 31 must fail at the checked literal,
source, quoted tree and instruction encoding checks. In separate Wasm
copies each edit changes a hit and a miss. These are regression controls.

## Local review evidence

Goosew commit `2ac92981326333b71a1e6b3c911c69171c149cca`.
Both builds use `--library -O2`. The second also uses
`--wasm-max-pages 32768 --wasm-region-profile examples/selfhost.regions`.
The following are SHA-256 digests. The checked IR and receipts include
checkout paths, so their digests describe this run only.

| Artifact | SHA-256 |
| --- | --- |
| Ordinary Wasm | `a988dda4a74e39ffaa13650d9797d09d93a3e5e07f955a4fba3d4cee7f698e74` |
| 32768-page Wasm | `573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7` |
| Shared checked IR | `6f3da883fc064c36cc9c726b1535a68bc3f6d1814e3ce00444f90f5d7e01b9ee` |
| Body including locals (185 bytes) | `dc55f6f4fc88a82dd9abd6e00d25ca34b7b2a47a9d86c028d799063143336993` |
| Instructions (180 bytes) | `6fda310258a3d6a7f27306fe4ec4f3318cf95636f2402c7adfb6f3fd88f35212` |
| Resolver instructions | `559adee83d43705d672b8dfd71a99cbb10b75bd4a0df5aa5ebefe36464573e6e` |
| Both BendTT books | `a95fdbe6be9c44400b22bbb4718fa7f2462a3a7ce5e83b11ca48c19081408f3c` |
| Ordinary receipt | `ecc544c225fb67810c11b4fb27a68f963cb83f11c700a8f0cad72aa658860aa4` |
| 32768-page receipt | `34dd8f42465f71b23b6f6cae91aad8b54675760d51c5fff47b3fd6ce43f7572e` |
