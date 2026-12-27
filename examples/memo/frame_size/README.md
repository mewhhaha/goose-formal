# Frame size query

`cc_frame_size(p, type_id)` adds up the bytes that a value of a type takes
in a frame. It calls itself and `cc_root_component_size`, which calls it
back. The [laws](LAWS.bend) compare its answer **and the returned program**
with [the rule](../../../src/FrameRule.bend) for every table, key and cache
state.

| Type | Answer |
| --- | --- |
| Negative or out-of-range key | 0, tables unchanged |
| Matching tag and bit 21 set | the cached frame, tables unchanged |
| Image | 24 |
| Self-relative run | 32 |
| Root struct | the frames of its fields, with 10 for an encoded integer |
| Struct with a relative tail | 8 more than the frame of the tail |
| Other declared struct | its size, with each field's size replaced by its frame |
| Tuple | the frames of its fields, with 8 for a reference or a sized integer |
| Declared enum | the tag size and the largest payload, and 8 more if it has a region width |
| Anything else | its size |

Padding fields of structs do not count. A miss stores its answer as an i64
beside the memo word and sets bit 21, and the queries it makes store theirs.
The [readback proof](../../../src/FrameReadback.bend) shows that the final
write preserves every other row of the table returned by the children.

The [entry condition](conditions.json) is described under
[ranked frames](../../../docs/contracts.md#ranked-frames). The `succeeds`
law uses it to exclude failures and to bound the answer. The `retry` law
uses it on the first call only. Querying the same key on the returned
program gives the same answer and leaves the program unchanged.

A stale hit also repeats. For example, a cached 5 for an image yields 5
both times even though the image rule would give 24.

## Fresh computation after publication

The [cold table](../../../src/FrameCold.bend) keeps all 24 ordinary
fields of each `Type`. It omits the four C memo fields, so their tag,
flags, frame and width all read as zero. The [blank entry proof](../../../src/FrameCold.bend) rules out
a frame hit at **every** key. The `cold_start` law forces the miss path
at every in-range, representable key. This matters when an aggregate reads a
child with a stale frame or a cached image test.

The `preserves` law starts from any admitted table. It follows the
history of the whole call, including child calls, and shows that the
row count and every field outside columns 24 through 27 stay the same.
Consequently, clearing all the C memos gives identical input tables
before and after the call.

The `fresh_published` law covers all kinds of type. Start at an in-range
key that fits the signed i32 conversion, and require the entry condition
on the cold table. The first call [publishes](../../../src/FramePosted.bend)
its exact answer with a matching tag and bit 21 set. A warm call on the
returned program and a fresh call after clearing that program's memos
both return the same answer **and the same program** as the first call.
The proof uses preservation and the fact that clearing twice has the
same effect as clearing once. It needs no assumption about the size
stored by the first call.

The [runtime cases](../../../tests/frame_size.mjs) perform all three
calls against the optimized Wasm. They reset only the memo bytes in
the actual output before the third call and compare the entire memory
after each call. The cases include shared children, padding, a negative
frame and an answer above the exact integer range of a JavaScript number.

## Partially populated caches

The [frame invariant](../../../src/FrameInvariant.bend) compares each
live frame with the layout rule on the cold table, before the final
store. It checks the full frame value and that the destination exists
in the result of the child calls. A failed computation cannot certify
an entry. The rule reads no cached answer from the supplied program.
A wrong tag or an unset frame bit has no obligation.

* `cold_start` establishes the invariant for an empty cache.
* `fresh_published` supplies the check for the frame it computes.
  `valid_update` proves that installing any checked frame preserves
  the invariant and the cold table. The next hit returns that frame
  with no changes to the receiver. These writes can occur in any order.
* `valid_exact` excludes a stale frame at a live key. The
  [`stale_frame` proof](PROOF.bend) shows that writing a different
  value produces a hit and fails the check. The original certificate
  still holds. An open array with a stored 5 returns 5 even though
  its checked frame is 24.
* `fresh_valid` covers a hit at any in-range, representable key of
  a valid cache. The hit returns the original program. Clearing all
  C memos and querying that key gives the same frame and may update
  the program.

These laws concern frame hits. They do not assume that a warm miss
can trust an unrelated cached width, size class or image flag, or that
the child entries it creates have each been checked independently.

## Fresh computation for open arrays

An array is open when it has variable length or when its mode is limited
and its count is negative. The [cold proof](../../../src/FrameFresh.bend)
clears column 25 of the requested row. This forces the image test and the
frame computation to run again. Neither visits the element. Given an
in-range key that fits the signed i32 cast, `cold_array` proves that this
call returns 24 and publishes both entries. No premise about the old
cache is needed.

For a matching frame hit, `fresh_array` uses the row invariant that the
stored frame is 24. The hit and the cold call then return the same
size, with their respective tables. Clearing just bit 21 would leave a
stale false image answer in force. [The runtime cases](../../../tests/frame_size.mjs)
exercise this distinction for both array modes.

`cc_root_component_size` is proved here as a part of `cc_frame_size`. It also
has [a proof of its own](../root_component_size).

## Applying the Wasm theorem

The [backend proof](BACKEND.bend) applies `Target.execution` to the actual
linked Wasm bodies. For every successful model result, the translation
proof supplies the same result in the exact source evaluator. The
refinement lemma `Refine.returned` carries it to the wrapping evaluation
used by the Wasm theorem.

The backend's `fresh_valid` compares the original hit with a cold
computation on the same layout. Its `fresh_published` proves three
executions return the same frame and program. The second execution
starts with the output of the first, and the third starts with the
cold copy of that output. All three use the same record and table
addresses.

## Reproduce

Set `SELFHOST` to the pinned selfhost directory and run from the root

```sh
./gooxedo batch "$SELFHOST/main.goose" examples/compiler.json \
  --only cc_frame_size --wasm -O2 --coverage "$SELFHOST"
```

Then give the printed module.json to

```sh
python3 tests/frame_size.py "$receipt"
```

The [test](../../../tests/frame_size.py) rejects changed checked
IR, source text, entry conditions, links and Wasm bodies. It also runs the
original bodies of both functions on a small type graph, comparing the whole
memory after each call.
