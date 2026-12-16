# What a Gooxedo proof depends on

A receipt names a declaration, its inputs, laws, assumptions and exclusions.
Read those fields before accepting it. In particular, check the domain of
the laws. A proof of success under a precondition gives no guarantee for
calls outside that domain.

## Detached review of one function

A reviewer with the original project and a trusted Gooxedo checkout can
export a certificate. Use a new output file. For an older build, pass
`--gooxedo /path/to/that/checkout/gooxedo` to `issue`.

```sh
python3 tools/certificate.py issue "$proof/receipt.json" contract.json
```

This first runs full replay with `--require-current`. It recompiles the
original inputs, compares the receipt and audits the interpreter profiles.
Review the certificate's named statements, the source and domain, the
interpreter profile hashes and the exact binary identity. Record the
printed SHA-256 separately, for example in a reviewed release manifest.
The pin identifies exactly what the reviewer approved. A digest supplied
alongside an unreviewed download cannot establish this.

Copy the proof directory, certificate and the [standalone checker](../tools/certificate.py)
to another machine with Python and the same trusted BendTT executable.
Set `pin` to the independently retained digest and `kernel` to that local
executable. No source tree, Gooxedo package, compiler or Bend frontend
is needed for this step.

```sh
python3 -I certificate.py check evidence/receipt.json contract.json \
  --expect "$pin" --kernel "$kernel"
```

The checker pins the receipt and every recorded artifact. It reads unique
declarations from the actual BendTT input, compares the law names and
theorem types, and hashes complete declarations for the model, captured
tree, input mapping, conditions and interpreters. For Wasm it reconstructs
the closed list of bytes for each encoding theorem from the specified
module span, including linked bodies. It checks the kernel binary digest
and runs it on a private copy of exactly the inspected proof. It requires
the complete verdict. Missing fields or unsupported declaration layouts
cause rejection.

This is a deterministic check of approved evidence. It does not derive a
new source interpretation from scratch. Trust in that interpretation
still rests with the reviewer and issuer. A different proof of the same
law, another kernel build or a changed path in the receipt needs fresh
review. For a module use Gooxedo's module replay to audit coverage and
relationships between members. One certificate covers only one member.

## Trust inventory

| Claim | What establishes it | Remaining assumption |
|---|---|---|
| Identity of the inputs | The driver records source digests, selector, signature, optimization, tool versions and binary hashes. Full replay repeats the original request. | The reviewer chose the intended source, compiler build, overload, dependencies and flags. Recorded paths may be local. |
| Source corresponds to checked rows | `goosew --check --dump-ir` supplies typed tables. [syntax.py](../trusted/syntax.py) re-parses the captured declarations. [capture.py](../trusted/capture.py) projects and replays checked rows independently of [lower.goose](../src/lower.goose). | Correctness of this parser and projection, compiler type checking, symbol resolution, layout and implicit conversions. The check covers the selected grammar and declarations. |
| Meaning of a named law | [kernel.py](../trusted/kernel.py) checks statements in the exported book. [contracts.py](../trusted/contracts.py) interprets the JSON expressions. BendTT checks the proof terms. | Review the elaborated types and definitions against the intended law. A custom Bend predicate can be weaker than its name suggests. |
| Totality, calls and effects | Safety goals require a successful result, an entry witness when needed and agreement under callee checks. Effects need a law about the result or store. | [Goose](../src/Goose.bend), [Semantics](../src/Semantics.bend), the contract transformation, any store model and their input representation describe the intended behavior. Entry conditions still bind callers. |
| Interpreter identity | [reference.py](../trusted/reference.py) fingerprints the transitive kernel definitions and archived library files against reviewed profiles. | The reference versions were reviewed correctly. Identity alone cannot establish semantic correctness. |
| Wasm agreement | The encoding theorem fixes instruction bytes. Execution and agreement theorems use [Wasm](../src/Wasm.bend) and [Encode](../src/Encode.bend). | Selection of the code span, ABI and memory layout, interpreter fidelity, valid memory, import and runtime assumptions in the receipt. No native execution or general compiler theorem follows. |
| Archive coverage | [modulecheck.py](../trusted/modulecheck.py) reconstructs the inventory and member identities. | The chosen scope and compiler enumeration are complete for the intended project. Unchecked callers and platform providers need separate evidence. |
| Acceptance of evidence | [record.py](../trusted/record.py) records BendTT input. Replay or detached checking runs BendTT. | Soundness of BendTT, its Lean build and runtime, Python, the checker in use, SHA-256, local tools and host. Treat full replay as a build with trusted inputs. |

### Saved indices and table updates

The [M1 rule](implementation-plan.md#m1--first-delivery) covers a push
that returns a saved index. The interpreter checks
scalar initializers before appending. It represents an i32 default of
`-1` symbolically until insertion. [RowPush.materialized](../src/RowPush.bend)
proves that this produces the same table as appending the decoded row.
The source result pairs the index with the new logical table. Source
totality assumes storage is available.

A [caller](implementation-plan.md#m1-callers) can forward the result or
bind the index and replace the table in the same exclusive record.
The projection checks the reborrow and field identity. A call in a
scalar expression cannot silently discard the new table. An indexed
i32 or i64 write checks the row bound and column declaration. When the
right-hand side appends another row, the destination index must be a
stable name. The second call sees the latest table, and the write uses
its returned table. [The prefix proof](../tests/row_push.bend) covers
an arbitrary earlier prefix and a second appended row.

The optimized Wasm proof uses the exclusive, non-segmented array
profile. The receipt records the required bytes in `reserved_row_bytes`.
The arena cursor must point to the first free row and the length must be
able to increase without overflowing u32. The row, header and cursor
writes must be disjoint from other live fields, existing rows and the
private scratch area. The forwarding list must be empty.

The interpreter checks a packed record's scratch writes in column order
and requires an exact-width copy to the arena cursor. A scalar row uses a
direct i64 store. The compiler can also initialize small records directly
at the cursor with several stores. That initialization path is unsupported. The interpreter accepts a result only after the length
increases by one, the cursor advances by one stride and the scratch frame
is restored. Under insufficient capacity the interpreter reports a fault.
The runtime tests separately check the abort message. For a frameless
wrapper, the scratch calculation also inspects the first direct call
on a straight-line path inside the leading block. The machine checks
all frame operations against the same budget.

After a complete append the [Wasm interpreter](../src/Wasm.bend)
distinguishes the saved length from the new length loaded from the
table header. The saved length is a valid index because the new length
is exactly one larger. The decoder allows only one table marked for
append. The interpreter accepts a write address formed from its reloaded
base, the saved index scaled by the declared stride and an exact column
offset. The offset may be added explicitly or encoded in the memory
instruction. The i32 or i64 store must cover the whole column. A later store
sees all earlier writes to the new row. The [result proofs](../src/NodeWrites.bend)
check the returned index, unchanged prefix and complete final row.

The [six wrappers](implementation-plan.md#m1-callers) check the arithmetic
precondition at the call to `new_node`. Storage assumptions remain the
responsibility of the caller. Writes to earlier rows, relocation and
multiple committed rows remain outside this Wasm profile.

## Versions and provenance

The checkpoint used goose-to-wasm `2ac92981326333b71a1e6b3c911c69171c149cca`,
Bend 2.0.41 and its Lean 4.34.0 BendTT build. The tested kernel SHA-256 was
`da51d56caf013a84caa49188b1f73027a176e1c5939b3176761c040fbf98e0fe`.
Use the recorded hash for the particular build. Candidate proof scripts
and checkpoints may save work but never substitute for kernel acceptance.

* Format 3 supports kernel-only legacy replay without the current totality check.
* Formats 4 and 5 include signature and totality checks. Format 5 adds contract checks.
* Format 6 adds checked rows. Format 7 adds archived source comparison and automatic return claims.
* Format 8 adds interpreter fingerprints. Detached certificates version 1 require format 8.

The [reference inventory](../trusted/reference.json) retains earlier
reviewed profiles. As of the single-row write proofs it has 32 source, 45 Wasm,
18 contract and 41 store profiles. Review changes using
`python3 -m trusted.reference` before adding an entry. Preserve earlier
entries for historical replay. To select a specific historical semantics,
check the actual profile hashes as well as the format number.

Full replay followed by detached checking passed on the 188-function
checkpoint's `lex_hex` (checkout `875208b`, source profile `af78cfd8…`)
and the later calendar `weekday` (source profile `4e9de894…`). Both are
format 8. The [contract tests](../tests/check.py) remove the original
project from its recorded location and check rejection after edits to
source, preconditions, input mappings, interpreter definitions and laws,
including changes accompanied by replacement receipt and certificate hashes.
