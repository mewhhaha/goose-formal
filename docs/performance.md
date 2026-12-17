# Verifying and resuming batches

Run `python3 tools/profile.py > profile.jsonl` on Linux. It uses the
`wa_load` and `node_extra_slot` compiler requests in one batch and the
offset overload of `read_name` in a separate standard library batch.
By default it uses the sibling goose-to-wasm checkout. Set `GOOSEW`,
`--selfhost` and `--binary` for another installation.

The script measures each stage in its own process. It checks the
exported BendTT input byte for byte against the proof that received a
verdict. It also compares every cold and resumed receipt byte for byte.
A failed command or missing cache hit stops the measurement.

## Add a batch to an existing compiler replay

When only the proof plan grows, compile just the new requests with
`--coverage` and [combine the two archives](../tools/combine_coverage.py).
This saves a second build of previously checked functions. Keep the
original proof and source files in place. For example, with `base` set
to the 239-function `module.json` and `previous_report` set to its full
manifest before the three static view requests were added, run

```sh
set -eu
src=$(realpath ../goose-to-wasm/selfhost)
./gooxedo batch "$src/main.goose" examples/static_views/plan.json \
  --coverage "$src" --wasm -O2 > build/views.log
added=$(tail -n1 build/views.log)
receipt=$(python3 tools/combine_coverage.py "$base" "$added")
python3 tools/manifest.py "$receipt" --replay full > build/combined.json
python3 tools/milestones.py build/combined.json --through M3 --previous "$previous_report"
```

The inputs must have disjoint roots, the same source, IR, Wasm, flags
and toolchain. The tool copies receipts into a fresh directory, rebuilds
the inventory and checks each member against a single set of compiler
statistics. It preserves member hashes. **Only the subsequent full replay
checks the proofs** and catches stale scripts or changes to shared code.
If an existing proof changes, rebuild the affected batch before combining.

On the first run, building 239 functions took 636 seconds with 12 workers.
Adding three functions took 48 seconds with three workers and assembling
the new inventory took 59 seconds. These timings exclude the full replay.
The host was also running other proofs, so these are observations from
one run with different workloads.

## Reusing work

Use [batch checkpoints](../README.md#resume-an-interrupted-batch) to keep
intermediate work. The digest on standard error names an immutable
index under `build/checkpoints/`. It records the path and SHA-256 of
each previously checked kernel input. The index is local and refers to
the original proof directories. The user must retain a trusted digest.
It is a record of what Bend produced on an earlier run.

Resume always repeats source processing, Wasm compilation, generation of
the obligations, receipt audits and kernel checking. A hit saves the
elaboration of the final `Verify.bend` file. The key covers the format,
Bend, its base library, BendTT and every Bend file in the proof directory.
These include generated source and Wasm terms, laws, proof scripts, contracts
and transitive local imports. Any edit to these files invalidates the key.
An unrecognized import disables reuse. Older pins also require the original
compilation and receipt to match. The next pin includes both resumed and
newly proved functions, even if a later function fails. Full replay ignores
the index.

In a paired test I added a comment outside the checked functions in
`selfhost/codegen.goose`. This changed the checked IR while leaving the
Wasm and all twelve sets of Bend files byte-identical. With six workers,
`gooxedo compiler --resume` went from 64 seconds with the old key to 52
seconds with the new key (19% less elapsed time). The old key matched
only the two arithmetic example proofs. The new key also matched all
twelve compiler proofs. Both runs produced the same compiler and program
results. These timings cover one local edit, including compilation and
runtime checks. A change to a quoted body still needs fresh elaboration.

For a narrower check, [select individual functions](../README.md#check-a-compiler-edit).
With two workers and a pin from the 278-body run, a batch for `wa_op`
and `wb_byte` took 20 seconds including a fresh optimized library build
and an inventory of all 2,803 declarations. Kernel-only replay also passed.
This measure excludes the self-build, program comparisons and the other
276 proofs. In a separate copy of the compiler, narrowing the wide
opcode range by one kept the `wb_byte` proof eligible for reuse and
caused the `wa_op` emission proof to fail.

## Measurements

These are single-run results on a Ryzen 7 7800X3D using Bend 2.0.41
and goose-to-wasm `2ac92981326333b71a1e6b3c911c69171c149cca` at
`-O2` with one worker. Host load varied. Cold means no prior checkpoint
was supplied. The compiler executable and operating system caches were
already warm. Times are wall seconds and memory is the largest process's
peak resident set in MiB, from Linux wait4. Peaks do not include the sum
of simultaneous processes. Rows overlap in work and should not be added.

| Workload | Stage | Wall s | CPU s | Max MiB | Artifact MB |
|---|---|---:|---:|---:|---:|
| `compiler` | extract | 9.080 | 9.901 | 2431.4 | 12.77 |
| `compiler` | cold | 31.298 | 34.164 | 2431.7 | 36.51 |
| `compiler` | resume | 25.615 | 25.785 | 2431.3 | 36.51 |
| `wa_load` | elaborate | 2.228 | 3.611 | 501.1 | 5.64 |
| `wa_load` | kernel | 20.382 | 18.878 | 89.6 | 5.64 |
| `wa_load` | runtime | 0.139 | 0.186 | 125.5 | 12.21 |
| `wa_load` | standalone | 16.685 | 15.901 | 89.7 | 20.03 |
| `wa_load` | full | 33.301 | 33.885 | 2431.3 | 20.03 |
| `node_extra_slot` | elaborate | 2.815 | 4.521 | 408.3 | 3.46 |
| `node_extra_slot` | kernel | 1.094 | 1.001 | 37.2 | 3.46 |
| `node_extra_slot` | runtime | 0.153 | 0.173 | 112.7 | 12.21 |
| `node_extra_slot` | standalone | 1.675 | 1.496 | 62.6 | 16.48 |
| `node_extra_slot` | full | 12.694 | 14.569 | 2415.6 | 16.48 |
| `read` | extract | 0.354 | 0.325 | 49.4 | 0.10 |
| `read` | cold | 3.372 | 4.401 | 392.6 | 3.05 |
| `read` | resume | 1.523 | 1.377 | 120.1 | 3.05 |
| `read_name` | elaborate | 1.629 | 2.800 | 345.0 | 2.50 |
| `read_name` | kernel | 1.003 | 0.851 | 28.0 | 2.50 |
| `read_name` | runtime | 0.879 | 0.813 | 66.1 | 0.07 |
| `read_name` | standalone | 1.287 | 1.125 | 42.7 | 3.05 |
| `read_name` | full | 4.028 | 4.821 | 363.9 | 3.05 |

Resuming saved 5.68 seconds (18%) for the two compiler proofs and
1.85 seconds (55%) for the reader. Both runs produced byte-identical
receipts. The checkpoint saves less of the compiler workload because
extraction and kernel checking still run on every invocation.

For extraction, output size counts the generated models, checked rows
and one shared Wasm binary. Batch output counts every file in each
independent proof directory. For elaboration the artifact is the
exported proof. Checking reads that proof, runtime tests read the
module, and replay reads the proof directory. The JSON includes CPU
seconds and byte counts. For a batch its input size field describes
only the entry file, which can import many other sources.

## Where the time goes

* Full replay previously ran the kernel on both the saved and regenerated
  proofs. It now independently hashes the saved proof, checks the fresh
  one, and requires identical receipt and artifact digests. A separate
  controlled comparison of the same `wa_load` receipt went from 41.50 to
  26.00 seconds. The 15.50 seconds saved closely matches the earlier
  15.02-second standalone kernel measurement. Standalone replay still
  invokes BendTT on the archived book.
* The [field summaries](../src/FieldCalls.bend) already let the
  [memory argument proof](../examples/emission/memarg/BACKEND.bend)
  compose a checked LEB128 writer with other fields. The
  [short encoding lemma](../src/ImmediateMachine.bend) relates the small
  immediate case to the general result. Both reduce proof authoring and
  avoid expanding the whole writer at each call site. The profile shows
  that kernel reduction remains expensive even with those lemmas.
  Reusing a verdict for a helper solely by its name or source text
  would miss specializations and imported definitions.
* A longer-term improvement would check shared declarations once in a
  kernel supporting separately checked modules. It would need to bind
  types, bodies, specialization choices and the full dependency closure,
  and to export self-contained proofs for independent replay. That
  requires kernel work and has no measured speedup here. The present
  implementation shares the checked IR and Wasm compilation in each
  batch and retains independent checks per function.
* For disk usage, [compressing the checkpoint](../README.md#store-a-checkpoint)
  reduced a 198-function archive from 3.53 GB to 91.5 MB. Sharing one
  immutable module during verification could save about 2.42 GB before
  compression. It would require a new archive layout and a way to export
  independent members without sharing mutable files.
