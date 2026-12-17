# Bootstrap and platform boundary

## Wasm self-build

```sh
./gooxedo compiler ../goose-to-wasm --all-planned --self-compile
```

The local `goosew` builds an optimized Wasm32 library from the selfhost
tree. Gooxedo checks the selected bodies, links the captured calls and
checks the startup path in that library. The checkout's Node host then
runs the same library to check and compile the same sources. Gooxedo
compares the checked IR bytes, the ordered `function_names` entries
including source paths, and the complete Wasm bytes. The two invocations
share the native standard-library directory. Timings are excluded.
The `self_compile` field of `compiler-check.json` records this comparison.
The smaller 12-function proof plan also supports this check at `-O0` and
`-O2` by omitting `--all-planned`.

The compiler reserves space for 949 array regions on the pinned checkout.
Even an equal split of 65,535 pages exhausted a region during self-compilation.
The [self-build profile](../examples/selfhost.regions) supplies weights to
`--wasm-region-profile` under a 32,768-page (2 GiB) maximum. The values come
from peak region usage during compilation and IR output on a memory64
instrumented build. They use the larger observation per region, rounded
up to whole MiB for regions using at least 256 KiB. Region 463 reached
the measurement limit during the IR dump, so it has a 300 MiB weight
for the 263 MiB output. The weights influence allocation and carry no
proof of sufficient capacity. A change to the compiler's region order
may require a new measurement.

The self-build demonstrates that this particular compiler reproduces
itself. The body proofs apply only to the named functions, their entry
conditions and the [assumed storage model](trust.md).

On the pinned checkout below, both optimization levels reproduced the
checked IR, all 3,161 ordered function bindings and the complete library.
The SHA-256 digests of the self-built Wasm modules were
`33b0ba935feef8dc806ef0f9a9b600d9bc29b78864ee463739740786c0e6cb58`
at `-O0` and
`573cf093da0db2a57d485d87bf902c9bfafa98899faf4bb4de9a4e4386f767f7`
at `-O2`. The unprofiled comparison below uses different build options.

## Reproduce the comparison

Use a trusted checkout of goose-to-wasm at
`2ac92981326333b71a1e6b3c911c69171c149cca` and the compiler coverage
archive produced by [make compiler](../README.md#measure-coverage-across-modules).
Set `receipt` to its `module.json` path. The checker executes the two local
compilers and builds a Linux probe using Clang, GNU C11, pthreads and
a linker with `--gc-sections`. Use `--cc` to select the probe compiler.
Keep the original source paths available.

```sh
stage=$(mktemp -d)
python3 ../goose-to-wasm/selfhost/bootstrap.py --verify --jobs 4 --output-dir "$stage"
python3 tools/bootstrap.py "$stage" "$receipt" > bootstrap.json
```

The [comparison](../tools/bootstrap.py) checks the frozen C digest, input
stability, bootstrap report, actual C bytes for two generations and local
compiler digest. It asks both the compiled seed and rebuilt compiler to
emit C again, then compares their optimized Wasm library outputs byte for
byte with the coverage archive. Node validates the library and enumerates
its imports. The report lists each `gp_` declaration by file and line.
Replay the coverage archive separately to check its proofs.

On x86_64 Linux with Clang 23.1.5, four translation units, no profile
and Goose optimization level 2, the comparison passed. The two
compiler executables had different hashes. Both emitted the following
identical artifacts.

| Artifact | SHA-256 |
|---|---|
| Trusted input, decompressed seed C | `3b355f158f27ec39bc903dbbeb362570d4fe795a68d451a73f079834d45057a3` |
| C from the seed and from the next compiler | `f999455c477e4ce44d83b7867acd4c71a42d62be3631599b3d11231c3d05deff` |
| Wasm32 library from both compilers and the coverage receipt | `a988dda4a74e39ffaa13650d9797d09d93a3e5e07f955a4fba3d4cee7f698e74` |

This establishes a fixed point on these sources. The seed can propagate
a shared error. Clang, the runtime headers, bootstrap scripts, OS and
native providers remain trusted. There is no independent proof of the C
backend, the generated native executable, AOT code or a second target.
The comparison deliberately rejects a new seed or a build that first
converges on a later generation.

## Services required from the host

There are 44 function imports in this Wasm library. These are the
**assumptions for a host**, grouped by observable behavior. Their
presence does not imply a verified body calls them. The host must
implement the declared ABI, read only live input ranges, respect output
capacities, and return errors using the guest's conventions. No proof
here covers all of those obligations.

| Imports | Required observation |
|---|---|
| `goose.write`, `print_i64`, `print_u64`, `print_f64`, `print_f32`, `print_bool`, `newline` in the same namespace | Write the requested bytes or formatted values to the designated stream in program order. |
| `goose.abort`, `goose.exit` | Terminate with the requested diagnostic or status. Do not return normally. |
| `env.system`, `env.gs_log` | Run the requested host operation with its documented status or deliver the log message. Effects outside guest memory are external. |
| `env.gs_find_any`, `gs_find_pair`, `frexp`, `ldexp`, `gs_f64_digits`, `format_f64` | Respect slice bounds, search ordering and miss convention. Use the specified floating-point decomposition, scaling, rounding and formatting. |

The remaining names below have prefix `env.gs_os_`.

| Suffixes | Required observation |
|---|---|
| `read_file`, `read_file_range`, `write_file`, `write_file_atomic`, `append_file` | Transfer the selected bytes and report failures. Atomic publication must not expose a partial replacement. |
| `file_exists`, `remove_file`, `rename_file`, `make_dir`, `is_dir`, `remove_dir`, `list_dir` | Reflect the selected filesystem and path semantics, including error outcomes and concurrent changes. |
| `read_line`, `read_stdin`, `read_stdin_max`, `write_stdout`, `write_stderr`, `flush_stdout` | Respect the stream, length limit, EOF, failure and ordering rules. |
| `arg_count`, `arg`, `getenv`, `resource_dir` | Provide the invocation's arguments, environment and resource paths with valid lifetimes. |
| `time_ns`, `clock_ns`, `sleep_ms`, `random_u64`, `random_bytes` | Supply clock and random observations and delay in the requested units. Values are external inputs. |

Allocation is a separate runtime obligation. Growth must preserve the
live prefix, provide enough addressable storage and observe the language's
invalidation rules. Successful allocation, valid buffers and exclusive
access are premises of the current writer theorems. Allocation failure
and concurrent writes need additional semantics.

## Platform declarations

The checked source tree has 52 `gp_` declarations. The
[native selector](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen_c.goose#L5296-L5434)
also checks signatures and environment requirements. A name match alone
cannot identify which native implementation ran.

* 21 `gp_grow_*` helpers must preserve existing entries and
  provide writable space up to the requested length. Native reservation
  alone does not establish a default value. Callers must initialize new
  entries before reading them.
* Eight dispatch and eight range routines cover parsing, checking, two
  lifetime passes, two optimization passes and C and Wasm generation.
  Every assigned range must finish once, outputs must be disjoint or
  synchronized, and the result must agree with serial execution.
* Native availability, default and effective jobs and the barrier select
  worker counts and synchronize completion.
* Four watch helpers and three daemon helpers observe changes, publish
  outputs and exchange request arguments and exit status.
* The remaining four cover editor requests, AOT output, SHA-256 block
  updates and cache publication. A successful provider must implement
  the requested operation. An unavailable provider must return its
  designated fallback status.

Eight [fallback proofs](../examples/platform) cover availability, default
jobs, [effective jobs](../examples/platform/jobs), AOT failure, three watch queries and the daemon client. **Zero
native provider implementations have a formal proof here.**

## Native observations and remaining assumptions

The [probe](../tests/providers.c) includes the regenerated single-unit C
in a separate executable. It runs the runtime initializer and calls the
private native routines directly. The following checks passed on the
Linux setup above with the 202-member library.

* Byte arrays grew through lengths 7, 8,193 and 65,537. Every old byte
  survived. A smaller request preserved both length and contents.
* File operations preserved embedded zeros and high bytes across write,
  append, whole-file read and a range ending at EOF. Missing files and
  a negative offset reported errors. Removal was observable.
* A pool of four workers covered 1,031 items exactly once in each of
  eight runs. Four workers saw the same generation at 64 pairs of
  barriers. Empty ranges and serial execution declined parallel work.
* The rebuilt compiler emitted the same Wasm with one and four requested
  workers and an empty cache, then again with four and the populated
  cache. Each cache contained the exact library under its content hash.
  This checks the published bytes. It does not measure cache hits.

These are finite examples. The probe uses a separate compilation of
the same C, with assertions enabled. It cannot establish that the shipped
binary selected a particular provider or that all schedules agree.
The comparison assumes stable inputs, a private writable filesystem,
a compatible Linux ABI, enough memory, address space and stack, and a
scheduler that makes progress. It trusts the C toolchain and libraries,
thread synchronization and atomics, CPU, filesystem and OS semantics,
Python, Node's Wasm validator and SHA-256. It also trusts the supplied
local stage and receipt paths. Never execute an untrusted stage.

Uncovered behavior includes other element sizes and alias patterns,
allocation exhaustion, faults during writes, competing cache writers,
crash recovery, worker failure, clock and random sources, live watches,
editor and daemon protocols, AOT, and hosts for the imported services
above. The comparison disables the daemon. It provides no production
guarantee for those paths or for untested inputs.
