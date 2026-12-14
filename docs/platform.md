# Bootstrap and platform boundary

## Reproduce the comparison

Use a trusted checkout of goose-to-wasm at
`2ac92981326333b71a1e6b3c911c69171c149cca` and the compiler coverage
archive produced by [make compiler](../README.md#measure-coverage-across-modules).
Set `receipt` to its `module.json` path. The checker executes the two local
compilers. Keep the original source paths available.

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

* 21 `gp_grow_*` helpers require sufficient initialized storage and
  preservation of existing entries.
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

Seven [fallback proofs](../examples/platform) cover availability, default
jobs, AOT failure, three watch queries and the daemon client. **Zero
native provider implementations have a formal proof here.** The bootstrap
exercises part of the production compiler. It does not isolate native
service behavior or demonstrate correct failure handling under faults.
