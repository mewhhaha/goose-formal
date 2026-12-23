# The words of a compiled type

`cg_result_types(p, id, out)` in `codegen.goose` pushes the types of the
Wasm words of `id` to `out`. [The proof](../examples/codegen/result-types/LAWS.bend)
states the complete array afterwards. The old elements stay in place and
the new ones follow in order:

| Type `id` | Pushed numbers |
|---|---|
| void (kind 1) | none |
| tuple (kind 13) | the `type_id` of each node on the list from `first` along `next` |
| any other type | `id` |
| negative or not in `p.types` | `id` |

An element id is an i32 that is sign-extended to i64. The list ends at the
first negative index, so an empty tuple pushes nothing.

The [entry condition](../examples/codegen/result-types/conditions.json) only
concerns tuples. Their list must stay inside `p.nodes` and end. The source
does not check either, and would trap or never return. The memory
assumptions are in [trust.md](trust.md#pushing-numbers-to-an-array-beside-a-record):
`out` is disjoint from the program and its reservation holds one element
for each pushed number. Verify the member and its rejection paths with

```sh
./gooxedo verify "$GOOSE/selfhost/main.goose" cg_result_types examples/codegen/result-types \
  --contracts examples/codegen/result-types/conditions.json \
  --module "$GOOSE/selfhost/codegen.goose" --wasm -O2
PYTHONPATH=.:tests python3 tests/number_list.py "$PROOF"
```

## Callers that are not proved yet

Five functions call it directly. None of them can be captured yet, and the
functions that stopped at `cg_result_types` before now stop at these points:

| Caller | What it waits for |
|---|---|
| `cg_checked_results` | a call that pushes to the array, followed by a Boolean result |
| `cg_control_get`, `cg_drop_type`, `cg_control_slots` | a growing array that the caller itself owns as the output, followed by a loop over its elements |
| `cg_call` | `cg_normalize`, which writes to more than one record |

`cg_loop`, `cg_match`, `cg_coro_match` and `cg_dispatch` wait for
`cg_control_get`, and `cg_discard` waits for `cg_drop_type`.
`cg_function_results` and `cg_body_function_results` need
`cg_checked_results` and `diagnose`.
