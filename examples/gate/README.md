# Matching preconditions across a module

The exported `gate` returns the conjunction of two flags. It calls
`relay` only if both flags are true. Both `relay` and the private
`accept` it calls require a true argument. Each has an independent
entry witness and a conditional return theorem. The public function
has no entry restriction.

```sh
d=examples/gate
./gooxedo batch "$d/gate.goose" "$d/plan.json" --check-calls --wasm -O0
```

Pass the printed module receipt to either replay mode. The check is
opt-in on each invocation, including replay of an existing complete
module. For example, with the path in `receipt`, run

```sh
./gooxedo replay "$receipt" --check-calls --kernel-only
./gooxedo replay "$receipt" --check-calls
```

Expect three matches. The proof of `relay` checks `accept`. The proof of
`gate` checks both `relay` and the nested `accept`. The checker reconstructs
each captured declaration from the same checked IR, resolves overloads
and compares preconditions using those declaration IDs. For each
conditional descendant the caller must have proved `Safety.calls` with
the same JSON condition as the descendant's entry. Different expressions,
even logically equivalent ones, require review and fail the exact match.
Additional checks on unconditional functions are allowed.

To see the difference between coverage and matching, copy the example
and remove the `contracts` field from the `gate` request only. A
`--complete` batch still proves every function and the same public return
value. Replay with `--check-calls` rejects that module because there is
no checked call condition for either descendant. The tests also try
a weaker rule and a contradictory rule.

## Boundaries

* The option implies complete coverage on a batch. All captured function
  bodies must have a format 8 member. For cross-file calls include the
  imported declarations in scope with `--coverage DIR` and a complete
  plan. Intrinsics and host assumptions remain as documented in each
  receipt.
* Entries report their conditions even for internal functions. A caller
  outside the checked trees still has to meet them. The export label
  comes from the Goose declaration flag, independent of Wasm symbol names.
* Each caller proof evaluates the captured call bodies, including argument
  binding and modeled effects. This check compares conditions. It does
  not replace a callee body with its return or effect theorem. Indirect
  calls, general recursion and arbitrary shared memory remain outside
  this example. See [the contract guide](../../docs/contracts.md).
