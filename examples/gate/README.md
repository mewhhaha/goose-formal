# Matching preconditions and results across a module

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
* Two direct calls also carry a return expression. In
  [relay.json](relay.json) the expression for `accept` is `"value"`.
  In [gate.json](gate.json) the expression for `relay` is `"enabled"`.
  The checker matches each expression against the callee's independent
  `returns` theorem. Replacing `"enabled"` with `true` happens to give
  the same answer when the call executes. It still fails the module
  check because the verified expressions differ.

The generated `check_return` proof uses a tree where the two helpers
are replaced at their respective direct call sites. `Safety.summaries`
establishes agreement with the original program. Binding the arguments,
checking the entry condition and proving that agreement still require
the original capture. The optimization levels exercise both linked and
inlined code where the compiler emits them.

See [the contract guide](../../docs/contracts.md#proof-obligations).
