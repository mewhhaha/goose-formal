# What preservation means for the Wasm32 compiler

The [predicate check](predicates.md) proves a result for a selected
compilation. For a supported return expression `e`, a checked
`predicate --wasm` run establishes the following equations, with the
input argument omitted for a constant function.

```text
C.tree() = Block(Return(lower(e)))
G.eval(C.tree(), C.inputs(x), Exact) = bit(meaning(e, x))
W.run(Target.code(), Target.inputs(x), m) = bit(meaning(e, x))
```

The last equation holds for every input pattern and modulus parameter
of this interpreter. It follows from a structural induction on predicates,
the [exact-to-modular simulation](../src/Refine.bend) and the execution
proof for this body. The body encoding, typed entry and direct links
are checked under the [Wasm assumptions](wasm.md). This bypasses the
intermediate compiler transformations. It leaves open whether every
run of each pass preserves behavior.

## Relation required at each pass

Fix the entry point, input values, platform, import implementations and
resource assumptions. A run starts in a pair of related states. The
relation maps source values and live allocations to the representations
at the next stage. It records which regions belong to the caller, which
are mutable, which references may alias and which storage is private.
Renaming a local or relocating an allocation can change the mapping.
All aliases to the same live object must agree under the updated mapping.

An observable behavior consists of the ordered external events and an
outcome. Events include calls and returns across the import boundary,
visible writes through shared references and transfers of ownership.
The outcome is one of the following.

* A normal return includes the result tuple, externally visible globals,
  live caller memory and ownership of returned values.
* A specified failure includes its class, prior events and any visible
  state the failure contract preserves. A trap cannot implement a
  successful return. A resource failure can be excluded only by a stated
  resource premise such as sufficient spare capacity.
* Divergence includes every finite prefix of observable events and the
  fact that no return or failure occurs. An infinite sequence of private
  steps cannot implement a terminating source execution.

For every allowed target run there must be a source run with matching
observations, related result and final states, and the same outcome.
Require a target execution to exist for every admitted entry. A stuck
state is a failed proof obligation. Under deterministic semantics this
requires the same behavior in both directions. Private scratch writes
can disappear only with a proof of disjointness and restoration of all
required frame state. For consecutive passes, compose state relations
through an intermediate state and apply observation matching backwards
from the final run to the original run.

These are specification requirements for the full compiler. The current
`S.Fault` includes unsupported or undefined evaluations. [Refines](../src/Refine.bend)
places no requirement on the modular result for such an exact evaluation.
Totality excludes that case on the admitted domain. A loop budget
exhaustion is a fault and gives no evidence of divergence. The local
interpreters have no general import trace or divergence semantics.

## Passes to check

The links identify the pinned
[driver path](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/driver.goose#L1842-L1936).
The checked dump and the Wasm library come from separate invocations.
The check-only path can run bounds analysis for check-free obligations.
The code generation path calls the optimizer before emitting the library.
Each row lists the relation that a general proof still needs.

| Stage | Required correspondence |
|---|---|
| [Binding and operation lowering](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/checker.goose#L8441-L8532) | Resolve each source occurrence to its declaration and overload. Preserve evaluation order, coercions and the lifetime of every borrow. |
| [Record layout](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/checker.goose#L2174-L2303) | Map field identities to byte extents, alignment and components. Preserve all permitted aliases and disjointness of other fields. |
| [Folding and inlining](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/optimizer.goose#L1265-L1460) | Relate original frames to renamed slots. Evaluate each actual once. Preserve overflow, short-circuit evaluation, early exits and effects. |
| [Tail calls](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/optimizer.goose#L1642-L1723) | A back edge must enter with the simultaneous argument values of the recursive call. Prove matching return and divergence behaviors. |
| [Bounds and pass scheduling](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/optimizer.goose#L4278-L4516) | Every eliminated check needs a path invariant valid after aliasing writes. Check which transformations actually ran for each optimization level. |
| [Function body emission](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen.goose#L8092-L8152) | Relate variables and continuations to slots, stack shapes, branch depths and scratch storage. Check instruction evaluation, calls, failure paths and frame restoration. |
| [Collection and region layout](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen.goose#L11186-L11567) | Preserve reachable functions, table entries, initial global values, memory limits and disjoint storage. |
| [Module assembly](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen.goose#L12739-L12953) | Check function indices, signatures, exports, imports, thunk identities, helper bodies, section lengths and initialized data against the final bytes. |

The same relation is required at `-O0` and `-O2`. The optimizer's
`inline_calls` flag can also be enabled by check-free declarations.
An optimization level alone cannot certify which rewrites happened.
A per-pass proof would need intermediate artifacts or independently
checkable certificates for these rewrites. C generation, native
providers, Wasm64 and execution by a particular engine remain separate
targets.
