# Source predicates and checked IR

Run `./gooxedo predicate path/to/receipt.json` on a current-format
function receipt. For a batch, select a single member receipt.
The command uses the archived source files and needs Bend installed.
It replays the original kernel proof, reconstructs the capture from
checked rows, checks the source hashes and syntax, and then checks two
new laws. It does not recompile the program or change the receipt.

## Supported declarations

The starting point is the [pinned Goose grammar](https://github.com/aardappel/goose/blob/052dc6ff8d749decc0346ee1bb73dc2772385115/docs/goose_spec.md#appendix-d-grammar-sketch-informative).
A function returns `bool` and has a single return statement. It has
either one numeric parameter or no parameters. A parameterless function
can combine Boolean literals only.

| Source expression | Interpretation |
|---|---|
| `true`, `false` | Boolean values |
| `p == k`, `p != k` | Equality and inequality on the parameter's bit pattern |
| `p < k`, `p <= k`, `p > k`, `p >= k` | Unsigned order for `u8` and signed order for `i64` |
| `a && b`, `a \|\| b` | Conjunction and disjunction with Goose grouping and short-circuit evaluation |

Here `p` names the parameter. The right operand is an integer or character
literal, or a resolved immutable constant of the same type with a literal
initializer. The admitted values are 0 through 255 for `u8` and 0 through
8191 for `i64`. Calls, implicit conversions between parameter and constant
types, memory accesses, local statements and other operators are excluded.
The signed order uses the existing [signed word definitions](../src/Signed.bend).

## What Bend checks

The [reader](../trusted/predicate.py) starts at declaration locations in
the saved files. It translates the [parser's](../trusted/syntax.py) output
to a Boolean expression using the spelling of the parameter and the
source values of referenced constants. The checked expression nodes do
not determine its operators, grouping or numeric values.

1. `quotation` checks that lowering this expression produces the exact
   captured return tree, including signed comparisons and constant slots.
2. `agrees` instantiates [Predicate.correct](../src/Predicate.bend), an
   induction over the expression, for the captured tree and its actual
   input environment. The exact IR evaluator must return the Boolean
   value given by the source expression for every input pattern.

With `--wasm`, a third law, `emitted`, relates the same source
expression directly to the result of `W.run` on the quoted code.
Gooxedo rechecks the archived Bend implementation of `Target.execution`
together with the predicate proof and audits the combined BendTT
export against the original Wasm body, inputs and interpreter
fingerprints. [Refine.returned](../src/Refine.bend) carries the exact
result through modular evaluation. The [pass obligations](passes.md)
describe the limits of this result.

The additional laws are checked in a temporary directory on each run.
The original receipt describes the original verification only. The
parser, construction of the source expression, declaration selection,
constant resolution and the mapping of parameter types to word semantics
remain trusted. No whole-file type checking or module resolution theorem
is implied.

At the 211-function compiler checkpoint this covered eleven predicates
in a separate run. They were `lex_digit`, `parse_assignment`,
`check_unsigned`, `check_integer`, `check_float`,
`check_array_member_builtin`, `life_cautious`, `cc_word_byte`,
`cc_split_word`, `gp_native_available` and `gp_watch_daemon_check`.
The [negative test](../tests/check.py) changes the digit upper bound
from `<= 57` to `< 58` in the IR. The two comparisons give the same
answer for every byte. Bend rejects the changed quotation.
