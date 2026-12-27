# Adding a statement kind to the rule for writers

A function that changes one record can be read one statement at a time. Both readers do this
after the older rules, which match whole bodies, have refused the function. This page lists what a new kind
of statement needs. [What a proof depends on](trust.md#procedures-on-one-record) states the rule itself.

First count how many functions would pass with the new kind. The first error of a function
often hides a second one, so the number of functions that stop at a message says little.

## 1. The two source readers

They are written separately and have to agree. Do not generate one from the other.

- `trusted/capture.py`, `procedure_body`: one branch for each statement kind. It appends a
  `G.Let` that binds the record again under the same slot. Add the kind to `edit_action`, or
  to a method of its own, if it fits neither an assignment, a push nor a call.
- `src/lower.goose`, `emit_steps`: the same case. It writes `S.chain(value, +vN => `
  and increments `close`. `S.chain` matches `G.Share` in the capture. Do not use
  `S.seq`, which matches a `G.Let` without `G.Share`.

Each branch has to do four things.

1. Put effects inside the operands first, in Goose's evaluation order. `lift` does this. Refuse
   an operand with an effect where Goose reads something before the operand runs, such as
   the address of a row or the old value of `+=`.
2. Refuse everything it does not describe: conversions, captures, flags, extra arguments, a second record.
3. Record the changed fields in `entry["emission"]`, under `pushes`, `pops`, `stores` or `revises`.
   A new kind of change needs its own list, also in `STEP_EFFECTS`.
4. Report how many rows it can add, through `spend`.

Run `make extractor` after each change of `src/lower.goose`. The quick checks do not
read the planned functions.

A new `G` term goes into `WRITES` in `trusted/capture.py` or into `READS` in `tests/record_slices.py`.
Constants such as -1 stay in their compact form, because Bend writes numbers in unary.

## 2. The audit

`trusted/kernel.py` derives the changed fields again from the checked theorem and compares them with
the capture. Extend it for a new list. If the function's result has another form, change the
expected type in `exact_checks` too.

## 3. The compiled code

`run_procedure` in `src/Wasm.bend` opens one part of the record at a time and closes it before the next.
`trusted/procedure.py` proposes the plan of parts. The plan is not trusted, so the runner has to
fault on every wrong plan. Prefer an existing part:

| Part | What the code may do |
| --- | --- |
| `Buffer` | append bytes to a byte array |
| `Growing{field}` | push rows to one table |
| `Dropping{field}` | pop from one table |
| `Scalars` | read and write scalar fields |
| `Cells` | read and write scalar fields and existing rows of all tables |
| `Borrowing` | the same as `Cells`, and use the address of a row from an earlier part |
| `Holding` | copy one row to the frame, or build one there, which then keeps it |

For a new part or store rule, add these cases to `tests/ProcedureCases.bend`:

- The honest body, which must run. Without it, a fault in the other cases proves nothing.
- The same body with a wrong plan, field, row size and width. A rule that takes `wide: Bool`
  cannot tell one byte from four.
- A pointer to a row where a pointer to the record is expected.
- A pointer that was read before the table grew.
- A push that lands on another table of the same shape.

A new constructor of `Slot` also needs a case wherever `tests/slot_cases.py` asks for one.

## 4. The proof

`--auto` writes the proof. `proof_paths.py` follows each path through both programs.
If the kernel reports "out of fuel":

- Keep the stack check, the place of the record and the run in separate lemmas. `src/ProcedureRun.bend` does this.
- Write the runner's own name in the lemma that joins them.
- In a function with calls, prove each stretch between two calls on its own. The callee's code is then a variable.

`bend` accepting a proof does not mean that the kernel accepts it.

## 5. The tests

- `tests/procedures.py`: accepted and refused copies of `tests/procedures.goose`. Every refused copy is a valid program.
- `tests/procedure_sources.py`: add the statement to the random functions. The captured model and
  a native build have to give the same record.
- `tests/wasm.mjs`: a case for each newly planned function. Without one it reaches the last case and fails.
- `examples/compiler.json`: the function, its module, `"auto": true` and its conditions.
- `python3 tools/check_calls.py`: a caller has to state the conditions of the functions it calls.
- `trusted/reference.json`: refresh it with `python3 -m trusted.reference` after a change to a file it covers.
  Keep one entry under `wasm`, because older versions of the machine have unsound loop rules.

Before you hand the change over:

1. Read every planned function with both readers. The models of functions planned before should not change.
   A function that another rule already covers can otherwise move to the new rule and break its callers.
2. Run `python3 tools/local_gate.py --quick`.
3. Ask for a review by someone who tries to get a wrong program accepted.
