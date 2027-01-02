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
| Acceptance of evidence | [record.py](../trusted/record.py) records BendTT input. For large proofs [record_later.py](../trusted/record_later.py) only saves it, and `gooxedo` runs BendTT when Bend has ended, so that the two don't need memory at once. Replay or detached checking runs BendTT. | Soundness of BendTT, its Lean build and runtime, Python, the checker in use, SHA-256, local tools and host. PR runs and the local gate may take a verdict from the [fast servers](proof-gate.md#fast-servers) instead, until BendTT checks the proof in the next nightly run. Treat full replay as a build with trusted inputs. |

### Large instruction bodies

For instruction spans over 4,096 bytes the [Wasm decoder](../trusted/wasm.py)
picks a sequence inside the function and cuts it between complete
instructions. A conditional and both branches stay together. Each
Bend lemma proves the bytes of a part for an arbitrary continuation.
The final lemma joins the parts, including the enclosing control
delimiters, into the same equality between the executable tree and
the entire original byte list that smaller functions use.

The [replay check](../trusted/kernel.py) reconstructs that list directly
from the module. Calls, frame limits and peak scratch space still have
separate proofs. Fixed byte reservations can reach 8,191 bytes. The
interpreter checks actual writes against the reserved space.

The encoder writes operands as the proof gives them. A group above 127
can join the next opcode to its number, and a missing sign byte can turn
a constant negative. The byte lists still match while a Wasm engine
reads another program. The replay check therefore follows the proved
code term and requires a literal operand inside the range that the
encoder writes faithfully. It rejects computed operands and unknown
instructions with operands. A new instruction needs its range in the
`OPERANDS` table.

A call in the proof also carries the body that the interpreter runs. The
replay check requires the list of calls and callees in the receipt and
compares each body with the module.

Three rules of the decoder protect assumptions of the interpreter, and
the replay check repeats them. Only the page resolver may return early.
A recursive call stands for its own function, and one nested query
cannot call another. A body that reads the forwarding list needs global
11 to start at zero. Outside a writer the receipt must also set
`empty_channels`.

These checks rely on the interpreter fingerprints and on the interpreter
itself. Receipts before format 8 have no fingerprints. Pass `--require-
current` to refuse them.

A successful encoding alone says nothing about which bytes the
function will write when it runs.

The [Bend launcher](../trusted/bend.py) gives the parser up to 80 MiB of
stack in a child process for these long lists. It respects an explicit
`BUN_JSC_maxPerThreadStackUsage` setting and the system hard limit.
BendTT uses its usual proof budget.

### Default arguments

The [independent parser](../trusted/syntax.py) matches a trailing omitted
argument to the corresponding parameter. It checks the original declaration
token, value, type and expression shape, including the operand of unary
minus. The [body projector](../trusted/capture.py) accepts Booleans, small
nonnegative decimal integers that fit the parameter, negative powers of
two in i64 and unescaped printable ASCII byte views up to 48 bytes.
Both executable models retain the expanded arguments. A supported
declaration alone does not ensure the body can execute in both models.
The [examples](../examples/defaults) cover mixed supplied and omitted
arguments, a byte length and signed comparisons in both operand orders.

### Parser lookahead and keyword bytes

The lookahead offset is an i64 parameter with a literal default.
The addition must fit signed i64. When the result is below the cursor's
end it must also be a valid index in the input.

[`parse_inline`](../examples/lookahead/parse_inline) also compares the
next identifier with `coro`. To size a nested loop, [Goose](../src/Goose.bend)
uses the low word of an i64 arithmetic initializer when its operands
evaluate exactly. This gives the wrapped execution a budget even when
the sum overflows. Execution still evaluates the initializer under the
selected arithmetic policy. Exact execution faults on overflow before
entering the loop. The entry condition rules out that fault and requires
valid spans for both token positions when present.

The [keyword proofs](../examples/lookahead/keyword) compare a source
literal with the bytes loaded by the optimized Wasm. Source capture
accepts literals of up to 4,095 bytes, with the escapes `\n`, `\r`, `\t`,
`\"` and `\\`. A compiled constant is read as a view of more than 48 bytes
only when the captured source spells a text at least that long, because
an integer can have the same bits. For a packed nonempty
view, the [encoder](../src/Encode.bend) reconstructs the i64 immediate
from its address and length. The [layout audit](../trusted/layout.py)
reads that interval from active data segments in initialization order.
The kernel audit binds those bytes, address digits and a universally
quantified pointer to the machine inputs. This includes the actual
address as one instance and avoids expanding a large unary numeral.
A view can use only a binding with exactly the same address and length.

The same check applies when a procedure initializes a private frame
with `memory.copy`. For example, the inlined `wb_copy` in
[`cg_message_bytes`](../examples/known/cg_message_bytes.json) copies four
bytes from a data segment. The decoder records the three-group address
and a positive length up to 48 immediately before the copy. The machine
looks up both in the input views and checks the end of the destination
against the frame size before writing. A missing view or a copy past the
frame boundary traps.

As with input tables, the bytes must still be present when the function
runs. In particular these proofs assume that no earlier write changed the
literal. They do not establish that invariant for the whole compiler.
The keyword wrappers also require valid spans for existing token IDs.
The independent call checks cover the omitted offset, the word predicate
and its nested token comparison.

The [expansion query proof](../examples/static_views/query) uses one
projected byte buffer and returns an i64 tag. The input condition
allows negative node IDs. For other IDs it requires a node in bounds
and a valid span for the referenced token if present. The result law
also covers skipped reads on malformed spans. It checks all four tags,
the signed guards, the 64-byte row copy, and each inlined comparison
against the original bytes. The two generated byte predicates must
match the separately verified `same_bytes` body in a closed group.
Each comparison retains the copied fields and the frame and stack
pointers through every iteration. The live byte pointer can be above
the loop counter and limit in the register allocation.
[`Backedge.counted_preserves`](../src/Backedge.bend) proves that
refreshing this prefix preserves every local.

The [static return laws](../examples/static_views) specify the byte
sequence for every host ID, constant kind and checker flag. A function
without an input buffer can return a byte view when its instructions
reference initialized module data. The layout audit and execution proof
bind the length and contents to the selected literal. The observation
excludes pointer identity and permission to mutate a returned slice.
The same assumption about earlier writes to module data applies.

### Growing a scalar array

The [scalar growth profile](../examples/grow32) recognizes a complete
`while arr.len < target { arr.push(0); }` body. The source projection
checks the exclusive reference, both parameter bindings, the signed
comparison, the two builtins and the literal. It gives the loop a
closed meaning in [Semantics](../src/Semantics.bend). Each entry in
the input and output lists represents one element. The kernel checks
that the array type, reservation stride and execution statement agree.
The supported element types are u8, i32 and i64, with strides of one,
four and eight bytes respectively. A request with bit 63 set leaves
the array unchanged.

The [execution proof](../examples/grow32/BACKEND.bend) runs the quoted
loop body through the [instruction interpreter](../src/Wasm.bend).
One pass reads the true length for the guard. On the push path the
length increment and cursor movement are measured from their values
at the start of that pass. Publishing an element requires the matching
store (`i32.store8`, `i32.store` or `i64.store`) at the old cursor, a cursor
advance by the stride and a length increment of one, in that order.
The next pass sees the new length. The two parameters must survive
each back edge. Temporary locals start unknown on every pass, so a read
before assignment fails. The induction requires an actual exit branch
on the final guard.

This assumes an exclusive fixed-base array with an inline length, no
forwarding list, and a cursor at the first free row above or at the pool
floor. The header, payload and allocator metadata must be disjoint.
Addresses and lengths must fit u32. Existing memory before the pool
descriptor must have at least `stride * max(0, signed(request) - length)`
writable bytes starting at the cursor.
The [short-capacity proof](../tests/grow32.bend) rules out success in
the interpreter with too few slots. The state at host abort belongs to
the separate [reserved growth model](manifest.md#reserved-growth).

### Growing a record array

The [record growth profile](../examples/grow_record) shares the scalar
loop guard and [induction on the missing count](../src/Shortfall.bend).
One logical row is a vector of packed bytes. The [source projection](../trusted/capture.py)
checks the array element type, field order, offsets, explicit values and
defaults against the source and checked IR. The source law gives an
independent expected row for each function.

The [execution proof](../examples/grow_record/BACKEND.bend) checks the
frame prologue and the restore of global 0 from its saved local. Each pass
starts with no known scratch bytes. The [interpreter](../src/Wasm.bend)
requires the stores and literal copies to construct a contiguous row
within the frame. It checks the complete copy to the old cursor, the
cursor advance by one record and the length increment by one. Both the
back edge and exit must preserve the arguments and saved frame base.
The result pairs the unchanged prefix with the appended rows.

The [scalar storage assumptions](#growing-a-scalar-array) apply with the
packed row size as stride. The 24-byte array header must be live with
no extension, global 11 must be zero and the scratch region starting at
global 0 must be disjoint from the array, pool metadata and static data.
Reserve at least the larger of 48 bytes and the actual frame size,
within current memory and the stack limit in global 10. The memory size
must be below 65,536 pages. The two fixed arrays used by
`gp_grow_cg_body_results` must still hold the bytes from the active data
segments. The [capacity proof](../tests/grow_record.bend) excludes a
successful result with too few slots. Page growth, pool exhaustion and
host abort are addressed separately in [reserved growth](manifest.md#reserved-growth).

### Growing through a record field

[opt_fact](../examples/grow_through/laws/opt_fact.bend) appends default
`OptFact` rows while `o.facts.len <= symbol`. The two readers check the
same owner and field at the length read and the push. The logical input
is the table behind that reference. The [execution proof](../examples/grow_through/BACKEND.bend)
starts each round with the owner address. The quoted code must load the
array reference at offset 10 to obtain the header. Each appended row has
eight zero bytes for flags and calls and eight 0xff bytes for literal.

The [record growth assumptions](#growing-a-record-array) apply with an
inclusive limit. Reserve `16 * max(0, signed(symbol) + 1 - length)` bytes,
counting in mathematical integers. A negative index needs no growth.
The live 120-byte owner must be disjoint from the header, payload, pool
metadata and scratch. The [short-capacity proof](../tests/grow_through.bend)
excludes success if even one required row is missing. This case covers a
single constant push each round.

For growth through a field, even `--kernel-only` replay reconstructs the
receipt's assumptions and exclusions from the checked rows and audited ABI.
It rejects a changed owner offset, a strict limit in the reservation, or
a missing scratch requirement. This profile requires format 8. Establishing
these conditions at each call site remains the caller's responsibility.

### Enlarging arrays inside a record

[check_root_index](../examples/checker/root-index/LAWS.bend) enlarges one
of two i32 arrays embedded in `Checker` with `resize(length, -1)` and
then stores one element. The [source projection](../trusted/capture.py)
accepts only that builtin, an i64 length and the literal fill -1 on a
member of the exclusive receiver. Its [meaning](../src/Semantics.bend)
is a new table with the old rows followed by the missing copies. A
length of 2^32 or more and a request that does not enlarge the array
both fault. Every observed field has to be an i32 array that the body
enlarges or stores into, and at least one has to be enlarged.

The [interpreter](../src/Wasm.bend) reads the length, the pool pointer and
the cursor through the header of the selected array. A fill loop runs the
quoted body once for each missing element and once more for the exit test.
Each pass must store one element at the cursor plus its counter times the
stride, and may change only the counter and two temporaries, which start
unknown. The loop bound and the cursor may not be kept in those locals.
The cursor and then the length are published. The checks of the pool
floor, the free space and the mapped memory, the loop and the new cursor
must all concern the same array, its current length, its stride and the
number of stored elements. A cursor read before an
earlier enlargement is therefore refused. From the space check until the
length is published only the headers and elements of other arrays can be
read. Any other access to the record traps. The shrinking branch of the builtin always traps.

This assumes that the receiver, both payloads and their pools are
pairwise disjoint, that each array owns its pool and that the cursor is
the end of its last element, at or above the pool floor. The rest of the
reservation must hold every new element of its own array and lie within
current memory of fewer than 65536 pages. Header alias tags and global 11 are zero.
Exhaustion and page growth remain in the
[reserved growth model](manifest.md#reserved-growth).

[life_par_sr_set](../examples/lifetimes/source-roots/LAWS.bend) and
[life_par_ss_set](../examples/lifetimes/source-sets/LAWS.bend) call one
helper, `life_paged_set`, with references to two arrays of the same record.
The projections read the body of such a helper in place of the call, with
each array parameter naming the field that was passed. They accept only a
void helper that does not return early, and the fields must be distinct
members of the exclusive receiver. The [receipt evidence](../trusted/capture.py)
lists every inlined helper, and the [syntax check](../trusted/syntax.py)
reads its source as well. The compiler inlines the same helper at -O2.

The [direct helper](../examples/lifetimes/paged-set/LAWS.bend) also has its
own proof at -O2. Two exclusive array references can be passed independently.
Each argument points to its own 24-byte header. The headers, payloads and
pools must be pairwise disjoint, with space for the new page. The source
and machine proofs collect the final directory and pool as fields 1 and 2
in parameter order. In the machine model the entries are adjacent. The
[layout check](../trusted/reach.py) tracks both pointers through the actual
code and rejects a load or store crossing either header, since their real
addresses can be far apart or in either order.

The directory is stored into but not enlarged, so its header and rows
are compared at the end as well. The [interpreter](../src/Wasm.bend) can
also read an element through the header of its array and then sees every
earlier store and enlargement. All three bodies read their page number
before any store.

The laws state the whole projected result after the store. The stored key reads
back its value, and every other key reads as it did before. The entry
condition asks that the key is not negative, its page has a directory
entry, the value fits i32, the pool has fewer than 2^31 slots and an
existing page has its slot in the pool. For a key in another page,
`others` also asks that the slot of that key is in the pool and is not the
written one. The compiler keeps whole pages of 1024 slots, which gives
this, but that invariant is not proved.
[Tests](../tests/paged_writer.py) reject changed keys, slots, lengths,
fills and fields in the real source and Wasm.

### Searching a list and appending one row

[check_add_root](../examples/checker/root-add/LAWS.bend) follows the list
of a key through `roots`, returns at the first row with the same root and
kind, and otherwise appends one row and publishes its index as the new
head. The [source projection](../trusted/capture.py) accepts one search
shape: a `while` over a nonnegative i64 cursor whose body reads one row,
tests i32 columns for equality with a bare return, and moves the cursor to
an i32 link column of the same row. The [meaning](../src/Semantics.bend)
faults if the cursor passes the table or the search needs more than one
visit beyond the number of rows. The append accepts only the `push` builtin with a complete
record constructor on a member of the exclusive receiver.

The [interpreter](../src/Wasm.bend) runs a loop that starts by leaving on
a negative cursor as such a search. Counted loops are refused. Neither it nor a function it calls may write
memory, and each pass may assign only temporaries, which start unknown.
The visits are limited to one more than the rows of the linked table,
which is named in the receipt's signature. A search that would need more
visits traps. Global 1, the arena cursor, must have its entry value after
each step.

The new row is built in the function's stack frame. Every column must be a
four-byte integer. The cells must be stored in order without a gap and the
frame must hold the whole row. The
append then needs a space check for one stride, one copy of the complete
row to the cursor, the new cursor and the new length, in that order and on
the same array. The frame must still be reserved at the copy and released
at the end. The [rejection test](../tests/root_append.py) runs changed bodies
through the interpreter and compares each result.

The assumptions of [enlarged arrays](#enlarging-arrays-inside-a-record)
apply to all three tables. The frame must also be disjoint from the
receiver, the payloads and the pools.

### Several updated tables

[`type_link`](../examples/tables/type-link) assigns to rows of two
arrays of one exclusive record. `rewrites` in the receipt lists their
fields. The kernel derives each listed layout again from its declaration
and requires every store to name a column of a listed array. All observed
fields must be listed, so a scalar field, a push, a resize or a read-only
table beside them is refused. So is a call to such a function.

Both arrays keep their length and address. The theorem assumes that the
receiver, both headers and both payloads are pairwise disjoint, and that
both headers have an empty pool field. `checkReceiver` checks these ranges.

A search of the source loop may follow one link column of an updated
array. Both cursors are mutable i64 locals and the limit is a different
i64 name. The capture accepts only the test `at >= 0 && at < limit`, or
`!=` in place of `<`, and the two steps `previous = at; at = rows[at].next`.
The [meaning](../src/Semantics.bend) is `S.trail`. It starts from the
current cursors, allows one step for each row and faults after that.

### Rebuilt tables

[`type_index_sync`](../examples/tables/type-index) updates two arrays and a
counter of one exclusive record. `rebuild` in the receipt names four
fields: `table` is cleared, enlarged and assigned, `rows` receives pushes
and assignments, `count` is an i64 field and `extent` a table that the
function only reads. The kernel derives the layouts again from their
declarations and requires each field to have exactly these uses. The two
arrays must be the ones that the called update assigns to.

The number of turns of every loop comes from the length of `extent`. The
interpreter runs them with `W.run_index`, and a body that needs more turns
has no result. The fill loop follows the rules of an
enlarged array: a visit stores one row at the cursor and may change only
the counter and two temporaries, which start unknown. New rows are copied
as whole words, so every column of the two arrays has eight bytes.

The receipt assumes that neither array moves. As for an enlarged array, the
receiver, both payloads and their pools are pairwise disjoint, and a cursor
is the end of the last element, at or above the floor of the pool. Each
array owns its pool, and the reservation holds every row that it has at any time. For
`type_index_sync` a rebuild needs twice the types, rounded up to a power of
two of at least 1024, for `table`, and `rows` needs one row for every type.
These lengths belong to the program, not to the profile, so `checkReceiver`
takes the largest ones as `lengths` and checks the ranges before a call.

### Rows named by index arrays

[`node_extra_index`](../examples/tables/node-extras) returns an i64 and
updates one exclusive record. `placed` in the receipt names the fields:
`arrays` are the arrays of i32 entries that are enlarged and assigned, `rows`
is the table that receives new rows, and `scalars` holds at most one i64
counter. The kernel derives the layouts again and requires each field to have
exactly these uses. Every called function must be a query of the same record.

The interpreter runs the body with `W.run_placed`. The lengths of the tables
bound the turns of its loops, and a body that needs more turns has no result.
Unlike other theorems, `Target.execution` holds only for inputs that satisfy
the entry condition. The certified statement has the same premise.

The receipt assumes that no table moves. Each enlarged table owns its pool,
the cursor is the end of the last row, and the reservation holds every row
that the function adds. The receiver, headers, payloads, pools and the stack
frame are pairwise disjoint. The function keeps 1024 zeros in that frame and
appends them in chunks. The interpreter treats the frame as unknown before
the fill, so a chunk longer than the filled part is a fault.

One loop is not run turn by turn. The loop that clears the frame word by
word is judged from one symbolic visit and one exit: the visit stores zero
at the current word and goes on, the exit leaves. Its bound must be a known
number whose words fit into the frame, and anything else is a fault.

### Calling a rebuild

A function that returns one i64 may call such a rebuild on its own exclusive
record, as [`type_find`](../examples/tables/type-find) does. Its receipt
carries the same `rebuild` roles. The kernel requires exactly one function
with loops among the captured ones, the same roles in every caller, and no
other update in a caller. The law speaks about the answer together with the
record that the rebuild leaves behind.

The interpreter runs the caller with `W.run_rebuilt` and the callee alone,
with `W.run_index`, on the record that the caller holds. The caller may load
but not store. After the call only its i64 values and the address of the
record remain. Every header, row and row address in its locals becomes
unknown, so a body that uses one of them later has no result, and its operand
stack has to be empty at the call. This does not cover the locals of an outer
caller or operands below an enclosing block. Those addresses still give
the right result, because every load through one reads the length or the row
that the record has now, as memory does while the arrays stay in place. The
receipt assumes that they do. In the source, too, a row borrowed before the
call is the row at that index in the current table.

### Updating a record at every row of a list

[check_copy_roots](../examples/checker/root-copy/LAWS.bend) follows a list
in `roots` and calls `check_add_root` at each row, which can append to the
same table. The source projection accepts a `while` over a nonnegative
i64 cursor, with an optional second condition. Its body binds scalars from
the row, moves the cursor to an i32 link column of that row, and ends with
one update of the exclusive receiver that does not read the cursor. The
[meaning](../src/Goose.bend) reads the scalars and the link before the
update and passes the updated receiver to the next visit. It faults after
one visit more than the table had rows when the loop began. This walk
returns only the receiver. A later use of the cursor needs the separate
statement rule, which returns both the receiver and the updated cursor.

The interpreter uses the matching rule for a loop that starts by leaving
on a negative cursor and also writes memory or calls a function that does.
Each visit starts from the receiver that the last one left, with every
local that the loop assigns unknown except the cursor. A visit has to end
by continuing the loop or by leaving it, without a stack frame. Leaving it
in another way, or running out of visits, has no result. After the loop,
the cursor and the other assigned locals are unknown. Global 1 follows the
same rule as in a search.

The interpreter also compares a head that is the constant -1 with a head
that a call returned. The [rejection test](../tests/root_copy.py) runs changed
bodies through the interpreter and compares each result with a separate
model of the function.

### Pushing numbers to an array beside a record

[cg_result_types](../examples/codegen/result-types/LAWS.bend) reads a
`Program&` and pushes to an `i64[>..]&` in a later parameter. The array is
the only field of its own exclusive reference, and every other record, if
there is one, is read-only and of a different type. The source projection
accepts a push of an i64, an i32 or a record, at any point of an update. An
i32 can be sign-extended to an i64 element. It also accepts a `while` over a
nonnegative i64 cursor whose body pushes one number and then moves the
cursor to an i32 link of a table in another record. The [meaning](../src/Goose.bend) evaluates the number before the
cursor moves. A visit to an index outside the table faults, and so does one
visit more than the table has rows.

The interpreter mode `run_collect` in [Wasm.bend](../src/Wasm.bend) follows
one push at a time. It checks the free space for exactly one element,
stores that element at the old end, and then moves the cursor
of the pool and the length by one. A store anywhere else, a second store, a
store of another width and a missing length all have no result. A walk
cannot begin, and a visit or the function cannot end, while a push is open.
A loop that pushes has to start by leaving on a negative cursor and each
visit has to end by continuing or leaving it. After the loop, the cursor and
every other local that the loop assigned are unknown.

A record is first built in the stack frame, one column after the other in
declaration order, and then copied to the array. The copy needs every
column at its own offset and width, with no gap, and the exact size of a
row. [expansion_hide](../examples/expansion/hide/LAWS.bend) pushes such a
row. The frame has to be closed before the function returns.

A function may also search the array before it pushes, as
[ws_push_unique_i32](../examples/lists/push-unique/LAWS.bend) and
[cg_ws_push_unique_res](../examples/lists/push-unique-from/LAWS.bend) do.
The source projection accepts one such loop, over the elements or over
`start..array.len`, whose only action is to return at an element that
passes a test. The interpreter forbids stores to the array, frame changes
and memory growth in the loop. Each visit has to leave the loop, leave
the function or continue with another cursor. A visit may read the array
and the read-only records. The visits that go on are at most as many as the
array has elements, then one more visit may leave the loop. Anything longer
is a fault. A search that starts at a negative index has no result unless
it returns early, even if its test reads no element.

[wchk_add_mdep](../examples/lists/push-dependency/LAWS.bend) compares
two identifiers in the same row. A negative identifier or an existing
pair leaves the array unchanged. Otherwise the function appends the pair.
The compiler reserves a 16-byte frame. A visit can copy a single eight-byte
row into the first half. The interpreter checks the current row index and
two consecutive four-byte columns. The copy is private to the visit. A
load at byte zero or four requires the copy, and a call or nested loop
cannot make the store. A miss builds the pending row in the second half
at bytes eight and twelve. The append must copy both columns together
after the pool reservation. These are the only scratch writes admitted
by this search and append path.

The array owns its pool. Its header, elements and pool are pairwise
disjoint and disjoint from the program record, its table headers and its
rows. Goose does not enforce this: it accepts `f(p, p.ids)`, where the
array is a field of the record that `f` only reads. A read of `p.ids` after
a push then sees the new element, but the proved result does not. The
statement says nothing about such a call, and a caller has to exclude it.
The pool cursor starts at the end of the last element. The remaining
reservation holds every pushed element, one for each row of the list, and is
within current memory of fewer than 65536 pages. The header alias tag is
zero. The rejection tests for [walks](../tests/number_list.py) and for
[rows and searches](../tests/array_push.py) run changed bodies
through the interpreter and compare each result.

### Reads beside an output buffer

A loop may read a record's text after the function has written to its
byte buffer. The model of `format_token_location` therefore assumes that the
buffer's header, bytes and allocator metadata are disjoint from the
record, its table headers and its tables. `W.Apart` marks such an output,
and the capture requests it only for a loop that counts over one text.
The length of that text bounds the visits. The receipt states the
separation, as for every writer beside records, and the free space: 130
bytes and the length of the whole text, not only of the path.

### Compiler event recording

The [event proofs](../examples/events.json) use a live, exclusive
`CgBody&`. A recorded event has a four-byte starting offset, a four-byte
operand and a one-byte opcode. The offset is the length of the code
**before** emission. The laws preserve the original event, local and
byte prefixes wherever those arrays are part of the result.

| Body | Change under its entry conditions |
|---|---|
| `cg_record` | Append one event when recording is enabled. |
| `cg_control` | Record operand zero when enabled and write the opcode once. |
| `cg_get`, `cg_set` | Record only if enabled and the signed slot is at least the parameter count. Emit `0x20` or `0x21` and the unsigned LEB128 representation of the slot bits in either case. |
| `cg_save`, `cg_tee` | Append the type, return the parameter count plus the old local count, record that index when enabled, and emit `0x21` or `0x22` followed by its unsigned LEB128 encoding. |

The code length and recorded operand must fit signed i32. A supplied
opcode must fit a byte. Allocation also requires a safe signed addition.
The [access](../examples/events/access/CALLS.bend),
[control](../examples/events/control/CALLS.bend) and
[allocation](../examples/events/allocate/CALLS.bend) proofs insert the
callee checks after argument evaluation. They show that no additional
fault occurs under the caller's entry condition. A byte writer can encode
a negative slot's bit pattern. These laws do not establish that the slot
names a valid local in the surrounding Wasm function.

The Wasm proofs assume separate exclusive arenas for the writable arrays,
each with its cursor at the live end. Reserve one nine-byte event row,
one eight-byte local when allocating and the byte capacity in the receipt
for an instruction. Counts and byte addresses must fit u32. The owner,
headers, arrays, reserved space, allocator metadata and scratch region
must be disjoint. The byte writer assumes no forwarding list. The runtime
checks use those layouts with exact and excess capacity. Actual compilation
also exercises the checkout's allocator on the selected examples. The
proofs leave shared-pool relocation, exhaustion and establishing these
invariants in other compiler callers open.

The [compiler command](../GUIDE.md#verify-parts-of-the-compiler) uses a
32,768-page maximum for the [hosted compiler](platform.md#wasm-self-build)
and a region profile whose digest is pinned in
[the inventory checker](../trusted/modulecheck.py).
Replay reconstructs the supported options from local constants. The
inventory checks the compiled memory limit. The startup and body checks use the
same module. Runtime probes temporarily expose private helpers to the
host. Compilation uses the original bytes. The local compiler, checkout,
Node host and proof toolchain must be trusted.

Replaying `compiler-check.json` requires the current plan for the
selected compiler bodies and the arithmetic example. It checks all
linked receipts, regenerates the entry proof, runs the probes on freshly
compiled bytes, and repeats the requested self-build and program
comparisons. The runner comes from the locally selected checkout. The
report describes which optional checks to run. Keep a trusted copy or
digest if you need to establish that no optional program or self-build
was dropped. Replaying a module receipt alone does not repeat the runtime
tests or compare the two compilers.

For generated callees without a separate top-level declaration, the
[specialization check](../trusted/specializations.py) can transfer a proof
of a leaf predicate over byte views from an unconditional origin. It checks
the declaration token, ABI, local declarations, instruction bytes, source
syntax, checked input tree and Wasm execution target.

The generic `min<T>` template in the standard library has no executable
origin in the selfhost inventory. The [scalar check](../trusted/scalar.py)
reconstructs the concrete `min<i64>` as an independent leaf, checks its
source and [proves both results](../trusted/min_i64.bend) equal to the
signed minimum for every pair of inputs. The out-of-line body takes
`(i64, i64, i32) -> i64`. The theorem quantifies over the third argument.
This rule applies only to the independently bound instance with its
checked signature and local declarations. Direct calls retain their ABI
checks. The flag packer separately proves execution of its own inlined
instructions. Replay regenerates the leaf proof in a fresh directory,
checks the interpreter fingerprints, encoding and exact statements, and
compares the proof to the archive.

Neither route adds top-level body credit. Unchecked callers still need to establish each callee's
preconditions and storage assumptions.

### Checking a read-only receiver

The proof of [`ws_fn_is_eligible`](../examples/known/ws_fn_is_eligible.json)
includes the checked body of an inline `library_node` instance. Its first
parameter has type `const Program&` and its source declaration says
`Program&`. [Capture](../trusted/capture.py) accepts this change for a
non-exported inline callee with one leading record reference and scalar
arguments and result. A non-inline query can use this spelling when it
takes a signed 64-bit cursor in addition to the receiver, returns one
signed 64-bit value and walks a single table of that receiver. The
[`life_cycle_destination`](../examples/loops/life_cycle_destination.json)
caller uses this rule for a specialization of `check_place_root`.

In both cases the reader checks the origin's symbol and signature, the
declaration and body tokens, the parameter list and both record
annotations. The two reference types must agree except for their IDs
and the read-only flag.

The [source check](../trusted/syntax.py) uses the recorded spelling for
that parameter in the declaration. It still compares the body with the
checked instance. The input layout and Wasm call checks retain the
read-only type. [Tests](../tests/node_origins.py) change the origin,
receiver type, annotations and source declaration.

At module replay, a generated predicate or cursor walk can use
the conditional proof of its origin if it is a leaf. The checker
rebuilds the entry from the archived contract with the instance's
field and slot bindings. It compares the entry in the member and
receipt, the generated guard, both quoted trees, the Wasm signature
and the entire function body. It checks the source from the archive.
The caller still has to prove the same entry condition. The transfer
does not cover a return summary or add a new top-level proof.

### Reusing a scalar return

[`cg_hoist_array_types_disjoint`](../examples/codegen/array-disjoint)
compares array element types before the compiler considers moving a
load. Both signed type IDs and the `cg_wide` flag are symbolic inputs.
The [decision](../src/ArrayDecision.bend) covers invalid IDs, the
slice/array distinction and element comparisons by kind, size,
nominal identity, integer width and signedness.
This result alone does not justify moving a load. The
[load check](passes.md#array-loads-moved-out-of-loops) finds a separate
reason for each loop in a given compilation.

The two size queries and two unsigned queries use the callee bodies in
the caller's own instruction tree. [ScalarCall](../src/ScalarCall.bend)
proves that a successful scalar projection selects a return with one
`i64` or Boolean and the original stack pointer. A trap, a different
stack shape or a pending memory edit cannot provide that evidence.
[CallPath](../src/CallPath.bend) restores pending operands and carries
the selected result through enclosing blocks. The proof checks that
rejoining the [instruction sequences](../src/ArrayResult.bend)
recovers the exact decoded tree. The split positions are specific to
the checked build. A change to the generated code can require a new
proof.

This proves the compiler's decision procedure under the existing
memory and ABI assumptions. A separate [pass obligation](https://github.com/mewhhaha/goose-formal/issues/118)
concerns which locations a store can change when a load moves.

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

The optimized Wasm proof assumes one exclusive, contiguous table.
The [projection](../trusted/capture.py) counts appends through nested
calls, counting repeated calls separately and taking the maximum over
returning branches. The receipt records the total byte requirement in
`reserved_row_bytes`. For more than one row it also records
`reserved_rows`. The [decoder](../trusted/wasm.py) limits the reservation
to 255 rows and requires the byte count to fit in u32.
The [kernel audit](../trusted/kernel.py) checks both reservation fields
against the captured count and physical stride and binds the reservation
to the machine inputs. A call returning an index and updated table must
publish at least one complete row. Each branch can publish up to the
reserved number. The returned row count must match the published
suffix and the cursor must advance by that count times the stride.
For example, the array operand constructor reserves three rows, then
appends either one identifier or an index node and two identifiers.
Unused capacity stays outside the returned table.

The arena cursor must start at the first free row. The length must be
able to increase by the full count without u32 overflow. The reserved
region, header length and cursor must be writable and disjoint from one
another, existing rows, scratch space and other live fields. The table
base must stay fixed and the forwarding list must be empty. Relocation
and writes to the original prefix are outside this profile.

An original descriptor still reads the original rows. For example,
[`operation_field_operand`](../examples/row_push/field_operand) compares
the field index against the old length and reads the signed i32 token
at byte 20 of the 64-byte node. The interpreter checks the address
stride and projects the original column without granting write access
to it. After publication, a reloaded descriptor can also address newly
appended rows by saved index.

The [interpreter](../src/Wasm.bend) checks each packed scratch row in
column order. It requires a full copy at the next free address, a cursor
advance of one stride and a length increase of one before publishing
that row. It then resets the scratch layout for the next append.
If the frame holds exactly the entire batch, each row starts at its
ordinal times the stride. Otherwise the interpreter expects the row at
offset zero. It checks every store and the copy source against that
slot, keeps the frame size fixed during construction and checks that
the whole copy fits. The [inlined parser](../examples/row_push/state_field)
uses offsets 0, 64 and 128. It stores the node kinds as i32 constants.

For a [record passed by value](../examples/row_push/arguments), the
second Wasm argument must point to a complete, live copy of the input
record, disjoint from the owner, table, arena metadata and reserved
row. The caller supplies canonical scalar bit patterns in declaration
order. These are ABI assumptions. The abstract input is a list of
field values. Only the declared ordinals are observed.

The same holds for a value beside the written record of a
[statement by statement](wasm.md) update. The caller must pass a copy, not a
row of a table that the function writes. No proved caller does so today,
because both readers refuse to hand a record value to such a function.

A record that is only read may be shared. Its address may be the one of
another parameter or of a table row, and the function must not write.

The [source projection](../trusted/capture.py) checks that the push
uses the second parameter itself and that its record type matches the
destination. The Wasm interpreter checks the source pointer, destination
address, column offsets, copy length, capacity, cursor and published
length for one packed row. The laws spell out all 14 fields of `Node`
and all 28 fields of `Type`. They cover the returned index, unchanged
prefix and appended row. They do not prove that a caller allocated a
valid copy or that arbitrary overlapping copies are safe.

A single scalar row can use a direct i64 store. Initializing a record at
the cursor through several direct stores remains unsupported. A result
requires the restored scratch frame and the correct final cursor.
Insufficient capacity faults. The [runtime tests](../tests/row_push.mjs)
also check the abort message and any row already published before the
abort.

A saved index contains the length at the time of the read and its
position relative to the original prefix. Bounds checks compare these
positions. Writes use the reloaded table base, the saved index scaled by
the declared stride, and the column offset. The offset may be added
explicitly or encoded in the memory instruction. Each i32 or i64 store
must cover a complete column of a published row. A saved address can
survive another append because the base is fixed. The
[`operation_member` proof](../examples/row_push/member) checks both
call contracts, both final rows, the original prefix and the returned
first index. Storage assumptions remain the caller's responsibility.

The [fixed expansion](../examples/row_push/expansion) and
[index](../examples/row_push/index) proofs check the synthetic flag
`2^34` along with the links. The [index backend](../examples/row_push/index/BACKEND.bend)
proves the source result with a symbolic flag exponent to avoid expanding
that number in unary. At exponent 34, Bend checks that the expression
tree equals the original capture. The execution theorem compares that
capture with the decoded Wasm using the concrete flag.

### Negative constants in i32 comparisons

The checker compares an i32 with a negated literal at width i32 but
leaves the literal itself typed i64. For each of the six comparisons
with an i32 entry parameter both captures take the low word of the literal.
The magnitude must be between 1 and 2^31 inclusive. The Wasm rule for
`i32.wrap_i64` keeps the same low word. Three
[equality examples](../examples/word_ops/words.goose) cover -3, -1 and
the lowest i32. Their checks reject a changed constant and the opposite
comparison. A zero-extended operand compared as i64 is outside the Wasm
rules, so that proof fails too. The [ordering examples](../examples/integers/integers.goose)
compare signed i32 values. The [result contracts](../examples/integers/plan.json)
for `>=` cover -5 and -1. At the lowest i32, the [law](../examples/integers/at_least_lowest/LAWS.bend)
requires `true` for every input.

Other operands can hold a compact bit pattern, including a global
constant, a local initialized by `(x as! u32) as! i32`, or a parameter
of a called function. When comparing such operands with `>=` against
a negative power of two, both captures sign extend the left operand
and keep the power symbolic. This lets the [writer](../examples/emission/const32/PROOF.bend)
check `v >= -64` even when its caller supplies a packed constant.
The [scalar law](../examples/integers/at_least_minus_64/LAWS.bend)
proves that the direct i32 comparison agrees with the writer's lower
bound for every wrapped input. A negative value passes exactly when
bits 6 through 31 are all ones. The [general proof](../src/SignedThreshold.bend)
shows that sign extension preserves this test. Nonnegative values
always pass.

An i32 function can also return a negated literal, with the same low word.

### Narrow and mixed-width integers

The [integer examples](../examples/integers/integers.goose) and
[signed arithmetic contracts](contracts.md#signed-arithmetic) cover
operations on operands narrower than i64 and between two widths. Both
captures accept exactly the types listed here, beside the i32, i64 and
unsigned forms described elsewhere.

| Source | Types | Meaning |
| --- | --- | --- |
| `a + b` | u8 | Sum modulo 2^8 |
| `a + b`, `a - b` | Two i32 operands | Check for signed i32 overflow before any widening of the result |
| `-m - x` | Negated literal with 1 ≤ m ≤ 2^31 and an i32 operand | Check at width 32 even when the literal keeps its i64 type |
| `a + b`, `a - b` | i32 and i64, in either order | Sign extend the i32, then check for signed i64 overflow |
| `a * b` | Two i32 operands without coercions | Signed product, a fault on overflow under the exact policy |
| `-a` | i32 | Zero minus the operand, a fault on overflow |
| `~a` | u8, u16, i32 | Complement of the bits of that width |
| `a \| b`, `a ^ b`, `a & b` | `\|` and `^` on i32, `^` on i64, all three on u16 | Bitwise result at that width |
| `a << n`, `a >> n` | i32 with a literal n from 0 to 31 | The left shift drops high bits. The right shift copies the sign |
| `a << n` | Two i32 entry parameters | Shift by the low five count bits and keep the low 32 bits |
| `a << n` | u8 with a u8 or i32 count, or a literal from 0 to 7 | Shift by the low three count bits and keep the low byte |
| `a << n` | i64 with an i32 count | Shift by the low six count bits and keep the low 64 bits |
| `a + b`, `a - b` | i64 on the left, u8 on the right | The byte is zero extended, then the i64 result is checked |
| Comparisons | Two i8, two i16 or two u16, or a small nonnegative literal on the right | Each operand is extended by its own sign rule |
| Comparisons | i64 with i16, i32 or u16, in either order | Compared as i64 |
| `as`, `as!` | i32 and u32, either direction | Preserve all 32 bits. A checked cast requires the high bit to be clear |
| `as` | i32 to u8 or u16 | Require every bit above the result width to be zero |
| `as` | i32 to u64, u64 to i32, u8 or u16 to i32, i8 or i16 to i64, i32 or i64 to i8 or i16 | The value, or a fault when the target cannot hold it |
| `as!` | i32 to i8, i16 or u64, i64 to i32 | Keep the low bits on narrowing and sign extend on widening |

For a negative literal on the left of i32 subtraction, the checked
readers validate its sign, shape and magnitude before retaining its low
32 bits. The source interpreter delays expanding the bits until the
right operand is known. The [conversion lemmas](../src/SignedOffset.bend)
prove that the guard and result are unchanged for either arithmetic
operation. In the Wasm interpreter, `i32.sub` pops the right operand
first. It can now consume a left operand represented by an all-ones
word or a 32-bit pattern after `i32.wrap_i64`. Other pattern widths trap.

For [u16 OR](../examples/integers/or_u16/LAWS.bend) and
[u16 XOR](../examples/integers/xor_u16/LAWS.bend) the Wasm interpreter
keeps all 32 result bits until the compiler's final mask. Each backend
proof shows that the low 16 bits agree with the pointwise operation on
the two u16 operands. With equal inputs OR preserves the word and XOR
returns zero.

The pinned checker masks shift counts by the operand width minus one
and wraps the result (`selfhost/checker.goose`, `T_SHL`). A shift can
discard signed high bits without an overflow fault. In the
[byte shift](../examples/integers/shift_u8/BACKEND.bend), the compiler
uses `i32.and` with 7 before `i32.shl` and with 255 after it. See
`cg_numeric` and `cg_normalize` in `selfhost/codegen.goose`. For a
[byte shifted by an i32](../examples/integers/shift_u8_32/BACKEND.bend),
the compiler first truncates the count to eight bits. This preserves
the low three bits even for negative counts. For example, shifting
`3` by `-1` gives `128`, and shifting it by `-8` gives `3`. For an
[i32 count on i64](../examples/integers/shift_i64_32/PROOF.bend),
`i64.extend_i32_s` preserves the low six bits consumed by `i64.shl`.
Thus −1 shifts by 63, and 64 shifts by zero. These new variable-count
forms require no range condition.

For an [i32 left shift](../examples/integers/shift_i32_32/LAWS.bend)
by an i32 count, both operands must be direct entry parameters. A global
or computed operand can instead be a compact bit list. This proof covers
ordinary words. A count of −1 shifts by 31, and −32 leaves the operand
unchanged. The result is taken modulo 2^32 even for signed operands.
Wasm's `i32.shl` masks the count itself.

Negative i32 constants can remain lists of bits in the source and Wasm
interpreters. The count needs only three, five or six low bits for
[byte](../examples/integers/packed_shift_u8/LAWS.bend),
[u32](../examples/integers/packed_shift_u32/LAWS.bend) and
[i64](../examples/integers/packed_shift_i64/LAWS.bend) shifts respectively.
For example, −5 gives counts of 3, 27 and 59. The three result laws show
that exactly the low five input bits survive. Wasm sign extension and
integer shifts check the width of the compact count before consuming it.
The i64 rule produces an integer directly, leaving the original-count
check for packed pointers unchanged.

The checked [u32 to i32](../examples/integers/from_u32/LAWS.bend)
conversion accepts values below 2^31. In the [opposite
direction](../examples/integers/to_u32/LAWS.bend) the input must be
nonnegative. Both conditions exclude the pattern `0x80000000`.
Both wrapping conversions preserve every pattern without a precondition.
The release instructions alone cannot distinguish these policies.
The extractor checks the destination type and its position relative
to `as`. Capture records the operation, operand and result types, and
the wrapping flag. A checked u32 to i32 cast also requires the i32
type node immediately after `as`, so clearing the flag on `as!` cannot
produce a checked cast. The independent syntax check compares the
recorded cast with the source, including the type and the presence of `!`.

A checked change from i32 to u32 accepts the low word of a wrapped
i64 only when that word is nonnegative. Large constants can remain
as lists of bits after the wrap. The [range proof](../src/CompactUnsigned.bend)
shows that testing whether all bits from position `k` up are zero
gives the same decision as comparing the decoded value with 2^k,
for every list and every `k`. At `k = 31`, the low word of 4294967300
is 4 and passes. The low word of 6442450944 has the sign bit set
and fails. The proof uses no bound on the length of the list.
Both readers check the operation type on the following comparison.
For example, the checked IR for two u32 operands must record u32
even though Wasm uses the same equality instruction for i32.

Checked narrowing to [u8](../examples/integers/packed_u8/LAWS.bend) or
[u16](../examples/integers/packed_u16/LAWS.bend) also tests the original
bits before truncating. For any bit list, the compact check gives the
same value or fault as the check on its decoded magnitude. The low word
4 fits both targets. The words 256 and 65536 fault when narrowed to u8
and u16 respectively, even though the emitted mask would leave zero.
A byte-sized result uses the scalar representation. A larger halfword
keeps its [zero-extended bit pattern](../examples/integers/packed_high_u16/LAWS.bend).
Decoding this representation preserves the value and the range check.
Wasm `i32.eq` compares all 32 bits against a zero-extended halfword.
The upper half therefore distinguishes 65536 from zero.
Both readers check the destination node and its position on the inner
`as! i32` and the outer `as u8` or `as u16`. The capture reader also
checks the type spelling and the `!` token. The compiler converts to the
requested type before converting to the expression result type. A stale
inner destination of u8 would turn 32769 into 1 before the u16 check.

For both `as` and `as!` from i32 to i8 or i16, the operand must be a
direct parameter of the entry function. The narrowing rules operate
on words. A global, local alias, callee argument or computed expression
can carry compact bits, so both readers reject those operands.

The [signed narrowing proof](../src/NarrowCast.bend) shows that the
source accepts a checked cast exactly when sign extending the low 8 or 16 bits
restores the original signed value. The contracts check this with a left
shift followed by an arithmetic right shift by 56 or 48. For an i32
operand, both captures first sign extend to i64 for the range check.
The [i8](../examples/integers/i32_to_i8/LAWS.bend) and
[i16](../examples/integers/i32_to_i16/LAWS.bend) laws cover success and
faults for all inputs. For example, −128 fits in an i8 and 128
fails the check even though both values have the same low byte.

Wasm uses `i32.extend8_s` or `i32.extend16_s` directly on an i32,
preceded by `i32.wrap_i64` for an i64. The [low-part proof](../src/Mask.bend)
shows why the source's intermediate widening leaves these low bits
unchanged. An out-of-range `as` faults in the source model and aborts
in the compiler's `--debug` mode. The non-debug Wasm truncates there,
outside the agreement contract.

For an i32 operand, `as! i8` and `as! i16` use those same release
instructions. The source keeps the low bits unconditionally. The
[byte](../examples/integers/i32_wrap_i8/LAWS.bend) and
[halfword](../examples/integers/i32_wrap_i16/LAWS.bend) laws give
the residue modulo 256 or 65536 for every input. The result is signed,
so both −128 and 128 become −128 under `as! i8`. Both readers check
the distance from `as` to the type against the wrapping flag. The trusted
reader also checks the spelling of the type and the intervening `!`.

An optimized build omits overflow checks on casts, sums and products, so those
functions need a contract that excludes the failing inputs. The proof
then covers only inputs that satisfy it. A [separate lemma](../src/NarrowSum.bend)
shows that the low byte of a 32-bit sum is the 8-bit sum.

For [i32 multiplication](../examples/integers/mul_i32/LAWS.bend),
`outcome` also covers inputs outside the contract. The source faults when
the product is below −2^31 or above 2^31 − 1. The
[range proof](../src/Product.bend) compares the product of the magnitudes
to the appropriate endpoint for each sign. Under
`["defined", ["i32.mul", "a", "b"]]` the source succeeds and the low
32 bits returned by `i32.mul` are the answer.

[The runtime test](../tests/integers.mjs) compares each compiled function
with exact integers around every type boundary. It checks every pair of
u8 operands for the byte shift, every byte with i32 counts around zero
and both signed endpoints, and every in-range input to the signed casts,
including the extension bits in the returned i32. [The mutation test](../tests/integers.py)
changes types and operators in the checked IR and edits the compiled bytes.
Every edit is valid Wasm and must fail in the execution proof. Forms
outside the table remain unsupported, such as u8 left shifts with a u32
count, i8 negation and i8 or i16 comparisons with a negated literal.

A read from a table can widen an i32 even without an explicit cast.
In `cc_field_index`, the result is i64. The proof splits on the two
index checks before it sign extends the field. A missing field and a
stored i32 with every bit set both return `-1`. The source represents
one as a literal and the other as a widened word. The
[lookup tests](../tests/layout_queries.py) distinguish the two and
check the adjacent case of a Boolean column in `cc_is_packed`.
Both functions have a result for every input in the model.

### Floating-point comparisons

The [comparison examples](../examples/floats/compare/compare.goose) cover
`==`, `!=`, `<`, `>`, `<=` and `>=` on two f32 or two f64 operands.
The readers require the checked comparison width to agree with both
operands. Mixed precision, implicit conversions and floating-point
arithmetic remain outside these rules.

For an ordered pair, the biased exponent and fraction together give
the magnitude order. This includes subnormals, the transition to normal
numbers and infinity. Two negative numbers use the reverse order. Of
opposite signs, the negative number is smaller unless both magnitudes
are zero. Positive and negative zero compare equal. A NaN in either
position makes only `!=` true, including comparisons with itself.

The source and Wasm interpreters share the NaN classification and the
order of bit patterns. Each reads its own comparison operator. The
[order proof](../tests/float_compare.bend) shows that the bit-list
comparison agrees with unsigned comparison of the encoded magnitudes
for any two equally wide fields. It also connects the bit-list tests
with the actual operations on both widths. The
[model tests](../tests/float_compare.py) check all six answers on
ordered and unordered inputs against the host. The
[Wasm tests](../tests/float_compare.mjs) pass integer bits through
a Wasm adapter so the host cannot change the payload of a signaling
or quiet NaN before it reaches the comparison.

The pinned compiler's [`cg_numeric_opcode`](https://github.com/mewhhaha/goose-to-wasm/blob/2ac92981326333b71a1e6b3c911c69171c149cca/selfhost/codegen.goose#L926-L935)
emits opcodes `0x5b` through `0x60` for f32 and `0x61` through `0x66`
for f64 in the order above. The mutation checks replace each opcode
with another valid comparison of the same width. The kernel must
accept the original body and reject every changed execution proof.

### Conversions between f32 and f64

`as f32` or `as! f32` on an f64 and `as f64` on an f32 act on bit lists in
[the source semantics](../src/Semantics.bend). Narrowing drops 29 or
more fraction bits and rounds to nearest with ties to even. A carry can
turn a subnormal into the smallest normal value or the largest normal
value into infinity. The capture and the Wasm rules for
`f32.demote_f64` and `f64.promote_f32` share this definition, so a
mistake in it would affect both sides. [A test](../tests/float_casts.py)
compares it with the processor on 437 bit patterns around every exponent
where the formula changes.

Wasm may choose the sign and payload when it converts a NaN. Both
conversions therefore fault on a NaN, and a proof needs the
[`ordered` precondition](contracts.md#writing-a-condition) or a path
that does not convert. The condition accepts only an f64, so a function
that widens an arbitrary f32 parameter cannot be proved yet. [Narrowing never creates a NaN](../src/FloatCast.bend),
so widening the result succeeds. The
[optimizer's helper](../examples/optimizer/float-value) uses both to
round a literal of type f32. Its contract allows a NaN for built-in
types other than f32. It excludes a NaN with an alias type, including an
alias of f64, because the contract cannot call the type query.

### Bytes of a floating-point value

`bytes_of` accepts one more argument: an immutable local array with one
f32 or f64 element. The source semantics reads it as the four or eight
bytes of the bit pattern, lowest first, as Wasm stores them. This is a
statement about the target, since the language leaves the byte order to
it. The stored bits include the payload of a NaN, so no condition is
needed. The array cannot be read in any other way, and both readers of
the source refuse one declared with `var`.

A loop over `0..n`, with n a constant from 1 to 16, is captured trip by
trip if its body only assigns to locals. [`float_bits`](../examples/floats/bits)
uses both to return the bits of an f64 as an i64.

### Large multipliers in signed products

A large immediate on the right of a signed 64-bit product can arrive as
a list of bits. The [source interpreter](../src/Semantics.bend) keeps
that list compact until the other operand is known. A zero multiplicand
always fits. For every other input, the same signed overflow test runs
on the value of the bits. The [product law](../src/Product.bend)
proves equality with an ordinary word operand for the overflow test,
the checked product and the wrapping product. The refinement proof
relates successful source results to their wrapping counterparts.

### Unsigned sums

The [word examples](../examples/word_ops/plan.json) prove each result
equals the mathematical sum modulo 2ⁿ for its fixed width. The width
parameter in the proof keeps the power symbolic. The equality fixing it
to 32 or 64 is part of the law. The Wasm rule for two 32-bit words applies
only to `Full32` operands. Frame addresses and table indices keep their
separate bounds and provenance checks.

The pinned build contains 59 typed `u32` or `u64` binary addition nodes
in the checked IR, including standard library expansions. Of those,
53 use operands of the same width. Six add a byte to a `u64` in the
decimal digit loops in `std.goose` (`parse_flt` and `significant`).
The byte is zero-extended before addition. The isolated examples cover
these operand shapes. Verifying their containing functions requires
separate proofs of the surrounding expressions and loops.

### Long sequences of field updates

A straight-line sequence of more than five field assignments to one
receiver can be split when a right-hand side includes a call or a
binary operation. The extractor emits `stage0_0`, `stage0_1`, and so on.
Each stage consumes the preceding stage's record. A fault stops the
sequence. The entry point and the law still refer to the full function.

For a large reduction, supply a `def translation` in `PROOF.bend` with
the same arguments and equality as the generated `law translation`.
Gooxedo uses it to transport the result to the independently captured
IR, then applies the usual preservation proof. This also works for
functions without loops. The kernel checks the original law in either case.

For example, [the round](../examples/cache/round/PROOF.bend) proves
the record after five updates, then the final value of all four words.
Unsigned 64-bit addition wraps modulo 2⁶⁴, including for `+=`.
The [machine proof](../examples/cache/round/BACKEND.bend) reconstructs
the intermediate locals and field values at a boundary in the actual
optimized instructions. Reconnecting the pieces checks that no instruction
or store was skipped. This establishes compilation of those updates.

The [word input](../examples/cache/word/LAWS.bend) reinterprets an
`i64` payload, updates two lanes around the inlined round and increments
the fifth field modulo 2⁶⁴. The [byte input](../examples/cache/byte/LAWS.bend)
requires `v < 256` for its natural-number argument. It proves the signed
addition of 256 fits and feeds the same word operation. The three
field-update proofs concern the behavior of these compiler routines.
They make no claim about the strength of the hash.

### Updating several slices of one record

[`opt_collect_fact`](../examples/optimizer/collect-fact/LAWS.bend) finds
a row through a table of hash slots, and then updates the row or stores a
new one. The signature lists `stores` as `[0]`: the first parameter is
the only record and the only thing written. This form is for a function
with a loop, a constructed row or stores into two slices. It calls no
query. Any other update of one record keeps its older model.

- The function can have one loop, a probe. An `i64` cursor selects a row
  in the loop's test, and only the last statement of the body moves it.
  The body can write only before it returns. The model allows one visit
  for each row and one more, in the source and in the Wasm run. A probe
  that needs more visits is a fault.
- A constructed row replaces an existing row one column at a time. The
  compiled code builds the row in its own stack frame and copies it. The
  Wasm model accepts the copy only if the stored cells fill the row
  without a gap.
- `+=` on an `i32` column is checked for overflow in the source. Every
  compound assignment reads the row again after the stores before it.
- An `i32` or `u32` argument enters both models as its low 32 bits,
  because that is what a store keeps.
- Two slices with the same row type could share rows, so the auditor
  rejects them. The callers must keep the record, its slice headers and
  the contents of its slices disjoint. `checkStores` in
  [receiver.mjs](../tools/receiver.mjs) checks those ranges before a call.

### Updating several records

A procedure can also write more than one of its record parameters, as in
the [node flag](../examples/codegen/scan-node-flag/LAWS.bend) and
[symbol flag](../examples/codegen/scan-symbol-flag/LAWS.bend) updates.
The signature lists in `stores` which of its record parameters are
written, counted from zero and without the other parameters. The
result pairs their final projections in parameter order, so it also
states which records a path leaves unchanged. Early returns yield the
records at that point. Later statements are repeated after each branch
that can return or that writes several records.

The [bounds sink](../examples/optimizer/bound_proven/LAWS.bend) stores a
node index into an `i64` slice of one record or flags the node in the
other. The element of an integer slice is its own row, at column zero.
Only a full slice of the sink leaves both the slice and the node alone
and requests a serial pass.

The element of a stored byte slice is one row as well, as in the
[region memo](../examples/codegen/scan-region/LAWS.bend). The function
writes one byte of the module's memo, or records a row in the worker's
patches. A byte slice that is only read stays one byte list.
A function that stores into a byte array cannot also read it. Another
field of the same type that is only read stays one view.

The kernel rebuilds the list's roles from the archive. Each assignment
must reach its field or row through a parameter of the record it
changes. All record parameters must refer to different structs. A callee
that itself writes several records, a loop in the function's own body and
an append are outside this model. A single written record has
[its own form](#updating-several-slices-of-one-record) with one loop.

In the Wasm model each written record has a separate state, and every
pointer carries the number of its record. A load, store or address
calculation runs with only that state. Reading or writing one record
through the pointer of another traps. This relies on the callers'
separation: the records, their table headers and all live payloads must
occupy disjoint regions. `checkStores` in
[receiver.mjs](../tools/receiver.mjs) checks those ranges before a call.

### An exclusive slice next to a record

A function can take a mutable record first and an `i64[:]` second,
followed by scalar `i64` inputs. The record's observed fields must be
scalars. Both arguments must be written, but any one path may leave
either untouched. The two readers bind each indexed assignment to the
same slice slot. A subsequent read therefore sees the revised row.
The result pairs the record projection with the final table. Only
column zero is used, and the length never changes.

The [event preparation proof](../examples/lists/prep-event/LAWS.bend)
checks the source's signed comparison before imposing the bounds and
increment checks. A full slice sets `overflow` even if the old count is
the largest signed word. An attempted store needs an in-range index.
On that path the high and low halves of the event come from the low
32 bits of the tag and identifier respectively. Every other row and
the previous overflow bit are preserved.

The two arguments must use disjoint storage. The receipt records the
required ranges. Replay reconstructs the slice role from checked rows
and checks its caller obligations again, including in kernel-only mode.
See the [machine check](wasm.md#an-exclusive-record-and-an-i64-slice)
for a way to test those ranges on a live instance.

### Read-only slices of records

A `const T[:]` parameter whose element is a packed struct is a table on
its own. The model receives its rows as a list, with one cell for each
declared field. The signature lists the slice in `row_slices` with its
stride and the columns that the function or its callees read. The kernel
rebuilds that layout from the archived declarations and compares it.

On the machine side the slice is one packed i64, with the length in the
high half and an address below it. The proof covers every address. The
receipt states what a caller has to supply: the rows are in linear
memory, end by 2^32 and hold in-range bit patterns at the observed
offsets. A walk along a link has one trip for each row and a final one,
[the same limit](contracts.md#paths-in-either-direction) in Goose and
in Wasm. The walk has to be in the function itself, not in a callee,
and has to bind the row before it reads a field. A writable slice of
records is not modelled.

The same rules hold for a slice of `bool`, `i32`, `i64`, `u32` or
`u64`, listed in `integer_slices`. Each element is a row of one column,
and the caller supplies 0 or 1 in every `bool` byte. The compiled code
can compare two such bytes directly, so another value would differ from
the source.

A slice can stand beside a record reference, as in
[`life_isl_enc_cls_ord`](../examples/slice_queries/class_ordinal/LAWS.bend).
A caller may pass a view of a table that the record holds. The model
keeps the rows that the slice had on entry, so the function and its
callees must not write to any record, buffer or table. The capture and
the kernel's audit both refuse a write in the captured terms. They also
refuse an `i64&` parameter beside such a slice, because a caller can lend
one of its elements. A loop over the slice needs the record to come first.

A negative `i32` module constant can be returned, widened, added or
tested for equality. An ordering test against one is a fault in the model,
so a function with such a test cannot be proved yet.

### Writing consecutive instructions

[`cg_wire_advance`](../examples/events/advance/LAWS.bend) and
[`cg_sp_node_ptr`](../examples/events/node/LAWS.bend) write a fixed
sequence of instructions through one code generator record. Some callees
receive the whole record and may add an event, such as `cg_get`. Others
receive only its code buffer, such as `wa_const`. Each event holds the
code length at its own call, so the law fixes the order of the calls.

The result is the caller's record with the final code and events. The
kernel finds the parameter a call writes from the captured declarations,
wherever it stands in the argument list. It rejects a call whose
destination is another record or field, a changed field list and a changed
callee role. Loops and a caller that writes a second record are outside this
model. Branches, returned numbers and other fields have
[a rule of their own](#procedures-on-one-record).

In the Wasm model a call that takes the record runs on the record, and one
that takes the buffer runs on the buffer alone, including the bytes the
optimized caller has already written itself. The buffer goes back into
the record before the next call. The model assumes what the caller of the
function must provide: the record, its table headers and the live code and
events are disjoint, and both tables have room for the whole sequence.
Growth is not modeled. The receipt lists both assumptions.

[Runtime tests](../tests/emission_calls.mjs) compare the real memory with
independently encoded instructions and events. The [rejection
tests](../tests/emission_calls.py) change operands, opcodes, destinations
and the order of calls.

### Procedures on one record

[`cg_end`](../examples/events/end/LAWS.bend) writes the end of a block and
drops the innermost label. [`cg_begin`](../examples/events/begin/LAWS.bend)
opens one, stores a new number for it and returns that number. Such a
function writes one exclusive record and
runs its statements in order. A statement may be a call that writes code,
a push or a pop of an i64 table, an update of a scalar field, an
immutable i64 name or a branch. The function may return early, also from a
branch inside a branch, and it may
return one number. Its value is the record that it leaves. Loops, a mutable name
and an assignment to a table element are refused. Both readers of the
checked IR apply the rule on their own.

A call that writes code may also stand inside an expression, on the right
of `&&` or `||`, or in an argument. It becomes a step of its
own before the statement. An operand that Goose evaluates before the
call is read before it, so it keeps its old value. That holds for a whole
operand, also if it contains such a call itself. A compound assignment
such as `f.depth += next(f)` is refused, because Goose loads the old
value first. A call in an index or in a value `if` is refused too, and so
is a slice before a call.

Records of other types may stand before or after the written one, as in
[`cg_mark_publications`](../examples/events/publications/LAWS.bend). The body and
its callees may only read them. The signature names the position of the
written record. The source reader finds it from the edits, and the kernel
checks that the record is exclusive and that no table of another record
grows, shrinks or is stored to. With a wrong position the stores would fault, since
`run_beside` marks all other records as read only. Every store through
such a record or one of its rows faults, and so does a callee that gets
one in the place of the record it writes. The model assumes that the
written record and its tables overlap none of the others. The receipt
lists this, and the caller has to establish it.

A function that writes several records one statement at a time also rests on
[reach.py](../trusted/reach.py). The machine lists the fields of these records
one after the other, so an address that runs over the end of one record
would show the next one. The Python check refuses code that computes such an
address. The kernel doesn't see it. [wasm.md](wasm.md#several-written-records) describes it.

The compiled body holds several parts of the record at once: the code
buffer, a table that grows, one that loses a row, or the scalar fields.
`run_procedure` in [Wasm.bend](../src/Wasm.bend) opens one of them at a
time and puts it back before the next. A plan beside the quoted code says
where the parts change and which part each callee borrows. The plan is not
trusted. The runner faults when an instruction touches memory outside the
open part, so a wrong plan makes the execution law false. It also faults

- when a pointer to a row is used as a pointer to the record, in a store or
  as an argument;
- when a branch or the end of a block would lose an operand;
- when the scratch pointer moves while a table loses a row;
- when a call pushes on another table than the one its caller expects;
- when a call writes an output stream, which the record cannot show;
- when a call needs more scratch bytes than the receipt states. Any body
  that uses the scratch pointer counts for at least 48.

A record field describes a table by its rows. The runner refuses a
procedure that returns the table header address or the packed pointer
and length as its numeric result. Two tables with identical rows can
have different addresses. Extracting the length alone is supported.

The free bytes, the free rows of each table and the scratch bytes are
assumptions, and the receipt lists them. The kernel checks that they
concern only the fields that can grow. It derives the popped tables and
the written fields from the captured statements. The free rows may exceed
what one run needs, because the count adds up branches that exclude each
other. Growth is not modeled.

[Runtime tests](../tests/procedures.mjs) reserve exactly what the receipt
states and compare the whole page. The [other tests](../tests/procedures.py)
compile edited sources that both readers must refuse, [hide
effects](../tests/procedure_attacks.py) from the runner, change the audited
evidence and single instructions, and run
[compiled bodies with wrong plans](../tests/ProcedureCases.bend) beside
the same bodies with an honest plan. For [random
procedures](../tests/procedure_sources.py) the captured source must give
the record that the compiled program prints, and so must the model of the
second reader.

#### Functions that write no code

A function that the older shapes refuse is read by the same rule, one
statement at a time. Then the record needs neither a code buffer nor a list
of events. A statement may also

- push a row with several columns, or a scalar row of another width;
- assign a column of an existing row, also with `+=` and `|=`;
- name a row of a table through a `const` or a writable borrow;
- return or name a Boolean, i32, u32 or byte.

A name for a row stands for the values that the row had at its declaration, as
long as nothing in the function, or in one that it calls, assigns to a row of
that type. Otherwise the source model keeps the index of the row, after a check
that the table has it, and each read through the name goes to the row as it is
then. This is how [`follow` and `share`](../examples/live_rows/rows.goose) read
a row after a call or after a store through another name. A store through a
name changes the row at its index. The table may get more rows while the name
is in use. Both readers refuse a function that names a row this way and gives
an array of such rows to a built-in call other than `push` and `len`, also in a
function that it calls: without the row, the model has no value, and a proof
would say nothing about the code that follows. They refuse a loop that writes
through a name from outside it, and a call that takes the name. They also
refuse a call with an effect inside a pushed row or in an assignment to a row,
because Goose takes the address of the row first.
The captured evidence marks such a function with `steps`. The kernel derives
the pushed, popped and revised tables and the written fields from the
captured statements again, and compares them.

One form of update combines a store to an exclusive `i32[:]` with a
push to a separate `i32[>..]&`. It takes one record and an i32, returns
no scalar, calls no other procedures and needs at most one new row. Any
other observed table must be an i32 slice used only for its length.
The [kernel](../trusted/kernel.py) checks the receiver of the element
assignment and requires exactly one reserved row for the vector.
The [dependency writer](../examples/step_writers/opt_collect_dep_val.json)
cannot read a `const` slice of i32 beside these updates.

Its [caller](../examples/step_writers/opt_collect_name_owner.json)
can read one such slice. The two records in this case have different
types. Only a single call can write the second one. The caller has no
assignments of its own. Both readers check the fields used by the
callee against its body, because its projection also contains fields
used only by the caller. The map must be absent from the fields the
callee uses. As with other read-only slices, its rows must be disjoint
from the writable rows and remain constant for the entire call.

[`opt_collect_name`](../examples/known/opt_collect_name.json) has a second
read-only slice, `nodes`. The two calls write the same record. The
first can change the dependency storage and the second can update
`facts`, `entries` and `slots`. Both can set `overflow`. The only table
the two calls share is `slots`, and the dependency writer reads just
its length. The reader checks this in the writer's body. It also checks
the fields lent to each call, and that neither wrapper stores directly.
The probe must leave both read-only slices out of its inputs and results.

The first call and its dependency writer are inlined. The second uses
[the fact collector's own proof](#calls-that-use-the-called-functions-own-proof).
The caller checks all three entry conditions. The
[probe induction](../src/ProbePath.bend) shows that the condition for
the node's symbol agrees with that for the argument passed to the probe
after the dependency update. It uses equality of the slot and entry
tables, `used`, the symbol and the call increment, without requiring the
rest of the record to stay unchanged.

A local variable without `var` can also hold a copy of a row, as in
[`opt_snap_discard`](../examples/step_writers/opt_snap_discard.json). It keeps
the old values when the row changes later. Both readers refuse a second
assignment, a reference to the copy and a call that takes it.

The compiled code copies such a row to its stack frame. The part `Holding`
accepts one copy of exactly one complete row, from the start of a row that
exists. When the part closes, every local that led into the frame only leads
to the copied values, and frame addresses on the operand stack are forgotten.
No instruction that follows may read the stack pointer, also not in a block.
The same holds for a function that is called, unless the plan runs it with
parts of its own. Such a call may ask for the pointer while the pointer
still lies above the copy. The runner checks when the part closes that the
copy ends there, so the frames of these calls lie behind it. Once the code
moves the pointer back, nothing that follows may have a frame. A function
with its own proof counts by the stack that its proof states. So no address
is left that a store to the
frame accepts, and the copy stays as it is until the end. One function can
hold one copy. As with other frames, the frame must lie apart from the record
and its tables.

An address into the frame that lies behind the copy stays an ordinary one, so
the function can still use the rest of its frame. The runner compares each
such address with the end of the copy when the part closes, and no part that
follows can lower a frame address. An address that is computed from the copy
becomes ordinary again once it reaches the copy's end.

A local variable can hold a new row too. It can start as a literal such
as `let x = Row { ... }` in [`life_summary_insert`](../examples/compiler.json)
or as a `var` copy of a row whose fields the function sets later. These
fields can include Booleans and numbers, including a two-byte unsigned
index such as `Token.source` in `check_name_literal`. Goose packs the fields
of a row, and the readers refuse a row with a gap. A branch that sets a
field takes the rest of the function with it, so each path has its own
values. Both readers refuse a second assignment to the whole variable,
a change of a field with `&=` or `^=`, a change inside a loop, a reference
to the variable and a call that takes it.

An immutable record literal may end in one more record of plain fields.
In `check_push_function`, the last field of `CheckActive` is a
`CheckFlowMark`. The local keeps that record as one value. A push or a
whole-row assignment reads its six fields in order into columns 1 through
6, after the function node in column 0. The independent layout check
derives the offsets from both declarations. Requiring the record to be
last preserves the column numbers of every other field. The
[tests](../tests/step_sources.py) also use a Boolean between two numbers
of different sizes, and exercise both appending and replacing a row.
The separate rule for returning a record is unchanged.

The compiled code builds such a row in its stack frame, or changes the copy
there. `Holding` takes these stores as well. A store has to hit exactly one
column of the kept row, with the width of that column, and gives a new list
of values. When the row is copied to a table, the runner reads the values
from this list, only if the copy starts at the first byte of the kept row,
has its full size, and every column has been stored before. The replay check
derives again that each such copy names a local with a row of that type. Which
one it is follows from the source model, which both readers have to agree on.

The compiler builds the `CheckActive` row with one i64 store at frame
offset zero, then a 48-byte copy of the value parameter at offset eight.
`Holding` accepts that copy only after a single i64 in the saved frame.
The source must start at the beginning of a read-only record, whose
packed fields must account for the whole, nonempty copy. The destination
must immediately follow the i64 and the combined row must fit the frame.
The interpreter keeps the first word and shifts every copied field by
eight bytes. As with other value parameters of a writer, the caller must
keep the copy apart from the written record, its tables and the frame.

[`check_name_literal`](../examples/row_push/name_literal.json) copies a
32-byte token, replaces its kind and derives its text range from two
four-byte fields in that copy. An integer can replace an existing byte
field using its low eight bits. It cannot create a new column.
A four-byte load must start at a four-byte field and stay inside the
copy. The [machine tests](../tests/RecordCopies.bend) cover a word after
an unaligned halfword, overlapping stores and a load before the row.

The token index must be in bounds, the signed subtraction must fit and
the old token count must fit in the new node's token field. The caller
supplies room for one token and one node. The function pushes the token,
calls `new_node`, then changes the new node's type. The [runtime test](../tests/name_literal.mjs)
also checks the state when a reservation is short. If only the token
fits, its append is visible before the second call aborts.

The compiled run may hold the scalar fields and the existing rows of all
tables at once, as the part `Cells`. A store has to hit one column of one
existing row, with the width of that column. The length of a table and the
address of its rows cannot change while this part is open. The model
assumes that scalar fields, headers, rows and allocator metadata are
pairwise disjoint, and the receipt lists this. A store with a constant offset
counts from the address on the stack, and the sum has to be the start of a column.

The compiled code can compute the address of a row once and use it after a part
has closed. The plan then opens the next part with `Retain`, which keeps such an
address in its local, and nothing can be read through it. Only the part
`Borrowing` takes it from the local again. It first compares the index with the
number of rows that the table has now, and faults if the row is gone. The
address is still right then, because a receipt assumes for each table that grows
that its base stays where it is. A new round of a loop forgets these addresses.

The part of a push can also read a row of another table through a kept address, as
`record` does in the [example](../examples/live_rows/rows.goose). When this part
opens, the address takes along the rows that the other table has now. A read
compares the index with their number, and the row size with the size that the
address was computed with. No store in this part can reach another table, so these
rows stay the same until the part closes. The address then drops them, and the next
part has to look again. An address in the table that grows gets no rows, so the
part cannot read through it.

The part `Reading`, which changes no table, reads through a kept address in the same
way. Here every table that the function can write shows its rows.

A row can also belong to a record that the function only reads, next to the record it
writes. The receipt already assumes that these records and the rows of their tables lie
apart from everything that the function writes. So a loaded address of such a row keeps
its values in all later parts, as the address of the record itself does, if it is
the address where the row starts. The code can copy the whole row into the frame.
It cannot store through that address or pass it as the record itself.

A store can also change an `i8` column of an old row, as in `retag` of the same
example. The runner stores the value's low byte, and only into a column of
bytes: a column of flags is read as zero or one, so it takes nothing else.
Both readers accept only the name of an `i8` or an `i8` column as the value.

A push can write the columns of a new row directly into the space that it
reserved, without a copy in the stack frame. The runner takes these stores only in
the order of the columns, each with the width of its column. The last one has
to end where the row ends, and the row counts only after it. Once the first
column is stored this way, the runner refuses a copy into the same row and
a column of it in the frame.

A condition whose arms call or change different parts has a plan for each arm.
The [open part](../examples/known/calls.goose) decides the condition, as in
`open_row(b, i, first) || open_row(b, i, second)`. Both answers are run. Each
arm starts with an empty stack and ends with one value if the condition
gives one, or else with none. What waits below the condition keeps its
numbers and the address of the written record, but nothing that was read through that address.
The address of a row is forgotten, since a push in an arm can move the row. Only a
row of a record that the function just reads keeps its address. A branch may leave an
arm of a condition without a value, and may leave more blocks from either kind.
The runner faults on a branch to the end of a condition with a value.

A byte field can get a whole slice at once, as in `p.messages.append(message)`.
The slice has to be a parameter of the function, or one that a caller hands
on unchanged. The buffer then needs as many free bytes as the slice is
long. The kernel derives that sum from `appends` in the evidence, and the
receipt states it and that the slice lies apart from everything written.

A parameter after the record can be one of the record's own growing
tables, as `dest` in `record_diagnostic(p, p.warnings, ...)`. Then `p` and
`dest` lead to the same rows. Both readers treat `dest` as another name for
the field, so the model never holds two versions of the table. The
first call in the program decides which field that is. The evidence keeps
it as `same`, the receipt says that the theorem covers no other table, and
the kernel checks that every captured call passes this field of the record
it lends. Two calls in one graph that pass different fields are refused.
A caller can pass another field than the one in the callee's own proof, as
`warn_at` does with `p.warnings`. That proof then says nothing about the call.
The caller's proof runs the callee's body on the field that it passes, so it
covers the call. The module check counts such calls as `other_table` and asks for
no call condition there.
In the compiled code the parameter and the field are two ways to the
address of one table header. The theorem takes this address for both.
When a part opens, the plan can let a local that holds the address of a
header read the field again (`Rebind`). The runner compares the two
addresses first and faults if they differ. A local keeps only the address
between two parts, never the rows. [Tests](../tests/table_parameters.py)
run a compiled function with wrong plans, addresses and instructions.

A statement that writes nothing but changes locals is read as one value. It
may be an assignment to a `var`, a loop, or an `if` around them, as the search for
an earlier entry and the count of lines in `record_diagnostic`. The value
holds the locals that change, and a flag with the answer if the statement
can return. Both readers refuse a push or a call with an effect
in such an assignment or `if`. The loops follow the [general rule](#read-only-functions-with-any-loops) and so
do the loops of the callees, also those that a loop calls in each round.

Such a loop can also store to scalar fields and to existing rows of the
written record, as in [`life_fp_map_clear`](../examples/compiler.json). The
value then holds the changed fields too, each one apart, so what the loop
leaves alone is the same behind it. Both readers derive that list of fields
from the assignments in the loop. They refuse such a loop if the function writes several
records, or if the loop returns a value. A `for` loop over a table copies
its row at the start of each round, so a store to that row does not
change the copy.

In [`lin_fresh_remove`](../tests/fresh_remove.mjs) the source scans the
original rows of `linear_fresh` once. It copies each retained word to
the write cursor. The limit is the original length plus one, including
the exit test. The last statement resizes the array only if it got
shorter. The compiled body of that conditional still contains the fill
loop for growth. The capture and kernel recognize a single resize call
inside a final `if` with no `else`, including an implicit return wrapped
around the `if`. They mark the fill after the scan. The fill has no
source rounds to spend, even when the conditional is skipped.

The [checks](../tests/fresh_remove.py) reject a wrong limit, a reordered
fill and changes to the scan, write cursor, resize guard and published
length. The [entry condition](../examples/loops/lin_fresh_remove.json)
allows any length for a negative node, which returns immediately.
For other nodes the length must fit a u32. The
[compaction proof](../examples/checker/linear-fresh/PROOF.bend) shows
that the read cursor plus the number of unread rows stays equal to
the original length. The write cursor never passes the read cursor,
so each store is in bounds and the final resize can only shorten
the array. The proof gives the entire resulting table. The usual
storage assumptions still apply to the compiled code.

[check_logical_capture](../examples/checker/logical-capture/LAWS.bend)
increments the flow clock, stamps each retained variable, and compacts
the narrowed prefix while appending symbols to the caller's list.
It publishes the new count and leaves the rest of the table allocated.
Its [entry condition](../examples/checker/logical-capture/conditions.json)
checks the clock increment on every call. A positive count also needs a
valid prefix of variable indices, a negative or valid old list tail, and
room in the signed list count for a push per input. The condition makes
no demands on the unused suffix.

The [proof](../examples/checker/logical-capture/PROOF.bend) uses the same
entry walk at two cursors. The read cursor advances every round. The
write cursor advances only when a row is retained. It cannot pass the
read cursor, so a store cannot change a future index. A successful push
gives the new tail an index inside the extended work table. These facts
also show that every pushed row meets the condition of
[check_list_push](../examples/links/checker/conditions.json).
The [tests](../tests/logical_capture.py) check both output records,
including previously linked items, duplicate rows and the unused suffix.

The [read table rebuild](../tests/read_rehash.mjs) first sizes the bucket
array. Its loop `while 2 * count <= l.reads.len { count <<= 1; }` has no
moving subscript. Both readers use the number of input rows plus one as
its limit, as they do for the subsequent scan. The machine also has a
loop between them to fill the bucket array with -1. The capture marks
it by the field of the filled array. The kernel checks the position and
field against the checked statements. `W.Kept` leaves that loop for the
resize rule to check, without consuming either source limit. When a
procedure sets a local to an i64 shifted left by one, the machine keeps
the low 64 bits as a number. The [shift checks](../tests/read_rehash.py)
prove the result for arbitrary input words and exercise the separate
shift by 32 used when packing a pointer.

Each round of the scan borrows a row, computes its bucket, then rewrites
a link in the same row. The [readers](../tests/read_rehash.py) allow this
only when any use of the borrow is in the next statement, an immutable
integer or Boolean binding with no effects. The sizing loop keeps a
second version of the record for the scan limit, so both readers apply
this restriction even to a live index. An ordinary loop with one version
can save a checked index and use it to read the updated row.
The theorem covers the projected fields of the rows. The runtime test compares
the whole memory, including the answer byte of each row. This rebuild reads
the original rows directly.

The [read rehash proof](../examples/lifetimes/reads-rehash/PROOF.bend)
assumes the input length is below `2^31`. It checks that the bucket
count is a positive u32 and establishes the helper's positive-count
condition at each call. The [result](../examples/lifetimes/reads-rehash/LAWS.bend)
follows both tables from the initial fill. It preserves the previous
bucket head in the current row before publishing its index.

A loop can keep a borrow while it changes a different record. The row
must come from a direct field of an unwritten parameter. Both readers
also check for assignments to this row type in the function and its
callees. For example, `check_has_format_hooks` scans `Program.symbols`
while updating the checker. The [reader tests](../tests/read_rehash.py)
cover both argument orders and reject a borrow from the written record.

The [list table rebuild](../tests/list_rehash.mjs) doubles a size until it
exceeds twice the next list count. It copies the old slots to an empty
local array, clears the table, fills it and scans the copy. A collision
starts a second loop that probes the new table. Each of the three source
loops has a limit of one more than the number of input slots, independently
of the count or the size of the new table. The
[entry condition](../examples/lifetimes/list-rehash/conditions.json)
bounds the count and the number of occupied rows separately. The
[probe proof](../src/ListProbe.bend) checks at most one more slot than
the number of rows already copied. It allows wraparound and a completely
full result. The [result theorem](../examples/lifetimes/list-rehash/LAWS.bend)
tracks the original count and the three fields of each copied row.

Both readers require a single whole-table append into a fresh local and
a single final scan of that local by value. The checked syntax includes
the declared element type. The [machine](../src/Wasm.bend) keeps the
snapshot only after a copy from this table, into a newly opened channel,
using the byte count for 16-byte rows. It checks publication of the
cursor and length in that order. The channel must be free, disjoint from
other storage and large enough for the copy. The kernel checks the
`table_snapshot` reservation against the opening instruction. Even a
kernel-only replay rebuilds the caller obligations and checks the
reservation. The first 24 bytes of the frame hold the local header.
The next 16 hold one scanned row and the last 16 hold the draft for the
fill. Each replacement must copy a complete row. A continue may restore
the current channel depth. At the end the code must restore the incoming
depth and the frame.
The [machine checks](../tests/FitCases.bend) distinguish these depths and
refuse stale cursors, early publication and reads after release.

The [summary slot reservation](../examples/lifetimes/summary-reserve/PROOF.bend)
can skip the copy. Before any channel opens, the high half of the inline
table header supplies its original length to the signed i64 comparison.
On the early return path the machine accepts only a restoration of the
saved channel count with an otherwise empty stack and the original
56-byte frame. It keeps every input field, then requires restoration of
the frame. Tests cover the strict comparison, stale channel counts,
shortened frames and attempts to take this exit after opening a channel.

The [span](../examples/lifetimes/span-rehash/PROOF.bend) and
[typed](../examples/lifetimes/typed-rehash/PROOF.bend) rebuilds copy
12-byte rows. The original inline table determines the stride, either
12 or 16 bytes, and the frame must hold the 24-byte header and two rows.
The model checks the exact byte count for saving and replacing a row,
the offset of the second temporary row and the restored frame size.
The shift by four for a 16-byte stride cannot stand in for multiplication
by twelve. A mixed-width scan or an unknown stride traps.

A round may also add rows, or call a function that writes to the record, as
[`cg_branch`](../examples/reported.json) does when it finds its label. The value
then holds the written records as a whole, and a return in a round leaves with the
flag, the answer and the records. The evidence says -1 where a loop can add any
number of rows. The theorem still names the free rows that it assumes, so it says
nothing about a run that finds fewer of them at the start of some round. A called
function that is known by its own proof must add a fixed number of rows.

A compiled round can need several parts of the record, one after the other. The plan
step `Turns` runs such a loop. It takes the copies of the body apart one by one and
gives each round the same plan. Between two rounds no part is open, the operand
stack is empty, and each local that the last part tied to the record is unknown or
holds the record's address again. A loop of this kind can't run inside another one.
A row that was held in the frame before the loop stays readable in a round whose plan
never opens the frame. In any other round the old contents are unknown. A round
whose plan opens `Holding` through `Switch`, `Retain` or `Rebind` can overwrite
the copy from the previous round. When that round starts, a local pointing inside
the old copy becomes an ordinary frame address. No operand below the loop keeps
the copy. In the [frame test](../tests/loop_turns.py), the same address reads
one after the second write, even though the first write stored zero. A call
can precede a write by the caller, but the callee uses its own frame.
Too few copies, too few steps or a plan that doesn't fit the code fault.

Each round of such a loop starts with the free bytes and the free rows that were there
when the loop began. So the theorem assumes that room for every round, and it says
nothing about a run where a later round has to make room first. The receipt lists
this assumption, also where only a called function has such a loop. A table that got a new
length since then is left out: it only has the rows of its new array.

If the function pushed rows before the loop, as `life_depth_note` does, the
limit of the loop is the length of the table at the start plus one for each
push statement in front of it. The compiled loop is given the same
sum, because its limits are read before the run starts.

`W.run_looped` runs the compiled body. It copies each loop as often as its
limit says before the run starts. The limits of the stack and of the runner's own turns
come from the original body. A callee gets four turns for each step of its plan,
because its code already holds the copies, whose number depends on the inputs. The rounds
of a loop are copies of one body, so the stack that a callee needs is that of
one round. This relies on the module being valid Wasm, which the proof run
checks first. A limit that is too small faults. The limit of a loop over a slice
in a callee is given by the checked function: the length of its own slice
parameter, or of the text that the slice is part of. A helper can also
pass on a fixed text. In that case the limit counts the bytes of the
decoded literal and one last test. A wrong choice loses a proof and
cannot make one, so the capture may take it from any call.

The part `Reading` holds the record while nothing in it is written. The
frame can then keep a copy of one row, as `for d in rows` makes it. A store to
the record, to a row or to its bytes faults, and closing the part returns
every field as it was. Views and copies do not outlive the part.

[Adding a statement kind](statement-kinds.md) lists what a new statement needs.

### A number as an output

[`cg_const_divisor`](../examples/step_writers/cg_const_divisor.json) and
[`cc_const_scalar_elem`](../examples/step_writers/cc_const_scalar_elem.json)
return a Boolean and write a second result through `i64&` or `u64&`. The
capture reads such a reference as a record whose only field is the number,
so everything about writers of one record holds for it. The theorem gives
the number after the call on every path, also where the function returns
without a store. The receipt assumes that the number overlaps none of the
records that the function reads. The kernel takes the width from the type
of the reference and refuses a record of this form in any other rule.
A function with two such outputs is not covered.

These functions also change local variables. A store to a local rebinds its
name, and a branch that stores to one carries the rest of the body with it.

The model lets a `u64` difference fault when it borrows, with two exceptions
that wrap as in the machine: a shift count, of which only the low bits
matter, and `0 - x`, which Goose code uses for the negated word.

### Updates of one record in any order

[`life_clear_kills`](../examples/record_writers/life_clear_kills.json)
and [`life_assume_link_nc`](../examples/record_writers/life_assume_link_nc.json)
set scalar fields of one record and fields of existing rows in its tables.
Stores, immutable names, branches and early returns may come in any order.
Every statement is applied to the record that the statements before it
left, so a later read sees an earlier store and a name keeps the value from
its own line. Pushes, loops, a second writable record and a name for a row
are not part of this rule. A function that returns a value beside the
record may store only scalar fields.

The model gives every table rows of its own. Two reference fields of a
record may name one array in Goose, as in `Rec { xs: q, ys: q }`, and a
store through `ys` then changes what `xs` reads. The theorem does not cover
that. It assumes that the receiver, every table header and payload and
scratch are pairwise disjoint, and the receipt says so. `checkReceiver` checks
these ranges for a record in memory, and the engine tests below confirm that
it refuses a shared array.

A constant such as -1 stays in a compact form until something reads it,
because Bend writes numbers out in unary. `S.replaced_by` stores such a
constant, and `RowEdit.same` proves that it gives the same table as a store
of the number itself. [Store tests](../tests/StoreWidths.bend) check that
an instruction which covers less or more than the field at its address is
refused.

These functions have generated proofs (`"auto": true`). The generator is
not trusted. It proposes rewrites from [RowEdit.bend](../src/RowEdit.bend),
and the kernel checks the finished proof. Most of these functions need an
entry condition, because a missing row or an overflowing counter faults.
[Small functions](../tests/record_writers.goose) cover two equal indices, a
name read before its field is overwritten, a branch that falls through and
an early return. [Engine tests](../tests/record_writers.mjs) run the compiled
functions beside the same updates in JavaScript and compare the whole page.

### Passing a growing array

A parameter such as `const u8[>..]&` or `Row[>..]&` holds the address of
the array's 24-byte header, not of its elements. Both projections treat it
as a borrowed record whose only field is that array, at offset zero. The
rules for a [table inside a borrowed record](#saved-indices-and-table-updates)
then cover its length, its element reads and its header loads.

[`life_set_kept`](../examples/lifetimes/kept/LAWS.bend) is the first
example. The kernel rebuilds this one-field record from the archived
reference and array types and rejects any other size, offset or element
type. The array may only be read or passed on to a helper that reads it.
A void function that starts with a `u8[>..]&` still treats it as an output
buffer, and pushes, stores and resizes through an array parameter are not
covered here. The model assumes a valid header and live elements, as it
does for an array stored in a record. When the function also writes to a
record, that record must not overlap the header or the elements. Goose
does not enforce this: `f(rows[0], rows, i)` compiles, but it is outside
the proof. The receipt lists the assumption.

The [rejection tests](../tests/array_argument.py) change the evidence, the
initial state and the compiled code. The [runtime
tests](../tests/array_argument.mjs) compare the real function with an
independent reference on empty and long arrays and on sets out of range.

### Appending bytes while reading a record

A void function can read records and append to one exclusive `u8[>..]&`.
[`cc_zero_initializer`](../examples/emission/zero/LAWS.bend) is the first
example. It reads the kind of a type from `Program` and writes `{}` or
`{0}`. The theorem gives the whole final buffer for every table, ID and
starting text.

The compiled proof starts with the interpreter's output state set to this
one buffer. Records are read-only slots, so a store through them has no
rule and the proof cannot finish. The kernel checks the buffer's type and
position again from the archived rows. It rejects an assignment to a record
and any helper without a result that is not itself a writer. A literal's
bytes are bound to the module's data section, and its length counts toward
the reserved space.

[`cg_normalize`](../examples/emission/normalize/LAWS.bend) also formats a
number in a scratch array of its helper before appending it. The kernel
finds this in the archived rows and then expects the runner that tracks the
stack frame, with its exact reservation. The helper that fills the scratch
array may write only to the array and the offset it is passed, and each call
must pass a local array and a local number. A read of a table row is allowed
again after the first write, since the rows and the buffer are disjoint.

A function that prints a table cell through the shared number writer agrees
with its machine code only for a cell that fits in 64 bits. Its compiled
theorem therefore has the entry condition as a premise. The kernel requires
that premise exactly for writers with a deferred number call beside a record
and with an archived condition, and it refuses the statement without it.

The model assumes that the buffer header, bytes, reservation and allocator
data overlap none of the records, their tables or the static data. The
receipt lists this. Growing the buffer past its reservation remains open.

The [rejection tests](../tests/record_output.py) use small programs that
write to a record or to two buffers, and change the evidence, the statement
and the compiled code. The [runtime tests](../tests/record_output.mjs) check
that only the buffer, its length and its cursor change.

### Updating one of several records

The [record transfer examples](../examples/record_transfer) have more
than one mutable parameter. Gooxedo follows direct writes and reborrows
through nested calls to select one result. It checks every write against
that selection, also when a caller changes argument order. The receiver
index in the signature is zero-based. Only that Wasm parameter gets a
mutable record. The kernel checks the input bindings against the
captured projection. The result law describes the destination's observed
fields. A call reusing the destination as another argument is outside
this model.

In the [early return example](../examples/guarded_edits/edits.goose),
a local holds the old value of a destination field. The first store
changes the destination while the local keeps that old value. A taken
return commits the writes on that path and skips the later table read.

A Boolean query can also publish its findings in scalar fields of one
exclusive record. Its result pairs the returned flag with the final
projection of that record, at every exit. The [answer examples](../examples/record_answers)
show a guard that reads a field after its store, an early return that
leaves later fields alone and a caller that returns the callee's answer.
The [index key](../examples/optimizer/index-key/LAWS.bend) uses the same
form with three helpers and two loops. The published record cannot hold
an observed table. A call to such a query is accepted only as the whole
returned value of a caller that publishes into the same record. Using
the answer inside a condition is outside this model.

A void function on one exclusive record can fill a spare row of a table,
or append one, and then increment the count held by the same record. The
table holds i64 values or records of i64 and Boolean columns. The write must be the last action and use a generic helper with
the exact body that [slots.py](../trusted/slots.py) checks against the
source, the checked nodes and the archived rows. A guard before it may
pass the record to a read-only Boolean search. The write is the only
effect and comes last, so the answer refers to the table and count that
the function received. `W.run_extension` gives the search the current
fields and does not model such a call once a row was written. The result
is the final record.
Another helper body, a second write, or a table or count that differs
from the searched one is rejected.
The [nonnegative symbols](../examples/optimizer/add-nonneg/LAWS.bend)
proof shows that the key ends up in the active prefix once the guard
passes, and that every earlier entry stays unchanged. The caller must
keep the table, its header, the allocator metadata and the record in
disjoint storage. Its entry condition admits only a count between zero
and the table length, unless the key is negative or the set is full.

Instead of calling a search, the function can loop over the rows from
zero to the count and return at the first match. The loop must read the
table that the write changes, have no other effect and come before the
write. `W.run_extension` runs it on the incoming record with one visit
for each row and one more for the exit test, and forgets every local
that the loop assigns. A write to a record table must give every column
a parameter or a literal. The runner copies all columns to a spare row
one by one, as the source assignment does. The
[guard proof](../examples/optimizer/add-guard/LAWS.bend) shows that a
matching guard is in the active prefix afterwards.

The last three statements can also build a new row and put it at a count:

```goose
let entry = Row { ... };
if p.used < p.rows.len { p.rows[p.used] = entry; } else { p.rows.push(entry); }
p.used += 1;
```

The test may be `p.used == p.rows.len` with the two arms exchanged. Guards
before it may only return. [slots.py](../trusted/slots.py) matches these
statements node by node, and `kernel.audit_row_slot` matches them again on
the archived rows. Both require one table and one count of the same
record, a complete row that is not changed after it is built, and no other
assignment or push. The function may not read a second table, because the
model does not record which table a store changes. [Two laws](../examples/row_place) state the result:
the row at the count is the new one, every other row stays, and the count
goes up by one. Their entry conditions admit a count between zero and the
table length.

In the Wasm model the row is first written to the frame and then copied.
`W.replace_row` accepts only a copy of exactly one row, with every column
written, and changes the old row one column at a time. The copy ends the
use of the frame row, and the length of the table stays. The
[tests](../tests/row_slot.py) compare the real functions with an
independent page model, and change the source, the evidence and the
compiled code.

A loop can open the stack frame in one part of the execution plan
and write the row in a later part. For [`parse_rewind`](contracts.md#rewinding-parser-nodes),
`W.live_top` reads the existing 64-byte frame size from the row writer
inside `Linking`. The usual frame bounds still apply to the individual
stores and the copy. [Offset tests](../tests/rewind.py) exercise both
48-byte and 64-byte allocations, including a pointer just beyond the end.

The external caller must supply live, correctly typed records with
disjoint storage. After replay, `checkRecordOutput` in
[receiver.mjs](../tools/receiver.mjs) takes the receipt, Wasm memory,
the record addresses in ABI order and the destination address chosen by
the caller. It checks the destination, bounds and overlap immediately
before the call. It supports ordinary records and requires unshared
memory. It cannot establish ownership, prevent later writes or check
the source entry condition.

A Boolean query that publishes into one record can also compare text
from the module's data image, as `opt_len_target_into` does with `len`.
The proof keeps those bytes fixed, so they must stay apart from the
published record and from every input. `checkRecordOutput` includes them
in its overlap check. The assumption that no earlier write changed the
literal remains with the caller.

The [optimizer path proof](../examples/records/pool_path) reads two
columns of `Program.symbols` and updates `OptBoundState`. The entry
condition requires a valid symbol index. A negative component owner
selects the original symbol and a field value of −1. Otherwise the
new path contains the owner and its component. Both branches clear
`path_imm`. The proof includes all checked stores and the out-of-range
failure in the two models. The runtime tests compare the entire memory
image, including the source table and the other fields of the state.

### Names for slices of a record

In `let tokens = c.tokens;` the name stands for the slice in a field of a record
parameter. Both readers take each use of such a name for `c.tokens` itself
([names.py](../trusted/names.py), [names.goose](../src/names.goose)). They leave it
alone if the function, or one that it can reach, stores to that field, to any whole
record, or through a reference to a slice of that type. The evidence
lists the names. The source check puts the field in their place in the parsed
source, and refuses a captured store that could change it.

A function that writes a record can read rows of a slice in it. The slice could
show rows that the function changes, also ones inside a row of another
type. So the receipt says that the rows of all slices lie apart from
everything written, and the caller has to establish it. Besides, the readers and the kernel
refuse a slice in a written record if a table of that record with rows of the same type
changes. They don't look for this in records that are only read. [Tests](../tests/slice_names.py)
cover the names and that refusal.

### Reading and writing module variables

A function that uses a mutable module variable, itself or through a call, is read as if it received one more
record as its first parameter. Its name is `module`, and its fields are all `var` declarations of the program.
Conditions name them as `["field", "module", "watch_probes"]`. The theorem holds for every value of the
variables, not only for the initial ones. `trusted/variables.py` and `src/variables.goose` add this record to
the checked IR independently. The record is constant unless the function or a callee writes a variable. The
source check compares each use with a top-level `var` of that name.

The compiled function has no such parameter. It names each variable by a fixed address, which follows from the
order, size and alignment of the declarations. The theorem's `VariablesAt` entry lists the addresses of the used
variables. `Variable32` encodes as an ordinary `i32.const` and gives a pointer only for a listed address. Every
other number faults when the code loads from it, and an address faults when the code computes with it.

The address rule itself is checked against the whole module in [places.py](../trusted/places.py). Without
optimization, each body has to contain the address of each variable that its source names, and of no other one.
Optimized bodies may only contain those that their source can reach. Runtime helpers may contain none.

Bend counts offsets in unary, so the machine does not use the real distances between variables. It lists them at
multiples of a step that is larger than every static offset in the quoted code, and it adds nothing to a pointer
that is not at offset zero. So no access can reach another variable, although memory holds it at another
distance. The layout audit computes the step again from the module's bytes.

A function that writes a variable must not reach it in a second way. The readers refuse a call that passes the
variable by reference beside the record. A caller from outside has to keep its records apart from the module's
memory, as for several records. The receipt names each variable with its address and lists this assumption when
the function writes anything and also takes a record.

A loop can scan a module table before appending to it. For a procedure
with just the written module record, the run starts `W.procedure_looped`
with `W.module_record` of the input locals and the same `W.with_trips`
copies as for an explicit receiver. The kernel reconstructs both terms.
In `cg_ws_push_ext_line`, local zero holds the token. All three arguments
enter the source model as 32-bit words. Both runs allow one visit per
input row plus the final test. Only a miss reaches the append.

The optimized call requires the exclusive 24-byte header at address
24444, the 12-byte rows, arena metadata and 48 bytes of writable scratch
to be pairwise disjoint. The cursor starts at the end of the rows, with
12 writable bytes before the control block, separate from all live data
and scratch. The rows and the reservation must fit in current memory,
so even the largest byte offset fits in u32. The length must have room
to increase by one without u32 overflow, and global 11 must be zero.
The receipt reserves the row even on a hit. It covers neither
relocation nor failure to allocate space.

`clear()` empties a growing array of the written record, also one whose header lies inside the record. The code
stores the length zero and then moves the cursor of the arena back to the start of the array. The plan part
`Clearing` covers both stores. It ends only after the second one, so a body that forgets it faults. The source
side replaces the rows by none, and `tests/ClearCases.bend` lists wrong bodies that have to fault.

`resize()` gives such an array any length. New elements hold a plain number or a constant record.
A missing fill value allows only shrinking or keeping the length. A length below zero or above 32 bits faults.
For a record, both readers check each field in declaration order. They accept zero, signed minus one and
literal flags, including defaults expanded from the declaration. They refuse a field read from a variable.
The plan part `Fitting` begins with the draft stores or the load of the old length, and ends with the store
of the new one. It changes one
array, and every other field that the machine sees then is a number of the record. The code compares the two lengths
and takes one of two ways.

- To grow, it finds the end of the array at the arena's cursor and tests that the arena has room and that memory
  reaches that far. A failed test traps. Then it fills the new elements and moves the cursor.
- To shrink, it tests that the arena keeps at least its first bytes and moves the cursor back.

Both ways end with the store of the new length. The machine accepts the store of a length only when the cursor, the
rows and that length belong together. A body that leaves out a step, or takes them in another order, faults.

The machine does not count the rounds of the fill loop. It looks at one visit with rows left and at the last one.
Every local that a visit assigns is unknown at its start, except the counter, so all visits do the same. One visit
has to store the fill value in the element at the counter, over the whole width of an element, add one to the counter
and go back. The last visit has to leave the loop without a store. The loop may not assign its bound or its base. Then
the new elements all hold that value, for any number of rounds.

For a record fill the machine checks every store against the layout of the array and the live stack frame.
The draft starts at the frame base and fills consecutive columns in order, without padding. Each loop visit
copies exactly one whole draft to its own destination. It cannot change the draft, move the frame or replace
the copy with a single store across several columns. The `coro_path_pop` proof checks the optimized code for
a four-field draft with three default sentinels. Its [entry condition](../examples/step_writers/coro_path_pop.json)
requires a 32-bit length only when the cursor shortens the path. Negative cursors and cursors at or beyond
the current end leave the record alone, even for a cursor larger than a Wasm length. The
[tests](../tests/coro_pop.py) compare the entire retained prefix. `tests/FitCases.bend` also checks a
growing array, including the contents of two new rows and the old prefix.

The layout `Elastic` in the function's inputs marks the arrays that the source resizes, and `Fitting` faults on any
other array. The layout audit writes the mark from the checked source. A caller can't use such a function by its own
proof, since its receipt would say nothing about these pools. The receipt names each array that gets another length. It assumes that such an array owns its pool, that the cursor of
the pool stands behind its last row, and that the rest of the reservation holds the new rows and overlaps nothing
else. `tests/FitCases.bend` lists wrong bodies that have to fault.

[`wchk_note_op_fn`](../examples/checker/note-op) resizes a module variable.
When recording is off or the symbol is negative, it leaves all three variables
unchanged. Otherwise the symbol table length must fit signed 64 bits and the
incremented symbol must fit unsigned 32 bits. The four operation fields and
the old operation count must fit signed 32 bits. The proof extends the symbol
table through the requested index with −1 entries if needed. A nonnegative
entry keeps its old operation. A negative one gets the old operation count,
and the function appends the four fields to a different module array.
The [tests](../tests/note_op.py) redirect the resize and the count read to
the wrong module array, among other changes.

[`life_mark_root_read`](../examples/lifetimes/mark-root-read) requires a root index in bounds
and both the roots and the read marks to have fewer than 2³² rows. Under these conditions
the proof gives the entire projected record on return. A positive activity, a clear dirty
flag and a positive root enable the update if either the frame or the class frame matches
the island. When the mark is missing, the table grows to the number of roots with zeroes
in the new rows. The update then stores the activity at the selected index. Every other
mark is preserved. The witness for the entry conditions starts with two roots and no marks
and takes the growth path.

[`life_mark_cell_read`](../examples/lifetimes/mark-cell-read) permits cell zero.
The cell index must be in bounds and both tables must have fewer than 2³² rows.
Only the cell's own frame is compared with the island. With a matching frame,
a positive activity and a clear dirty flag, a missing mark grows the table to
the cell count. The update stores the activity at that cell and preserves
every other existing mark. Both proofs use the same
[growth and store lemmas](../src/ReadMarks.bend).

[`life_par_vis_mark`](../examples/lifetimes/visit-page) accepts an empty
directory and generation table. The [entry condition](../examples/lifetimes/visit-page/conditions.json)
checks the signed additions and u32 lengths for each required enlargement.
A missing key grows the directory to the chunk number plus 64 and fills
the gap with signed i32 minus one. For a negative key, the old generation
length must fit a signed i32. It becomes the base of a new page of 1,024 zeroes.
An existing page needs only the requested slot to be in bounds.

The [proof](../examples/lifetimes/visit-page/PROOF.bend) gives the Boolean
answer and both tables in full. An equal generation returns false and keeps
any allocations already made. A different generation stores the current
value and returns true. The [tests](../tests/page_marks.py) include both ends
of a page, a negative key and a first visit with generation zero.
The [writer test](../tests/step_writers.mjs) covers growth by at least 64
keys and by 1,024 generation slots. Both exceed the 60 spare rows in the
[generic comparison](../tests/wasm_functions.mjs).
Ten changes to the optimized code must fail both the proof check and
the comparison of its return and tables with the source.

[`life_bump_gval_cell`](../examples/lifetimes/bump-gval-cell) leaves the record
unchanged during discovery and for a negative cell. Otherwise the global
epoch and the selected cell both receive the incremented epoch. Only a
missing cell causes growth, with zeroes in any gap. Both additions must be
safe, the old row count must be nonnegative as an i64 and the requested
length must fit in a u32. These bounds apply only to the updating branch.
The runtime comparison supplies space for the new length.

[`life_set_contents`](../examples/lifetimes/set-contents) takes a nonnegative root
index in bounds. Both the index and the new contents must fit signed 32 bits.
The read and stamp lengths must fit signed 64 bits, the incremented index must
fit unsigned 32 bits and both counters must admit a signed increment. The proof
gives all nine observed fields on return. A change advances the held epoch and
can dirty the current observer during discovery. The inlined `life_mark_dirty_groot`
then tests the revised row. Its entry condition still holds after that edit. If
the row qualifies, the function sets its dirty flag and appends the index. It
always advances the contents stamp and writes it at the root index, extending
the stamp table with zeroes through that index if needed.

[`check_nonnegative_set`](../examples/checker/nonnegative) uses `-2` for a
missing proof. At an existing node it writes any value, including `-2`.
Past the end, `-2` leaves the whole table alone. Any other proof grows
the table through the requested node and fills the gap with `-2`.
The [source law](../examples/checker/nonnegative/LAWS.bend) gives the
complete table in each case. Both interpreters keep negative powers of
two compact while constructing a row. The [machine tests](../tests/ProcedureCases.bend)
check that the eight-byte fill materializes the same word for insertion
and replacement, and that a smaller store does not accept it.

On the existing-row path the unsigned index must be in bounds. Only
growth requires a nonnegative signed old length, a defined signed
increment and a new length that fits a u32. The caller supplies space
for the new rows. The [entry tests](../tests/record_entries.py) check
the last legal u32 length without constructing a table of that size.

For these stepwise procedures with a resize, a manual source proof can leave
`BACKEND.bend` to the path search. In the root mark proof the search groups the turns
of the procedure up to the next stretch of instructions in the plan. Each lemma leaves
the remaining fuel as a variable, so the kernel stops there. The proof joins the lemmas
with the actual fuel, checks the staged code against the quoted body and shares the
intermediate results across branches. The target equality still covers inputs outside
the source entry conditions. Full replay regenerates the proof and checks its digest
when there is no supplied backend.

With both a push and a resize, the search also names shared local updates
and groups final stores with the preceding section. It recovers the complete
symbolic result from those sections for the source comparison. Each section
and the final comparison still have to pass the kernel.

A push can also grow an array whose header lies inside the record. While it grows, its header is the first field
that the machine sees, and no other field keeps free rows. The receipt lists the free row that the push needs.
The code copies a row of eight bytes from the stack with one load and one store of eight bytes at any alignment.
`CopyEight` stands for this pair and has its encoding. It copies the staged cells from the frame to the free row
and faults everywhere else. `tests/record_writers.py` changes such bodies in compiled functions of the compiler.

A row that the code builds on the stack can hold minus one in a column of 32 or 64 bits. The machine keeps it as
all ones of that width (`Limit{True{},0n}`, `AllOnes32{}`), and a copy of the row into a table writes
`2^32 - 1` or `2^64 - 1` there. Any other number that the frame doesn't keep still faults.

### Reading the fields of a record inside another one

`m.batch.active` reads a field of the record that lies in the field `batch` of `m`. If no other rule reads a
function, both readers put the fields of the inner record in the place of `batch`, with names such as
`batch.active`, and take each use for a member of `m`. `trusted/records.py` and `src/records.goose` do this
independently, before module variables and names for slices are looked at. The checked IR itself doesn't change.

- A field lies at the sum of both offsets. The capture requires that all fields of the resulting record follow
  each other without a gap, so an offset or a field that differs is refused.
- Every use of the inner record has to be a field access. If a function assigns it, passes it on or lends it,
  its fields stay hidden, and so do records two levels deep and records in or with a `root` declaration.
- A name of two parts keeps the place of the first part. The source check looks for both names in the source.
- The receipt marks this reading, and its saved rows list the fields that were replaced.

[Tests](../tests/inner_records.py) give each use another field, place or name, change the compiled code of
[three small functions](../examples/inner_records), and compare which functions both readers refuse.

### Updating a record inside another record

[`life_fpw_hash_type`](../examples/lifetimes/hash_type) passes `w.sha` to
a function that updates the hash in place. The hash is stored inside the
worker, so its address is the worker's address plus a field offset. The
[projection](../trusted/capture.py) resolves the field through its checked
owner and type. It replays the implicit dereference and borrow, and
requires the embedded layout to have the size of the parent field.
`G.Update` puts the record returned by the call back into that field.
A second call therefore starts from the first call's result.

The Wasm interpreter addresses each observed lane as the parent offset
plus the inner offset. The signature records both layouts, and the kernel
derives the input bindings from them. The result law describes the lanes
of the embedded record. As with other records, fields that the function
never observes are absent from the logical input. The [runtime
check](../tests/cache_round.mjs) compares all of memory after each call,
which covers the rest of the worker on the tested inputs.

This form accepts one level of embedding in an exclusive parent. The
embedded record must be the parent's only observed field, and all its
observed fields must be scalars. The callee must write it and no other
argument may refer to the parent. Tables inside the embedded record,
frame-allocated parents and updates to other parent fields are rejected.

[`life_fpw_field_ord`](../examples/lifetimes/field_ord) also passes a part
of a text, `ctx.text[a..b]`, that another record holds as a `const` slice.
Its loops are in the callee, and the source gives the number of trips:
`G.trips` is the most items that any traversal of the captured tree visits,
plus one. The kernel rebuilds this limit from the tree and the inputs, so a
receipt can't choose it. Only the bytes of a borrowed text may set it. The
part has to lie inside the text, which is an entry condition here. The
[checks](../tests/field_ord.py) compare 189 calls with the source rules,
including tokens that end before they start or after the text.

The [embedded example](../examples/embedded) stores the record after three
other fields. Its automatic proofs cover two updates in a row and an
update before an early return. The [checks](../tests/hash_type.py) change
the field, offsets and layout in turn.

### Updating several arrays of one record

[`mark` and `erase`](../examples/bitmap/pair/pair.goose) change a word
and the bit that summarizes it in a second array. The capture lists the
ordinals of the writable arrays as `keyed`. The interpreter tags each
of them with the offset of its header. A row address carries that tag,
and every load or store resolves it against the current rows of the
array it names. A store through one header therefore cannot change
the other array, even when the payloads or indices coincide.

The kernel audit checks each element assignment against the declared
field, the exclusive receiver, the operator and the element type. It
classifies every assignment itself and rejects any other form, so the
listed ordinals must be exactly the arrays with such an assignment.
The result is the whole projected record. The arrays are embedded
`[>..]` fields of integers or records, and their lengths stay fixed. Receipts
assume that the receiver, the payloads and scratch are pairwise disjoint.

`release` also stores a scalar and holds `const Key&` from a third array
of the record. Capture binds that row once, before the stores. A snapshot
agrees with the source only while the row cannot change, so the capture
rejects a mutable binding and a borrow from any array the function
or its callees write. No append runs in these functions. The interpreter reads the held row from the initial keys.

[`set_live`](../examples/bitmap/live/live.goose) also stores a `bool` in
a column of a record row. Rows hold integers, so the source model writes
1 or 0 and compares the old byte with zero. The interpreter accepts a
one-byte store of a Boolean only at a one-byte column of a listed array.
Incoming Boolean columns must hold 0 or 1, as elsewhere, because the
compiled code compares whole bytes. `checkReceiver` checks this.
The law covers the early return, which leaves the record unchanged when
the flag already has the requested value. It says nothing about whether
the word agreed with the flag before the call.

`set_cell` in the same file computes the word, the group and both masks
from the cell. A branch may bind immutable scalars and const rows. Each
is evaluated at its declaration and ends with the branch. The law fixes
the bit that changes in each array. A second law, `scannable`, assumes
the [bitmap condition](contracts.md#bitmap-scans) of the three scans and
shows that both final arrays satisfy it, for any later cursor. Each
summary bit then still says whether its word is nonzero, including in a
partial last group. Two examples beside the
[proof](../src/BitmapChange.bend) show that the condition fails for a
stale summary, after a set and after a clear. The law does not relate
the words to the `live` flags of the rows.

The laws of the other functions state both final arrays. `erase` clears
the summary bit only if the updated word is zero. They do not relate the caller's `bit` and
`group_bit` to the index or prove that the summary was correct before
the call. The [checks](../tests/pair_writes.py) redirect the second store,
test the word before its update and compare all of memory at runtime.

[`set_contents`](../examples/bitmap/epoch/epoch.goose) advances an `i64`
column with `+=`, in a row that a field of the record selects. The model
reads the old value at the same index and adds with overflow as a fault,
so the entry condition excludes overflow. The execution theorem holds for
the wrapped sum. The [proof](../src/IslandCount.bend) covers an unchanged
value, both counters and a selector that names no row. Other compound
assignments to a column of a record row are rejected, except `|=` on a
`u8` and setting one bit of a `u32`.

#### Appending to a list with a free row

[`mark_cell` and `mark_root`](../examples/bitmap/dirty/dirty.goose) set the
flag of a row and push the row's index on a list in the same record. The
law states when the row is listed, the new flag and the longer list. A
row whose flag is already set leaves the record unchanged. The law does
not say that every flagged row is on the list.

The source model of a push always succeeds. The theorem about the
compiled code covers only a push that need not move the array. Its layout
gives the interpreter one free row, so the length is below the capacity.
The receipt states this as an assumption, together with the free row being
disjoint from the receiver and all other payloads. A caller has to
establish it. The proof says nothing about a call that finds the array
full. `checkReceiver` compares the capacity with the length and reserves
the extra row.

The interpreter admits the element store and then the length store, once
for each array. A second push traps. A path that stores the element and
never the length has no result, so it cannot pass for an unchanged
record. The code has two other branches, for a segmented array
and for a move to a larger allocation. Both are quoted as raw bytes, as
[below](#growth-loops-that-must-not-run), and trap. The audit requires a
listed push for these quotes and derives the listed arrays from the
source nodes.

A program that never enables regions keeps every growing array in its own
arena, as the compiler does for `life_mark_dirty_gcell` and
[`life_mark_dirty_groot`](../examples/lifetimes/dirty-root). The free row
then starts at the cursor in the control block of the arena. The receipt
assumes that the arena is exclusive, that the cursor is at the end of the
last row and that one more row fits before the control block. The
interpreter requires the element store, the cursor store and the length
store in this order. This form has no raw branches. The audit infers the
form from the number of raw quotes and rejects another claim, and
`checkReceiver` compares the cursor with the end of the rows.

[`life_set_refs`](../examples/lifetimes/set-refs.json) combines this
arena push with updates to two existing tables. The call can change the
reference count and dirty flag in `cells`, the parameter version in
`frames`, the dirty list, three counters and the current observer's
dirty flag. The agreement theorem compares the complete projected
record. The entry and call proofs establish definedness under the
[source conditions](contracts.md#updating-a-cells-reference-count).
The caller still supplies a disjoint arena with room for one i32.
The [memory tests](../tests/pair_writes.mjs) compare all bytes, including
the untouched rows, and reject a stale cursor, a full arena and overlapping
cell and key storage.

For this update, reducing the entire `W.run` at once exhausts the
kernel's fuel. The [proof generator](../proof_stages.py) proposes
machine states at the ends of blocks. The section lemmas use
[`CodeSplit`](../src/CodeSplit.bend) to run parts of the quotation with
a variable tail. Each join supplies the actual tail and checks both
the reconstructed section and its continuation against the quotation.
Branches keep their separate states, including the locals, stack and
modified record.
The final theorem still compares `W.run` with `G.eval` on all inputs.

#### Tables of an embedded record

[`hold`](../examples/bitmap/nested/nested.goose) finds the bit to change in
a table that it reads through `h.fixed.slots`. `fixed` is a record stored
inside `Holders` and `slots` is a `const` reference to an array elsewhere.
The proof keeps `Holders` as one flat record. The key of an inner field
follows all of the parent's own keys, and its byte offset is relative to
the parent. The audit rebuilds both from the two declarations.

Only `const` references to arrays are accepted, from a single embedded
record, and the function has no store through them. Goose itself permits
a caller to make such a reference point at an array that the function
writes. The model would then miss the write. Receipts therefore assume
that these arrays and their headers overlap neither the receiver nor any
array that the function writes, and each caller has to establish it.
`checkReceiver` checks it for the arguments of a call.
Conditions name the field as `["field", "h", "fixed.slots"]`.

A function that writes nothing, and whose callees write nothing, may read
such tables from any parent that it borrows, `const` or not.
[`life_in_scope`](../examples/inner_tables/life_in_scope.json) reads
`l.ro.scope_ranges` this way. It doesn't matter there whether the arrays
overlap, so these receipts need no assumption about that. The capture and
the audit both check that no function in the graph has a store. A
function that writes can't call such a query yet.

#### Fields behind a stored reference

[`life_isl_can_decode_root`](../examples/stored_records/can_decode/conditions.json)
reads `l.isl.ord_to_glob`, where `isl` is a reference that `Lifetimes`
stores. The model stays one flat record, with the same keys as for an
embedded record. The byte offset of such a field is relative to the
inner record, and its `reference` entry gives the offset of the pointer in
the parent. The kernel rebuilds both layouts from the archived
declarations. In Wasm, a load of the pointer has to come before any read of
the inner record, whose address is a parameter of its own in the theorem.

The caller has to supply a parent whose stored pointer holds the address
of a live inner record. The two records may overlap or share arrays,
because the function and its callees must not write anything. Headers and
rows of the observed arrays have to be live too. The capture and the audit
refuse a write, an `i64&` parameter, a second stored reference in the same
parent and a reference from the inner record to a third one.
Conditions name the field as `["field", "l", "isl.ord_to_glob"]`.

#### Growth loops that must not run

[`reserve`](../examples/bitmap/grow/grow.goose) starts with two loops that
push zeros until both arrays can hold the word. The theorem covers only
calls that find both arrays large enough. It says nothing about a call
that grows an array.

The capture accepts a `while` in such an update if its guard is one
comparison and its body only pushes zeros to arrays of the same record.
The model returns a fault as soon as a guard is true, so a law with a
normal result must derive from the entry condition that every guard is
false. For `reserve` the condition is that the word exists and the scans'
bitmap condition holds, which makes the summary cover the word table. Only
the checked function itself may contain these loops, because a caller's
proof would not see the condition.

The decoder gives meaning to the compiled loop up to its first exit branch.
The rest of the body is quoted as raw bytes in one `Unentered`
instruction, which traps when executed. The encoding theorem compares
these bytes but not their structure. The audit of the exported proof
therefore scans each quote again and requires whole instructions that
never leave their block. Otherwise a quote could close its block and
hide live code. The audit also requires as many quotes as the source
has growth loops, and none in any other function. A push anywhere else
in the update is rejected.

### Editing a column without appending

The [layout cache example](../examples/memo/prepare) checks a mutable
record whose only observed field is one exclusive table. The output
is that record with the complete revised table, including neighboring
rows and unmodified columns. The length stays constant. The extractor
threads each branch's changed record into later reads and writes. The
independent capture checks the projection, index and field types. The
kernel audit reconstructs the assignments and packed column offsets.
The Wasm interpreter checks the stride and index before forming a row
address. It resolves that address against the latest table on every
load. Four- and eight-byte writes must start at declared columns
of exactly that width.
The exclusive receiver, header, payload and scratch must be disjoint.

The [prescan writer](../examples/codegen/scan-patch) revises a packed
slice and scalar fields of one receiver. The kernel checks the slice
offset, the writable parameter and the base of each scalar assignment.
A pointer into this slice carries the byte offset of the descriptor.
The interpreter uses that offset to find the current payload after
earlier stores. A write to the descriptor itself fails. The output
covers the entire projected record, including the revised rows.
The descriptor lives inside the receiver. Its payload must occupy
a disjoint range, which `checkReceiver` checks before the call.

The entry condition allows a full patch buffer even if no live row
exists at the current count. That path sets the overflow flag and
returns. Otherwise the count must select a live row and admit a signed
increment. [The inlined caller](../examples/codegen/scan-print) needs
this condition only in a worker with a nonnegative node. The proof
covers all tag bits and shows the emitted bit pattern. Unpacking that
pattern as a lossless pair would need separate tag and index bounds.

The two [edge writers](../examples/codegen/scan-edge) add a growing array
to this record. The kernel derives the appended field from the captured
push and requires it to differ from the revised slice. The Wasm theorem
assumes that the array header, live and spare rows, allocator, receiver,
patches and scratch are disjoint, and that one row is reserved. `checkReceiver`
checks these ranges and reports the spare rows as `capacity`. The host
must make sure that it is at least one when the worker flag is off. In
that case `cg_scan_edge` also requires a symbol that fits `i32`.

The [option setters](../examples/options) print beside a record update.
The kernel derives the number of the trace field from the declaration
and requires it to follow every declared field. It rejects a trace in a
callee, and an output helper whose events no result observes. The module
audit checks the stream imports and the message bytes as it does for
[ordered output](contracts.md#check-ordered-output). The assumption about
the host is the same: it writes the bytes in order, returns normally and
leaves memory unchanged.

The [two-table example](../examples/table_roles/roles.goose) reads
`nodes` and edits `types`. Both have the same row type. The kernel
checks the store path, both header bindings and the table used for the
postcondition. A pointer to a read-only row cannot authorize a store.
The output preserves every observed field, including the unmodified
table. Each dynamic header and each live payload must occupy a separate
region. An inline header belongs to the receiver itself.

After replay, a JavaScript caller can check the observed memory ranges
immediately before a call. Pass the parsed function receipt, the actual
WebAssembly memory and the receiver address. Supplying expected payload
addresses from the caller also catches interchanged, disjoint arrays.

```js
import { checkReceiver } from "./tools/receiver.mjs";

const tables = checkReceiver(receipt, instance.exports.memory, p, {
  addresses: {nodes: nodesBase, types: typesBase},
});
```

For code with scratch storage, include the incoming `stack` address
and, when the receipt uses global 10, its value as `limit`.
[The helper](../tools/receiver.mjs) checks the occupied row ranges,
observed headers, pool markers, Boolean flag bytes and scratch. It
assumes a replayed receipt for this instance, stable unshared memory,
live allocations and no intervening writes. The caller still establishes
ownership, sufficient capacity and the function's entry conditions.

The [layout update examples](../examples/layout_updates/layout.goose)
also return an i64 alongside the updated receiver. Check the complete
library and all its call conditions with

```sh
./gooxedo batch examples/layout_updates/layout.goose \
  examples/layout_updates/plan.json --wasm -O2 --complete --check-calls
```

Each setter must reborrow the same exclusive first argument. A call
used as an initializer produces one pair. Its receiver replaces the
old binding before any later access. Early returns keep the receiver
current at that point. A direct return of the call forwards both
values. A scalar-only `returns` contract cannot stand in for this
state change.

For a nested Wasm call, `procedure_result` pairs the returned scalar with
the borrowed fields. `land_whole` restores those fields at their original
offsets and pushes the scalar above the caller's remaining operands.
An i64 becomes a `Long`. A Boolean becomes a `Flag`, as in the short-circuit
call from `cc_bounded_relative_image` to `cc_flat_relative_image`.
Either Boolean can accompany updates to the type table. A fault or a
pair containing an unsupported scalar still fails the call.

The [table examples](../examples/table_roles) also cover a loop in a
callee. For `visit_from`, the cursor follows `nodes` and a hit revises
`types`. Each call maps the cursor's record parameter back to the
actual argument. The kernel
checks the loop bound and the writable table separately in the Wasm
theorem. The [loop proof](../src/VisitMachine.bend) covers a taken
back edge, the branch to the hit, the negative sentinel, and exhaustion.
The [source proof](../src/VisitSource.bend) shows why the acyclic entry
condition suffices and why a nonmatching self-link exhausts every
finite budget. A cycle can run forever in the raw Wasm.

A read-only caller can search several tables. The capture lists every
table that bounds a search, as an argument slot and a field. With more
than one, the theorem uses `W.walk_tables`. It gives each loop one
visit per row, plus a final test, of the last table that the loop body
reads through a record that stays in one local. That read loads the next
link. A loop without such a table gets 10 visits. This choice cannot
make a wrong result provable, since a loop that runs out of visits
traps. With a budget from the wrong table, the caller is still
captured but its theorem is false and has no proof. The [two-table caller](../examples/table_budgets/budgets.goose)
passes the endpoint in one table to a search in another. Its
[Wasm proof](../src/TableWalksMachine.bend) covers tables of unrelated
lengths, cycles in either one, and both exits of each loop. Check it
and its rejected changes with `python3 tests/table_budgets.py`.

```sh
./gooxedo batch examples/table_roles/roles.goose \
  examples/table_roles/plan.json --wasm -O2 --complete --check-calls
```

The [row laws](../src/Revision.bend) distinguish borrowing a row from
copying it. Both check the index at the binding site. A borrow retains
the evaluated index and reads from the latest table. A copy retains
the old fields. Its Wasm proof checks the full stride, the copy into
an allocated frame and restoration of the frame base. The receipt
records which bounds the code uses, including linked bodies. Global 0
must start a disjoint scratch region of the recorded size within the
current memory, below the applicable limit in global 10 or the literal
8 MiB library limit, or both when both occur.

The [cache proof](../src/WidthCache.bend) covers a negative sentinel,
two conditional width assignments, a hit, a miss and a second lookup
with different flags. A padding guard skips the calls even for an
out-of-range index. These six functions exercise the verification
rules separately from the compiler count. Checking recursive layout
functions still requires a proof of the child walk and cache invariant.

`cc_memo_prepare` requires an in-range index below 2³¹. A matching
tag preserves the entire table. A stale tag installs the index and
clears the flags, including any validity bits. The [law](../examples/memo/prepare/LAWS.bend)
does not assume that entries with matching tags are correct. That
requires a separate invariant about cache producers and their callers.

[`cc_memo_set2`](../examples/memo/set) checks that same condition before
the mutable call. The write reads flags from the **returned** table,
including on a miss. The [bit proof](../src/TwoBits.bend) gives the
exact result for any u32 value and shift, with the shift reduced modulo
32. For values 0 through 3 and reduced shifts up to 30, the bits on
either side of the slot are preserved from the prepared row. At 31 only
one bit fits. Larger values can set higher bits because the compiler
shifts the whole input. [`cc_memo_set_bool`](../examples/memo/boolean)
uses 2 for true and 1 for false. Neither setter guarantees that a caller
chose the right slot for a particular predicate.

The [64-bit cache setter](../examples/memo/set64) uses a separate
encoding. It stores 3 for true and 1 for false. The [mask proof](../src/MemoField.bend)
shows that clearing a slot with `old & ~mask` agrees with complementing
all 64 bits and then taking the intersection. The interpreters keep
that complement as a list of bits, so a call with a constant slot can
avoid constructing an enormous unary integer. Source capture checks
the unary operator and both word types. The Wasm decoder requires the
exact `i64.const -1`, `i64.xor`, `i64.and` sequence, and the encoding
theorem checks all four bytes. A frozen cache leaves the row unchanged.

### Recursion with a depth limit

A read-only query may call itself if its entry guard bounds an i64
depth, or if its first local after any guards reads the row at one of
its numbers. The source model and the Wasm model each replace a nested
call with a copy of the body that has one call less, and with a fault
once none is left. Both take the number of calls from the same guard
constant, or from the row count of that table plus one. A guard
`depth >= K` in the second statement after a first `if` supplies
`K + 1` calls, including the last one that tests the cutoff. The
[growth query](../examples/codegen/recursive/heap-type-growth.json)
can revisit a type. Each loop inside a branch has its own bound from
the number of field rows. An open path in `S.toured` may reach the
cutoff at a type row. The same check still rejects an exhausted loop
and a missing row. A wrong number can fail a
proof but cannot make a false one pass, because running out faults and
the safety theorem excludes faults. The kernel audit checks that every
recursive call in the Wasm body names the proved function and passes all
its arguments: three if the entry guard gives the bound, or the record
and one to four numbers if the rows do. It also compares their number
with the captured source calls. The Wasm model has no limit on the
machine stack, as for other calls.

In a walk over children, an `if` and any following `else if` arms can
choose the first row after the cursor declaration and before the
`while`. Each arm must assign that same cursor exactly once. The capture
binds the initializer once, uses the first matching assignment and keeps
the old value if no test succeeds. No initializer, guard or assignment
may call the query itself. [The field query](../examples/codegen/recursive/from-bytes.json)
uses a single guard. [The lifetime checker](../examples/checker/recursive/has-generics.json)
reads the declaration of a struct or enum and selects a tuple's first
field in a second arm. Its earlier guard `depth > 16` allows recursion
at depth 16. The call at depth 17 still tests the type index first.

A query that copies its row keeps the copy in a stack frame while it
calls itself, as [`check_tail_contains`](../examples/checker/recursive/tail-contains.json)
does. `W.limited_frames` then starts each nested call without a frame, so
the addresses in it count from zero again. This describes the real stack,
because the call allocates its frame above that of its caller. The model
faults unless the arguments are the record and plain numbers, since an
address in the frame of the caller would mean another place in the call.
It also faults unless the call gives back both stack pointers as they
were and answers with a flag, a 64-bit number or a constant such as -1.
None of these can hold an address. Only then does the caller get its copied
row back. A loop that holds only an empty block marks the nested body for
the model, so a query faults if its code or a callee has such a loop.

The receipt states the bytes of one frame. The region that must be free
at global 0 is that size times the number of calls that are active at the
same time, which the proof only bounds by one more than the rows of the
table. A program with a small stack and a deep tree can need more than it
has. A query with a depth limit counts its calls from the limit instead.
The theorem says nothing about such a run. Its prologue traps if it
compares the frame with global 10, as the compiler's stack check does.
Only the query itself may have a frame, not its callees, and it may not
call other recursive queries.
[Small bodies](../tests/frame_calls.py) check each of these rules.

A read-only predicate on the same record may call these queries if they
answer with a flag, also
if it is one of them. Its capture lists each one by function index with its own number of calls,
taken from the guard or from the row count, and the Wasm model attaches a
bounded copy of the body at every call to that index. A caller that
starts deeper needs fewer calls than it gets. The number for a depth
waits for the rows of an observed table, and in the source for the row
argument. This changes when a term unfolds, not its value,
and keeps the proof from unrolling all 66 levels at once.

A test inside a branch of such a query may fall through to the
statements after the outer `if`. The capture then holds a copy of them
on that path. The query is read-only, so a copy cannot repeat an effect.
Each copy binds its immutable locals in the same slots. No statement can
read such a local before its declaration in the same copy.

Such a query may also walk the children of its row and call itself in
the guards of that loop. `Goose.plug` puts the copy of the body into the
tests of an `if` as well as its branches, because a guard is a test. The
source model gives each walk the row count of its table plus one as its
number of visits, and the extracted model counts them in a parameter of
its own. In the Wasm model a loop gets the same number each time that a
call starts it. Both fault when none is left, so too small a number
cannot make a false proof pass.

### Updating an existing list tail

The [list examples](../examples/links) pair the entire final table with
the final endpoint values. The primitive i64 references in `parse_link`
are separate, writable eight-byte cells. The checker uses three fields
of a second writable record. Their storage must be live, disjoint from
the receiver and its table, and separate from scratch and allocator
metadata. The receiver's borrowed header in the parser is independent.
The checker embeds the header and needs one reserved 16-byte row under
the [append assumptions](#saved-indices-and-table-updates). Both use
ordinary headers and an empty forwarding chain.

The [parser law](../examples/links/parser/LAWS.bend) admits any negative
node and preserves all three inputs on that path. If the first index
is negative, both endpoints become the new node. Only the remaining
path requires a valid old tail and a node representable as signed i32.
The [checker law](../examples/links/checker/LAWS.bend) requires safe
signed addition of one to the count. A nonnegative tail has to name an
old row. The [row lemma](../src/ListLinks.bend) proves that the write
leaves the appended value and its final -1 intact. The proof does not
assume or establish reachability from the head, acyclicity, or agreement
between the old count and the chain length.

### Recursive queries with a depth argument

The [clone query](../examples/memo/needs_clone/README.md) binds a
three-argument self-call in an array arm and one in each of three field
loops. The independent layout walk counts those four sites and requires
a final backedge in each loop. The kernel checks the call arities, finite
back-references, literal bytes and original two-argument nested queries.
The source and checked-IR projections independently bind the signed depth
increment, the owner passed to each child and the exit on a true result.

The outer schedule allows 66 calls plus the number of type rows on a
path. Each call has one more field visit than the immutable node count.
Nested image and size queries still use their own bounds. The entry
condition checks the structural rank independently of memo contents.
Only a caller that establishes it can use the conditional success theorem.
The optimized execution equality compares the projected final receiver
as well as the Boolean, including image and size updates on a clone miss.

### Recursive queries with a mode argument

`cc_relative_fields` passes a third, Boolean argument unchanged to its
array call and to the call in its field loop. The projection requires
that both edges forward the parameter itself. The kernel check fixes the
arity of three at both call sites, the `i64` and `bool` parameter types,
and the absence of nested queries. `Wasm.mode_query` uses the bounds of an
ordinary recursive table query, because the mode does not limit the path.

### Tail queries with nested searches

`cc_relative_tail_struct` calls itself once a level, outside its field
loop, and asks four other recursive queries. Some of those ask others in
turn, so five are linked. The capture allows this only when every query
uses the caller's two tables. `layered` in the receipt lists how many calls
each query makes to itself. The check compares those counts with the
captured source, and a law about each query's code finds its field loop.

`Wasm.layered` links the innermost queries first. Each query gets a depth
and field budget from the row counts of the caller's tables. An own call
stays open only inside its function, and any other open call becomes a
trap. `Wasm.tail_query` then links the function itself with the same
budgets. The [linkage proof](../src/TailLink.bend) shows that no part of
the program is left out.

### Two functions that call each other

`cc_frame_size` calls itself and `cc_root_component_size`, which calls it
back. The capture accepts such a helper only if its last statement returns
that call, on the same record. The key may differ and the helper may do more
before it: its whole body stands at the call in the captured tree, so the
source proof covers what it does. For Wasm the decoder also requires that the
helper has no loop and calls back once. The evidence
lists the helper, the field loops and the callee of each nested frame under
`frame`, and the receipt names the helper's Wasm index.

`Wasm.pair_query` links the other queries first, as a tail query does. Each
level then replaces the call of the helper by the helper's own body, whose
call back takes the same child as a direct call. So the two functions share
one budget of depth and fields, and neither can recurse without using it.
The kernel requires that the main function calls the helper once, that only
it does so, that both take the caller's record and an i64 key and return
an i64, and that a theorem states the helper's index. An own call of either
function that is left after linking becomes a trap.

`cc_root_component_size` is also proved as a function of its own. It then
stands twice in the program: as the checked function, and as the body behind
each call in the query. The capture reads it twice, with other slots for the
second copy. The integer caller must itself be the query's helper.
`Wasm.enter_pair` builds the query and its helper as above, below the code of
the caller. The receipt lists the query's Wasm index and its number of own
calls under `entered`. The kernel compares both with the capture and
with laws about the query's code, and binds every own call of the pair to the
function that it belongs to.

The two functions form one recursion. The proof of either one starts from
its own condition and covers every call between the two, as for a function
that calls itself. So the [check of calls](proof-gate.md) doesn't count the
helper as a callee of these two, and their condition files have no rule for
it. The checked function's call of the query does need a rule. Nothing
compares the helper's own condition with the calls inside the recursion. The
proof that the whole program returns covers them. For another function that
calls the pair, both are callees.

The [flat field scan](contracts.md#two-guarded-loops-in-one-wasm-quote)
is a Boolean caller outside this pair. Its `entry_scan` identifies the root,
while `scan` identifies the distinct Boolean scan below the frame query.
Each must have its own loop theorem and agree with the captured record,
the revised table and the read-only link table. The frame query and helper
still return integers and must differ from both scans.

`Wasm.enter_scan` substitutes the linked query at the one direct frame
call in the caller's loop. Padding can jump to the header before the
final backedge. The decoder and replay check the signed cursor test,
assignment and branch labels against instruction boundaries.
`Wasm.budgeted` gives the caller one more copy of the loop body than
there are link rows. Both backedges consume a visit. An extra backedge
traps. Calls retain their original linked bodies, so the self-relative
scan inside the frame query runs under `Wasm.bounded` with its own
visit count. The binding proof checks the copied code and the empty
inner scan against the quoted instructions. A separate induction over
the copies checks the signed cursor test each time and passes the
actual local stack and revised table along a backedge. The linked
loop proof covers the node and type loads, bounds checks, skips,
breaks and all four reference call sites. The child proofs use the
same original row and visit counts and the same mutable receiver
flag as the caller. The frame search starts in the callee state,
with the root-component search as its helper. A separate equality
ties both bodies and both indices to the quote. Each continuation
uses the table returned by the preceding call. The loop theorem
needs the initial locals and row count and has no premise about a
child result.

The entry proof covers arbitrary tables and keys through the signed
bounds check. It closes both rejecting paths and identifies the state
entering the memo read. The memo proof covers all three matching
nonzero codes for in-range keys. It checks the tag, bits 6 and 7,
and the complete unchanged record. A miss preserves the receiver
and key through the start of the size guard. The miss proof follows
the actual kind and size tests. Size writes remain visible both at
the declaration load and on a negative reply. The caller initializes
the loop cursor and flags, preserves traps and runs the final setter
on the revised rows after a successful exit. The proof checks that
a rejecting break overrides any earlier true relative flag.

The source proof compares the captured code with the lowered model
under exact evaluation on all inputs. It also compares the captured
code with the plain rule for every wrapping modulus. These comparisons
include faults. A separate proof relates both exact readers to every
successful reply of the checked rule, which tests the frame graph
before the call. The binding test regenerates
the frame example's nested contracts for the flat capture and checks
their compiled definitions. Each selected reference query uses the
rows returned by its predecessor. The caller proof discharges
each reached visit with the linked queries. The execution theorem
compares the complete Wasm with wrapping source evaluation for all
inputs, including faults. The compiled law preserves every successful
exact model result. A separate theorem constructs such a result from
an input check for the reached queries and links. The kernel checks
that condition against the independent rule. It has no generated
contract in the compiler plan yet.

The test elaborates the source, loop and caller separately. It
rejects unequal declarations under a shared name before combining
the three proofs. The final BendTT run checks all the declarations
and applies the caller to the actual source, loop and miss proofs
with both captured frame bodies. The test checks the generated law
signatures, nested frame contracts and interpreter profiles. It
compares executable terms against both byte proofs and checks that
the result theorem uses the linked queries. The input guard never
consults the caller result, as the test checks separately.

### Callers of a recursive query

A caller lists the loops inside its callees (`leaves`), the recursions it
calls (`nested`), its own loops over a table (`cursors`) and other called
functions without a loop (`wrappers`). The kernel compares these lists
with laws about each callee's code. A missing or misplaced index is an
error. The linker replaces the leaves first and the recursions after
them, each with a budget taken from the current tables.

### Queries that return a row

A read-only query can return `const Row&`, and its caller can read fields of
the result, as in `node_extra_get(p, i).origin`. Nothing changes a table
while such a function runs, so both readers take the reference as the value
of the row. Every `return` must borrow an indexed row of the same table, or
pass on the row of another such query. The replay check finds the table by
following those returns itself, and compares the columns that the callers
read. A checked function can't be such a query, because its result has no
form in the Wasm model. A recursive query can't return a row.

So such a query has no proof of its own either. The proof of its caller runs
its body and everything that it calls, in the source and in the compiled
code. The module check counts these calls as `row_query` and asks for no
member and no call condition there, unless the caller also reaches the
function without the query.

### Calls that use the called function's own proof

A caller's proof normally runs the body of every function that it calls. A
plan entry with `"known": ["cg_field_defaults"]`, or the option `--known`,
leaves such a body out. The function needs a proof of its own in the same
archive, and a full one unless the caller's proof is partial too. A name with a leading `+` says that this proof reads loops
with the general rule.

The caller's theorem then has one more input for each such function, a list
of answers. In the source, `G.Known` looks up the answer for the arguments
of the call, which are the fields that the function uses, its numbers and
the module flags that it reads. In the code, `W.Known` stands in the place
of the function's body and looks up the same answer. The theorem holds for
every list, so it also holds for the list of the answers that the
function's own theorem gives. That last step isn't checked by the kernel.
It is an argument about two theorems, and it needs both to talk about the
same call:

- [known.py](../trusted/known.py) reads the function as its own proof does,
  and compares its declaration, records, fields, columns and flags with
  what the caller assumes.
- The machine only lends the record if it has the free rows, the room and
  the stack that the function's own proof asks for. The receipt lists these
  needs, and `compare_known` derives them again from the other receipt.
- If the function's own proof takes texts of its error reports as fixed bytes
  of the module, the caller's receipt has to list the same bytes.
- If the function's own proof takes its free space to be there again in every
  round of a loop, the caller's receipt says so too (`restocked`).
- The caller proves the function's entry condition at every call, also
  behind a query that returns a row.
- `match_known` in [modulecheck.py](../trusted/modulecheck.py) refuses a
  missing proof, a partial one for a caller with a full proof, one with other
  assumptions, and a cycle.
- The function's own proof takes its records to be apart. The reader refuses
  a call where another argument could show the changed record, such as a
  record inside it or a view of bytes.
- A function that is read one statement at a time can take an `i8`. The
  function's own proof starts from a value whose sign is extended, and the
  machine faults if the caller's code passes another number. For the other short
  numbers it doesn't check the width. A number that is too large asks another
  question than the source, so the two answers can't be proved equal, but this
  finds nothing if the caller never uses the answer.
- The `i32` constant minus one, and a `u32` constant above 8191 that is written
  as an argument, are no arguments that the model can pass. Both sides fault
  there, so a partial proof would say nothing about such a call. No listed
  function has one.
- The proof of a called function starts from values of its parameters' types. A
  local of the machine doesn't know them, and holds the constants zero and one
  as flags. So the declaration of the call says how each argument is taken: as a
  bool, as an `i8`, as another number (a flag then means zero or one), or as a
  slice or a buffer (`taken_as` in `trusted/known.py`, `taken_slot` in the
  machine). A bool only takes a flag, an `i8` only a flag, a value whose sign is
  extended or a number below 128. The kernel builds the same declaration from the parameters and
  compares it.
- No other function in the module may have the same name, because conditions
  name the function whose answer they mean.

A single receipt with such a call says so, and claims nothing until
`--check-calls`, `--check-group` or the compiler's module check has compared
the two proofs. The summary doesn't count a caller whose function has no
proof in the archive, or only a partial one while the caller claims a full
proof.

[Member lookup](../examples/known/check_find_member.json) can compare
canonical identifier keys directly. Otherwise it calls
[`same_name`](../examples/tokens/same). Both paths count every node
passed, including a padding field that the caller asks to skip. The
return value is the matching node and its zero-based position, or
`-1` and the length on a miss. The Wasm result stack has the ordinal
on top in both cases. The negative sentinel directly below it stays
in the same compact form as a single signed boundary result.

The entry check follows the whole member chain with a budget from
the node table. An empty table and the least signed starting index
witness this condition. The proof checks that truncation preserves
the sign and that this input skips the loop for any body. On a
nonempty walk the guard checks every node and ordinal increment, then
both the identifier read bound and the comparison's own precondition
on every unskipped row. This is sufficient even when a match stops
the search early, or the direct comparison skips the call. The [closed tests](../tests/member_lookup.py)
use distinct replies for different calls. The [engine
tests](../tests/member_lookup.mjs) exercise the compiled comparison
itself and check both returned words and the caller's memory.

The [compiler plan](../examples/compiler.json) uses this rule for writers
with the following entry conditions.

* [`cc_run_skip`](../examples/known/cc_run_skip.json) reads the element type
  only at a valid index in the type table. It passes the output including
  `g_self_skip_` to `cc_number`.
* [`cc_run_writer`](../examples/known/cc_run_writer.json) needs two signed
  increments of the serial number. `cc_ref_temp` receives the value after
  the first increment.
* [`cc_image_padding`](../examples/known/cc_image_padding.json) needs one
  increment for positive padding. Zero or negative sizes return without
  consuming a number.
* [`cg_emit_in_span`](../examples/known/cg_emit_in_span.json) checks the
  event position and coroutine slot before `cg_get`. Distinct endpoints
  also need a signed difference that fits in 64 bits.

The [entry tests](../tests/step_entries.py) evaluate the conditions in the
exported proofs. The [runtime tests](../tests/step_writers.mjs) compare
the bytes with the compiled functions and count cases outside the stated
bounds separately.

A [partial proof](#proofs-without-the-total-statement) can use another
function's full proof too. That proof shows for all inputs that the code
gives every answer of its source, also where the entry condition fails, so
the caller has no condition to prove. `--check-known` compares only these
calls and takes partial callers.

A partial proof can also use another partial proof. It only speaks about
inputs for which the caller's source gives an answer. That source then got
an answer from every function that it called, and for those calls the
partial proof of the function says what the code gives. The list of answers
in the caller's theorem holds just these. A full proof has to show that the
answers exist, so `match_known` refuses a partial proof there.

The called function's proof can end at an error report
([see below](#proofs-that-leave-out-error-reports)). Its source has no answer
behind the report, and so the caller has none either. The caller's receipt
then lists the same report under `assumes`, and `match_known` refuses one
that leaves it out. A field that the function only changes behind the report
isn't part of its proof, and the answer doesn't have it.

A proof that is used this way can use further proofs. The caller's plan entry
names those too, although it doesn't call them itself, so that both readers
read each function as its own proof does. Where a named function has
no reading with the names before it, [capture.py](../trusted/capture.py) reads it without them.
Nothing enforces that an entry is complete. The readers
follow the body of a function that the entry leaves out, and what the caller
assumes is compared with the receipt in both cases. `order` in the capture
lists the named ones, each after the ones that it calls. Every proof is still compared with
those that it uses directly, and a cycle is refused.
[`partial.goose`](../examples/known/partial.goose) has an example of each.

The called function can also be a writer, whose first parameter is the
growing byte array and whose others are numbers. `cc_run_writer` calls
`cc_number` 19 times this way. The question then holds all bytes that the
buffer has at the call, through `G.Filled`, and the answer (`S.Octets`) is
the whole buffer after it. The caller lends the free bytes that the writer's
own proof asks for (`LendAnswer`), and the machine traps if it has fewer left,
if the writer wants a field or a row, or if the buffer isn't open. A writer
that needs as many free bytes as a text is long has no such form yet.

With a separate output parameter, [`cc_param` and `cc_export_c_type`](contracts.md#printing-an-export-type-or-parameter-name)
read a record and pass one signed word to a known byte writer.
`W.print_run` accepts this call only on the designated output with no
other operands on the stack. The two published counts must agree with
the bytes written so far. The call consumes the writer's full reservation
and starts the next append with its answer. The machine refreshes output
locals and discards saved addresses and counts that could be stale.

A call inside another callee, conditional arm or loop cannot use this
rule. A read-only query can compute the word first. `W.print_looped`
checks call sites before copying the query's loop and uses the same
trip counts as the source. The [machine tests](../tests/DeferredCalls.bend)
cover stale locals, compact negative one, extra operands, misplaced calls
and insufficient space.

`cg_vector_memory` writes a prefix byte and calls `wb_u` three times
on the same buffer for the opcode, the alignment and the offset. The
procedure proof reserves one byte for the prefix and at most ten
for each call. Each request includes all the preceding bytes, even
when two operands are equal. The [closed examples](../tests/step_entries.py)
check that an answer about a different buffer cannot justify the call.

A condition can use the answers too. `["answer", ["weight", "b", "i"]]` is
the number that the call returns. `["after", ["mark", "b", "i", "k"], C]`
states C for the records after the call. A name before C stands for the
number that the call returned.

The [type flag query](../examples/lists/flags) can use a separate proof
whose helper has a private work list. All functions in that proof must
be read-only Boolean loops over the same const record reference and an
`i64`. Only one helper may hold a list of `i64`, and none of these
functions may depend on further replies or module variables. The list
never crosses the call boundary. The caller's receipt retains the free
channel and push-space assumption, even through further calls. The
module check rejects a missing requirement. Reading an embedded table
beside a reply is allowed only for a const predicate with no effects
or module flags.

Records by value, module variables read as a record, intrinsics and
functions with several results have no such form yet. The compiler
must keep the call. A body copied into its caller is refused. [known_calls.py](../tests/known_calls.py) proves small examples and
tries forged receipts, and [wasm_functions.py](../tests/wasm_functions.py)
runs callers in an engine together with the real code of these functions.

### Loops over a table that a row or record refers to

`for t, id in p.types` also works when `types` is a reference to an array.
The Python reader refuses a function that changes a visited table inside the
loop. The Goose reader does not look for every such change, but its model
alone never makes a proof. The replay check follows the calls of the
loop body and refuses one that changes the length of the visited table or
array of numbers. A table may grow after the loop, as in
`check_note_literal_use`.

### Proofs without the total statement

Many functions fault for some inputs that no caller passes, and writing the
condition that rules those inputs out can take longer than the rest of the
proof. A plan entry with `"partial": true`, or the option `--partial`, leaves
it out. Then the theorem says that the compiled code gives each result that
the source has. It does not say for which inputs the source has a result,
and nothing about the code for the others. The source has none, for example,
where a signed sum overflows, while the optimized code goes on with the
wrapped number.

Each loop has a [limit](#read-only-functions-with-any-loops) that depends only
on the inputs, and a loop that is still running at its limit counts as
having no result, in the source and in the code. With the total statement a
limit that is too small only loses the proof. Without it, nothing shows that
the limit is large enough: `while xs[i & 0] > i { i += 1; }` can need more
rounds than its limit allows, and then the theorem is empty for that input.
So the claim is that the code gives every answer that the source reaches
within its loop limits. Exhaustion alone says nothing about whether an
unbounded execution would terminate. For example, the
[three-row path comparison](../tests/paired_paths.py) has two cursors
that each advance twice through the same chain of wrappers. The four
rounds available for three rows run out just before comparing the two
names. The [full proof of that walk](contracts.md#comparing-two-node-paths)
requires its guard to finish within the limit.
The functions that write a number into code have a loop too. It shifts a
64-bit number by seven bits in each round, so its fixed limit of ten rounds
is always enough.
A called function with a proof of its own has the limits of that proof.
[`examples/agreed.json`](../examples/agreed.json) lists the compiler functions
that are proved this way. Some of them use the own proof of a function that they
call. Their test proves these functions again and compares the two. They are not in the compiler plan and not in its
count. The module check refuses such a proof in a check of calls, and
counts it apart elsewhere.

`Safety.total` is missing from such a proof, and `certified` says that each
answer of the source is the answer of the code. LAWS.bend has one law, that
the model equals the captured tree for all inputs. The receipt carries
`"partial": true`, and the replay check compares the statements with that
mark, so neither kind of proof passes for the other. The option can't be
combined with a condition or a stated result, which would need the total
statement. Recursive queries and functions that build a local record and hand
it to a query don't support it yet.

### Proofs that leave out error reports

Many compiler functions report an error for some inputs. They pass it to
`diagnose` or `diagnose_at`, which have no proof, or to a function such as
`cg_fail` that always ends in one of these. A partial proof of a function that
is read one statement at a time can end at such a call. The model takes an
input that reaches the call as one without a result, so the theorem says
nothing about it: not that the error is reported, and nothing about what the
function does before or after. For the other inputs it is an ordinary
[partial proof](#proofs-without-the-total-statement).

The receipt names each function that is called there, so `cg_fail` and not
`diagnose`, and its statement doesn't depend on what that function does. The
arguments of the call hold no other call and nothing that ends a loop or a
function, so an input that reaches the statement reaches the call unless it
faults. The statements from the call on are compared with the source text.

Both readers choose the calls in the same way: `diagnose`, `diagnose_at`, and
functions whose last statement is such a call and that hold no `return`,
`guard`, `?`, `defer` or `yield` before it. So the reader follows
`parse_error`, which can return without a report, while a proof ends at
`cg_fail`. A mistake in this choice can end a proof too early, but the receipt
still names the call.

The evidence lists these functions under `stops` and the receipt under
`assumes`. A plan entry needs `"partial": true` and, for example,
`"assumes": "diagnose"`, with commas between several names. [`examples/reported.json`](../examples/reported.json)
lists the compiler functions that are proved this way. They stand in no other
plan and in no count. [The test](../tests/reported.py) forges and removes the
mark, and changes the source and the code of
[a small program](../examples/reported/cursor.goose).

This differs from the functions of
[`examples/open_calls.json`](wasm.md#errors-reported-to-an-unproved-function). Their theorems do say
when the error is reported, and with which message.

### Read-only functions with any loops

A function that only reads can have `while` loops, `for` loops over an
i64 range, a slice or a table, and any nesting of these with `break`,
`continue`, `return`, assignments and branches. Selection first tries
the shapes described above. Only when none of them fits does it capture
the whole call graph [one statement at a time](../trusted/general_loops.py),
which the evidence records as `general`.
A plan entry with `"general": true`, or the option `--general`, asks for
this reading even if a known shape fits. The automatic proof needs that
for [`cc_place_type`](../examples/loops/cc_place_type.json), whose loop
also fits a shape that has only handwritten proofs.

A read-only query may declare several mutable local integer arrays before
its loops. Both readers require the explicit form
`var row: i64[N] = [0; N]`, with the same literal length in both places
and 1 to 65 cells. They check the element type, fixed layout and byte size.
Each array starts as a table of N singleton rows. `row[j]` reads its
sole column, and `row[j] = v` replaces that cell and rebinds this array
alone. A negative or out-of-range index faults. There is no growing,
aliasing or copying by reference in this rule. Arrays remain local to the
query.

An integer loop that moves through such an array gets N visits plus a
final test. `S.allowed` can defer unfolding until an argument is known.
Every value of that argument still gives N + 1 rounds. The evidence
also lists a separate loop for each optimized zero initializer. The
source repeat constructs a table directly. The Wasm theorem has to
show that the actual filling loop finishes, including its last cell.
The [small array test](../tests/fixed_rows.py) checks a nested recurrence
and a changed rotation against optimized executions, including a separate
out-of-bounds test of both readers.

For loops through input data, the interpreter allows one round
for each element of the slice or row of the table that it moves through,
and one for the last test. The capture picks the slice or table that the
loop runs over, or else the first one read at an index the loop changes, such
as `alts` in `roots[alts[i].root]`. If there is none, an index can also be a
name that each round sets from such a changing value, as `middle` in a
binary search. Running out is a fault in the source model
and a trap in the [Wasm model](wasm.md#a-limit-for-each-loop). A limit that
doesn't fit the loop can therefore lose a proof, but not make a wrong one
pass. Only a proof [without the total statement](#proofs-without-the-total-statement)
says less with such a limit. `loops` in the
capture lists these limits in source order, and the kernel compares them
with the limits of the compiled code.

A round starts by binding every live name again, in one fixed order. This
changes no value. It gives the state the same form before each round, so
the [generator](../proof_loops.py) can find the induction statements by
running one round and generalizing the result. It proves by induction
that the model agrees with the source, that every admitted input returns
and that the compiled code gives the same answer.

If the caller of a function with a condition has a loop, or the function
has one, [`proof_guards.py`](../proof_guards.py) proves that each call
meets the condition. It writes a value that asks only those conditions, in
the order of the evaluation, and shows that the caller's condition gives
an answer to all of them. Then the checked program and the source program
agree, with the result of each loop as a variable. The plan proves
[`cg_slot_at`](../examples/loops/cg_slot_at.json) this way.

The limits of a callee's loops are taken before the caller's first round. If
the callee loops over a part of a text, that part can be longer in a later
round. So when the first call also passes a text parameter of the checked
function, as in `same_bytes(part, name)`, the length of that parameter is the
limit. After a test that both have the same length, it fits every round.

A comparison such as `same_bytes(part, "GP_COMPILER_PARALLEL_MARKER")`
can take its bound from the second argument when that argument is a
plain ASCII literal. The reader checks the slice types, token and
single-loop shape. It counts the literal's bytes plus one final test
in the machine plan and uses the literal slot for the source loop.
The extracted program still reads the actual slice. The proofs
check that the two computations agree and that the entry condition
suffices to finish the scan.

In [the format hook search](../examples/loops/check_has_format_hooks.json),
`token_is` receives `"format"` inside the loop and forwards it to
`same_bytes`. The generator proves the call condition at each eligible row
by induction on the symbol scan. It keeps the inner loop count variable
when proving agreement, then instantiates it with seven rounds. For
totality it uses the checked end of the token and the length comparison
to prove that each of the six byte reads is in bounds. The kernel checks
both the count substitution and the byte bounds.

The position in an element loop is an ordinary `i64` sum. In a function with
such loops the Wasm rules don't take a sum for a position in the text of the
first parameter, which they do in functions that only cut that text.

A function may return two `i64` values. The compiled code then returns both on
the stack.

`x++` and `x--` on a mutable `i64` local are checked sums with 1. An `i64`
module constant may also be minus a power of two, from -1 to -2^62. Other
negative `i64` constants are refused.
The model compares an `i64` with a written `-2^k` in `S.against`, the same
order as elsewhere, which waits for the other operand so that a checker never
writes out the constant.

This profile excludes writes to caller storage, table growth, records
built by the function, and loops with no supported bound.

A read-only `while` loop with only 64-bit integer arguments can use
a fixed bound when its test reads a local that the body assigns. It
gets 64 body visits and one final test. A further visit faults. The
first argument delays expansion of the loop, without changing that
bound. The Wasm statement uses the same 65 visits.

For [opt_add_bits](../examples/loops/carry-addition/LAWS.bend), the
[carry proof](../src/CarryRounds.bend) shows why the loop finishes.
With each update, the carry gains another low zero bit. The
[sum proof](../src/CarrySum.bend) shows that the exclusive bits and
the shifted carry preserve the sum modulo the word width. Together
these give totality and the wrapped sum for every pair of inputs.
The [controls](../tests/word_loops.py) change the bound in both
directions, the carry, the step and the exit.

[`check_list_at`](../examples/loops/check_list_at.json) returns a value
and updates two cache entries. Indices zero and one bypass both caches.
For other indices the checker may swap the two entries before testing
whether to resume at a cached position. A missing item then returns
`-1` with that swap still visible. A hit saves the list head, requested
index and selected item, moving the old primary entry to the second
slot if the head changed.

The entry condition checks the links actually followed and the final
read. Each increment must be defined and the walk gets one step per
row plus the final test. An unused cache entry can contain an invalid
index. Even a cycle can give a result within this bound. This proves
what the checker does with the supplied cache. It does not establish
that the cache is consistent with earlier lookups. The [closed
cases](../tests/list_cached.py) compare both entries and the result.
The [engine tests](../tests/list_cached.mjs) also check the full memory
page on both returns and failed reads. The execution proof first checks
that the decoded instructions equal the shared code used by every path.
The kernel rejects each instruction change at that equality.

[`opt_mul_bits`](../examples/loops/shift-and-add/LAWS.bend)
returns the low 64 bits of the product for every pair of input words.
The outer loop tracks the partial sum plus the product of the shifted
factor and the remaining multiplier, modulo 2⁶⁴. A set bit runs the
inlined [carry loop](../src/BitAdder.bend) to completion before either
operand shifts. Each loop has a separate bound of 65 visits including
the final zero test. A second left shift in the [interpreter](../src/Wasm.bend)
consumes the truncated result of the first, masking each count separately.
The [controls](../tests/word_products.py) change both limits, both loop
bodies, the shifts and the result.

[`opt_isqrt_lt`](../examples/loops/strict-square-root/LAWS.bend)
returns zero for a nonpositive bound. For a positive bound it finds the
largest integer from 0 through 1,025 whose square is strictly below it.
The proof tracks the inequalities at both ends, checks every signed
addition, shift, product and subtraction, and shows that eleven updates
suffice. Agreement uses the compiler's full 65 rounds after a checked
equality of the source and machine limits. The Wasm tests sweep the
entire documented range 1 through 1,048,577 and both clamped extremes.

A counted walk can return an input row by value. `check_binding_at`
and `check_interval_at` start at `list.first`. Their [entry conditions](../examples/loops)
check every row used to read `next`, each counter increment and the
row copied after the loop. A nonpositive index returns the first row
if it exists. The input table supplies one round per row plus the final
test. A cycle is allowed when the requested index is reached in time.
A missing row or an exhausted budget gives no permission to call the
function. The [tests](../tests/counting_rows.py) check both admitted and
rejected inputs and change the limit, step, exit and final copy. They
[run both bodies](../tests/counting_rows.mjs) on cyclic and terminating chains.

[`check_mark_literal_binding`](../examples/loops/check_mark_literal_binding.json)
walks the same binding table but stops at the first matching parameter.
It sets the literal flag only if the matching row lies at or beyond the
typed prefix. The walk can end at a negative link. A missing row on the
path fails the condition, but a bad link after a match is never followed.
The [tests](../tests/literal_binding.py) check every row on return, including
unchanged flags on other matches.

[Generated programs](../tests/loop_sources.py) compare the captured
meaning with native runs, including programs that have to fault and loops
over texts.
[Runtime tests](../tests/loop_functions.mjs) compare the compiled
[compiler functions](../examples/loops) with their source on random
tables, including indices outside a table.

### The address of a returned record

The caller of a function that [returns a record](wasm.md#returning-a-record)
passes the address for it. The proofs assume that all bytes of the record
at that address are writable and separate from every input record, every
table and the frame of the function. The model has one state for the
result and another for the inputs, so it does not see an overlap. A
function that writes a field before it reads an input would give another
answer if the caller passed the input's own address, as in `a = f(a)`. A
record parameter without `&` is an address as well. The proof of a
function doesn't check its callers.

For a record built by the function, Wasm receipts must use format 8.
Both full and kernel-only replay rebuild the caller conditions from the
checked rows and the verified ABI. The conditions must name the record,
give its packed size and require the separation above. Regenerate older
receipts that described such an output as a 16-byte cursor. A function
that actually returns a cursor keeps its original calling convention.

The proof also assumes that the reserved frame fits above the incoming
stack pointer. The compiler emits a check for it, but neither the check
nor its place before the first store is part of the theorem.

The kernel rebuilds the offsets, widths and size of the record from the
archived declaration. The entry condition can exclude an overflow: under
the exact policy `["defined", ["i32.add", x, y]]` says that a sum fits.
Without it the source has no answer for such an input and the proof fails.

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
  Writable slices and tables of byte slices also require format 8 so replay
  checks their layout and caller obligations, including in kernel-only mode.

The [reference inventory](../trusted/reference.json) retains earlier
reviewed profiles of the source, contract and store groups. It holds only
the current Wasm profile. Earlier Wasm interpreters ran some counted loops
in a separate state without checking that every instruction in the loop
could be repeated there. An earlier result check could also read a table
address as a numeric answer. The current result check recognizes an i32
literal or offset followed by a flag, as in the
[lifetime root encoder](contracts.md). The literal must carry exactly 32
bits. The offset contributes its low 32 bits. This changes the Wasm and
store fingerprints because both reach the result check. Receipts that
use a retired Wasm profile need a new proof.
Review changes using `python3 -m trusted.reference` before adding an
entry. Preserve earlier entries for historical replay unless a flaw in
them lets a proof describe other behavior. To select a specific historical
semantics, check the actual profile hashes as well as the format number.

Full replay followed by detached checking passed on the 188-function
checkpoint's `lex_hex` (checkout `875208b`, source profile `af78cfd8…`)
and the later calendar `weekday` (source profile `4e9de894…`). Both are
format 8. The [contract tests](../tests/check.py) remove the original
project from its recorded location and check rejection after edits to
source, preconditions, input mappings, interpreter definitions and laws,
including changes accompanied by replacement receipt and certificate hashes.
