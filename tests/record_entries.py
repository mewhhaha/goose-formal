"""Check the exact entry condition and every affected cell for compiler record updates."""
import json
import sys

from changes import changed_steps, checked_rows, reject_body_uses, reject_ir, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from proof_terms import wrap
from stack_scan import table
from step_entries import outcome


def atom(k, *args):
    return wrap("Semantics_3a_" + k, *args)


def record(*fields):
    value = atom("EmptyRecord")
    for number, item in reversed(fields):
        value = atom("Field", number, item, value)
    return atom("Good", value)


MOD = 1 << 64
HIGH = (1 << 63) - 1


def data(rows):
    return atom("Table", table(*rows))


def word(n):
    return atom("Word", n % MOD)


def bit(b):
    return atom("Bit", wrap(str(b)))


def parameter_uses():
    # A spare row is replaced. A count at or beyond the end appends
    # one row, without filling a gap or changing the old prefix.
    rows = [(6, 8, 10, 0), (12, 14, 16, 1)]
    for initial in (False, True):
        for used in (-1, 0, 1, 2, 4, HIGH - 1, HIGH):
            args = table(*rows), used % MOD, 22, 23, 24, wrap(str(initial))
            if used < 0 or used == HIGH:
                yield args, False, atom("Fault")
                continue
            after = rows.copy()
            after[used:used + 1] = [(22, 23, 24, int(initial))]
            yield args, True, record((0, data(after)), (12, word(used + 1)))


def region_calls():
    # The global list and the active batch can start at different lengths.
    batch = [(9, 8, 7, 6, 5), (11, 12, 13, 14, 15)]
    global_calls = [(1, 2, 3, 4, 5)]
    for enabled, active, callee, used in [
        (False, True, 8, -1), (False, False, 8, 2), (True, True, -1, HIGH),
        (True, False, 8, HIGH), (True, False, 0, -1),
        (True, True, 8, -1), (True, True, 0, 0), (True, True, 8, 1),
        (True, True, 8, 2), (True, True, 8, 3), (True, True, 8, HIGH),
    ]:
        args = (table(*batch), wrap(str(active)), used % MOD, table(*global_calls),
                wrap(str(enabled)), 29, 13, callee % MOD, MOD - 1)
        new, calls = batch.copy(), global_calls.copy()
        if enabled and callee >= 0:
            row = (29, callee, 13, MOD - 1, MOD - 1)
            if not active:
                calls.append(row)
            elif 0 <= used <= len(batch):
                new[used:used + 1] = [row]
                used += 1
            else:
                yield args, False, atom("Fault")
                continue
        yield args, True, record((4, data(new)), (5, bit(active)), (16, word(used)),
                                 (38, data(calls)), (50, bit(enabled)))


def seen():
    # Unobserved cells on both sides make a shifted store visible.
    rows = [tuple(range(11)), tuple(range(20, 31))]
    for places, refs, contents, place in [(56, 57, 58, 59), (1 << 31, 0, (1 << 32) - 1, 27)]:
        for index in (-1, 0, 1, 2, HIGH):
            args = table(*rows), place, refs, contents, places, index % MOD
            if not 0 <= index < len(rows):
                yield args, False, atom("Fault")
                continue
            after = rows.copy()
            old = rows[index]
            after[index] = (*old[:6], places, refs, contents, place, old[10])
            yield args, True, record((50, data(after)))


def base_hash():
    # Widen the signed fields before adding their offsets. Only site
    # starts at full width and can overflow a signed addition.
    for values in [(0, 2, 9, 8, 4), (4, -1, -3, -2, -1), (4, 1 << 30, 7, -(1 << 31), (1 << 31) - 1)]:
        kind, ty, places, cell, field = values
        for site in (-1 - HIGH, -2, -1, 0, HIGH - 1, HIGH):
            args = tuple(v % (1 << 32) for v in values) + (site % MOD,)
            if site == HIGH:
                yield args, False, atom("Fault")
                continue
            result = ((site + 1) * 14029467366897019727 ^ kind * 1609587929392839161
                      ^ (cell + 1) * 9650029242287828579 ^ (ty + 1) * 12682985525061530331
                      ^ (field + 2) * 6364136223846793005)
            if site < -1:
                result ^= 0x9E3779B97F4A7C15
            if kind == 4:
                result ^= places * 2870177450012600261
            yield args, True, atom("Good", word(result))


def undo():
    # The same target must fit all four arrays, including any shorter
    # one. Use distinct values so that swapping two arrays is visible.
    for lengths in [(0, 0, 0, 0), (3, 3, 3, 3), (4, 3, 2, 1), *[
            tuple(1 if j == i else 3 for j in range(4)) for i in range(4)]]:
        rows = [[(10 * i + k,) for k in range(n)] for i, n in enumerate(lengths)]
        for target in (-1, 0, 1, 2, 3, 4, 1 << 32, HIGH):
            args = tuple(table(*r) for r in rows) + (target % MOD,)
            if 0 <= target <= min(lengths):
                yield args, True, record(*[(182 + i, data(r[:target])) for i, r in enumerate(rows)])
            else:
                yield args, False, atom("Fault")


def symbols():
    # A missing entry gets the all-ones sentinel, distinct from a supplied
    # base of -2. The node argument itself is a word at the ABI boundary.
    sentinel, base = (1 << 32) - 1, (1 << 32) - 2
    for node in (2, MOD + 2):
        args = table(), table(), node, base, 17
        yield args, True, record((29, data([(sentinel,), (sentinel,), (base,)])),
                                 (30, data([(0,), (0,), (17,)])))
    for bases, counts in [([], []), ([5, 6], [7, 8]), ([9, 10, 11], [12]), ([], [3, 4, 5])]:
        for node in (-1 - HIGH, -1, 0, 1, 2, 4, (1 << 32) - 1, HIGH):
            a, b = [(n,) for n in bases], [(n,) for n in counts]
            args = table(*a), table(*b), node % MOD, 42, 17
            if node >= (1 << 32) - 1:
                yield args, False, atom("Fault")
                continue
            if node >= 0:
                a.extend([((1 << 32) - 1,)] * (node + 1 - len(a)))
                b.extend([(0,)] * (node + 1 - len(b)))
                a[node], b[node] = (42,), (17,)
            yield args, True, record((29, data(a)), (30, data(b)))


def nonnegative():
    sentinel = MOD - 2
    for initial in ([], [19], [9, sentinel, 0, 3]):
        for node in (-1 - HIGH, -1, 0, 1, 2, 4, 6, (1 << 32) - 1, HIGH, MOD + 2):
            for value in (0, (1 << 63), sentinel, MOD + 7, MOD + sentinel):
                rows = [(x,) for x in initial]
                # Pass oversized naturals through the ABI truncation in
                # Capture.inputs, including a second spelling of -2.
                args = table(*rows), node % MOD if node < 0 else node, value
                i = node - MOD if node >= MOD else node
                proof = value % MOD
                if i < 0 or i >= (1 << 32) - 1 and proof != sentinel:
                    yield args, False, atom("Fault")
                    continue
                if i < len(rows) or proof != sentinel:
                    rows.extend([(sentinel,)] * (i + 1 - len(rows)))
                    rows[i] = (proof,)
                yield args, True, record((33, data(rows)))


def replay_keys():
    sentinel = (1 << 32) - 1
    for initial in ([], [17], [9, sentinel, 0, 3]):
        for node in (-1 - HIGH, -1, 0, 1, 2, 4, 6, sentinel, HIGH, MOD + 2):
            for key in (0, sentinel - 1):
                rows = [(x,) for x in initial]
                args = table(*rows), node % MOD, key
                i = node - MOD if node >= MOD else node
                if i >= sentinel:
                    yield args, False, atom("Fault")
                    continue
                if i >= 0:
                    rows.extend([(sentinel,)] * (i + 1 - len(rows)))
                    rows[i] = (key,)
                yield args, True, record((28, data(rows)))


def examples(book, name):
    tests = {
        "cg_push_parameter_use": parameter_uses, "cg_region_call": region_calls,
        "life_summary_seen": seen, "life_summary_base_hash": base_hash,
        "wchk_commit_guses": undo, "wchk_set_fn_syms": symbols, "wchk_set_replay_key": replay_keys,
        "check_nonnegative_set": nonnegative,
    }[name]
    fuel, size, limit = book.fuel, book.nodes, sys.getrecursionlimit()
    try:
        sys.setrecursionlimit(max(limit, 20000))
        if name in ("wchk_set_fn_syms", "wchk_set_replay_key", "check_nonnegative_set"):
            # Check the last length that fits a u32 without materializing
            # billions of rows. The next node would need one row too many.
            for node, fits in [((1 << 32) - 2, True), ((1 << 32) - 1, False), (1 << 32, False)]:
                book.fuel, book.nodes = fuel, size
                args = (table(), table(), node, 42, 17) if name == "wchk_set_fn_syms" else (table(), node, 42)
                allowed = outcome(book, args, "Requires_3a_entry")
                assert allowed == book.quote(atom("Good", bit(fits)))
        for i, (args, permit, answer) in enumerate(tests(), 1):
            allowed = atom("Good", bit(permit))
            for fn, want in (("Requires_3a_entry", allowed), ("Capture_3a_tree", answer)):
                book.fuel, book.nodes = fuel, size
                got = outcome(book, args, fn)
                assert got == book.quote(want), (name, i, fn, got.pretty())
    finally:
        sys.setrecursionlimit(limit)
    print("Checked", i, "entries and complete results for", name)


def check_source(folder, name):
    ir, root, original = checked_rows(folder)
    nodes = ir["nodes"]
    reached = [nodes[n["id"]] for n in original.evidence["nodes"]]
    if name == "check_nonnegative_set":
        reject_body_uses(folder, 14)
    if name == "wchk_commit_guses":
        # Drop the target of one resize and leave its receiver intact.
        receivers = [nodes[n["first"]] for n in reached if n["kind"] == 20]
        assert len(receivers) == 4 and len({n["symbol"] for n in receivers}) == 4
        reject_ir(ir, root, [(n, "next", -1) for n in receivers])
        return
    changes = [(n, "integer", n["integer"] + 1) for n in reached
               if n["kind"] in (12, 19, 22)]
    if name == "life_summary_base_hash":
        # Other u64 coefficients still yield valid trees. Check those
        # trees against the original spelling of each literal.
        valid = [edit for edit in changes if edit[0]["kind"] == 12 and edit[0]["type_id"] == 9]
        assert len(valid) == 7
        reject_stale_source(folder, ir, root, original, valid, reading=original.reading)
        changes = [edit for edit in changes if edit not in valid]
    assert len(changes) == {
        "cg_push_parameter_use": 4, "cg_region_call": 6, "life_summary_seen": 4,
        "life_summary_base_hash": 22, "wchk_set_fn_syms": 12, "wchk_set_replay_key": 7,
        "check_nonnegative_set": 7,
    }[name]
    reject_ir(ir, root, changes)


CHANGES = {
    "cg_push_parameter_use": [
        ("replace a row when the index is at the end", "53450d00", "57450d00"),
        ("copy only part of the overwritten row", "4119fc0a00000c", "4118fc0a00000c"),
        ("copy only part of the appended row", "4119fc0a000020", "4118fc0a000020"),
        ("increment the used count twice", "42017c2102", "42027c2102"),
    ],
    "cg_region_call": [
        ("skip callee zero", "590d010b", "550d010b"),
        ("link the new call to row zero", "427f210c20", "4200210c20"),
        ("swap append and replacement", "51450d00", "52450d00"),
        ("skip a batch position", "42017c210c", "42027c210c"),
    ],
    "life_summary_seen": [
        ("allow the row at the end", "5a044041", "56044041"),
        ("use another places field", "412d6a4104", "41296a4104"),
        ("get refs from the place column", "41086a4104", "41046a4104"),
        ("get contents from refs", "410c6a4104", "41086a4104"),
        ("get place from contents", "41046a4104", "410c6a4104"),
    ],
    "life_summary_base_hash": [
        ("advance site twice", "42017c42cf", "42027c42cf"),
        ("replace the first xor with addition", "167e8520", "167e7c20"),
        ("drop the field offset", "42027c42ad", "42007c42ad"),
        ("include site minus one", "590d0020", "550d0020"),
        ("select a different effect kind", "4104470d00", "4105470d00"),
    ],
    "wchk_commit_guses": [
        ("reuse the literal undo table", "41a4a401411810", "41bca401411810"),
        ("reuse the index undo table", "41bca401411810", "41a4a401411810"),
        ("truncate the write table twice", "41d4a401411810", "41eca401411810"),
        ("truncate the non-null table twice", "41eca401411810", "41d4a401411810"),
        ("refuse equality for the first table", "4b04404183", "4f04404183"),
    ],
    "check_nonnegative_set": [
        ("fail to grow at the old end", "42208859450d00", "42208855450d00"),
        ("skip the wrong sentinel", "2002427e52", "2002427f52"),
        ("add an extra row", "200142017c220c", "200142027c220c"),
        ("fill gaps with minus one", "427e210d", "427f210d"),
        ("halve the fill stride", "200a4103746a", "200a4102746a"),
        ("halve the store stride", "2001a74103746a", "2001a74102746a"),
        ("store the node instead of the proof", "2002210c", "2001210c"),
        ("reject the largest valid length", "42ffffffff0f56", "42ffffffff0f5a"),
    ],
    "wchk_set_replay_key": [
        ("skip function zero", "590d000c01", "550d000c01"),
        ("leave the first missing row unallocated", "57450d00", "53450d00"),
        ("grow past the requested entry", "20004201", "20004202"),
        ("fill missing keys with zero", "427fa72103", "4200a72103"),
        ("refuse the last legal length", "42ffffffff0f56", "42ffffffff0f5a"),
        ("halve the row stride", "a7410274", "a7410174"),
        ("store a zero key", "20012103", "41002103"),
    ],
    "wchk_set_fn_syms": [
        ("skip function zero", "590d000c", "550d000c"),
        ("fill missing bases with zero", "427fa72104", "4200a72104"),
        ("grow the count table by an extra row", "42017c220e420053044041c9", "42027c220e420053044041c9"),
        ("halve the base stride", "4102746a21032001", "4101746a21032001"),
        ("halve the count stride", "4102746a21032002", "4101746a21032002"),
    ],
}


def check(folder):
    receipt = json.loads((folder / "receipt.json").read_bytes())
    name = receipt["function"]
    assert {"total", "satisfiable", "compiled"} <= set(receipt["checks"]) and "partial" not in receipt
    check_source(folder, name)
    examples(ClosedBook((folder / "Proof.bendtt").read_text()), name)
    if name == "check_nonnegative_set":
        # The final edit is tested at the u32 bound above. A real table of
        # that length cannot fit into the engine's 32-bit memory.
        changed_steps(folder, receipt, CHANGES[name][:-1], allow_abort=True)
    if name in ("wchk_set_fn_syms", "check_nonnegative_set"):
        # The proof splits this writer into pieces. Its execution lemma
        # first identifies their concatenation with the emitted body.
        goal = "BACKEND.same"
    elif name == "wchk_set_replay_key":
        goal = "BACKEND.machine"
    else:
        goal = "BACKEND.ran" if receipt["wasm"].get("procedure") else "Target.execution"
    reject_wasm(folder, receipt, CHANGES[name], goal=goal)
