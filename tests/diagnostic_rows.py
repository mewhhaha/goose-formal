"""BendTT checks on row operations in the pinned optimized diagnostic body."""
import shutil

from prefix_frames import HERE, ROOT
from changes import elaborate_bodies, execution_probe
from diagnostic_syntax import fragments
from trusted import kernel, layout, reference, wasm


def allocation(work):
    shutil.copyfile(HERE / "frame_allocation.bend", work / "Allocation.bend")


def inline(lower, helper, ir, files):
    # Reuse the generated exact standalone source/target theorem. The
    # final refinement against the independent model belongs to the CLI.
    target, sep, _ = helper.modules(lower)[0].partition("law compiled:")
    assert sep and "law execution:" in target and "def execution(" in target
    return (lower.modules()["Capture.bend"], lower.evidence["functions"], helper.metadata,
            target.replace("import ./Model.bend as Model\n", ""), fragments(ir, files))


def standalone(data, metadata):
    assert metadata["function_index"] == 594
    reader, sig, _ = layout.layout(data).body(594)
    assert sig == (b"\x7f", b"\x7f")
    return wasm.Body.read(reader, None, [])


def library(data, work, companion):
    source, _, metadata, helper, expressions = companion
    with (work / "Target.bend").open("a") as out:
        out.write("\n" + standalone(data, metadata).declaration(594) + "\n")
    (work / "Helper.bend").write_text(helper)
    (work / "Capture.bend").write_text(source)
    (work / "Fragments.bend").write_text(expressions)
    for name in ("RoundFlow", "Sequence", "Token", "ListLinks", "LoopFrames"):
        shutil.copyfile(ROOT / "src" / f"{name}.bend", work / f"{name}.bend")
    for path in (HERE / "diagnostic_row_proofs").glob("Diagnostic*.bend"):
        shutil.copyfile(path, work / path.name)


def attach(data, work, companion):
    library(data, work, companion)
    with (work / "Verify.bend").open("a") as out:
        for name in ("Guards", "Zero", "Join", "Recurrence", "Fold", "Swap", "Loops"):
            out.write(f"import ./Diagnostic{name}.bend as {name}\n")


def audit(data, book, companion):
    source, functions, metadata, _, _ = companion
    kernel.audit_tree(book, source, functions)
    kernel.audit_encoding(book, data, metadata, 594)
    terms = reference.declarations(book)
    assert "Helper_3a_execution" in terms
    goals = {
        "Rows": "split reached clear_a clear_b clear_c first_store last_store leaves",
        "Guards": "exits distance lengths guards",
        "Index": "prev2 prev curr temp_a temp_b temp_c",
        "Word": "prev2_cell prev_cell curr_cell",
        "Fill": "turn",
        "Repeat": "cleared out update repeat finished",
        "Initialize": "a b c cleared complete",
        "Rotate": "first_seed last_seed start_row first_cell last_cell first_copy last_copy past answer",
        "Cell": "cost minimum up_last left_last diagonal_last swap_last dimensions crosses cutoff",
        "Copy": "complete rotation",
        "Seed": "complete seed",
        "Result": "update save answer",
        "Load": "loaded up",
        "Candidate": "predecessor read_first reread result",
        "Recurrence": "up minimum",
        "Zero": "zeros reset initialized prev2 prev curr",
        "Join": "seed_prev seed_prev2 start save rotate_prev2 rotate_prev answer",
        "Byte": "physical accessed shape source",
        "Fold": "split lowered result",
        "Swap": "path folded index dimensions older crossing first_row first_column",
        "Loops": "split prepare header enter advance",
        "Source": "read write init_a init_b init_c seed_a seed_b start save rotate_a rotate_b answer",
        "Agreement": "cost minimum up left diagonal swap cutoff ca prior cb older first_row first_column byte crossing",
        "Lower": "standalone caller source lower first prior next older keeps",
    }
    for module, names in goals.items():
        for name in names.split():
            term = f"Diagnostic{module}_3a_" + name.replace("_", "__")
            assert term in terms, term
    print("BendTT checked both entry guards, all row initializers, bounded accesses, recurrence steps, rotation and cutoff")
    print("Checked four integer ranges, four inlined byte folds and the full transposition guard against the source")
    print("These are operation-level proofs, with no whole-function distance receipt.")


# Each changed immediate or opcode has the same width and stack effect.
# The fresh encoding must pass, then execution must fail at the named lemma.
MUTATIONS = (
    ("Rows.reached", "prev overlaps prev2", [(88, 0x88, 0x80)]),
    ("Guards.guards", "length cutoff on equality", [(192, 0x57, 0x53)]),
    ("Rows.first_store", "initializer stride", [(295, 8, 4)]),
    ("Loops.prepare", "omit the last seed", [(647, 1, 0)]),
    ("Rotate.last_seed", "seed stride", [(700, 3, 2)]),
    ("Cell.left_last", "wrong predecessor row", [(1237, 25, 24), (1293, 25, 24)]),
    ("Lower.older", "changed inline case range", [(1523, 0xc1, 0xc2)]),
    ("Cell.crosses", "reversed transposition guard", [(1566, 0x47, 0x46)]),
    ("Cell.swap_last", "transposition at j-1", [(1584, 2, 1), (1640, 2, 1)]),
    ("Rotate.last_cell", "result stride", [(1694, 3, 2)]),
    ("Cell.cutoff", "cutoff on equality", [(1747, 0x57, 0x53)]),
    ("Rotate.last_copy", "rotate current into prev2", [(1826, 24, 25)]),
    ("Rotate.answer", "read half index", [(1952, 3, 2)]),
)


def mutated(target, body, edits):
    code = bytearray(body.instructions)
    for pos, old, new in edits:
        assert code[pos] == old
        code[pos] = new

    def link(index):
        assert index == 3069
        return 2

    other = wasm.Body.read(layout.Reader(bytes(code)), link, [])
    original = body.declaration(None)
    assert target.count(original) == 1
    return target.replace(original, other.declaration(None))


def reject_changes(work, body):
    target = (work / "Target.bend").read_text()
    variants = [mutated(target, body, edits) for _, _, edits in MUTATIONS]
    group = elaborate_bodies(work, [target, *variants])
    for (goal, label, _), source in zip(MUTATIONS, variants, strict=True):
        execution_probe(work, work, "Diagnostic" + goal, group=group)([(source, label)])
        print("Rejected", label, "at Diagnostic" + goal)
