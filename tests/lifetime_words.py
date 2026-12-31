"""Check both ways the compiler reads the packed LifeAlt record."""
import json

from changes import checked_rows, reject_ir, reject_stale_source, reject_wasm
from node_origins import source_literals


def check_source(folder):
    ir, root, cap = checked_rows(folder)
    name = cap.evidence["function"]
    assert name in ("life_alt_hash_step", "life_atom_hash")
    step = "life_alt_hash_step"
    literals = [
        (step, b"var x = (h ^ p1) * ", b"11400714819323198485", b"11400714819323198486"),
        (step, b"return (x ^ p2) * ", b"14029467366897019727", b"14029467366897019726"),
        (step, b"a.byteview { flags |= ", b"4", b"2"),
    ]
    if name == "life_atom_hash":
        literals.extend([
            (name, b"return life_hash_finish(life_alt_hash_step(", b"1469598103934665603", b"1469598103934665602"),
            ("life_hash_finish", b"x = h ^ (h >> 29); x *= ", b"1099511628211", b"1099511628212"),
        ])
    source_literals(folder, cap, literals)
    # Include the body of each inlined helper in both sets of edits.
    nodes = [ir["nodes"][n["id"]] for n in cap.evidence["nodes"]]
    reads = [(n, "symbol", -1) for n in nodes if n["kind"] in (17, 20, 21, 48)]
    values = [(n, "integer", n["integer"] + 1) for n in nodes if n["kind"] in (12, 18, 19, 22)]
    assert (len(reads), len(values)) == ((25, 28) if name == step else (36, 37))
    # Unsigned words are carried in a signed IR field. Their spelling is
    # checked by the source comparison after the expression is captured.
    words = [edit for edit in values if edit[0]["kind"] == 12 and edit[0]["type_id"] == 9]
    assert len(words) == (6 if name == step else 8)
    reject_ir(ir, root, reads + [edit for edit in values if edit not in words])
    for edit in words:
        original = edit[0]["integer"]
        owner = ("life_atom_hash" if original == 1469598103934665603 else
                 "life_hash_finish" if original == 1099511628211 else step)
        reject_stale_source(folder, ir, root, cap, [edit], reading=cap.reading, function=owner)


def check(folder):
    check_source(folder)
    record = json.loads((folder / "receipt.json").read_bytes())
    # Each step of the instruction stream has its own execution lemma.
    reject_wasm(folder, record, EDITS[record["function"]], goal="runs_*")


EDITS = {
    "life_alt_hash_step": [
        ("sign extend the root", "ad2001411b10fd174104", "ac2001411b10fd174104"),
        ("read the target as origin", "41046a4104", "41086a4104"),
        ("overlap the first two fields", "422086842103", "421f86842103"),
        ("read the origin as target", "10fd174108", "10fd174104"),
        ("read the unused word as bound", "10fd17410c", "10fd174110"),
        ("shift the bound too far", "422086842104", "422186842104"),
        ("read slotread as exact", "10fd174118", "10fd174119"),
        ("set bit zero for slotread", "20054202", "20054201"),
        ("use exact as byteview", "10fd17411a", "10fd174118"),
        ("reuse the slotread bit", "20054204", "20054202"),
        ("read the unused word as component", "10fd174114", "10fd174110"),
        ("overlap component with the flags", "20054220", "2005421f"),
        ("discard the incoming accumulator", "20002003", "20032003"),
        ("change the first multiplier", "4295f8a9fa97b7de9b9e7f", "4294f8a9fa97b7de9b9e7f"),
        ("change the second multiplier", "42cfd6d3bed2c7abd942", "42ced6d3bed2c7abd942"),
        ("add the last word", "8521020c00", "7c21020c00"),
    ],
    "life_atom_hash": [
        ("take the origin from the target", "41046a4104", "41086a4104"),
        ("read the bound as target", "10fd174108", "10fd17410c"),
        ("reuse the byteview flag for exact", "10fd174118", "10fd17411a"),
        ("reuse the exact flag for slotread", "10fd174119", "10fd174118"),
        ("use the wrong byteview bit", "20064204", "20064201"),
        ("read the unused field instead of component", "10fd174114", "10fd174110"),
        ("change the initial word", "428387f49c87f6c3b2142004", "428287f49c87f6c3b2142004"),
        ("add the first multiplier", "4295f8a9fa97b7de9b9e7f7e", "4295f8a9fa97b7de9b9e7f7c"),
        ("use the first pair twice", "20058542cfd6d3bed2c7abd942", "20048542cfd6d3bed2c7abd942"),
        ("add the second multiplier", "42cfd6d3bed2c7abd9427e", "42cfd6d3bed2c7abd9427c"),
        ("merge the final word with OR", "8521030c00", "8421030c00"),
        ("change the first final shift", "2003421d", "2003421e"),
        ("change the final multiplier", "42b38380808020", "42b28380808020"),
        ("change the second final shift", "2003421f", "2003421e"),
        ("retain the last bit", "22034201", "22034200"),
        ("make the last shift signed", "8821020c00", "8721020c00"),
        ("return the component and flags", "24012001", "24012006"),
    ],
}
