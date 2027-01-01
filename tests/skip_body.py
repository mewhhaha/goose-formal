"""Inspect the body scanner's contract, source result and compiled branch choices."""
import json

from changes import checked_rows, reached, reject_body_uses, reject_stale_source, reject_wasm
from closed_terms import ClosedBook
from loop_cases import cases, seq
from trusted import reference


def bodies():
    for text, answer in [
        (b"", None), (b"}", 0), (b"{}", None), (b"{}}", 2), (b"}x", 0),
        (b"\xff\x00}", 2), (b"\r}", None), (b"\r\n}", 2),
        (b"//}", None), (b"//}\n}", 4), (b"//}\r\n}", 5), (b"//}\r}", None),
        (b"/**/}", 4), (b"/*}*/}", 5), (b"/*/**/}", None), (b"/*/**/*/}", 8),
        (b"/*\r*/}", None), (b"/*\r\n*/}", 6), (b"/*//*/}", None), (b"/*// */}", 7),
        (b"'}'}", 3), (b'"}"}', 3), (b'"\\', None), (b'"\\\n"}', 4),
        (b'"\n"}', None), (b'"\\\"}"}', 5), (b'"""a}""', None), (b'"""}"""}', 7),
    ]:
        yield (seq(text), 0, len(text)), True, "absent" if answer is None else answer
    text = seq(b"{}}")
    yield (text, 1, 2), True, 1
    yield (text, 2, 2), True, "absent"
    yield (text, 0, 2), True, "absent"
    yield (text, 2, 1), False, "absent"
    yield (text, 0, 4), False, 2  # A successful early return cannot establish the bound.
    yield (text, 3, 4), False, None
    yield (text, (1 << 64) - 1, 0), False, None


def check(folder):
    record = json.loads((folder / "receipt.json").read_bytes())
    assert {"total", "satisfiable", "compiled", "certified"} <= record["checks"].keys()
    assert "LoopAgreement.bend" in record["artifacts_sha256"]
    ir, root, original = checked_rows(folder)
    assert original.reading == "+"
    reject_body_uses(folder, 125)
    edits = [(n, "integer", n["integer"] + 1) for n in ir["nodes"].values()
             if n["id"] >= root and n["kind"] == 12 and n["type_id"] == 6]
    assert len(edits) == 26
    reject_stale_source(folder, ir, root, original, edits)
    book = (folder / "Proof.bendtt").read_text()
    cases(ClosedBook(book), bodies)
    # This equality must be used by the execution theorem, even if a
    # changed instruction would also cause a later loop lemma to fail.
    proof = reference.declarations(book)
    assert "BACKEND_3a_initial__code__same" in reached(proof, ["Target_3a_execution"])
    reject_wasm(folder, record, [
        ("initial depth", "024042012104", "024042022104"),
        ("outer carriage return", "200a410d46047f", "200a410c46047f"),
        ("opening brace", "41fb00470d00", "41fa00470d00"),
        ("closing depth", "200442017d2104", "200442017c2104"),
        ("line comment CR", "410d47054100", "410e47054100"),
        ("nested comment", "200642017c2106", "200642017d2106"),
        ("comment close", "200642017d2106", "200642017c2106"),
        ("triple-quote guard", "42027c2002530d00", "42027c2002550d00"),
        ("closing width", "42037c21050c01", "42027c21050c01"),
        ("single quote", "4127470d01", "4126470d01"),
        ("escape", "41dc004645", "41db004645"),
    ], goal="BACKEND.initial_code_same")
