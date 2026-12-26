"""Re-encode valid changes to the flat loop and test lost memo writes.

Run python3 tests/guarded_flat.py path/to/module.json after current replay.
Use the same module and child premises as tests/guarded_steps.py.
"""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from guarded_steps import FLAT, FLAT_CHILDREN, generate, instructions, loop
from trusted import kernel, layout, reference
from trusted.modulecheck import same


# Change the padding continue to an exit. For the bad scalar, tee the
# cleared ok bit and return it rather than branching to the memo setter.
# Finally, publish false instead of true after accepting a reference.
CHANGES = {
    "skip": ("51 0d 00 20 08 24 0b 0c 01", "51 0d 00 20 08 24 0b 0c 02"),
    "early": ("21 07 20 08 24 0b 0c 03", "22 07 20 08 24 0b 0f 00"),
    "stale": ("41 01 41 ff 01 71 21 06", "41 00 41 ff 01 71 21 06"),
}


def variants(work, module, index, binary, resolver):
    """Elaborate the changed loops beside the original, with their own byte laws."""
    target = work / "FlatScanTarget.bend"
    source = target.read_text()
    i = index[FLAT]
    data = instructions(binary, i)
    start = binary.body(i)[2]["instruction_offset"]
    same(module[start:start + len(data)], data, "flat body")
    for label, (old, new) in CHANGES.items():
        before, after = bytes.fromhex(old), bytes.fromhex(new)
        same(data.count(before), 1, label)
        same(len(before), len(after), label)
        raw = module[:start] + data.replace(before, after) + module[start + len(data):]
        # layout.body validates the edited function's control flow and stack.
        text = loop(layout.layout(raw), index, resolver, FLAT, FLAT_CHILDREN, "")
        part = text[text.index("def ops("):]
        source += "\n" + re.sub(r"\b(ops|encoding|linkage)\(", label + r"\1(", part)
    target.write_text(source)

    # The chosen image path must publish its positive memo bit. A child
    # returning the same flag with unchanged rows must fail this witness.
    with (work / "FlatScanExamples.bend").open("a") as out:
        out.write("""
def unchanged() -> C.Code:
  C.Bodies{W.Step{W.True32{},W.End{}},trap(),trap(),trap()}
""")

    # The four children are parameters, so mutate their consumer. Test that
    # overwriting the final table with the pre-frame rows invalidates the law.
    rule = work / "FlatScanRule.bend"
    source = rule.read_text()
    part = source[source.index("def decide("):source.index("def select(")]
    same(part.count("compare(j,b,zs,k,w)"), 1, "frame result")
    rule.write_text(source + "\n" + part.replace("def decide(", "def lost(")
                    .replace("compare(j,b,zs,k,w)", "compare(j,b,d,k,w)"))


def probe(work, proof, label, edits, goal, *, check_encoding=True):
    # Reuse the elaborated theorem unchanged. Include its dependencies
    # and, for Wasm, both target laws so an encoding failure cannot pass.
    definitions = proof.copy()
    edits_back = {alt: name for name, alt in edits.items()}
    for name, alt in edits.items():
        changed = reference.TOKEN.sub(lambda m: edits_back.get(m[0], m[0]), proof[alt])
        if proof[name] == changed and (not check_encoding or name.endswith(("ops", "encoding", "decide", "short"))):
            raise AssertionError(f"unchanged {label} {name}")
        definitions[name] = changed
    pending = [goal]
    if check_encoding:
        pending.extend(("FlatScanTarget_3a_encoding", "FlatScanTarget_3a_linkage"))
    seen = set(pending)
    for name in pending:
        for dep in reference.TOKEN.findall(definitions[name]):
            if dep in definitions and dep not in seen:
                pending.append(dep)
                seen.add(dep)
    if set(edits) - seen:
        raise AssertionError(f"{label} missed {set(edits) - seen}")
    file = work / "Probe.bendtt"
    file.write_text("\n\n".join(text for name, text in definitions.items() if name in seen) + "\n")
    verdict = subprocess.run([kernel.kernel_path(), file], capture_output=True, text=True)
    if not edits:
        same((verdict.returncode, verdict.stdout.strip()), (0, "ALL PROOFS CHECK"), "original proof")
    elif (verdict.returncode != 1
          or not verdict.stdout.startswith(f"SOME PROOFS FAIL\nIn {goal}:\nexpected: ")
          or "\nobserved: " not in verdict.stdout):
        raise AssertionError(f"unexpected {label} verdict: {verdict.stdout[:400]} {verdict.stderr[:200]}")
    print("Rejected" if edits else "Accepted", label, "at", goal, flush=True)


def check(path):
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        index, binary, resolver = generate(path, work)
        folder = path if path.is_dir() else path.parent
        variants(work, (folder / "Module.wasm").read_bytes(), index, binary, resolver)
        subprocess.run(["bend", "FlatScanExamples.bend", "-o", "Proof.bendtt"], cwd=work, check=True)
        proof = reference.declarations((work / "Proof.bendtt").read_text())
        subprocess.run([kernel.kernel_path(), work / "Proof.bendtt"], check=True)
        actual = "FlatScanPath_3a_actual"
        calls = "FlatScanCalls_3a_path"
        image = "FlatScanStep_3a_image__step"
        for goal in (actual, calls, image, "early"):
            probe(work, proof, "original", {}, goal)
        for label in CHANGES:
            prefix = "FlatScanTarget_3a_"
            edits = {prefix + name: prefix + label + name for name in ("ops", "encoding", "linkage")}
            probe(work, proof, label, edits, image if label == "stale" else actual)
        probe(work, proof, "lost image update", {"short": "unchanged"}, "early")
        probe(work, proof, "lost frame update", {"FlatScanRule_3a_decide": "FlatScanRule_3a_lost"}, calls)


if __name__ == "__main__":
    check(Path(sys.argv[1]))
