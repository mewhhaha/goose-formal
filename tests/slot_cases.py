"""Modules that name every value of the Wasm machine have to name new ones too.

Bend reports a missing case only when a proof uses the module. This finds it without a proof.
"""
from pathlib import Path
import re


ROOT = Path(__file__).resolve().parents[1]


def constructors():
    text = (ROOT / "src/Wasm.bend").read_text()
    text = text[text.index("\ntype Slot is Data:"):]
    return set(re.findall(r"^  ([A-Z]\w*)\{", text[:re.search(r"\n(def|law|type) ", text[1:]).start()], re.M))


def matches(text):
    """Each definition with the constructors that its longest match names, and all others in it."""
    for block in re.split(r"\n(?=def |law |type )", text):
        fronts = {}
        for line in re.findall(r"^    case (.*)", block, re.M):
            for found in re.finditer(r"W\.([A-Z]\w*)\{", line):
                fronts.setdefault(line[:found.start()], set()).add(found[1])
        if fronts:
            yield block.split("(")[0], max(fronts.values(), key=len), set(re.findall(r"W\.([A-Z]\w*)\{", block))


def main():
    slots, checked = constructors(), 0
    for path in sorted((ROOT / "src").glob("*.bend")):
        for name, named, mentioned in matches(path.read_text()):
            # A match with a catch-all names a few constructors.
            if len(named & slots) < len(slots) // 2:
                continue
            checked += 1
            # Some constructors are split further, or treated in front of the list.
            missing = slots - mentioned
            assert not missing, f"{path.name}: {name} has no case for {', '.join(sorted(missing))}"
    assert checked >= 6, checked
    print("Found every machine value in", checked, "exhaustive matches")


if __name__ == "__main__":
    main()
