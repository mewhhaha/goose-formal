"""Modules that name every value of the Wasm machine, or every source expression, have to name new ones too.

Bend reports a missing case only when a proof uses the module. This finds it without a proof.
"""
from pathlib import Path
import re
import sys


ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from trusted import procedure
import record_slices


def constructors(module, kind):
    text = (ROOT / "src" / module).read_text()
    text = text[text.index(f"\ntype {kind} is Data:"):]
    return set(re.findall(r"^  ([A-Z]\w*)\{", text[:re.search(r"\n(def|law|type) ", text[1:]).start()], re.M))


def matches(text, prefix):
    """Each definition with the constructors that its longest match names, and all others in it."""
    named = re.compile(rf"\b{prefix}\.([A-Z]\w*)\{{")
    for block in re.split(r"\n(?=def |law |type )", text):
        fronts = {}
        for line in re.findall(r"^    case (.*)", block, re.M):
            for found in named.finditer(line):
                fronts.setdefault(line[:found.start()], set()).add(found[1])
        if fronts:
            yield block.split("(")[0], max(fronts.values(), key=len), set(named.findall(block))


def check(module, prefix, kind, least):
    values, checked = constructors(module, kind), 0
    for path in sorted((ROOT / "src").glob("*.bend")):
        for name, named, mentioned in matches(path.read_text(), prefix):
            # A match with a catch-all names a few constructors.
            if len(named & values) < len(values) // 2:
                continue
            checked += 1
            # Some constructors are split further, or treated in front of the list.
            missing = values - mentioned
            assert not missing, f"{path.name}: {name} has no case for {', '.join(sorted(missing))}"
    assert checked >= least, checked
    return checked


def accesses():
    """The planner follows addresses through loads and stores. One that it doesn't know leaves a wrong stack."""
    known = {name for name in constructors("Wasm.bend", "Instr") if name.startswith(("Load", "Store"))}
    listed = procedure.LOAD | procedure.STORE
    assert known == listed, f"only one side knows {', '.join(sorted(known ^ listed))}"
    for name in known:
        trace = procedure.Trace({}, {}, 0)
        trace.stack = [("record", 0)] + [procedure.NOTHING] * (name in procedure.STORE)
        writes, _ = trace.follow(("Step", (name, 0, 0)))
        assert (writes, trace.stack) == (([procedure.SCALARS], []) if name in procedure.STORE else ([], [procedure.NOTHING])), name
    return len(known)


def main():
    print("Followed", accesses(), "kinds of loads and stores")
    print("Found every machine value in", check("Wasm.bend", "W", "Slot", 6), "exhaustive matches")
    print("Sorted", record_slices.terms(), "source expressions into reads and writes")
    print("Found every source expression in", check("Goose.bend", "G", "Expr", 5), "exhaustive matches")


if __name__ == "__main__":
    main()
