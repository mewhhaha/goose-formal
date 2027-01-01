"""Bind the Goose and Wasm semantics to the actual declarations in BendTT.

Run python3 -m trusted.reference after reviewing a change to the trusted
interpreters. The command prints candidate fingerprints, never accepts them.
"""

from functools import lru_cache
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


PROFILES = Path(__file__).with_name("reference.json")
LIBRARIES = {
    "source": ("Signed", "Bits", "Semantics", "Goose"),
    "wasm": ("Wasm", "Encode"),
    "contracts": ("Contracts",),
    "store": ("Store", "Memory", "Bounds", "Refine"),
}
ROOTS = {
    "source": ("Goose_3a_", "Semantics_3a_"),
    "wasm": ("Wasm_3a_", "Encode_3a_"),
    "contracts": ("Contracts_3a_",),
    "store": ("Store_3a_",),
}
HEADER = re.compile(r"(?:opaque )?([a-zA-Z0-9_.]+) : ")
TOKEN = re.compile(r"[.a-zA-Z0-9_]+")
SPECIALIZATION = re.compile(r"Semantics_3a_apply\.qv(?:_[0-9]+)?")
# Bend writes one copy of a template for each function that it is given.
INSTANCE = re.compile(r"\.q[qv]*(?:_[0-9]+)?$")
STATEMENTS = ("Target_3a_", "Capture_3a_", "Model_3a_", "LAWS_3a_", "Safety_3a_", "Requires_3a_", "Ensures_3a_",
              "Records_3a_", "Tables_3a_", "Memory_3a_", "Bounds_3a_", "RecordWrite_3a_", "Mask_3a_", "Store_3a_")
ASSIGNMENT = re.compile(r"![+-]?x[0-9]+ = |=>|==|=")


@lru_cache(maxsize=1 << 13)
def declared(chunk):
    """The name in one canonical declaration. Most of them are in every book."""
    declaration, newline, body = chunk.partition("\n")
    header = HEADER.match(declaration)
    if (not header or not declaration.endswith(" =") or not newline or not body.startswith("  ")
            or "\n" in body or "#" in chunk or "\x00" in chunk
            or re.search(r"\bopaque\b", chunk[header.end():])
            or "=" in ASSIGNMENT.findall(declaration[:-2] + body)):
        raise ValueError(f"unrecognized BendTT declaration near {chunk[:69]}")
    return header[1]


@lru_cache(maxsize=1 << 13)
def words(text):
    """The different names in a text, in the order of their first use."""
    return tuple(dict.fromkeys(TOKEN.findall(text)))


def declarations(book):
    """Split only the canonical two-line declarations printed by Bend.

    BendTT itself checks the syntax and the proof. Reject comments, extra
    headers and shadowing. In a term the only single '=' is a let binding.
    """
    found = {}
    for chunk in book.rstrip("\n").split("\n\n"):
        name = declared(chunk)
        if name in found:
            raise ValueError(f"duplicate BendTT definition {name}")
        found[name] = chunk
    return found


def closure(definitions, group):
    """Visit definitions in a fixed order, including types and bodies.

    Bend specializes S.apply once per primitive, assigning .qv indices in
    order of first use. A model or proof helper can change this order.
    Assign a fresh identifier on the first *reference* from the trusted
    modules. Replace it at every use and in its definition. Retain the
    full type, implementation, opaque flag and all other names verbatim.
    """
    pending = sorted(name for name in definitions
                     if name.startswith(ROOTS[group]) and not SPECIALIZATION.fullmatch(name))
    seen = set(pending)
    aliases = {}
    result = []
    for name in pending:
        text = definitions[name]
        for word in words(text):
            if word in definitions and word not in seen:
                pending.append(word)
                seen.add(word)
                if SPECIALIZATION.fullmatch(word):
                    # NUL cannot occur in an accepted input.
                    aliases[word] = f"\0{len(aliases)}\0"
        if "Semantics_3a_apply.qv" in text:
            text = TOKEN.sub(lambda match: aliases.get(match[0], match[0]), text)
        result.append(text)
    return result


def separate(definitions, group):
    """Leave out copies of templates that only a proof uses.

    A proof can apply a template of the interpreter to its own handler.
    The interpreter never reaches such a copy, so it says nothing about the
    pinned semantics. No statement may depend on one.
    """
    copies = {name for name in definitions
              if name.startswith(ROOTS[group]) and INSTANCE.search(name) and not SPECIALIZATION.fullmatch(name)}
    pending = [name for name in definitions if name.startswith(ROOTS[group]) and not INSTANCE.search(name)]
    seen = set(pending)
    for name in pending:
        for word in words(definitions[name]):
            if word in definitions and word not in seen:
                pending.append(word)
                seen.add(word)
    extra = copies - seen
    # Follow the helpers behind each statement as well.
    stated = [word for name, text in definitions.items() if "_3a_" not in name or name.startswith(STATEMENTS)
              for word in words(text.partition("\n")[0]) if word in definitions and word != name]
    reached = set()
    while stated:
        name = stated.pop()
        if name in extra:
            raise ValueError(f"a statement depends on {name}, a copy of the {group} interpreter that nothing pins")
        if name not in reached:
            reached.add(name)
            stated += [word for word in words(definitions[name]) if word in definitions]
    return {name: text for name, text in definitions.items() if name not in extra}


def profile(folder, definitions, group):
    if group == "wasm":
        definitions = separate(definitions, group)
    blocks = closure(definitions, group)
    files = [lib + ".bend" for lib in LIBRARIES[group]]
    return {
        "declarations": len(blocks),
        "kernel_sha256": hashlib.sha256("\n\n".join(blocks).encode()).hexdigest(),
        "files": {name: hashlib.sha256((folder / name).read_bytes()).hexdigest() for name in files},
    }


def audit(folder, book, target, contracts):
    definitions = declarations(book)
    groups = ["source"]
    if target or "Encode_3a_bytes" in definitions:
        groups.append("wasm")
    if contracts or "Contracts_3a_enforce" in definitions:
        groups.append("contracts")
    # The first interpreter with isolated writer calls also pins the
    # flat-memory interpretation and its correspondence theorems.
    if "Wasm_3a_merge" in definitions and "Store_3a_absolute__store" in definitions:
        groups.append("store")
    trusted = json.loads(PROFILES.read_text())
    checked = {}
    for group in groups:
        actual = profile(folder, definitions, group)
        if actual not in trusted[group]:
            raise ValueError(f"unrecognized {group} interpreter in BendTT or archived library")
        checked[group] = actual["kernel_sha256"]
    return checked


def candidate(src):
    # Generate the reference without any projection, target, model or
    # user laws. No file from a receipt participates in this operation.
    with tempfile.TemporaryDirectory() as work:
        folder = Path(work)
        for names in LIBRARIES.values():
            for name in names:
                shutil.copyfile(src / f"{name}.bend", folder / f"{name}.bend")
        (folder / "Reference.bend").write_text(
            "import Base\nimport ./Encode.bend as E\nimport ./Contracts.bend as K\nimport ./Store.bend as T\n")
        subprocess.run(["bend", "Reference.bend", "-o", "Reference.bendtt"], cwd=folder, check=True)
        definitions = declarations((folder / "Reference.bendtt").read_text())
        return {key: [profile(folder, definitions, key)] for key in LIBRARIES}


if __name__ == "__main__":
    print(json.dumps(candidate(PROFILES.parent.parent / "src"), indent=2))
