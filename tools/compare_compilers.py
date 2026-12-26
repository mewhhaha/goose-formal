"""Find changes in the planned compiler functions across two self-hosted builds.

    python3 tools/compare_compilers.py ../goose-to-wasm ../candidate > changes.csv

Each checkout supplies its own build/bin/goosew and selfhost/main.goose.
Compare original source text, the Wasm signature and all bytes of the body
(including local declarations and call indices). This is a migration aid.
Even a byte-identical body can call a changed function or use a new layout.
Nothing in this report authorizes proof reuse.
"""

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
from hashlib import sha256
import json
import re
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from trusted import helpers
from trusted.layout import Reader, checked_indices, layout
from trusted.modulecheck import declarations, hosted_flags, SELFHOST_PAGES
from trusted.syntax import Source


@dataclass(frozen=True)
class Function:
    source: str
    signature: tuple | None
    body: str | None
    ambiguous: bool = False


def plan(examples=ROOT / "examples"):
    """Read all compiler plans, keeping module names in the keys."""
    selected = {}
    for filename, kind in (("compiler.json", "full"), ("agreed.json", "partial"), ("reported.json", "reported")):
        for row in json.loads((examples / filename).read_bytes()):
            key = row["module"], row["function"]
            if key in selected:
                raise ValueError(f"duplicate planned function {key}")
            if (row.get("partial", False) is not (kind != "full")
                    or bool(row.get("assumes")) != (kind == "reported")):
                raise ValueError(f"wrong plan for {key}")
            selected[key] = kind
    return selected


def declaration(data, source, name, block):
    """Use checked coordinates and the independent lexer. Braces in strings and comments do not count."""
    i, j = source.locate(name), source.locate(block)
    if i == 0 or i >= j or source.tokens[i - 1][1] != "fn" or source.tokens[j][1] != "{":
        raise ValueError(f"expected function and block at {name['text']}")
    i -= 1
    while i and source.tokens[i - 1][1] in ("recursive", "pub", "inline", "export"):
        i -= 1
    depth = 0
    for k in range(j, len(source.tokens)):
        at, text = source.tokens[k]
        if text == "{":
            depth += 1
        elif text == "}":
            depth -= 1
            if depth == 0:
                return data[source.tokens[i][0]:at + 1]
    raise ValueError(f"unterminated function at {name['text']}")


def function_names(plain, named, imported, defined):
    """Read the extra name section only if it labels exactly the library we compared.

    The release backend writes imports, then every live Goose function in
    index order up to _start. Some runtime helpers after _start have no name.
    """
    if not named.startswith(plain):
        raise ValueError("--wasm-names changed the program")
    suffix = Reader(named[len(plain):])
    if suffix.byte() != 0:
        raise ValueError("expected a custom section")
    section = suffix.part()
    suffix.done()
    if section.vector() != b"name" or section.byte() != 1:
        raise ValueError("expected Wasm function names")
    names = section.part()
    section.done()
    entries = {}
    for _ in range(names.u32()):
        index, name = names.u32(), names.vector().decode()
        if index in entries or index >= imported + defined:
            raise ValueError("duplicate or out-of-range Wasm name index")
        entries[index] = name
    names.done()
    start = [i for i, name in entries.items() if name == "_start" and i >= imported]
    if len(start) != 1 or any(i not in entries for i in range(start[0])):
        raise ValueError("incomplete Wasm function names")
    by_name = defaultdict(list)
    for index in range(imported, start[0]):
        by_name[entries[index]].append(index)
    return by_name


def named_indices(declared, sources, stats, names):
    """The newer backend drops functions after checking reachability.

    Statistics give declaration sites but include functions that disappeared.
    The name section gives indices but omits source locations. Only identify
    a body if both halves of this join are unambiguous. None means ambiguous,
    a missing key means the function was not emitted.
    """
    reached = defaultdict(list)
    for entry in stats["function_names"]:
        reached[entry["name"]].append(entry)
    indices = {}
    for node, (name, line, module) in declared.items():
        if name not in names:
            continue
        sites = reached[name]
        if len(sites) != 1 or len(names[name]) != 1:
            indices[node] = None
            continue
        entry = sites[0]
        if (entry["id"], entry["source"], entry["line"]) != (node, sources[module], line):
            indices[node] = None
            continue
        indices[node] = names[name][0]
    return indices


def expanded(text):
    """Expand local.tee to local.set and local.get of the very same local."""
    result = []
    for line in text.splitlines():
        # helpers.text puts each instruction on a separate line.
        if re.fullmatch(r"22(?:[8-f][0-9a-f])*[0-7][0-9a-f]", line):
            result.extend(("21" + line[2:], "20" + line[2:]))
        else:
            result.append(line)
    return tuple(result)


def helper_difference(name, old, new):
    """Classify two bodies for review. Dropping a call needs a semantic review."""
    if old == new:
        return "same"
    before, after = expanded(old), expanded(new)
    if before == after:
        return "local.tee"
    if name in ("$append_image", "$reserve"):
        for i in range(len(before) - 2):
            if (before[i:i+3] == ("2000", "4104", "call $forward")
                    and before[:i] + before[i+3:] == after):
                return "omitted $forward"
    return None


def runtime_indices(binary):
    """These library builds emit their runtime functions after the unique start wrapper."""
    starts = [i for i, labels in binary.exports.items() if "_start" in labels]
    if len(starts) != 1 or starts[0] < binary.imported:
        raise ValueError("expected one defined _start wrapper")
    return range(starts[0] + 1, binary.imported + len(binary.bodies))


def runtime_changes(before, after):
    """Match helper descriptions independently of indices and addresses.

    Start with the pinned helper names. Only propagate a candidate name to
    its caller if there is exactly one match. A match here never extends
    the set of digests that the proof checker accepts.
    """
    names = helpers.check(before, runtime_indices(before))
    segments = list(before.active_segments())

    def old_name(i):
        return f"import {before.function_imports[i]}" if i < before.imported else names[i]

    original = {name: helpers.text(before, segments, i, old_name) for i, name in names.items()}
    segments = list(after.active_segments())
    indices = runtime_indices(after)
    found, active = {}, set()

    def identify(i):
        if i < after.imported:
            return f"import {after.function_imports[i]}"
        if i in found:
            return found[i][0]
        if i not in indices or i in active:
            raise ValueError(f"unexpected dependency on function {i} in a runtime helper")
        active.add(i)
        text = helpers.text(after, segments, i, identify)
        active.remove(i)
        matches = [(name, change) for name, old in original.items()
                   if (change := helper_difference(name, old, text))]
        if len(matches) != 1:
            raise ValueError(f"expected a unique match for runtime helper {i}, got {len(matches)}")
        name, change = matches[0]
        found[i] = name, change, sha256(text.encode()).hexdigest()
        return name

    for index in indices:
        identify(index)
    labels = {row[0] for row in found.values()}
    if len(labels) != len(found):
        raise ValueError("repeated runtime helper")
    return [(i, *found[i]) for i in indices], sorted(set(original) - labels)


def snapshot(root, selected):
    """Compile the whole library, then resolve names separately in each build."""
    root = root.resolve()
    compiler, tree = root / "build/bin/goosew", root / "selfhost"
    source = tree / "main.goose"
    version = subprocess.check_output([compiler, "--version"], text=True).splitlines()[0]
    print(f"{root.name}: {version}", file=sys.stderr, flush=True)
    help_text = subprocess.check_output([compiler, "--help"], stderr=subprocess.STDOUT)
    flags = [compiler, "--library", "-O2", *hosted_flags(SELFHOST_PAGES)]
    with tempfile.TemporaryDirectory() as work:
        wasm, stats = Path(work) / "library.wasm", Path(work) / "stats.json"
        subprocess.run([*flags, source, "--wasm-stats", stats, "-o", wasm], check=True, stdout=subprocess.DEVNULL)
        plain = wasm.read_bytes()
        binary = layout(plain)
        names = None
        if b"--wasm-names" in help_text.split():
            named = Path(work) / "named.wasm"
            subprocess.run([*flags, "--wasm-names", source, "-o", named], check=True, stdout=subprocess.DEVNULL)
            names = function_names(plain, named.read_bytes(), binary.imported, len(binary.bodies))
        ir = json.loads(subprocess.check_output([*flags, "--check", "--dump-ir", source]))
        stats = json.loads(stats.read_bytes())
    return collect(ir, tree, selected, binary, stats, names), binary


def collect(ir, tree, selected, binary, stats, names):
    declared = declarations(ir, tree)
    bindings = (checked_indices(ir, binary, stats) if names is None
                else named_indices(declared, ir["sources"], stats, names))
    grouped = defaultdict(list)
    for root_id, (name, _, module) in declared.items():
        path = Path(ir["sources"][module])
        key = path.relative_to(tree).as_posix(), name
        if key in selected:
            grouped[path].append((key, root_id))

    found = defaultdict(list)
    for path, functions in grouped.items():
        data = path.read_bytes()
        src = Source(data)
        for key, root_id in functions:
            node = ir["nodes"][root_id]
            name = ir["tokens"][node["token"]]
            block = ir["tokens"][ir["nodes"][node["right"]]["token"]]
            text = declaration(data, src, name, block)
            signature, code = None, None
            if (index := bindings.get(root_id)) is not None:
                # Compare full body bytes even for opcodes outside the proof interpreter.
                rank = index - binary.imported
                _, offset, size = binary.bodies[rank]
                code = sha256(binary.code[offset:offset + size]).hexdigest()
                signature = binary.signatures[rank]
            ambiguous = root_id in bindings and index is None
            found[key].append(Function(sha256(text).hexdigest(), signature, code, ambiguous))
    return found


def changes(selected, before, after):
    """Never pair functions by line, IR node number or Wasm index."""
    for key, kind in sorted(selected.items()):
        old, new = before.get(key, []), after.get(key, [])
        if len(old) != 1 or old[0].body is None:
            raise ValueError(f"expected one compiled baseline function for {key}")
        if len(new) != 1:
            yield (*key, kind, "missing" if not new else "ambiguous", "", "")
            continue
        a, b = old[0], new[0]
        text = "same" if a.source == b.source else "changed"
        if b.ambiguous:
            yield (*key, kind, text, "ambiguous", "ambiguous")
            continue
        if b.body is None:
            yield (*key, kind, text, "not emitted", "not emitted")
            continue
        yield (*key, kind, text, "same" if a.signature == b.signature else "changed",
               "same" if a.body == b.body else "changed")


def report(rows, out, summary):
    """Write one CSV with a separate human-readable summary."""
    writer = csv.writer(out, lineterminator="\n")
    writer.writerow(("module", "function", "plan", "source", "wasm_signature", "wasm_body"))
    writer.writerows(rows)
    print(f"Compared {len(rows)} planned functions.", file=summary)
    for keys, count in sorted(Counter(row[3:] for row in rows).items()):
        print(f"{count:4}  {' '.join(keys).rstrip()}", file=summary)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("baseline", type=Path)
    parser.add_argument("candidate", type=Path)
    parser.add_argument("--plans", type=Path, default=ROOT / "examples",
                        help="directory with compiler.json, agreed.json and reported.json")
    parser.add_argument("--helpers", action="store_true", help="compare runtime helpers to the pinned release")
    args = parser.parse_args()
    selected = plan(args.plans)
    old, baseline = snapshot(args.baseline, selected)
    new, candidate = snapshot(args.candidate, selected)
    if args.helpers:
        helpers_found, absent = runtime_changes(baseline, candidate)
        print(f"Compared {len(helpers_found)} runtime helpers.", file=sys.stderr)
        for i, name, change, digest in helpers_found:
            if change != "same":
                print(i, name, change, digest, file=sys.stderr)
        for name in absent:
            print("Missing helper", name, file=sys.stderr)
    rows = list(changes(selected, old, new))
    report(rows, sys.stdout, sys.stderr)


if __name__ == "__main__":
    main()
