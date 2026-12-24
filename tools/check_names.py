"""Look for names that a written proof uses and its shared module no longer has.

The shared modules are checked alone in minutes, but a proof in examples/ only
runs in its own shard. A definition that moved to another module then fails
late. This compares names and runs no proof, so it gives no proof credit.

    python3 tools/check_names.py
"""

from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
IMPORT = re.compile(r"^import \./(\w+)\.bend as (\w+)", re.M)
DEFINED = re.compile(r"^(?:def|law|type) (\w+)|^  (\w+)\{", re.M)


def defined(path, cache={}):
    """The names of a module, with the constructors of its types."""
    if path not in cache:
        cache[path] = {a or b for a, b in DEFINED.findall(path.read_text())}
    return cache[path]


def missing(path):
    """Qualified names without a definition, for the imports that src/ provides."""
    script = re.sub(r"#.*", "", path.read_text())
    text = re.sub(r"^import .*", "", script, flags=re.M)
    found = set()
    for module, alias in IMPORT.findall(script):
        source = ROOT / "src" / f"{module}.bend"
        # A module beside the proof or one generated for it has other names.
        if source.exists() and not (path.parent / source.name).exists():
            used = set(re.findall(rf"(?<![\w.]){alias}\.(\w+)", text))
            found |= {f"{alias}.{name} ({module})" for name in used - defined(source)}
    return sorted(found)


def main():
    paths = sorted({*ROOT.glob("examples/**/*.bend"), *ROOT.glob("src/*.bend")})
    failed = {path: names for path in paths if (names := missing(path))}
    for path, names in failed.items():
        print(f"{path.relative_to(ROOT)}: no definition of {', '.join(names)}", file=sys.stderr)
    if not failed:
        print(f"{len(paths)} modules use only names that exist.")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
