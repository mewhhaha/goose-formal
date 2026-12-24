"""The longest text and the escapes that both readers accept outside writers."""
import json
from pathlib import Path
import subprocess
import tempfile

from trusted import capture

from changes import shaped_model

READ = {
    "short": '"key"',
    "escapes": r'"a\n\r\t\"\\"',
    "unicode": '"§"',
    "longest": '"' + "x" * capture.TEXT_LIMIT + '"',
}
BYTES = {"escapes": b'a\n\r\t"\\'}
# The compiler accepts these too, but the readers do not decode them.
REFUSED = {
    "zero": r'"a\0"',
    "hexadecimal": r'"\x41"',
    "too_long": '"' + "x" * (capture.TEXT_LIMIT + 1) + '"',
}


def spelled(contents):
    return "G.Literal{" + "".join(f"Con{{{b}n, " for b in contents) + "Nil{}"


def fixture(goosew):
    texts = READ | REFUSED
    source = "\n".join(f"fn {name}() -> const u8[:] {{ return {text}; }}" for name, text in texts.items())
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder) / "texts.goose"
        path.write_text(source + "\n")
        dump = subprocess.check_output([goosew, "--library", "--check", "--dump-ir", path])
    ir = json.loads(dump)
    words = {t["id"]: t["text"] for t in ir["tokens"]}
    roots = {words[n["token"]]: n["id"] for n in ir["nodes"] if n["kind"] == 3}
    for name, text in texts.items():
        try:
            tree = capture.capture_root(ir, roots[name])
        except ValueError as error:
            assert name in REFUSED, (name, error)
            continue
        assert name in READ, f"captured {name}"
        assert spelled(BYTES.get(name, text[1:-1].encode())) in str(tree.modules()), f"wrong bytes for {name}"
        model = shaped_model(dump, name, roots[name])
        assert model.returncode == 0, model.stderr
    print("Both readers accept", len(READ), "texts, the capture refuses", len(REFUSED))


if __name__ == "__main__":
    import os
    fixture(os.environ["GOOSEW"])
