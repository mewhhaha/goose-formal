"""Reuse Bend and BendTT verdicts in CI when every input is byte-identical.

Install replaces both executables in the runner's private directory with
small launchers. They pin the real binaries, the Bend library and this file.
A launcher answers from the store only if a complete key matches. The key
covers the arguments, tools, relevant settings and the closed set of source
files. Anything it doesn't recognize goes to the real tool.

The nightly gate installs no store to read, so it checks everything again
and its records replace the store. Local commands never use this file.
"""

from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import zlib


VERSION = 1
VERDICT = b"ALL PROOFS CHECK"
FAILURE = b"SOME PROOFS FAIL"
HERE = b"\0cwd\0"
SETTINGS = ("BUN_JSC_maxPerThreadStackUsage", "LEAN_STACK_SIZE_KB")
IMPORT = re.compile(r"import(?:\s+Base|\s+(\.{1,2}/(?:\w+/|\.\./)*\w+\.bend)\s+as\s+\w+)\s*(?:#.*)?")


def digest(data):
    return sha256(data).hexdigest()


def closure(entry):
    """Hash the entry and all transitive imports, or return None if unsure.

    Bend also looks at sibling names, for example a LAWS.bend next to its
    proof. Include every Bend filename in the directories involved.
    """
    base = entry.parent
    files, names = {}, {}
    pending = [entry]
    while pending:
        path = Path(os.path.normpath(pending.pop()))
        key = os.path.relpath(path, base)
        if key in files:
            continue
        try:
            data = path.read_bytes()
            text = data.decode()
        except (OSError, UnicodeDecodeError):
            return None
        files[key] = digest(data)
        folder = os.path.relpath(path.parent, base)
        if folder not in names:
            names[folder] = sorted(p.name for p in path.parent.glob("*.bend"))
        for line in text.splitlines():
            line = line.strip()
            if line.startswith("#") or not re.search(r"\bimport\b", line):
                continue
            found = IMPORT.fullmatch(line)
            # Foreign code, packages and unusual layouts run without reuse.
            if not found:
                return None
            if found[1]:
                pending.append(path.parent / found[1])
    return dict(files=files, names=names)


def bend_request(args, cwd, env):
    """Describe a proof command as (key inputs, expected output) or None."""
    if len(args) < 2 or not re.fullmatch(r"\w+\.bend", args[0]):
        return None
    adapter = None
    if args[1:] == ["--verdict"]:
        output = env.get("GOOXEDO_PROOF")
        kernel = env.get("GOOXEDO_KERNEL")
        if (output is None) != (kernel is None):
            return None
        if output is not None:
            adapter = digest(Path(kernel).read_bytes())
    elif args[1:] == ["--check-only"]:
        output = None
    elif len(args) == 3 and args[1] == "-o" and re.fullmatch(r"\w+\.bendtt", args[2]):
        output = str(cwd / args[2])
    else:
        return None
    sources = closure(cwd / args[0])
    if sources is None:
        return None
    checker = env.get("BENDTT")
    if not checker:
        return None
    custom = {name: value for name, value in env.items()
              if name.startswith("BEND_") and name not in ("BEND_DIR", "BEND_NO_TELEMETRY")}
    return dict(args=args, sources=sources, checker=digest(Path(checker).read_bytes()),
                adapter=adapter, custom=custom), output


def kernel_request(args, cwd, env):
    if len(args) != 1:
        return None
    return dict(book=digest((cwd / args[0]).read_bytes())), None


def reusable(kind, args, code, stdout, stderr, output):
    """Only complete verdicts are recorded. Crashes and kills never are."""
    if code == 0:
        if kind == "bendtt" or args[1:] == ["--verdict"]:
            return VERDICT in stdout and (output is None or os.path.isfile(output))
        return output is None or os.path.isfile(output)
    if code != 1 or "-o" in args:
        return False
    return stdout.startswith(FAILURE) if kind == "bendtt" else FAILURE in stdout + stderr


def pack(code, stdout, stderr, book, cwd):
    here = os.fsencode(cwd)
    parts = [stdout.replace(here, HERE), stderr.replace(here, HERE), book or b""]
    body = b"".join(parts)
    head = dict(code=code, sizes=[len(p) for p in parts], book=book is not None, sha256=digest(body))
    return json.dumps(head).encode() + b"\n" + zlib.compress(body, 6)


def unpack(data, cwd):
    head, _, body = data.partition(b"\n")
    head = json.loads(head)
    body = zlib.decompress(body)
    if digest(body) != head["sha256"] or sum(head["sizes"]) != len(body):
        raise ValueError("damaged record")
    first, second, _ = head["sizes"]
    here = os.fsencode(cwd)
    return (head["code"], body[:first].replace(HERE, here), body[first:first + second].replace(HERE, here),
            body[first + second:] if head["book"] else None)


def lookup(stores, key, cwd):
    for store in stores:
        try:
            return unpack((Path(store) / key).read_bytes(), cwd)
        except (OSError, ValueError, KeyError, zlib.error):
            continue
    return None


def record(store, key, data):
    with tempfile.NamedTemporaryFile(dir=store, prefix=".", delete=False) as out:
        out.write(data)
    os.replace(out.name, Path(store) / key)


def launch(kind, real, tools):
    args, cwd, env = sys.argv[1:], Path.cwd(), os.environ
    new = env.get("CI_MEMO_NEW")
    stores = [new, env.get("CI_MEMO_STORE")] if env.get("CI_MEMO_REUSE") == "true" else []
    stores = [store for store in stores if store]
    make = {"bend": bend_request, "bendtt": kernel_request}[kind]

    def identify():
        request = make(args, cwd, env)
        if request is None:
            return None, None
        inputs, output = request
        settings = {name: env.get(name) for name in SETTINGS}
        data = json.dumps([VERSION, kind, tools, settings, inputs], sort_keys=True).encode()
        return digest(data), output

    try:
        key, output = identify() if new else (None, None)
    except OSError:
        key = None
    # The recording adapter must create its archive. Let it reject an old one.
    archive = env.get("GOOXEDO_PROOF") if kind == "bend" else None
    if key is None or (archive and os.path.lexists(archive)):
        os.execv(real, [real, *args])
    found = lookup(stores, key, cwd)
    if found is None:
        result = subprocess.run([real, *args], capture_output=True)
        code, stdout, stderr = result.returncode, result.stdout, result.stderr
        try:
            if reusable(kind, args, code, stdout, stderr, output):
                book = Path(output).read_bytes() if output and os.path.isfile(output) else None
                # Skip the record if an input changed during the check.
                if identify()[0] == key:
                    record(new, key, pack(code, stdout, stderr, book, cwd))
        except OSError as error:
            # Losing a record costs time later. It never changes a verdict.
            print(f"ci_memo: {error}", file=sys.stderr)
    else:
        code, stdout, stderr, book = found
        if book is not None:
            with open(output, "xb" if archive else "wb") as stream:
                stream.write(book)
        if log := env.get("CI_MEMO_LOG"):
            with open(log, "ab", buffering=0) as stream:
                stream.write(f"{kind} {key}\n".encode())
    sys.stdout.buffer.write(stdout)
    sys.stdout.buffer.flush()
    sys.stderr.buffer.write(stderr)
    sys.stderr.buffer.flush()
    # A signal has no exit code of its own. Report the shell's convention.
    os._exit(code if code >= 0 else 128 - code)


LAUNCHER = """#!{python} -IS
# Generated by tools/ci_memo.py. Pins the real tool and everything it loads.
from importlib.util import module_from_spec, spec_from_file_location
from hashlib import sha256
if sha256(open({module!r}, "rb").read()).hexdigest() != {sha!r}:
    raise SystemExit("changed launcher")
spec = spec_from_file_location("ci_memo", {module!r})
memo = module_from_spec(spec)
spec.loader.exec_module(memo)
memo.launch({kind!r}, {real!r}, {tools!r})
"""


def install(temp, module=Path(__file__).resolve()):
    """Wrap the verified tools once, after their own pins have been checked."""
    bend, kernel = temp / "bend/bin/bend", temp / "bendtt"
    library = {str(p.relative_to(temp)): digest(p.read_bytes())
               for p in sorted((temp / "bend/bend2").rglob("*")) if p.is_file()}
    real = {}
    for kind, path in (("bend", bend), ("bendtt", kernel)):
        real[kind] = path.with_name(kind + ".real")
        if real[kind].exists():
            raise ValueError("already installed")
    tools = dict(library=library, bend=digest(bend.read_bytes()), bendtt=digest(kernel.read_bytes()))
    for kind, path in (("bend", bend), ("bendtt", kernel)):
        path.rename(real[kind])
        # The kernel answers from the book alone, whatever Bend produced it.
        pins = tools if kind == "bend" else tools["bendtt"]
        path.write_text(LAUNCHER.format(python=sys.executable, module=str(module), sha=digest(module.read_bytes()),
                                        kind=kind, real=str(real[kind]), tools=pins))
        path.chmod(0o700)


def select(new, output, failed):
    """Keep new records. A failed job may have recorded a bad rejection."""
    output.mkdir(exist_ok=True)
    count = 0
    for path in sorted(new.iterdir()):
        if not re.fullmatch("[0-9a-f]{64}", path.name):
            continue
        data = path.read_bytes()
        if failed and json.loads(data.partition(b"\n")[0])["code"]:
            continue
        if (output / path.name).exists():
            continue
        shutil.copyfile(path, output / path.name)
        count += 1
    return count


def merge(sources, store):
    """Collect complete, readable records. Later sources never replace one."""
    store.mkdir(exist_ok=True)
    count = 0
    for path in sorted(p for source in sources for p in source.rglob("*") if p.is_file()):
        if not re.fullmatch("[0-9a-f]{64}", path.name):
            raise ValueError(f"unexpected record {path.name}")
        if not (store / path.name).exists():
            unpack(path.read_bytes(), Path("/"))
            shutil.copyfile(path, store / path.name)
            count += 1
    return count


def main(mode, *args):
    if mode == "install":
        install(Path(*args))
    elif mode == "select":
        new, output, status = args
        print(f"Saved {select(Path(new), Path(output), status != 'success')} new verdicts")
    elif mode == "merge":
        store, *sources = args
        print(f"Merged {merge(map(Path, sources), Path(store))} new verdicts, "
              f"{sum(1 for _ in Path(store).iterdir())} in total")
    else:
        raise SystemExit("usage: ci_memo.py install TEMP | select NEW OUTPUT STATUS | merge STORE SOURCE...")


if __name__ == "__main__":
    main(*sys.argv[1:])
