"""Reuse Bend and BendTT verdicts in CI when every input is byte-identical.

Install replaces both executables in the runner's private directory with
small launchers. They pin the real binaries, the Bend library and this file.
A launcher answers from the store only if a complete key matches. The key
covers the arguments, tools, relevant settings and the closed set of source
files. Anything it doesn't recognize goes to the real tool.

If CI_FAST is set, a proof without a record goes to the servers of
tools/ci_fast.py first. Their verdicts have keys of their own, which only
launchers with the same servers read.

The nightly gate runs the official tools and reads only the verdicts of its
own run, so it checks everything again, once. Its records replace the store.
Outside CI only the local gate uses this file.
"""

import contextlib
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import tempfile
import zlib


VERSION = 1
# The file beside offered records with the keys of those read from elsewhere.
USED = "used"
# Main keeps one store per group of jobs, so that no job downloads them all.
# One full run makes 1.3 GB for the compiler shards and 0.9 for each other
# group. GitHub drops the caches of a repository that were unused for longest,
# also the tools, when all pass 10 GB. Two versions of the stores must fit.
GROUPS = {"compiler": 1_600_000_000, "examples": 1_100_000_000, "regression": 1_100_000_000}
VERDICT = b"ALL PROOFS CHECK"
FAILURE = b"SOME PROOFS FAIL"
# Bend prints the same banner when its own stack overflows or it cannot load
# a file. Only a located or compared goal is a decision about the proof.
REASON = re.compile(rb"^(?:Location:|(?:- )?expected\s*: )", re.M)
OVERFLOW = b"stack overflow"
HERE = b"\0cwd\0"
SETTINGS = ("BUN_JSC_maxPerThreadStackUsage", "LEAN_STACK_SIZE_KB")
IMPORT = re.compile(r"import(?:\s+Base|\s+(\.{1,2}/(?:\w+/|\.\./)*\w+\.bend)\s+as\s+\w+)\s*(?:#.*)?")


def digest(data):
    return sha256(data).hexdigest()


def closure(entry):
    """Hash the entry and all transitive imports, or return None if unsure.

    Bend also looks at sibling names, for example a LAWS.bend next to its
    proof. Include every Bend filename in the directories involved. It
    resolves imports from real paths, so links are left to the real tool.
    """
    base = entry.parent
    if os.path.realpath(base) != str(base):
        return None
    files, names = {}, {}
    pending = [entry]
    while pending:
        path = Path(os.path.normpath(pending.pop()))
        key = os.path.relpath(path, base)
        if key in files:
            continue
        # Diagnostics name outside files by absolute path. Skip those too.
        if key.startswith("..") or os.path.realpath(path) != str(path):
            return None
        try:
            data = path.read_bytes()
            text = data.decode()
        except (OSError, UnicodeDecodeError):
            return None
        files[key] = digest(data)
        folder = os.path.relpath(path.parent, base)
        if folder not in names:
            siblings = list(path.parent.glob("*.bend"))
            if any(p.is_symlink() for p in siblings):
                return None
            names[folder] = sorted(p.name for p in siblings)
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
    text = stdout + b"\n" + stderr
    if code != 1 or "-o" in args or not REASON.search(text) or b"overflowed" in text or OVERFLOW in text.lower():
        return False
    return stdout.startswith(FAILURE) if kind == "bendtt" else FAILURE in text


def seal(key, code, sizes, book, body):
    return digest(json.dumps([key, code, sizes, book]).encode() + b"\n" + body)


def pack(key, code, stdout, stderr, book, cwd):
    here = os.fsencode(cwd)
    parts = [stdout.replace(here, HERE), stderr.replace(here, HERE), book or b""]
    body = b"".join(parts)
    head = dict(code=code, sizes=[len(p) for p in parts], book=book is not None)
    head["sha256"] = seal(key, *head.values(), body)
    return json.dumps(head).encode() + b"\n" + zlib.compress(body, 1)


def unpack(key, data, cwd):
    head, _, body = data.partition(b"\n")
    head = json.loads(head)
    body = zlib.decompress(body)
    if seal(key, head["code"], head["sizes"], head["book"], body) != head["sha256"] or sum(head["sizes"]) != len(body):
        raise ValueError("damaged record")
    first, second, _ = head["sizes"]
    here = os.fsencode(cwd)
    return (head["code"], body[:first].replace(HERE, here), body[first:first + second].replace(HERE, here),
            body[first + second:] if head["book"] else None)


def lookup(stores, key, cwd):
    for store in stores:
        try:
            return unpack(key, (Path(store) / key).read_bytes(), cwd)
        except (OSError, ValueError, KeyError, zlib.error):
            continue
    return None


def record(store, key, data):
    with tempfile.NamedTemporaryFile(dir=store, prefix=".", delete=False) as out:
        out.write(data)
    os.replace(out.name, Path(store) / key)


def follow_parent():
    # A caller's timeout kills this launcher. Take the real tool down too.
    import ctypes
    import signal

    ctypes.CDLL(None).prctl(1, signal.SIGKILL)


# The exit code for CI_FAST_ONLY when the official tools are needed.
UNSETTLED = 75


def fast_servers(folder):
    """Load the client that was built with the servers, and what tells them apart from others."""
    from importlib.util import module_from_spec, spec_from_file_location

    spec = spec_from_file_location("ci_fast", folder / "ci_fast.py")
    module = module_from_spec(spec)
    spec.loader.exec_module(module)
    return module, digest((folder / "settings.json").read_bytes())


def launch(kind, real, tools):
    args, cwd, env = sys.argv[1:], Path.cwd(), os.environ
    new = env.get("CI_MEMO_NEW")
    stores = [new, env.get("CI_MEMO_STORE")] if env.get("CI_MEMO_REUSE") in ("true", "run") else []
    stores = [store for store in stores if store]
    make = {"bend": bend_request, "bendtt": kernel_request}[kind]

    def identify():
        request = make(args, cwd, env)
        if request is None:
            return None, None
        inputs, output = request
        settings = {name: env.get(name) for name in SETTINGS}
        # Other runtime options could load code or change Bend itself.
        if any(name.startswith("BUN_") and name not in SETTINGS for name in env):
            return None, None
        settings["stack"] = resource.getrlimit(resource.RLIMIT_STACK)
        data = json.dumps([VERSION, kind, tools, settings, inputs], sort_keys=True).encode()
        return digest(data), output

    try:
        key, output = identify() if new else (None, None)
    except OSError:
        key = None
    # The recording adapter must create its archive. Let it reject an old one.
    archive = env.get("GOOXEDO_PROOF") if kind == "bend" else None
    # Bend starts the kernel's launcher. A verdict of the real tool, which gets
    # an official key, must not come from a fast checker behind it.
    official = {name: value for name, value in env.items() if name not in ("CI_FAST", "CI_FAST_ONLY")}
    if key is None or (archive and os.path.lexists(archive)):
        if env.get("CI_FAST_ONLY"):
            os._exit(UNSETTLED)
        os.execve(real, [real, *args], official)
    found = lookup(stores, key, cwd)
    if found is None and env.get("CI_FAST"):
        # A refusal or any trouble here only means that the real tool decides.
        try:
            folder = Path(env["CI_FAST"])
            servers, version = fast_servers(folder)
            fast_key = digest(f"{key} {version}".encode())
            found = lookup(stores, fast_key, cwd)
            if found is not None:
                key = fast_key
            elif settled := servers.settle(folder, kind, args, cwd, env, output):
                code, stdout, stderr = settled
                with contextlib.suppress(OSError):
                    book = Path(output).read_bytes() if output else None
                    if identify()[0] == key:
                        record(new, fast_key, pack(fast_key, code, stdout, stderr, book, cwd))
                finish(code, stdout, stderr)
        except Exception as error:
            # Bend takes any output of the kernel here for a failure.
            with open(Path(env["CI_FAST"]) / "errors.log", "a") as log:
                print(f"{kind} {args}: {error!r}", file=log)
    if found is None and env.get("CI_FAST_ONLY"):
        os._exit(UNSETTLED)
    if found is None:
        result = subprocess.run([real, *args], env=official, capture_output=True, preexec_fn=follow_parent)
        code, stdout, stderr = result.returncode, result.stdout, result.stderr
        try:
            if reusable(kind, args, code, stdout, stderr, output):
                book = Path(output).read_bytes() if output and os.path.isfile(output) else None
                # Skip the record if an input changed during the check.
                if identify()[0] == key:
                    record(new, key, pack(key, code, stdout, stderr, book, cwd))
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
    finish(code, stdout, stderr)


def finish(code, stdout, stderr):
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


def group(job):
    """The store that a job reads and that receives its records."""
    job = job.lower()
    return "compiler" if job.startswith("compiler") else "examples" if job.startswith("regression-examples") else "regression"


def keep(incoming, main, limits=GROUPS):
    """Add the records of each job to its group and drop the ones unused for longest.

    Returns the groups that changed. A record that a job only read from main
    comes as a name. It stays longer, but a store without it doesn't get it
    back, since the nightly run may have removed it.
    """
    jobs = {}
    for folder in incoming.iterdir():
        if not folder.is_dir() or not folder.name.startswith("memo-"):
            raise ValueError(f"unexpected artifact {folder.name}")
        jobs.setdefault(group(folder.name.removeprefix("memo-")), []).append(folder)
    changed = []
    for name, limit in limits.items():
        store = main / name
        fresh = jobs.get(name, [])
        store.mkdir(parents=True, exist_ok=True)
        count = merge(fresh, store)
        for path in (p for folder in fresh for p in folder.iterdir()):
            for key in path.read_text().split() if path.name == USED else [path.name]:
                if not re.fullmatch("[0-9a-f]{64}", key):
                    raise ValueError(f"unexpected record {key}")
                with contextlib.suppress(FileNotFoundError):
                    os.utime(store / key)
        size = dropped = 0
        for path in sorted(store.iterdir(), key=lambda p: p.stat().st_mtime_ns, reverse=True):
            size += path.stat().st_size
            if size > limit:
                path.unlink()
                dropped += 1
        print(f"- {name}: {count} new verdicts, {dropped} dropped, {sum(1 for _ in store.iterdir())} in total")
        if count or dropped:
            changed.append(name)
    return changed


def offer(delta, log, output):
    """Copy only the PR's records that this very run made or relied on, and name the others that it used."""
    used = {line.split()[1] for line in log.read_text().splitlines()} if log.exists() else set()
    output.mkdir(exist_ok=True)
    count = 0
    for path in delta.iterdir():
        if path.name in used and not (output / path.name).exists():
            shutil.copyfile(path, output / path.name)
            count += 1
    if others := sorted(key for key in used if not (output / key).exists()):
        (output / USED).write_text("\n".join(others) + "\n")
    return count


def share(store, offered, output):
    """Copy the records that this run read from main, for the next job of the same run only."""
    output.mkdir(exist_ok=True)
    names = (offered / USED).read_text().split() if (offered / USED).exists() else []
    for key in names:
        # A failed job names its own bad rejections too. They aren't in the store.
        if (store / key).exists():
            shutil.copyfile(store / key, output / key)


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
    for path in sorted(p for source in sources for p in source.rglob("*") if p.is_file() and p.name != USED):
        if not re.fullmatch("[0-9a-f]{64}", path.name):
            raise ValueError(f"unexpected record {path.name}")
        if not (store / path.name).exists():
            unpack(path.name, path.read_bytes(), Path("/"))
            shutil.copyfile(path, store / path.name)
            count += 1
    return count


def main(mode, *args):
    if mode == "install":
        install(Path(*args))
    elif mode == "select":
        folder, status = Path(args[0]), args[1]
        failed = status != "success"
        select(folder / "new", folder / "offer", failed)
        offer(folder / "delta", folder / "log", folder / "offer")
        share(folder / "store", folder / "offer", folder / "shared")
        count = select(folder / "new", folder / "delta", failed)
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            print(f"new={count}", file=output)
        reused = len((folder / "log").read_text().splitlines()) if (folder / "log").exists() else 0
        print(f"- Recorded {count} new verdicts and reused verdicts {reused} times.")
    elif mode == "merge":
        store, *sources = args
        print(f"Merged {merge(map(Path, sources), Path(store))} new verdicts, "
              f"{sum(1 for _ in Path(store).iterdir())} in total")
    elif mode == "group":
        print(group(*args))
    elif mode == "keep":
        changed = keep(*map(Path, args))
        with open(os.environ["GITHUB_OUTPUT"], "a") as output:
            for name in changed:
                print(f"{name}=true", file=output)
    else:
        raise SystemExit("usage: ci_memo.py install TEMP | select MEMO STATUS | merge STORE SOURCE... | group JOB | keep INCOMING MAIN")


if __name__ == "__main__":
    main(*sys.argv[1:])
