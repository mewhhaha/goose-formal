"""Prove with two fast servers, for local work and pull requests.

Bend starts again for every function, and spends most of its time on shared
files and on comparisons that BendTT makes once more. The first server is
Bend itself with tools/fast/bend.patch: it stays up, keeps the shared files
and leaves out those comparisons. The second is tools/fast/checker.cpp, which
follows bendtt.lean and checks an equal definition only once.

The launchers of tools/ci_memo.py ask them if CI_FAST names a folder made by
`build`. Only a complete success counts. For a refusal, a crash, a timeout or
a request with any unusual setting the launcher runs the official tools, so
every refusal and message is theirs. The nightly run never sets CI_FAST.

    python3 tools/ci_fast.py build TEMP     build them in TEMP/fast, after ci_memo.py install TEMP
    python3 tools/ci_fast.py warm FAST      let Bend translate the shared files before the first proof
    python3 tools/ci_fast.py stop FAST      end the servers of this folder
"""

import contextlib
import fcntl
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import socket
import subprocess
import sys
import tempfile
import threading
import time

VERDICT = b"ALL PROOFS CHECK\n"
CHECKED = VERDICT + b"Use --verdict for mathematical validity.\n"
# The program inside the pinned Bend 2.0.41, before and after the patch.
PROGRAM = "38732e0072bd312eb4c513de5c49156cc2794a714d19d74a9c5393f064bca722"
PATCHED = "dd38dd617d40ed90709f68aa720f5854058a98fc1a9afebd0522a6b1317bb856"
START, LENGTH = 82481197, 357470
# A server without work ends. The largest proof takes about 20 seconds.
IDLE, PATIENCE = 120, 180
STACK = 80 * 1024 * 1024
# Bend needs up to 5 GB for more source than this. Only the first server gets it.
LARGE = 2_000_000
# What nearly every proof imports.
SHARED = ("Semantics", "Goose", "Refine", "Wasm", "Encode", "Memory")


def digest(data):
    return sha256(data).hexdigest()


def build(temp):
    """Prepare both servers beside the verified tools. Returns their folder."""
    root = Path(__file__).resolve().parents[1]
    sources = [root / name for name in ("tools/ci_fast.py", "tools/fast/bend.patch", "tools/fast/checker.cpp")]
    out = temp / "fast"
    out.mkdir()
    bend = temp / "bend/bin/bend.real"
    if not bend.is_file():
        raise SystemExit("install the launchers of tools/ci_memo.py first")
    with bend.open("rb") as file:
        file.seek(START)
        program = file.read(LENGTH)
    if digest(program) != PROGRAM:
        raise SystemExit("this isn't the Bend that tools/fast/bend.patch was made for")
    script = out / "bend.js"
    script.write_bytes(program)
    subprocess.run(["patch", "--quiet", "--batch", "--fuzz=0", "--no-backup-if-mismatch", script, sources[1]], check=True)
    if digest(script.read_bytes()) != PATCHED:
        raise SystemExit("tools/fast/bend.patch gives another program than expected")
    # Bend looks for its library beside the program.
    for path in (temp / "bend/bend2").iterdir():
        (out / path.name).symlink_to(path)
    compiler = os.environ.get("CC", "clang-18").replace("clang", "clang++")
    subprocess.run([compiler, "-std=c++17", "-O2", "-Wall", "-Wextra", "-Werror", sources[2], "-o", out / "checker", "-lpthread"], check=True)
    shutil.copyfile(sources[0], out / "ci_fast.py")
    # The key of every verdict from these servers includes this file.
    settings = dict(bend=str(bend), kernel=str(temp / "bendtt"), sources=[digest(path.read_bytes()) for path in sources],
                    adapters=[digest((root / "trusted" / name).read_bytes()) for name in ("record.py", "record_later.py")])
    (out / "settings.json").write_text(json.dumps(settings, sort_keys=True))
    return out


def commands(folder, settings):
    """How each server starts: Bend twice, since one proof keeps it busy."""
    stack = str(STACK - 2 * 1024 * 1024)
    env = dict(PATH=os.environ.get("PATH", ""), HOME=os.environ.get("HOME", "/"), BEND_NO_TELEMETRY="1", BUN_BE_BUN="1",
               BUN_JSC_maxPerThreadStackUsage=stack, BUN_JSC_forceRAMSize="4000000000")
    bend = [settings["bend"], "run", str(folder / "bend.js"), "--fast-server"]
    return dict(bend=(bend, env), checker=([str(folder / "checker"), "--server"], {}))


def room():
    """Allow a second Bend only where there is memory for both."""
    total = os.sysconf("SC_PAGE_SIZE") * os.sysconf("SC_PHYS_PAGES")
    return 2 if total > 14 << 30 else 1


def prepare():
    """Give a new server a deep stack. If memory runs out, it should end before any proof."""
    Path("/proc/self/oom_score_adj").write_text("500")
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (STACK if hard == resource.RLIM_INFINITY else min(STACK, hard), hard))


@contextlib.contextmanager
def reserve(folder, names):
    """Hold the first free server, or wait for one."""
    files = [open(folder / f"{name}.lock", "a") for name in names]
    held = None
    try:
        while held is None:
            for name, file in zip(names, files, strict=True):
                with contextlib.suppress(BlockingIOError):
                    fcntl.flock(file, fcntl.LOCK_EX | fcntl.LOCK_NB)
                    held = name
                    break
            else:
                time.sleep(0.02)
        yield held
    finally:
        for file in files:
            file.close()


def connect(folder, name, command, env):
    """Connect to a server that this process holds, and start it if needed."""
    at = folder / f"{name}.sock"
    deadline = time.monotonic() + 30
    process = None
    while True:
        link = socket.socket(socket.AF_UNIX)
        try:
            link.connect(str(at))
            return link
        except (FileNotFoundError, ConnectionRefusedError):
            link.close()
            if process is None:
                at.unlink(missing_ok=True)
                with open(folder / f"{name}.log", "ab") as log:
                    process = subprocess.Popen([*command, str(at), str(IDLE)], env=env, cwd=folder, stdin=subprocess.DEVNULL,
                                               stdout=log, stderr=log, start_new_session=True, preexec_fn=prepare)
                (folder / f"{name}.pid").write_text(str(process.pid))
            elif process.poll() is not None or time.monotonic() > deadline:
                raise
            time.sleep(0.02)


def end(folder, name):
    with contextlib.suppress(OSError, ValueError):
        pid = int((folder / f"{name}.pid").read_text())
        if str(folder / f"{name}.sock").encode() in Path(f"/proc/{pid}/cmdline").read_bytes().split(b"\0"):
            os.kill(pid, signal.SIGKILL)


def stop(folder):
    for path in folder.glob("*.pid"):
        end(folder, path.stem)


def ask(folder, settings, kind, request, large=False):
    """Return the answer of a server. Only "ok" confirms the request."""
    names = [kind] if kind == "checker" else ["bend0"] if large or room() == 1 else ["bend1", "bend0"]
    command, env = commands(folder, settings)[kind]
    with reserve(folder, names) as name:
        try:
            with connect(folder, name, command, env) as link:
                link.settimeout(PATIENCE)
                link.sendall(request.encode() + b"\n")
                answer = b""
                while part := link.recv(4096):
                    answer += part
            return answer.decode(errors="replace").removesuffix("\n")
        except TimeoutError:
            end(folder, name)
            return "unsure of anything in this time"


def warm(folder):
    """Give each Bend the files that every proof imports. It takes 12 seconds, while a job still reads its input."""
    settings = json.loads((folder / "settings.json").read_text())
    sources = Path(__file__).resolve().parents[1] / "src"
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        here = Path(temp).resolve()
        for path in sources.glob("*.bend"):
            shutil.copyfile(path, here / path.name)
        (here / "Warm.bend").write_text("import Base\n" + "".join(f"import ./{name}.bend as {name}\n" for name in SHARED))
        started = [threading.Thread(target=ask, args=(folder, settings, "bend", json.dumps([str(here / "Warm.bend"), str(here / f"book{i}")])))
                   for i in range(room())]
        for thread in started:
            thread.start()
        for thread in started:
            thread.join()


def refusal(book):
    """Name the definition of a book whose type the fast checker finds wrong, or return None.

    Only for tests that break a proof on purpose. What it says about a book is
    no evidence for a proof, and the nightly run asks the official kernel.
    """
    if not os.environ.get("CI_FAST"):
        return None
    folder = Path(os.environ["CI_FAST"])
    try:
        answer = ask(folder, json.loads((folder / "settings.json").read_text()), "checker", str(Path(book).resolve()))
    except Exception:
        return None
    found = re.fullmatch(r"no In (\S+): expected (?:a type that fits|equal sides)", answer)
    return found and found[1]


def settle(folder, kind, args, cwd, env, output):
    """Answer a request that tools/ci_memo.py recognized, or return None."""
    settings = json.loads((folder / "settings.json").read_text())
    if kind == "bendtt":
        return (0, VERDICT, b"") if ask(folder, settings, "checker", str(cwd / args[0])) == "ok" else None
    # Unknown adapters and kernels are there to test something.
    adapted = args[1:] == ["--verdict"] and output is not None
    if Path(env["GOOXEDO_KERNEL"] if adapted else env["BENDTT"]).resolve() != Path(settings["kernel"]):
        return None
    if adapted and digest(Path(env["BENDTT"]).read_bytes()) not in settings["adapters"]:
        return None
    if any(name.startswith("BEND_") and name not in ("BEND_DIR", "BEND_NO_TELEMETRY") for name in env):
        return None
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        book = Path(temp) / "book"
        large = sum(path.stat().st_size for path in cwd.glob("*.bend")) > LARGE
        if not (ask(folder, settings, "bend", json.dumps([str(cwd / args[0]), str(book)]), large) == "ok"
                and ask(folder, settings, "checker", str(book)) == "ok"):
            return None
        if output is not None:
            # The recording adapters never replace a book.
            with open(output, "xb" if adapted else "wb") as out:
                try:
                    out.write(book.read_bytes())
                except OSError:
                    os.unlink(output)
                    raise
    return 0, {"--verdict": VERDICT, "--check-only": CHECKED}.get(args[1], b""), b""


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("build", "warm", "stop"):
        raise SystemExit("usage: ci_fast.py build TEMP | warm FAST | stop FAST")
    print({"build": build, "warm": warm, "stop": stop}[sys.argv[1]](Path(sys.argv[2]).resolve()) or "")
