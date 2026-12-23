"""Run the complete proof gate without GitHub, on one machine or on several.

It runs the same shards and final checks as the hosted gate, on a private
checkout of a commit. A proof whose inputs didn't change is looked up instead
of checked again, under the same rules as in CI (tools/ci_memo.py and
docs/proof-gate.md). Verdicts and shard results go to a shared folder, so
machines can divide the shards. The nightly run on main reads none of them.

    python3 tools/local_gate.py --quick          only the checks without proofs
    python3 tools/local_gate.py                  the whole gate, using results that others finished
    python3 tools/local_gate.py --part 3/10      the third of ten parts, on this machine
    python3 tools/local_gate.py --shards compiler-1 regression-core
    python3 tools/local_gate.py --status         which shards of this tree are finished
    python3 tools/local_gate.py --wait 30        wait for the others, then only run the final checks

Every machine has to use the same commit. The final checks reject results
from another tree, plan or toolchain.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import fcntl
import io
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ci_memo
from trusted.kernel import digest

SHARED = Path("/mnt/project-files/ci/gate")
# Receipts record absolute paths, as well as the launchers' digests. Every
# machine uses these same paths, like the hosted runners do.
WORK = Path("/tmp/gooxedo-gate")
REPO, GOOSE, TOOLS = WORK / "goose-formal", WORK / "goose-to-wasm", WORK / "tools"
GOOSE_PATHS = ("bootstrap", "host/web", "native", "scripts", "selfhost", "stdlib")
WORKFLOW = Path(".github/workflows/proofs.yml")
HASH = re.compile("[0-9a-f]{64}")


def git(*args, folder=ROOT, text=True):
    result = subprocess.run(["git", "-C", folder, *args], check=True, capture_output=True, text=text).stdout
    return result.strip() if text else result


def pin(pattern, path):
    return re.search(pattern, path.read_text(), re.M)[1]


def quick_tests(root):
    """The hosted gate's own list of checks without proofs."""
    text = (root / WORKFLOW).read_text()
    plan = text[text.index("- &plan"):]
    return re.findall(r"python3 (tests/\w+\.py)$", plan[:plan.index("\n      - ")], re.M)


def publish(folder, stem, data):
    """Write a file named by its digest, so a reader can detect a partial copy."""
    folder.mkdir(parents=True, exist_ok=True)
    name = f"{stem}{digest(data)}.tar"
    with tempfile.NamedTemporaryFile(dir=folder, prefix=".", delete=False) as out:
        out.write(data)
    os.replace(out.name, folder / name)
    return name


def find(folder, stem):
    """Return the bytes of each complete file with this stem."""
    for path in sorted(folder.glob(f"{stem}*.tar")) if folder.is_dir() else []:
        name = path.name[len(stem):-4]
        if HASH.fullmatch(name):
            data = path.read_bytes()
            if digest(data) == name:
                yield data


def tar(entries):
    # A compiler shard has more than 500 MB of mostly repetitive proof text.
    data = io.BytesIO()
    with tarfile.open(fileobj=data, mode="w:gz", compresslevel=1) as out:
        for path, name in entries:
            out.add(path, name)
    return data.getvalue()


def untar(data, folder):
    with tarfile.open(fileobj=io.BytesIO(data)) as source:
        source.extractall(folder, filter="data")


def build_tools():
    """Collect the pinned tools of this machine for all the others."""
    bend, kernel = shutil.which("bend"), os.environ.get("BENDTT")
    goose = Path(os.environ.get("SELFHOST", ROOT.parent / "goose-to-wasm/selfhost")).resolve().parent
    revision = pin(r"GOOSE_REVISION: ([0-9a-f]{40})", ROOT / WORKFLOW)
    if not bend or not kernel or not (goose / "build/bin/goosew").is_file():
        raise SystemExit("Set PATH, BENDTT and SELFHOST for the pinned Bend, BendTT and compiler checkout.")
    source = Path(bend).resolve().parents[1]
    if (source / "bin/bend.real").exists():
        raise SystemExit("bend on PATH is a recording launcher. Use the original.")
    with tempfile.TemporaryDirectory() as temp:
        temp = Path(temp)
        copy = temp / "goose-to-wasm"
        copy.mkdir()
        untar(git("archive", revision, *GOOSE_PATHS, folder=goose, text=False), copy)
        subprocess.run(["git", "init", "-q", copy], check=True)
        (copy / ".git/HEAD").write_text(revision + "\n")
        shutil.copytree(goose / "build/bin", copy / "build/bin")
        shutil.copyfile(goose / "build/toolchain.json", copy / "build/toolchain.json")
        return tar([(copy, "goose-to-wasm"), (source, "tools/bend"), (Path(kernel).resolve(), "tools/bendtt")])


def install_tools(shared):
    """Unpack the shared tools, check their pins and add the recording launchers."""
    revision = pin(r"GOOSE_REVISION: ([0-9a-f]{40})", ROOT / WORKFLOW)
    recipe = digest((revision + (ROOT / "tools/ci-bend.sh").read_text()).encode())[:16]
    bundle = next(find(shared / "tools", f"{recipe}-"), None)
    if bundle is None:
        bundle = build_tools()
        publish(shared / "tools", f"{recipe}-", bundle)
        print("Shared the pinned tools of this machine", flush=True)
    untar(bundle, WORK)
    if digest((TOOLS / "bendtt").read_bytes()) != pin(r'^echo "([0-9a-f]{64})  \$BENDTT"', ROOT / "tools/ci-bend.sh"):
        raise SystemExit("BENDTT isn't the pinned kernel")
    if git("rev-parse", "HEAD", folder=GOOSE) != revision:
        raise SystemExit("the shared compiler checkout isn't at the pinned revision")
    shutil.copyfile(ROOT / "tools/ci_memo.py", TOOLS / "ci_memo.py")
    ci_memo.install(TOOLS, TOOLS / "ci_memo.py")


def environment():
    env = {key: value for key, value in os.environ.items() if not key.startswith(("BUN_", "GITHUB_", "CI_", "GOOXEDO_"))}
    jobs = str(os.cpu_count())
    env.update(PATH=f"{TOOLS}/bend/bin:{env['PATH']}", BEND_DIR=str(TOOLS / "bend/bend2"), BENDTT=str(TOOLS / "bendtt"),
               GOOSEW=str(GOOSE / "build/bin/goosew"), SELFHOST=str(GOOSE / "selfhost"), CC=env.get("CC", "clang-18"),
               BEND_NO_TELEMETRY="1", PYTHONUNBUFFERED="1", GOOXEDO_JOBS=jobs, CI_ARITHMETIC_JOBS=jobs, CI_ROW_JOBS="3")
    return env


def pull(shared, store):
    """Add the complete packs of verdicts that this machine hasn't read yet."""
    seen = store.with_name("packs")
    seen.mkdir(parents=True, exist_ok=True)
    store.mkdir(exist_ok=True)
    count = 0
    for path in sorted(shared.glob("*.tar")) if shared.is_dir() else []:
        if not HASH.fullmatch(path.stem) or (seen / path.stem).exists():
            continue
        data = path.read_bytes()
        if digest(data) != path.stem:
            print(f"Skipped the incomplete pack {path.name}")
            continue
        try:
            with tarfile.open(fileobj=io.BytesIO(data)) as pack:
                for item in pack:
                    if not item.isreg() or not HASH.fullmatch(item.name) or (store / item.name).exists():
                        continue
                    record = pack.extractfile(item).read()
                    ci_memo.unpack(item.name, record, Path("/"))
                    ci_memo.record(store, item.name, record)
                    count += 1
        except (tarfile.TarError, ValueError, KeyError, zlib.error) as error:
            print(f"Skipped the damaged pack {path.name}: {error}")
        (seen / path.stem).touch()
    return count


def push(shared, records, store):
    """Share one stage's new verdicts."""
    names = sorted(p.name for p in records.iterdir())
    if names:
        name = publish(shared, "", tar([(records / name, name) for name in names]))
        (store.with_name("packs") / name[:-4]).touch()


class Gate:
    def __init__(self, args, env, commit, tree):
        self.args, self.env, self.commit, self.tree = args, env, commit, tree
        self.store = args.cache / "store"
        self.verdicts = args.shared / "verdicts"
        self.rows, self.others, self.started = [], [], time.monotonic()

    def run(self, name, command, extra=()):
        """Run one stage with its own record folder and keep its good verdicts."""
        new, offer, reused = (WORK / "stages" / name / part for part in ("new", "offer", "reused"))
        shutil.rmtree(new.parent, ignore_errors=True)
        new.mkdir(parents=True)
        log = self.args.logs / f"{name}.log"
        env = dict(self.env, CI_MEMO_NEW=str(new), CI_MEMO_STORE=str(self.store), CI_MEMO_LOG=str(reused),
                   CI_MEMO_REUSE="false" if self.args.fresh else "true", **dict(extra))
        timed = ["python3", "tools/ci_timing.py", name.replace("_", "-"), *command]
        start = time.monotonic()
        with log.open("wb") as stream:
            code = subprocess.run(timed, cwd=REPO, env=env, stdout=stream, stderr=subprocess.STDOUT).returncode
        count = ci_memo.select(new, offer, failed=code != 0)
        ci_memo.merge([offer], self.store)
        try:
            push(self.verdicts, offer, self.store)
        except OSError as error:
            print(f"Couldn't share the new verdicts: {error}")
        hits = len(reused.read_text().splitlines()) if reused.exists() else 0
        self.rows.append((name, code == 0, count, hits))
        print(f"{'passed' if code == 0 else 'FAILED'} {name} in {time.monotonic() - start:.0f} s, "
              f"{count} new verdicts, {hits} reused" + ("" if code == 0 else f". See {log}"), flush=True)
        return code == 0

    def quick(self):
        jobs = [(Path(name).stem, ["python3", name]) for name in quick_tests(REPO)]
        jobs.append(("call-conditions", ["python3", "tools/check_calls.py"]))
        with ThreadPoolExecutor(4) as pool:
            return all(list(pool.map(lambda job: self.run(*job), jobs)))

    def prepare(self):
        """Build the extractor, name this toolchain and read the shard plan."""
        if not self.run("extractor", ["make", "build/extract-wtime"]):
            raise SystemExit("the extractor doesn't build")
        files = [TOOLS / "bend/bin/bend", TOOLS / "bendtt", TOOLS / "ci_memo.py", GOOSE / "build/bin/goosew",
                 REPO / "build/extract-wtime"]
        self.tools = digest(json.dumps([digest(path.read_bytes()) for path in files]).encode())
        self.results = self.args.shared / "results" / self.tree / f"{self.args.base[:12]}-{self.tools[:16]}"
        self.binding = {"GITHUB_RUN_ID": "1", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_STEP_SUMMARY": os.devnull,
                        "CI_CONTEXT_SHA256": digest(self.tree.encode()), "CI_TOOLS_SHA256": self.tools,
                        "BASE": self.args.base}
        output = WORK / "plan"
        subprocess.run(["python3", "tools/ci_gate.py", "plan"], cwd=REPO, check=True,
                       env=dict(self.env, GITHUB_OUTPUT=str(output)))
        self.lanes = {lane: json.loads(shards) for lane, _, shards in
                      (line.partition("=") for line in output.read_text().splitlines())}

    def finished(self, shard):
        return next(find(self.results, f"{shard}."), None)

    def missing(self):
        return [shard for shards in self.lanes.values() for shard in shards if self.finished(shard) is None]

    def shard(self, lane, shard):
        temp, output = WORK / "stages" / f"{shard}-files", WORK / "stages" / f"{shard}-output"
        shutil.rmtree(temp, ignore_errors=True)
        temp.mkdir(parents=True)
        output.unlink(missing_ok=True)
        passed = self.run(shard, ["python3", "tools/ci_gate.py", "run", lane, shard],
                          dict(self.binding, RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output)))
        try:
            if passed:
                publish(self.results, f"{shard}.", tar([(temp / "outgoing", "outgoing"), (output, "output")]))
            else:
                self.results.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(self.args.logs / f"{shard}.log", self.results / f"{shard}.failed.log")
        except OSError as error:
            print(f"Couldn't share the result of {shard}: {error}", flush=True)
            passed = False
        shutil.rmtree(temp)
        return passed

    def shards(self, lane, chosen):
        """Run the chosen shards that nobody finished yet."""
        failed = []

        def work(shard):
            if self.finished(shard) is not None:
                self.others.append(shard)
            elif not (self.args.stop and failed) and not self.shard(lane[shard], shard):
                failed.append(shard)

        # Many stages of a regression shard keep only one or two cores busy.
        with ThreadPoolExecutor(self.args.jobs) as pool:
            list(pool.map(work, chosen))
        return not failed

    def final(self, lane, shards):
        """Check the set of results the way the hosted Compiler and Regression jobs do."""
        temp, pins = WORK / "stages" / f"{lane}-files", {}
        shutil.rmtree(temp, ignore_errors=True)
        (temp / "incoming").mkdir(parents=True)
        for shard in shards:
            data = self.finished(shard)
            if data is None:
                return False
            untar(data, temp / "part")
            name, _, value = (temp / "part/output").read_text().strip().partition("=")
            pins[name] = value
            (temp / "part/outgoing").rename(temp / "incoming" / f"1-1-{shard}")
            shutil.rmtree(temp / "part")
        return self.run(lane, ["python3", "tools/ci_gate.py", "check", lane],
                        dict(self.binding, RUNNER_TEMP=str(temp), CI_SHARD_OUTPUTS=json.dumps(pins)))

    def summary(self, passed, scope):
        behind = subprocess.run(["git", "-C", ROOT, "merge-base", "--is-ancestor", self.args.base, self.commit]).returncode
        total = time.monotonic() - self.started
        lines = [f"**Local proof gate: {'passed' if passed else 'FAILED'}**" + (f" ({scope} only)" if scope else ""), "",
                 f"- Commit `{self.commit}`, tree `{self.tree}`",
                 f"- Main at `{self.args.base}`" + (", **not contained in this commit, so merge main and rerun**" if behind else "")]
        if self.others:
            lines.append(f"- {len(self.others)} shards finished earlier or on other machines")
        lines += [f"- Here: {sum(r[2] for r in self.rows)} proof verdicts checked, {sum(r[3] for r in self.rows)} reused, "
                  f"{len(self.rows)} stages in {total // 60:.0f} min {total % 60:.0f} s"]
        failed = [r[0] for r in self.rows if not r[1]]
        if failed:
            lines.append(f"- Failed: {', '.join(failed)}")
        return "\n".join(lines)


def split(lanes, part, parts):
    """Deal the shards out so that each machine gets both kinds of work."""
    names = [shard for shards in lanes.values() for shard in shards]
    return names[part - 1::parts]


def execute(args, gate):
    """Return whether everything requested passed, and what that covers."""
    if args.quick:
        return gate.quick(), "quick checks"
    gate.prepare()
    if args.status:
        failed = {path.name.partition(".")[0] for path in gate.results.glob("*.failed.log")}
        missing = gate.missing()
        for shard in (s for shards in gate.lanes.values() for s in shards):
            print(f"{'finished' if shard not in missing else 'FAILED  ' if shard in failed else 'missing '} {shard}")
        return not missing, "shards finished"
    lane = {shard: name for name, shards in gate.lanes.items() for shard in shards}
    if args.part or args.shards:
        chosen = split(gate.lanes, *args.part) if args.part else args.shards
        if unknown := set(chosen) - lane.keys():
            raise SystemExit(f"unknown shards {sorted(unknown)}")
        print(f"This machine runs {', '.join(chosen)}", flush=True)
        return gate.shards(lane, chosen), ", ".join(chosen)
    passed = gate.quick() and gate.run("smoke", ["make", "wasm"])
    if not passed and args.stop:
        return False, None
    if args.wait is not None:
        deadline = time.monotonic() + args.wait * 60
        while (missing := gate.missing()) and time.monotonic() < deadline:
            time.sleep(15)
        if missing:
            print(f"Still missing after {args.wait} minutes: {', '.join(missing)}")
            return False, None
        gate.others = list(lane)
    else:
        passed = gate.shards(lane, lane) and passed
        if not passed and args.stop:
            return False, None
    for name, shards in gate.lanes.items():
        passed = gate.final(name, shards) and passed
    return passed, None


def fraction(text):
    match = re.fullmatch(r"(\d+)/(\d+)", text)
    if not match or not 1 <= int(match[1]) <= int(match[2]):
        raise argparse.ArgumentTypeError("expected a part like 3/10")
    return int(match[1]), int(match[2])


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    what = parser.add_mutually_exclusive_group()
    what.add_argument("--quick", action="store_true", help="skip everything that needs proofs")
    what.add_argument("--part", type=fraction, metavar="K/N", help="run one of N parts of the shards")
    what.add_argument("--shards", nargs="+", metavar="SHARD", help="run these shards")
    what.add_argument("--status", action="store_true", help="list the finished shards")
    what.add_argument("--wait", type=float, metavar="MINUTES", help="wait for other machines, then run the final checks")
    parser.add_argument("--commit", default="HEAD", help="the commit to test")
    parser.add_argument("--base", default="origin/main", help="the main commit to merge into")
    parser.add_argument("--fresh", action="store_true", help="look up no verdict or earlier result")
    parser.add_argument("--jobs", type=int, default=1, metavar="N",
                        help="run N shards at once, which needs about 7 GB of memory each")
    parser.add_argument("--stop", action="store_true", help="stop at the first failure")
    parser.add_argument("--shared", type=Path, default=Path(os.environ.get("GOOXEDO_GATE", SHARED)))
    parser.add_argument("--cache", type=Path, default=Path.home() / ".cache/gooxedo-gate")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Python assertions are disabled")
    if args.fresh:
        # Private folders, so neither verdicts nor results of earlier runs count.
        args.cache = args.cache / f"fresh-{time.time_ns()}"
        args.shared = args.cache / "shared"
    if args.commit == "HEAD" and git("status", "--porcelain", "--untracked-files=no"):
        raise SystemExit("Commit your changes first. The gate tests an exact commit, never the working tree.")
    commit = git("rev-parse", "--verify", args.commit + "^{commit}")
    tree = git("rev-parse", "--verify", commit + "^{tree}")
    args.base = git("rev-parse", "--verify", args.base + "^{commit}")
    args.logs = ROOT / "build/local-gate"
    args.logs.mkdir(parents=True, exist_ok=True)

    with open(f"{WORK}.lock", "w") as lock:
        try:
            fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
        except BlockingIOError:
            raise SystemExit("Another local gate is running on this machine.") from None
        shutil.rmtree(WORK, ignore_errors=True)
        WORK.mkdir()
        subprocess.run(["git", "clone", "-q", "--shared", "--no-checkout", ROOT, REPO], check=True)
        git("fetch", "-q", ROOT, commit, args.base, folder=REPO)
        git("checkout", "-q", "--detach", commit, folder=REPO)
        install_tools(args.shared)
        if not args.quick and not args.status:
            print(f"Read {pull(args.shared / 'verdicts', args.cache / 'store')} shared verdicts", flush=True)
        else:
            (args.cache / "store").mkdir(parents=True, exist_ok=True)
            (args.cache / "packs").mkdir(exist_ok=True)
        gate = Gate(args, environment(), commit, tree)
        passed, scope = execute(args, gate)
        text = gate.summary(passed, scope)
    (args.logs / "summary.md").write_text(text + "\n")
    print("\n" + text)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
