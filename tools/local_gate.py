"""Run the complete proof gate without GitHub, on one machine or on several.

It runs the same shards and final checks as the hosted gate, on a private
checkout of a commit. A proof whose inputs didn't change is looked up instead
of checked again, under the same rules as in CI (tools/ci_memo.py and
docs/proof-gate.md). Verdicts and shard results go to a shared folder, so
machines can divide the shards. The nightly run on main reads none of them.
New proofs go to the fast servers of tools/ci_fast.py, unless --official says
to use Bend and BendTT for everything, like the nightly run.

    python3 tools/local_gate.py --quick          only the checks without proofs
    python3 tools/local_gate.py                  the whole gate
    python3 tools/local_gate.py --join           help another machine with the same commit and base
    python3 tools/local_gate.py --status         which shards of this tree are finished
    python3 tools/local_gate.py --shards compiler-1 regression-core

One machine runs the whole gate. Any number of others join it and take the
shards that nobody has claimed. The first one also runs the final checks,
which reject results from another tree, plan or toolchain.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import contextlib
import fcntl
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import threading
import time
import zlib

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
from tools import ci_fast, ci_memo
from trusted.kernel import digest

SHARED = Path("/mnt/project-files/ci/gate")
# Receipts record absolute paths, as well as the launchers' digests. Every
# machine uses these same paths, like the hosted runners do.
WORK = Path("/tmp/gooxedo-gate")
REPO, GOOSE, TOOLS = WORK / "goose-formal", WORK / "goose-to-wasm", WORK / "tools"
GOOSE_PATHS = ("bootstrap", "host/web", "native", "scripts", "selfhost", "stdlib")
CLAIM_SECONDS = 45 * 60
EXAMPLES = "regression-examples-"
SLOW = ("regression-core", "regression-frontend", "regression-interfaces")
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


@contextlib.contextmanager
def atomic_write(path):
    """Show peers only a complete result or failure log."""
    path.parent.mkdir(parents=True, exist_ok=True)
    out = tempfile.NamedTemporaryFile(dir=path.parent, prefix=".", delete=False)
    try:
        with out:
            yield out
        os.replace(out.name, path)
    except BaseException:
        Path(out.name).unlink(missing_ok=True)
        raise


def publish(folder, stem, data):
    """Write a file named by its digest, so a reader can detect a partial copy."""
    name = f"{stem}{digest(data)}.tar"
    with atomic_write(folder / name) as out:
        out.write(data)
    return name


def candidates(folder, stem):
    for path in sorted(folder.glob(f"{stem}*.tar")) if folder.is_dir() else []:
        name = path.name[len(stem):-4]
        if HASH.fullmatch(name):
            yield path, name


def find(folder, stem):
    """Return the bytes of each complete file with this stem."""
    for path, name in candidates(folder, stem):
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


def install_tools(shared, official):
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
    if not official:
        ci_fast.build(TOOLS)


def extractor_releases(root, checkout):
    """Keep downloads between private checkouts, never the built extractor."""
    releases = root / "build/releases"
    releases.mkdir(parents=True, exist_ok=True)
    target = checkout / "build/releases"
    target.parent.mkdir(parents=True, exist_ok=True)
    # wtime-extractor.sh verifies both archives on every build, including
    # cache hits. Removing the temporary checkout only removes this link.
    target.symlink_to(releases, target_is_directory=True)


def environment():
    env = {key: value for key, value in os.environ.items() if not key.startswith(("BUN_", "GITHUB_", "CI_", "GOOXEDO_"))}
    # The proof pool can use every CPU. The regression and row schedulers
    # accept at most four and three workers respectively.
    jobs = os.cpu_count() or 1
    env.update(PATH=f"{TOOLS}/bend/bin:{env['PATH']}", BEND_DIR=str(TOOLS / "bend/bend2"), BENDTT=str(TOOLS / "bendtt"),
               GOOSEW=str(GOOSE / "build/bin/goosew"), SELFHOST=str(GOOSE / "selfhost"), CC=env.get("CC", "clang-18"),
               BEND_NO_TELEMETRY="1", PYTHONUNBUFFERED="1", GOOXEDO_JOBS=str(jobs),
               CI_CHECK_JOBS=str(min(jobs, 4)), CI_ROW_JOBS=str(min(jobs, 3)))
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


def write_claim(path):
    """Never expose an empty timestamp, even if the worker dies mid-write."""
    pending = path.with_name("." + path.name)
    try:
        pending.write_text(str(time.time()))
        pending.replace(path)
    finally:
        pending.unlink(missing_ok=True)


def renew_claim(path, done):
    """A long official check can outlast the timeout for an abandoned shard."""
    while not done.wait(CLAIM_SECONDS / 3):
        try:
            write_claim(path)
        except OSError as error:
            # A missed renewal may duplicate work. Only a result can finish it.
            print(f"Couldn't renew {path.name}: {error}", flush=True)


class Gate:
    def __init__(self, args, env, commit, tree):
        self.args, self.env, self.commit, self.tree = args, env, commit, tree
        self.store = args.cache / "store"
        self.verdicts = args.shared / "verdicts"
        self.rows, self.others, self.here, self.started = [], 0, 0, time.monotonic()
        self.lock, self.pulling = threading.Lock(), threading.Lock()
        self.token, self.settle = f"{os.getpid()}-{os.urandom(4).hex()}", 5
        self.running, self.stopped = set(), False
        self.unshared, self.sharing = set(), threading.Lock()

    def stop(self, *_):
        """End the workers of every stage. Each stage then shares its verdicts and gives up."""
        self.stopped = True
        for stage in list(self.running):
            with contextlib.suppress(ProcessLookupError):
                os.killpg(stage.pid, signal.SIGKILL)

    def launch(self, command, **options):
        """Run a stage in its own process group, so that no worker outlives it."""
        with subprocess.Popen(command, start_new_session=True, **options) as stage:
            self.running.add(stage)
            if self.stopped:
                self.stop()
            code = stage.wait()
            # A stage that failed leaves the processes that it started.
            with contextlib.suppress(ProcessLookupError):
                os.killpg(stage.pid, signal.SIGKILL)
            self.running.discard(stage)
        return code

    def run(self, name, command, extra=()):
        """Run one stage with its own record folder and keep its good verdicts."""
        new, offer, reused = (WORK / "stages" / name / part for part in ("new", "offer", "reused"))
        shutil.rmtree(new.parent, ignore_errors=True)
        new.mkdir(parents=True)
        log = self.args.logs / f"{name}.log"
        env = dict(self.env, CI_MEMO_NEW=str(new), CI_MEMO_STORE=str(self.store), CI_MEMO_LOG=str(reused),
                   CI_MEMO_REUSE="true", **dict(extra))
        if not self.args.official:
            env["CI_FAST"] = str(TOOLS / "fast")
        timed = ["python3", "tools/ci_timing.py", name.replace("_", "-"), *command]
        start = time.monotonic()
        with log.open("wb") as stream:
            code = self.launch(timed, cwd=REPO, env=env, stdout=stream, stderr=subprocess.STDOUT)
        count = ci_memo.select(new, offer, failed=code != 0)
        ci_memo.merge([offer], self.store)
        try:
            push(self.verdicts, offer, self.store)
        except OSError as error:
            print(f"Couldn't share the new verdicts: {error}")
        if self.stopped:
            raise SystemExit(f"Stopped during {name}, {count} new verdicts kept")
        hits = len(reused.read_text().splitlines()) if reused.exists() else 0
        self.rows.append((name, code == 0, count, hits))
        print(f"{'passed' if code == 0 else 'FAILED'} {name} in {time.monotonic() - start:.0f} s, "
              f"{count} new verdicts, {hits} reused" + ("" if code == 0 else f". See {log}"), flush=True)
        return code == 0

    def quick(self):
        jobs = [(Path(name).stem, ["python3", name]) for name in quick_tests(REPO)]
        jobs.append(("call-conditions", ["python3", "tools/check_calls.py"]))
        jobs.append(("compiler-readers", ["python3", "tools/check_readers.py"]))
        jobs.append(("proof-names", ["python3", "tools/check_names.py"]))
        jobs.append(("fast-servers", ["python3", "tests/ci_fast.py"]))
        with ThreadPoolExecutor(4) as pool:
            return all(list(pool.map(lambda job: self.run(*job), jobs)))

    def prepare(self):
        """Build the extractor, name this toolchain and read the shard plan."""
        if not self.run("extractor", ["make", "build/extract-wtime"]):
            raise SystemExit("the extractor doesn't build")
        files = [TOOLS / "bend/bin/bend", TOOLS / "bendtt", TOOLS / "ci_memo.py", GOOSE / "build/bin/goosew",
                 REPO / "build/extract-wtime", *([] if self.args.official else [TOOLS / "fast/settings.json"])]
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
        self.lanes["regression"] += self.lanes.pop("examples")

    def finished(self, shard):
        return next(find(self.results, f"{shard}."), None)

    def has_result(self, shard):
        """Poll without holding a whole archive. Final checks read and verify the bytes again."""
        for path, name in candidates(self.results, f"{shard}."):
            found = hashlib.sha256()
            with path.open("rb") as source:
                while block := source.read(256 * 1024):
                    found.update(block)
            if found.hexdigest() == name:
                return True
        return False

    def missing(self):
        return [shard for shards in self.lanes.values() for shard in shards if not self.has_result(shard)]

    def shard(self, shard):
        lane = next(name for name, shards in self.lanes.items() if shard in shards)
        print(f"started {shard}", flush=True)
        with self.pulling:
            pull(self.verdicts, self.store)
        temp, output = WORK / "stages" / f"{shard}-files", WORK / "stages" / f"{shard}-output"
        shutil.rmtree(temp, ignore_errors=True)
        temp.mkdir(parents=True)
        output.unlink(missing_ok=True)
        passed = self.run(shard, ["python3", "tools/ci_gate.py", "run", lane, shard],
                          dict(self.binding, RUNNER_TEMP=str(temp), GITHUB_OUTPUT=str(output)))
        try:
            if passed:
                publish(self.results, f"{shard}.", tar([(temp / "outgoing" / f"1-1-{shard}", "outgoing"), (output, "output")]))
                (self.results / f"{shard}.failed.log").unlink(missing_ok=True)
                self.here += 1
            else:
                with (self.args.logs / f"{shard}.log").open("rb") as log, \
                        atomic_write(self.results / f"{shard}.failed.log") as out:
                    shutil.copyfileobj(log, out)
        except OSError as error:
            # Without a result or a failure log, this machine would take the
            # same shard again as soon as it gave up the claim.
            with self.sharing:
                self.unshared.add(shard)
            print(f"Couldn't share the result of {shard}: {error}. Retry with --shards {shard}", flush=True)
            passed = False
        shutil.rmtree(temp)
        return passed

    def failures(self):
        return {path.name.partition(".")[0] for path in self.results.glob("*.failed.log")}

    def scheduling_failures(self):
        # A worker must be able to report an error while a claim settles.
        failed = self.failures()
        with self.sharing:
            return failed | self.unshared

    def claim_path(self, shard):
        return self.results / "claims" / f"{shard}.{self.token}"

    def claims(self, shard):
        """Tokens of the machines working on this shard, without abandoned ones."""
        active = []
        for path in (self.results / "claims").glob(f"{shard}.*"):
            try:
                if time.time() - float(path.read_text()) < CLAIM_SECONDS:
                    active.append(path.suffix[1:])
            except (OSError, ValueError):
                active.append(path.suffix[1:])  # Still being written or just released.
        return active

    def claim(self, shard):
        """Reserve a shard. Two machines may collide, then the lower token keeps it.

        A missed collision only repeats work, since both results are valid.
        """
        if self.claims(shard):
            return False
        path = self.claim_path(shard)
        path.parent.mkdir(parents=True, exist_ok=True)
        write_claim(path)
        time.sleep(self.settle)
        # It may have finished between reading the results and the claims.
        if min(self.claims(shard), default=self.token) == self.token and not self.has_result(shard):
            return True
        path.unlink(missing_ok=True)
        return False

    def next(self):
        """Claim the next shard, or say whether to wait for another machine."""
        with self.lock:
            failed = self.scheduling_failures()
            if self.args.stop and failed:
                return None, False
            available = set(self.missing()) - failed
            open_shards = [shard for shard in order(self.lanes) if shard in available]
            # These prove the same functions. Afterwards the examples only look them up.
            blocked = any(shard in open_shards for shard in self.lanes["compiler"])
            for shard in open_shards:
                if (blocked and shard.startswith(EXAMPLES)) or not self.claim(shard):
                    continue
                # A peer can publish a failure and release its claim between
                # our first scan and the end of the settling interval.
                failed = self.scheduling_failures()
                if shard not in failed and not (self.args.stop and failed):
                    return shard, True
                self.claim_path(shard).unlink(missing_ok=True)
                if self.args.stop:
                    return None, False
            return None, bool(set(open_shards) - failed)

    def work(self):
        """Take shards until every one has passed or failed somewhere."""
        while True:
            if self.stopped:
                raise SystemExit("Stopped")
            shard, more = self.next()
            if shard is None:
                if not more:
                    return
                time.sleep(15)
                continue
            path = self.claim_path(shard)
            done = threading.Event()
            renewal = threading.Thread(target=renew_claim, args=(path, done))
            try:
                renewal.start()
                self.shard(shard)
            finally:
                done.set()
                if renewal.ident is not None:
                    renewal.join()
                path.unlink(missing_ok=True)

    def share_work(self):
        with ThreadPoolExecutor(self.args.jobs) as pool:
            for worker in [pool.submit(self.work) for _ in range(self.args.jobs)]:
                worker.result()
        missing = self.missing()
        self.others = sum(map(len, self.lanes.values())) - len(missing) - self.here
        for shard in sorted(self.failures() & set(missing)):
            print(f"FAILED {shard}. See {self.results / shard}.failed.log. Retry it with --shards {shard}")
        return not missing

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
            lines.append(f"- {self.others} shards finished earlier or on other machines")
        if self.unshared:
            lines.append(f"- Could not share results for {', '.join(sorted(self.unshared))}")
        lines += [f"- Here: {sum(r[2] for r in self.rows)} proof verdicts checked, {sum(r[3] for r in self.rows)} reused, "
                  f"{len(self.rows)} stages in {total // 60:.0f} min {total % 60:.0f} s"]
        failed = [r[0] for r in self.rows if not r[1]]
        if failed:
            lines.append(f"- Failed: {', '.join(failed)}")
        return "\n".join(lines)


def order(lanes):
    """The slow shards first, and the examples after the proofs they reuse."""
    names = [shard for shards in lanes.values() for shard in shards]
    return sorted(names, key=lambda name: 2 if name.startswith(EXAMPLES) else 0 if name in SLOW else 1)


def execute(args, gate):
    """Return whether everything requested passed, and what that covers."""
    if args.quick:
        return gate.quick(), "quick checks"
    gate.prepare()
    if args.status:
        missing, failed = gate.missing(), gate.failures()
        for shard in order(gate.lanes):
            print("finished" if shard not in missing else "FAILED  " if shard in failed
                  else "running " if gate.claims(shard) else "waiting ", shard)
        return not missing, "shards finished"
    if args.shards:
        if unknown := set(args.shards) - set(order(gate.lanes)):
            raise SystemExit(f"unknown shards {sorted(unknown)}")
        return all([gate.has_result(shard) or gate.shard(shard) for shard in args.shards]), ", ".join(args.shards)
    if args.join:
        return gate.share_work(), "shards"
    passed = gate.quick() and gate.run("smoke", ["make", "wasm"])
    if not passed and args.stop:
        return False, None
    if not gate.share_work():
        return False, None
    for name, shards in gate.lanes.items():
        passed = gate.final(name, shards) and passed
    return passed, None


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    what = parser.add_mutually_exclusive_group()
    what.add_argument("--quick", action="store_true", help="skip everything that needs proofs")
    what.add_argument("--join", action="store_true", help="only take shards, for a gate that runs on another machine")
    what.add_argument("--shards", nargs="+", metavar="SHARD", help="run these shards")
    what.add_argument("--status", action="store_true", help="list the finished shards")
    parser.add_argument("--commit", default="HEAD", help="the commit to test")
    parser.add_argument("--base", default="origin/main", help="the main commit to merge into")
    parser.add_argument("--fresh", action="store_true", help="look up no verdict or result of an earlier gate")
    parser.add_argument("--official", action="store_true", help="give every new proof to Bend and BendTT themselves")
    parser.add_argument("--jobs", type=int, default=1, metavar="N",
                        help="run N shards at once. Two run out of memory on 16 GB with the long writers")
    parser.add_argument("--stop", action="store_true", help="stop at the first failure")
    parser.add_argument("--shared", type=Path, default=Path(os.environ.get("GOOXEDO_GATE", SHARED)))
    parser.add_argument("--cache", type=Path, default=Path.home() / ".cache/gooxedo-gate")
    args = parser.parse_args()
    if not __debug__:
        raise SystemExit("Python assertions are disabled")
    pinned = args.shared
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
        extractor_releases(ROOT, REPO)
        install_tools(pinned, args.official)
        if not args.quick and not args.status:
            print(f"Read {pull(args.shared / 'verdicts', args.cache / 'store')} shared verdicts", flush=True)
        else:
            (args.cache / "store").mkdir(parents=True, exist_ok=True)
            (args.cache / "packs").mkdir(exist_ok=True)
        env = environment()
        if args.jobs > 1:
            env["CI_WATCH"] = "false" # Several shards would mix up what they read.
        gate = Gate(args, env, commit, tree)
        for number in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            signal.signal(number, gate.stop)
        try:
            passed, scope = execute(args, gate)
        finally:
            ci_fast.stop(TOOLS / "fast")
        text = gate.summary(passed, scope)
    (args.logs / "summary.md").write_text(text + "\n")
    print("\n" + text)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
