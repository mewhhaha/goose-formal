"""Check signed constants and the composed compiler writers.

The byte laws, the source trace and the optimized bodies are changed one at
a time. The runtime oracle is an assembler in tests/fixed_writers.mjs.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
import json
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import proof_machine
import proof_writers
from trusted import bend, wasm
from trusted.layout import Reader


def leb(x):
    out = []
    while True:
        b, x = x & 127, x >> 7
        if x == -(b >> 6):
            return out + [b]
        out.append(128 | b)


def check_constants(work):
    case = work / "signed-groups"
    case.mkdir()
    for path in (ROOT / "src").glob("*.bend"):
        shutil.copyfile(path, case / path.name)
    source = """import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./CompactGroups.bend as C
"""
    # Signs, one- and two-byte boundaries, sign extension and truncation.
    values = [-(1 << 63), -8193, -8192, -8191, -65, -64, -63, -8, -1, 0,
              1, 63, 64, 65, 8191, 8192, 8193, 65535, (1 << 31) - 1, 1 << 31,
              (1 << 32) + 64, (1 << 52) - 1, 1 << 52, (1 << 63) - 1]
    for i, x in enumerate(values):
        def quoted(xs):
            return "[" + ",".join(f"{b}n" for b in xs) + "]"

        groups = [(x >> n) & (1 if n == 63 else 127) for n in range(0, 64, 7)]
        narrowed = (x + (1 << 31)) % (1 << 32) - (1 << 31)
        source += f"""
def bits{i}() -> List<&2,Bool>:
  B.expand({quoted(groups)},64n)

def groups{i}() -> {{B.signed_groups(bits{i}()) == {quoted(leb(x))} : List<&2,Nat>}}:
  {{==}}

def short{i}() -> {{B.fits_above(6n,bits{i}()) == {x >= -64}{{}} : Bool}} &
  {{B.fits_below(63n,6n,bits{i}()) == {x < 64}{{}} : Bool}}:
  ({{==}},{{==}})

def cast{i}() ->
  {{S.widen32(S.narrow(S.Word{{32n}},S.Flags{{bits{i}()}})) ==
   S.magnitude({quoted([(narrowed >> n) & (1 if n == 63 else 127) for n in range(0, 64, 7)])}) : S.Value}}:
  {{==}}
"""
    (case / "Cases.bend").write_text(source)
    subprocess.run(["bend", "Cases.bend", "--verdict"], cwd=case, check=True)
    print(f"Checked {len(values)} signed LEB encodings, range flags and wrapped i32 constants")


def mutations(work, folder):
    # Change the expression and its proof hint together. The original byte
    # law must still catch the different immediate at the affected call.
    cases = [
        (("Capture", "WriterTrace"), "G.Boundary{False{}, 52n}", "G.Boundary{False{}, 51n}", "narrow_step29"),
        (("Requires",), "G.Integer{9n}", "G.Integer{10n}", "checked_narrow_step29"),
    ]
    for names, old, new, goal in cases:
        target = work / goal
        target.mkdir()
        for path in folder.glob("*.bend"):
            shutil.copyfile(path, target / path.name)
        for name in names:
            path = target / (name + ".bend")
            original = path.read_text()
            assert original.count(old) == 1
            path.write_text(original.replace(old, new))
        result = subprocess.run([sys.executable, bend.__file__, "bend", "Verify.bend", "--verdict"], cwd=target,
                                capture_output=True, text=True)
        if not result.returncode or f"Location: {goal}" not in result.stdout + result.stderr:
            raise AssertionError((result.stdout + result.stderr)[-600:])
    print("The 67-call writer rejected a changed mantissa mask and a stronger nested precondition")


def patches(name):
    """Give a label, pattern, replacement and the width whose run must differ."""
    # An inlined byte append loads the buffer length, resolves its pool,
    # stores the byte and advances the pool end and the length in turn.
    resolve = rb"\x41\x01\x10\xfd\x17"
    yield ("length not advanced", rb"(\x41\x01)\x6a(\x21.\x42\x01)", b"\\1\x1a\\2", "narrow")
    # The model has no rule for a store outside the next free byte.
    yield ("byte stored at another address", rb"\x20(.)(" + resolve + rb"\x20.\x3a\x00\x00)",
           lambda m: bytes([0x20, m[1][0] - 1]) + m[2], "narrow")
    yield ("pool end left in place", rb"\x20(.)\x20(.)(\x36\x02\x00\x20)",
           lambda m: bytes([0x20, m[1][0], 0x20, m[2][0] - 1]) + m[3], "narrow")
    yield ("branch past the later calls", rb"(\x28\x02\x14\x45\x0d)\x00", b"\\1\x02", "narrow")
    if name == "cg_float_wrap_body":
        # The first copy of this immediate is dropped before the call.
        yield ("implicit mantissa bit", rb"(\x41\xc2\x00\x42)\x80(\x80{6}\x08\x10)", b"\\1\x81\\2", "narrow")
    else:
        yield ("narrow type for wide memory", rb"\x42\xfe(\x00\x21)", b"\x42\xff\\1", "wide")
        yield ("unknown type for narrow memory", rb"\x42\xff(\x00\x21)", b"\x42\xfd\\1", "narrow")
    if name == "cg_resolver_body":
        # Each width sets the mask and the shift in its own branch.
        yield ("mask for 4 kB pages", rb"(\x42)\xff(\x1f\x21.\x42\x02\x21)", b"\\1\xfe\\2", "narrow")
        yield ("shift for wide entries", rb"(\x42\xff\xff\x00\x21.\x42)\x03", b"\\1\x02", "wide")
    yield ("stack pointer restored from another local", rb"\x20(.)\x24\x00\x0b$",
           lambda m: bytes([0x20, m[1][0] + 1, 0x24, 0, 0x0b]), "narrow")


def optimized(folder):
    """Reject changed instructions and a short frame in the machine trace."""
    record = json.loads((folder / "receipt.json").read_bytes())
    target = record["wasm"]
    data = (folder / "Module.wasm").read_bytes()
    start, end = target["instruction_offset"], target["end_offset"]
    code = data[start:end]
    arities = dict(target["calls"])
    flags = {g["address"] for g in record["signature"].get("globals", [])}
    source = (folder / "Target.bend").read_text()
    programs = re.findall(r"^def (?:(?:code|callee\d+)(?:_(?:first|second|part\d+|rest\d+))?|inputs)"
                          r"\(.*\n(?:  .*\n)+", source, re.M)
    trace = (folder / "MachineTrace.bend").read_text()
    prologue, chunks, epilogue = proof_machine.split(source)
    size = target["scratch_bytes"]
    budget = f"{size}n" if size < 256 else f"W.number(W.Groups{{{size % 128}n, {size // 128}n}})"

    with tempfile.TemporaryDirectory() as tmp:
        case = Path(tmp)
        for path in folder.glob("*.bend"):
            shutil.copyfile(path, case / path.name)
        # The laws and encodings have no part in these single steps.
        (case / "Target.bend").write_text("import Base\nimport ./Semantics.bend as S\nimport ./Wasm.bend as W\n\n"
                                          + "\n".join(programs))
        laws = case / "LAWS.bend"
        laws.write_text(laws.read_text().split("\nlaw ")[0] + "\n")

        def check(goal, text):
            # Keep the stated states and code, then check one lemma alone.
            keep = [item for item in text.split("\n\n") if item.startswith("import") or re.match(
                rf"def (?:\w+_(?:locals|frame|state|flow)\d+|(?:part|rest)\d+|prologue|epilogue|{goal})\(", item)]
            (case / "Step.bend").write_text("\n\n".join(keep) + "\n")
            run = subprocess.run([sys.executable, bend.__file__, "bend", "Step.bend", "--check-only"],
                                 cwd=case, capture_output=True, text=True)
            return run.returncode, run.stdout + run.stderr

        def rejects(label, goal, changed):
            status, report = check(goal, changed)
            assert status and f"Location: {goal}\n" in report, (label, report[-600:])
            goals.append(goal)

        goals = []
        for label, pattern, new, mode in patches(record["function"]):
            altered, found = re.subn(pattern, new, code, count=1, flags=re.S)
            assert found == 1 and altered != code and len(altered) == len(code), label
            subprocess.run(["node", "-e", "new WebAssembly.Module(require('fs').readFileSync(0))"],
                           input=data[:start] + altered + data[end:], check=True)
            images = wasm.Static(flags, set(), False, None, None)
            quoted = wasm.Body.read(Reader(altered), arities.get, [], images, False).declaration(None)
            entry, stages, leave = proof_machine.split(quoted)
            if leave != epilogue:
                assert entry == prologue and stages == chunks, label
                old, text = (f"def epilogue() -> W.Code:\n  {proof_machine.body(x, 'W.End{}')}"
                             for x in (epilogue, leave))
                goal = f"{mode}_result"
            else:
                changes = [i for i, pair in enumerate(zip(chunks, stages)) if pair[0] != pair[1]]
                assert entry == prologue and len(stages) == len(chunks) and len(changes) == 1, label
                old, text = (f"def part{changes[0] + 1}() -> M.Part:\n  {proof_machine.part(x[changes[0]])}"
                             for x in (chunks, stages))
                goal = f"{mode}_step{changes[0] + 1}"
            assert trace.count(old) == 1, label
            rejects(label, goal, trace.replace(old, text))
        count = len(goals)

        # The frames of nested calls are live together. The stated budget
        # must be the reservation, even if a run could do with less. The
        # caller's frame alone must trap.
        rejects("short reservation", "frames", trace.replace(
            f"{{{budget} == W.reservation", f"{{{size - 8}n == W.reservation"))
        # Every one of those statements holds for the code that was compiled.
        status, report = check("|".join(goals), trace)
        assert status == 0, report[-600:]
        inputs = "inputs([9n]," + ("False{}," if flags else "") + "7777n)"
        text = (case / "Target.bend").read_text()
        outer = re.search(r"W\.Small32\{(\d+n)\}", proof_machine.body(prologue, ""))[1]
        assert int(outer[:-1]) < size
        try:
            proof_machine.simulate("bend", case, text, [prologue, *chunks], inputs, outer)
        except ValueError as exc:
            assert "cannot continue after stage" in str(exc), exc
        else:
            raise AssertionError("ran nested writers in the frame of their caller")
    print(f"{record['function']} rejected {count} changed instructions, a wrong reservation and a run in the outer frame")


def check(folder):
    subprocess.run(["node", Path(__file__).with_name("wasm.mjs"), folder], check=True)
    optimized(folder)


def resolver_mutations(work, folder):
    """Change the captured setup or calls, with a fresh proof hint for each."""
    source = (folder / "Capture.bend").read_text()
    laws = (folder / "LAWS.bend").read_text()
    mask = "G.If{G.Name{4n}, G.Boundary{False{}, 14n}, G.Name{1n}}"
    shift = "G.If{G.Name{4n}, G.Integer{3n}, G.Name{2n}}"
    calls = [line for line in source.splitlines() if line.startswith("    G.Let{0n, G.Call{")]
    first, second = calls[3:5]
    cases = {
        "wide-mask": (mask, mask.replace("14n", "13n"), "wide_step"),
        "wide-shift": (shift, shift.replace("3n", "2n"), "wide_step"),
        "narrow-shift": ("G.Let{2n, G.Integer{2n},", "G.Let{2n, G.Integer{3n},", "narrow_step"),
        "order": (first + "\n" + second, second + "\n" + first, "narrow_step"),
    }

    def reject(item):
        name, (old, new, goal) = item
        assert source.count(old) == 1, name
        target = work / name
        shutil.copytree(folder, target, ignore=shutil.ignore_patterns("*.json", "*.bendtt"))
        changed = source.replace(old, new)
        (target / "Capture.bend").write_text(changed)
        writer = SimpleNamespace(writer=True, parameters=[None, None], globals=[{"slot": 3}])
        (target / "WriterTrace.bend").write_text(proof_writers.proof(changed, laws, writer, True))
        result = subprocess.run(["bend", "WriterTrace.bend", "--verdict"], cwd=target,
                                capture_output=True, text=True)
        output = result.stdout + result.stderr
        assert result.returncode and f"Location: {goal}" in output, (name, output[-600:])

    with ThreadPoolExecutor(2) as pool:
        list(pool.map(reject, cases.items()))
    print(f"The two-width resolver writer rejected {len(cases)} changed constants and write orders")


if __name__ == "__main__":
    # Use the module.json from the fixed writer plan or a compiler batch.
    module = Path(sys.argv[1]).resolve()
    roots = {r["function"]: r["root"] for r in json.loads(module.read_text())["functions"]}
    with tempfile.TemporaryDirectory() as work:
        check_constants(Path(work))
        mutations(Path(work), module.parent / f"function-{roots['cg_float_wrap_body']}")
        resolver_mutations(Path(work), module.parent / f"function-{roots['cg_resolver_body']}")
