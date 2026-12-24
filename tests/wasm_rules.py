"""Compare numeric rules of the Wasm interpreter with a real engine.

The interpreter is written in Bend, whose compiled numbers stop at 2^48.
Rewrite the compiled module to use unbounded integers, so that it runs on
whole i64 words. This changes how the definitions are evaluated and not
what they say, apart from the three shortcuts below.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
STEPS = 3000
SHARES = 2
DRIVER = """import Base
import ./Wasm.bend as W
import ./Encode.bend as E

def step(i: W.Instr, stack: W.Stack, state: W.State) -> W.Flow:
  W.step(i,stack,W.BaseLocals{},state,0n)

def encode(i: W.Instr) -> List<&2,Nat>:
  E.instr(i,Nil{})
"""
RUNTIME = f"""let left = 0
export const reset = (steps = {STEPS}) => {{ left = steps }}
const tick = name => {{ if (left-- < 0) throw new Error("too many steps in " + name) }}
const nat_min = (a, b) => a < b ? a : b
"""
# These count down by one or two. Take the equal steps at once.
SHORTCUTS = [
    (r"function \$Semantics_difference\(\$0, \$1, \$2\) \{",
     r"\g<0> const least = nat_min($1, $2); $1 -= least; $2 -= least;"),
    (r"function \$Bits_odd\(\$0\) \{", r"\g<0> $0 %= 2n;"),
    (r"function \$Bits_half\((\S+)\) \{", r"\g<0> return \1 / 2n;"),
]


def replace(text, pattern, new):
    text, count = re.subn(pattern, new, text)
    assert count, f"unexpected output of the Bend compiler, no {pattern}"
    return text


def unbounded(text, shortcuts=SHORTCUTS):
    """Turn the numbers of a compiled module into BigInts."""
    start, end = text.index("// Program\n"), text.index("export default")
    runtime, program = text[:start], text[start:end]
    unknown = set(re.findall(r"\bu32\w*|\bf32\w*|word_to\w*|>>>|\bMath\.(?!min\()\w+|\.length", program))
    assert not unknown, f"no rule for {unknown}"
    program = re.sub(r'"(?:[^"\\]|\\.)*"|(?<![\w$.])(\d+)(?![\w$.])',
                     lambda m: m[0] if m[1] is None else m[1] + "n", program)
    program = program.replace("Math.min(", "nat_min(")
    program = re.sub(r"^function (\S+?)\((?:.*)\) \{\n  for \(;;\) \{", r'\g<0> tick("\1");', program, flags=re.M)
    for pattern, new in shortcuts:
        program = replace(program, pattern, new)
    runtime = replace(runtime, r"b && Math\.trunc\(a / b\), b \? a % b : a", "b ? a / b : 0n, b ? a % b : a")
    runtime = replace(runtime, r"if \(n > 281474976710655\)", "if (false)")
    return runtime + RUNTIME + program + text[end:]


def check(work):
    folder = work / "wasm_rules"
    folder.mkdir()
    for name in ("Encode", "Semantics", "Signed", "Bits", "Wasm"):
        shutil.copy(ROOT / "src" / f"{name}.bend", folder)
    (folder / "Rules.bend").write_text(DRIVER)
    subprocess.run(["bend", "Rules.bend", "-o", "Rules.mjs"], check=True, cwd=folder, stdout=subprocess.DEVNULL)
    module = folder / "Unbounded.mjs"
    module.write_text(unbounded((folder / "Rules.mjs").read_text()))
    commands = [["node", ROOT / "tests/wasm_rules.mjs", module, str(i), str(SHARES)] for i in range(SHARES)]
    with ThreadPoolExecutor() as pool:
        for done in pool.map(lambda command: subprocess.run(command, check=True), commands):
            assert done.returncode == 0


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as work:
        check(Path(work))
