"""Build staged Bend proofs for the optimized code of fixed writers.

Like the source traces, these hints are outside the trusted checker. Bend
runs the quoted instructions once to propose the state after each inlined
writer call. The generated proof states every such step, and the kernel
rechecks it against Target.code() and the reservation of its frames.
"""
from pathlib import Path
import os
import re
import shutil
import subprocess
import sys
import tempfile

import trusted.bend as elaborator


TOKEN = re.compile(r"\s*([A-Za-z_][\w.]*|\d+n|[{}\[\](),])")
CLOSING = {"{": "}", "[": "]", "(": ")"}
# These end a stage. Each inlined writer call contains at least one.
NESTED = {"W.Block", "W.Loop", "W.Call", "W.If32", "W.If64", "W.IfVoid", "W.IfElse"}
IMPORTS = "import Base\nimport ./Semantics.bend as S\nimport ./Wasm.bend as W\n"
# Distinct inputs mark where the caller's bytes and pointer occur in a
# computed state. No writer constant can contain either value.
BYTES, POINTER = "[9n]", "7777n"


def parse(text):
    """Read one Bend constructor term as (head, bracket, arguments)."""
    tokens = TOKEN.findall(text)
    stack, last = [("", "", [])], None
    for i, token in enumerate(tokens):
        if token == "[":
            stack.append(("", "[", []))
        elif token in "{(":
            stack.append((last, token, []))
        elif token in "}])":
            head, bracket, items = stack.pop()
            if CLOSING.get(bracket) != token:
                raise ValueError("unbalanced term in optimized code")
            stack[-1][2].append((head, bracket, items))
        elif token != ",":
            last = token
            if i + 1 == len(tokens) or tokens[i + 1] not in "{(":
                stack[-1][2].append(token)
    if len(stack) != 1 or len(stack[0][2]) != 1:
        raise ValueError("expected one term in optimized code")
    return stack[0][2][0]


def show(term):
    if isinstance(term, str):
        return term
    head, bracket, items = term
    return head + bracket + ",".join(map(show, items)) + CLOSING[bracket]


def replace(term, name, value):
    if term == name:
        return value
    if isinstance(term, str):
        return term
    head, bracket, items = term
    return head, bracket, [replace(x, name, value) for x in items]


def expand(term, definitions):
    """Join the pieces into which the encoding proof splits long bodies."""
    if isinstance(term, str):
        return term
    head, bracket, items = term
    if bracket == "(" and head in definitions:
        body = definitions[head]
        return expand(replace(body, "last", items[0]) if items else body, definitions)
    return head, bracket, [expand(x, definitions) for x in items]


def sequence(code):
    """List the instructions of one body, without the rest inside each."""
    items = []
    while code[0] != "W.End":
        items.append((code[0], code[2][:-1]))
        code = code[2][-1]
    return items


def body(items, last):
    text = "".join(f"{head}{{" + "".join(show(x) + "," for x in args) for head, args in items)
    # Callee names inside the instructions belong to the quoted target.
    text = re.sub(r"\b(callee\d+)\(", r"Target.\1(", text)
    return text + last + "}" * len(items)


def part(items):
    """Write one stage as an open list of instructions, blocks and calls."""
    if any(head not in ("W.Step", "W.Block", "W.Call") for head, _ in items):
        raise ValueError("expected branches of a fixed writer inside its blocks")
    opened = [("M.Part" + head.removeprefix("W."), args) for head, args in items]
    return body(opened, "M.PartEnd{}")


def split(target):
    """Return the prologue, one chunk per nested call, and the epilogue."""
    definitions = {m[1]: parse(m[2]) for m in re.finditer(
        r"^def (code\w*)\((?:last: W\.Code)?\) -> W\.Code:\n((?:  .*\n)+)", target, re.M)}
    if "code" not in definitions:
        raise ValueError("missing optimized code for the fixed writer")
    top = sequence(expand(definitions["code"], definitions))
    blocks = [i for i, (head, _) in enumerate(top) if head == "W.Block"]
    if len(blocks) != 1:
        raise ValueError("expected one block with all calls of the fixed writer")
    at, = blocks
    chunks = [[]]
    for item in sequence(top[at][1][0]):
        chunks[-1].append(item)
        if item[0] in NESTED:
            chunks.append([])
    return top[:at], [x for x in chunks if x], top[at + 1:]


def writes(chain):
    """Split nested local or frame writes from the values below them."""
    items = []
    while not isinstance(chain, str) and chain[0] == "W.SetAt":
        items.append(chain[2][:2])
        chain = chain[2][2]
    return items, chain


def extend(new, old, name):
    """State new values relative to the previous stage when it only adds writes."""
    items, base = writes(new)
    if old is not None:
        before, root = writes(old)
        added = len(items) - len(before)
        if added >= 0 and items[added:] == before and base == root:
            items, base = items[:added], name
    return "".join(f"W.SetAt{{{show(i)},{show(v)}," for i, v in items) + show(base) + "}" * len(items)


def simulate(bend, folder, target, pieces, inputs, budget):
    """Run the instructions in Bend and return the state after each piece."""
    definitions = re.findall(r"^def (?:callee\d+|inputs)\(.*\n(?:  .*\n)+", target, re.M)
    source = IMPORTS + "\n" + "\n".join(definitions) + f"""
def settle(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{{True{{}},yes,no}}: settle(yes)
    case W.Fork{{False{{}},yes,no}}: settle(no)
    case other: other

def go(code: W.Code,f: W.Flow) -> W.Flow:
  settle(W.fixed_in(code,f,0n,{budget}))
"""
    for i, piece in enumerate(pieces):
        source += f"\ndef piece{i}() -> W.Code:\n  {body(piece, 'W.End{}').replace('Target.', '')}\n"
    source += (f"\ndef main() -> List<&2,W.Flow>:\n  +ls : W.Locals = {inputs}\n"
               "  +f0 : W.Flow = W.Run{ls,W.EmptyStack{},W.prepare(ls,W.initial(W.get(ls,0n)))}\n")
    for i in range(len(pieces)):
        source += f"  +f{i + 1} : W.Flow = go(piece{i}(),f{i})\n"
    source += "  [" + ",".join(f"f{i}" for i in range(len(pieces) + 1)) + "]\n"
    with tempfile.TemporaryDirectory(dir=folder) as temp:
        # Do not leave the run among the checked artifacts of this proof.
        temp = Path(temp)
        for path in folder.glob("*.bend"):
            shutil.copyfile(path, temp / path.name)
        (temp / "Simulate.bend").write_text(source)
        command = [sys.executable, str(Path(elaborator.__file__).resolve()), str(bend), "Simulate.bend"]
        result = subprocess.run(command, cwd=temp, env=os.environ, capture_output=True, text=True)
    if result.returncode or not result.stdout.strip():
        raise ValueError("cannot run the optimized fixed writer\n" + (result.stderr + result.stdout)[-800:])
    # Bend prints the qualified names of the imported modules.
    text = result.stdout.replace("Wasm.", "W.").replace("Semantics.", "S.")
    states = parse(text.replace(BYTES, "xs").replace(POINTER, "ptr"))[2]
    for i, state in enumerate(states):
        if state[0] != "W.Run" or state[2][2][0] != "W.Writing":
            raise ValueError(f"optimized fixed writer cannot continue after stage {i}")
    return states


def stages(name, states, chunks, inputs, budget):
    """Prove one run, for one value of the global flag."""
    params, args = "+xs: List<&2,Nat>,+ptr: Nat", "(xs,ptr)"
    out, n = [], len(chunks)
    previous = memory = None
    for i, state in enumerate(states):
        ls, stack, writing = state[2]
        sp, *fields, area = writing[2]
        top, frame, image = area[2]
        # The first state is the audited layout of the actual inputs.
        value = inputs if i == 0 else extend(ls, previous, f"{name}_locals{i - 1}{args}")
        out.append(f"def {name}_locals{i}({params}) -> W.Locals:\n  {value}")
        out.append(f"def {name}_frame{i}() -> W.Locals:\n  {extend(frame, memory, f'{name}_frame{i - 1}()')}")
        rest = ",".join(show(x) for x in (sp, *fields))
        out.append(f"def {name}_state{i}({params}) -> W.State:\n"
                   f"  W.Writing{{{rest},W.Area{{{show(top)},{name}_frame{i}(),{show(image)}}}}}")
        out.append(f"def {name}_flow{i}({params}) -> W.Flow:\n"
                   f"  W.Run{{{name}_locals{i}{args},{show(stack)},{name}_state{i}{args}}}")
        previous, memory = ls, frame

    def run(code, i):
        return f"F.path(W.fixed_in({code},{name}_flow{i}{args},m,{budget}))"

    last = f"{name}_flow{n + 1}{args}"
    out.append(f"def {name}_run{n + 1}({params},+m: Nat) ->\n  {{{run(f'rest{n + 1}()', n + 1)} == {last} : W.Flow}}:\n  {{==}}")
    for i in range(n, 0, -1):
        out.append(f"""def {name}_step{i}({params},+m: Nat) ->
  {{{run(f'M.code(part{i}(),W.End{{}})', i)} == {name}_flow{i + 1}{args} : W.Flow}}:
  {{==}}""")
        out.append(f"""def {name}_run{i}({params},+m: Nat) ->
  {{{run(f'rest{i}()', i)} == {last} : W.Flow}}:
  M.advance(part{i}(),rest{i + 1}(),rest{i}(),{name}_flow{i}{args},{name}_flow{i + 1}{args},{last},m,{budget},
    {{==}},{name}_step{i}(xs,ptr,m),{name}_run{i + 1}(xs,ptr,m))""")

    # Join the prologue and the release of the frame to the calls, then
    # compare the whole run with the byte law of the source proof.
    body_code = "W.Block{rest1(),epilogue()}"
    left = f"F.path(W.fixed_in(epilogue(),F.path(W.leave({last})),m,{budget}))"
    result = f"S.Good{{S.Buffer{{xs,G.flatten(L.{name}())}}}}"
    out.append(f"""def {name}_enter(+last: W.Code,{params},+m: Nat) ->
  {{{run('prologue(last)', 0)} == {run('last', 1)} : W.Flow}}:
  {{==}}""")
    out.append(f"""def {name}_whole({params},+m: Nat) ->
  {{{run(f'prologue({body_code})', 0)} == {left} : W.Flow}}:
  Equal.trans(W.Flow,{run(f'prologue({body_code})', 0)},
    {run(body_code, 1)},{left},
    {name}_enter({body_code},xs,ptr,m),
    M.block(rest1(),epilogue(),{name}_flow1{args},{name}_locals1{args},{name}_state1{args},{last},m,{budget},
      {{==}},{name}_run1(xs,ptr,m)))""")
    # Check each fact about the whole body on its own.
    out.append(f"""def {name}_result({params},+m: Nat) -> {{W.observe({left}) == {result} : S.Value}}:
  {{==}}""")
    out.append(f"""def {name}({params},+m: Nat) ->
  {{W.fixed_writer(Target.code(),{inputs},m) == {result} : S.Value}}:
  M.finish(prologue({body_code}),Target.code(),{inputs},{name}_flow0{args},{left},
    {result},m,{budget},shape(),frames(),{{==}},{name}_whole(xs,ptr,m),{name}_result(xs,ptr,m))""")
    return out


def proof(bend, folder, target, capture):
    """Generate MachineTrace.bend for a writer checked by W.fixed_writer."""
    if not capture.writer or not capture.writer.get("fixed"):
        raise ValueError("machine trace needs a fixed writer")
    prologue, chunks, epilogue = split(target)
    # Sizes from 256 bytes are written as two LEB groups.
    budget = re.search(r"\{E\.scratch\(code\(\)\) == (\d+n|W\.number\(W\.Groups\{\d+n, \d+n\}\)) : Nat\}", target)
    if not budget:
        raise ValueError("fixed writer needs a checked frame reservation")
    budget = budget[1]
    out = [IMPORTS + """import ./Target.bend as Target
import ./LAWS.bend as L
import ./FixedWriter.bend as G
import ./SelectedFlow.bend as F
import ./FixedMachine.bend as M""",
           f"def prologue(last: W.Code) -> W.Code:\n  {body(prologue, 'last')}",
           f"def epilogue() -> W.Code:\n  {body(epilogue, 'W.End{}')}",
           f"def rest{len(chunks) + 1}() -> W.Code:\n  W.End{{}}"]
    for i in range(len(chunks), 0, -1):
        out.append(f"def part{i}() -> M.Part:\n  {part(chunks[i - 1])}")
        out.append(f"def rest{i}() -> W.Code:\n  M.code(part{i}(),rest{i + 1}())")
    out.append("""def shape() -> {prologue(W.Block{rest1(),epilogue()}) == Target.code() : W.Code}:
  {==}""")
    out.append(f"""def frames() -> {{{budget} == W.reservation(Target.code()) : Nat}}:
  {{==}}""")
    modes = {"narrow": "False{},", "wide": "True{},"} if capture.globals else {"narrow": ""}
    for name, flag in modes.items():
        states = simulate(bend, folder, target, [prologue, *chunks],
                          f"inputs({BYTES},{flag}{POINTER})", budget)
        out.extend(stages(name, states, chunks, f"Target.inputs(xs,{flag}ptr)", budget))
    return "\n\n".join(out) + "\n"
