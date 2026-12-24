"""State the result of a proved Wasm body on bytes of linear memory.

`src/ByteModel.bend` proves once that a program of its instructions gives
the same result in the model and on bytes, and `src/ByteCheck.bend` decides
which programs that covers. This module writes the program and its arguments
in the terms of those files. A wrong translation cannot pass, because the
kernel compares both with the receipt's own Target.bend.
"""
import re
import shutil

from trusted.kernel import nat

# Instructions with the same meaning in both files.
CONSTANTS = {"False32": "No{}", "True32": "Yes{}", "Count64": "Count{}", "ReadAliases": "Aliases{}"}
SIMPLE = {"Drop": "Drop{}", "ReadSP": "ReadSP{}", "WriteSP": "WriteSP{}", "Eqz32": "Zero32{}", "Eqz64": "Zero64{}",
          "Add32": "Add32{}", "Load64": "Here{True{}}", "Load8": "Here{False{}}",
          "Wrap64": "Wrap{}", "ExtendS32": "Widen{}", "Shr64": "Shift64{}", "Shl32": "Shift32{}",
          "Mul32": "Times32{}", "RestoreAliases": "Restore{}",
          **{f"{name}32": f"Compare{{D.{name}32{{}}}}" for name in
             ("Eq", "Ne", "LtS", "GtS", "LeS", "GeS", "Lt", "Gt", "Le", "Ge")},
          **{f"{name}64": f"Pair{{D.{name}{{}}}}" for name in
             ("Eq", "Ne", "LtS", "GtS", "LeS", "GeS", "Lt", "Le", "Ge", "And", "Or", "Xor", "Sub")}}
INDEXED = {"Get", "Set", "Tee", "Br", "BrIf"}
# Loads of an i32 without an offset, and of the last word of a header.
WORDS = {"0n": "Word32{}", "20n": "Tag{}"}
TRAPS = {"Abort": "Abort", "DeadCall": "Dead"}
NODES = {"Block", "If32", "If64", "IfElse", "IfVoid"}
VALUES = {"Long": "Long", "Flag": "Bit", "Small": "Byte", "Full32": "Word"}
NUMBERS = {"Long", "Flag", "Small"}
# Names of the statement's own variables.
BINDERS = {"m", "fuel", "memory", "sp", "room", "placed"}


class Unsupported(ValueError):
    """The body or its arguments have no counterpart in ByteModel.bend yet."""


def parse(text):
    """Read a Bend term as (name, arguments), a list or a plain word."""
    tokens = re.findall(r"[A-Za-z_][\w.]*|\d+n|\S", text)
    at = 0

    def items(close):
        nonlocal at
        out = []
        while tokens[at] != close:
            out.append(term())
            if tokens[at] == ",":
                at += 1
        at += 1
        return out

    def term():
        nonlocal at
        word = tokens[at]
        at += 1
        if word == "[":
            return items("]")
        if at < len(tokens) and tokens[at] in "{(":
            close = "}" if tokens[at] == "{" else ")"
            at += 1
            return word, close, items(close)
        return word

    result = term()
    if at != len(tokens):
        raise Unsupported("term")
    return result


def render(term):
    if isinstance(term, str):
        return term
    if isinstance(term, list):
        return "[" + ", ".join(map(render, term)) + "]"
    name, close, args = term
    return name + ("{" if close == "}" else "(") + ", ".join(map(render, args)) + close


def constructor(term):
    if not isinstance(term, tuple) or not term[0].startswith("W.") or term[1] != "}":
        raise Unsupported("term")
    return term[0][2:], term[2]


def instruction(term):
    name, args = constructor(term)
    if name in CONSTANTS:
        return f"D.Literal{{D.{CONSTANTS[name]}}}"
    if name in SIMPLE:
        return "D." + SIMPLE[name]
    if name in INDEXED:
        return f"D.{name}{{{render(args[0])}}}"
    if name == "LoadField":
        return f"D.Load{{{render(args[0])}, {render(args[1])}}}"
    if name == "Load32" and args[0] in WORDS:
        return "D." + WORDS[args[0]]
    if name in TRAPS:
        return f"D.{TRAPS[name]}{{{render(args[0])}}}"
    literal = {"Small32": "Small", "Large32": "Large", "Const64": "Wide"}.get(name)
    if literal is None:
        raise Unsupported(f"instruction {name}")
    return f"D.Literal{{D.{literal}{{{render(args[0])}}}}}"


def steps(term):
    """The instructions that a body starts with, and what follows them."""
    out = []
    while term[0] == "W.Step":
        out.append(render(term[2][0])[2:])
        term = term[2][1]
    return out, term


def carried(body):
    """How a loop repeats: the low locals that a round keeps, and its limit.

    This follows `resume_locals` and `bounded` in src/Wasm.bend. The kernel
    compares both answers with those definitions, for every state.
    """
    ops, rest = steps(body)
    text = " ".join(ops)

    def local(at):
        found = re.fullmatch(r"(?:Get|Tee)\{(\d+)n\}", ops[at]) if at < len(ops) else None
        return int(found[1]) if found else None

    def low(index):
        return max(9, 1 + index)

    if re.match(r"Get\{\d+n\} Get\{\d+n\} GeS64\{\}", text):
        width, bound = low(max(local(0), 1 + local(1))), local(1)
        if re.match(r"BrIf\{1n\} Get\{\d+n\} Get\{\d+n\} Get\{\d+n\} Ge64\{\}", " ".join(ops[3:])):
            raise Unsupported("loop that folds bytes")
        return width, f"Some{{{bound}n}}"
    if re.match(r"Get\{\d+n\} False32\{\} LtS32\{\}", text):
        return 9, "None{}"
    if re.match(r"Get\{\d+n\} Const64\{0n\} LtS64\{\} BrIf\{1n\}", text):
        if len(ops) == 4 and rest[0] == "W.Block":
            inner = steps(rest[2][0])[0]
            found = re.fullmatch(r"Get\{(\d+)n\}", inner[0]) if inner else None
            return low(int(found[1])) if found else 9, "None{}"
        if local(4) is None or not ops[4].startswith("Get"):
            return 9, "None{}"
        at = 5
        while True:
            for op in ops[at:]:
                if op.startswith("Tee{"):
                    return max(9, int(op[4:-2])), "None{}"
            if rest[0] != "W.Call":
                return 9, "None{}"
            (ops, rest), at = steps(rest[2][3]), 0
    if re.match(r"Get\{\d+n\} Const64\{0n\} (LtS|GeS|GtS|LeS)64\{\}", text):
        return 9, "None{}"
    if len(ops) == 2 and local(0) is not None and rest[0] == "W.Call" and rest[2][1] == "2n":
        if ops[1].startswith("Large32{"):
            return 8, "None{}"
        if ops[1].startswith("Small32{"):
            return 9, "None{}"
    raise Unsupported(f"loop {' '.join(ops[:4])} {rest[0]}")


class Program:
    """A body and the callees that it reaches, each as one definition."""

    def __init__(self, bodies):
        self.bodies = bodies
        self.callees = {}

    def shape(self, term):
        """The evidence that each loop repeats as the program says."""
        name, args = constructor(term)
        if name == "End":
            return "Unit{}"
        rest = self.shape(args[-1])
        if name == "Step":
            return rest
        if name == "Call":
            # A resolver is one instruction here, and has no loops.
            return rest if self.resolver(args[2]) else f"({args[2][0]}_shape(), {rest})"
        parts = [*map(self.shape, args[:-1]), rest]
        if name == "Loop":
            parts.insert(0, "({==}, {==})")
        return "(" + ", (".join(parts[:-1]) + f", {parts[-1]}" + ")" * (len(parts) - 1)

    def resolver(self, body):
        return render(self.bodies[body[0]]).startswith("W.Block{W.Loop{W.Step{W.ReadAliases{}, ")

    def callee(self, term):
        name = term[0]
        if name not in self.callees:
            self.callees[name] = None
            self.callees[name] = self.code(self.bodies[name])
        return name + "()"

    def code(self, term):
        name, args = constructor(term)
        if name == "End":
            return "D.End{}"
        rest = self.code(args[-1])
        if name == "Step":
            return f"D.Do{{{instruction(args[0])}, {rest}}}"
        if name == "Loop":
            width, bound = carried(args[0])
            return f"D.Loop{{{width}n, {bound}, {self.code(args[0])}, {rest}}}"
        if name in NODES:
            return f"D.{name}{{" + ", ".join([*map(self.code, args[:-1]), rest]) + "}"
        if name != "Call":
            raise Unsupported(f"instruction {name}")
        index, arity, body, _ = args
        # A call without a body stands for a recursive one.
        if body[0] not in self.bodies or self.bodies[body[0]][0] == "W.End":
            raise Unsupported("recursion")
        # The kernel rejects any other body in place of the lookup.
        if self.resolver(body):
            return f"D.Resolve{{{render(index)}, {rest}}}"
        return f"D.Call{{{render(index)}, {arity}, {self.callee(body)}, {rest}}}"


def columns(term):
    name, args = constructor(term)
    if name == "Unknown":
        return "M.Last{}"
    if name != "Column":
        raise Unsupported(f"column {name}")
    return f"M.Column{{{', '.join(map(render, args[:-1]))}, {columns(args[-1])}}}"


def table(term):
    """The address, stride, columns and rows of a table."""
    name, args = constructor(term)
    if name != "Rows":
        raise Unsupported(f"array {name}")
    base, stride, schema, rows = args
    return f"{render(base)}, {render(stride)}, {columns(schema)}, {render(rows)}"


def fields(term):
    name, args = constructor(term)
    if name == "Unknown":
        return "M.End{}"
    if name != "Cell":
        raise Unsupported(f"argument {name}")
    kind, value = constructor(args[1])
    if kind in NUMBERS:
        field = f"M.Number{{M.{kind}{{{render(value[0])}}}}}"
    elif kind == "Full32":
        field = f"M.Part{{M.Word{{{render(value[0])}}}}}"
    elif kind == "Header":
        field = f"M.Part{{M.Array{{{render(value[0])}, {table(value[1])}}}}}"
    else:
        raise Unsupported(f"field {kind}")
    return f"M.Field{{{render(args[0])}, 0n, {field}, {fields(args[2])}}}"


def arguments(term):
    name, args = constructor(term)
    if name == "BaseLocals":
        return "D.Base{}"
    if name != "SetAt":
        raise Unsupported(f"argument {name}")
    kind, value = constructor(args[1])
    if kind in VALUES:
        result = f"D.{VALUES[kind]}{{{render(value[0])}}}"
    elif kind == "Header":
        result = f"D.Head{{{render(value[0])}, {table(value[1])}}}"
    elif kind == "Rows":
        result = f"D.Table{{{table(args[1])}}}"
    elif kind == "Record":
        result = f"D.Place{{{render(value[0])}, {render(value[1])}, {fields(value[2])}}}"
    else:
        raise Unsupported(f"argument {kind}")
    return f"D.Bind{{{render(args[0])}, {result}, {arguments(args[2])}}}"


def definitions(target):
    found = re.finditer(r"^def (\w+)\(([^\n]*)\) -> W\.(?:Code|Locals):\n((?: [^\n]*\n)+)", target, re.M)
    return {m[1]: parse(m[3]) for m in found}


def statement(target, wide):
    """The module that imports Target.bend and states its result on bytes."""
    law = re.search(r"^law execution:\n((?:  for [^\n]*\n)+)  \{W\.(?:run|walk)\(code\(\), inputs\((.*?)\), m(?:, (\w+))?\) == (.*) : S\.Value\}\n",
                    target, re.M)
    if not law:
        raise Unsupported("runner")
    bodies = definitions(target)
    program = Program(bodies)
    code, values = program.code(bodies["code"]), arguments(bodies["inputs"])
    binders = re.findall(r"  for \+?(\w+): ([^\n]*)\n", law[1])
    names, table_name, result = law.group(2, 3, 4)
    # The model starts at most ten rounds of a loop, or one more than the table has rows.
    rounds = f"S.rows({table_name})" if table_name else "9n"
    if [name for name, _ in binders] != [*(n for n in names.split(", ") if n), "m"]:
        raise Unsupported("parameters")
    if any(name in BINDERS for name, _ in binders[:-1]):
        raise Unsupported("parameter name")
    params = ", ".join(f"+{name}: {kind}" for name, kind in binders[:-1])
    every = ", ".join(name for name, _ in binders)
    imports = dict(re.findall(r"^import \./(\w+)\.bend as (\w+)$", target, re.M))
    added = {"Target": "Target", "ByteMachine": "Y", "ByteModel": "D", "RecordMemory": "M", "ByteCheck": "K"}
    if set(imports.values()) & set(added.values()) or set(imports) & set(added):
        raise Unsupported("import")
    imports |= added
    lines = ["import Base", *(f"import ./{path}.bend as {name}" for path, name in imports.items()), ""]
    for name, body in program.callees.items():
        lines += [f"def {name}() -> D.Code:", "  " + body, ""]
        lines += [f"def {name}_shape() -> D.Loops({name}()):", "  " + program.shape(bodies[name]), ""]
    lines += ["def code() -> D.Code:", "  " + code, "", f"def arguments({params}) -> D.Env:", "  " + values, "",
              "law same_arguments:", *(f"  for +{name}: {kind}" for name, kind in binders[:-1]),
              f"  {{D.locals(arguments({names})) == Target.inputs({names}) : W.Locals}}", "",
              f"def same_arguments({names}):", "  {==}", "",
              "law on_bytes:", *(f"  for +{name}: {kind}" for name, kind in binders),
              "  for +fuel: Nat", "  for +memory: List<&2, Nat>", "  for +sp: Nat", "  for +room: D.Room(32n, memory)",
              f"  for placed: D.Framed(arguments({names}), memory)",
              f"  D.Answer({result}, {wide}, Y.outcome(Y.run(1n+Nat.add({rounds}, fuel), Target.code(),",
              f"    Y.Run{{D.frame(arguments({names}), sp), Y.Empty{{}}, memory, sp}})), memory, sp)", "",
              f"def on_bytes({every}, fuel, memory, sp, room, placed):",
              f"  K.proved(code(), {wide}, arguments({names}), m, {rounds}, {result},",
              f"    fuel, memory, sp, room, placed, {{==}}, {program.shape(bodies['code'])},",
              f"    {{==}}, Target.execution({every}))", ""]
    return "\n".join(lines)


def wide(record):
    """Whether the function returns an i64. A Boolean is an i32."""
    results = record["wasm"]["results"]
    if len(results) != 1:
        raise Unsupported("result")
    return "False{}" if results == ["bool"] else "True{}"


def assemble(src, archive, destination, record):
    """Write a proof folder that also states the archived result on bytes."""
    saved = {name for name in record["artifacts_sha256"] if name.endswith(".bend")}
    extra = statement((archive / "Target.bend").read_text(), wide(record))
    pending = {"ByteMachine.bend", "ByteModel.bend", "ByteCheck.bend", "RecordMemory.bend"}
    added = set()
    while pending - added:
        name = min(pending - added)
        added.add(name)
        text = (src / name).read_text()
        if name in saved and (archive / name).read_text() != text:
            raise ValueError(f"receipt uses another version of {name}")
        shutil.copyfile(src / name, destination / name)
        pending |= set(re.findall(r"^import \./(\w+\.bend)\b", text, re.M))
    for name in record["artifacts_sha256"]:
        if name != "Proof.bendtt":
            shutil.copyfile(archive / name, destination / name)
    verify = destination / "Verify.bend"
    # Bend reads imports in order, and BACKEND.bend may prove the law used here.
    text = re.sub(r"\A(?:import [^\n]*\n)+", lambda m: m[0] + "import ./Bytes.bend as OnBytes\n", verify.read_text())
    verify.write_text(text)
    (destination / "Bytes.bend").write_text(extra)


def check_statement(proof, wide):
    """Compare the kernel's whole statements with those built from the receipt's own execution law.

    The premise about memory reads `arguments`, also a part that no run
    reads, so a second statement says that these are the receipt's inputs.
    """
    lines = proof.splitlines()
    laws = [line for line in lines if line.startswith("Target_3a_execution : ")]
    stated = [line for line in lines if line.startswith("Bytes_3a_on__bytes : ")]
    found = len(laws) == 1 and re.fullmatch(
        r"Target_3a_execution : (.*)\{\(Wasm_3a_(run|walk) Target_3a_code (?:\(Target_3a_inputs([ x\d]*)\)|Target_3a_inputs) x(\d+)"
        r"(?: \+?(x\d+))?\) == (.*) : Semantics_3a_Value\} =", laws[0])
    if not found or (found[2] == "walk") != bool(found[5]):
        raise ValueError("unexpected execution law")
    binders, values, last, answer = found[1], (found[3] or "").split(), int(found[4]), found[6]
    rounds = f"(Semantics_3a_rows {found[5]})" if found[5] else nat(9)
    kinds = re.findall(r"∀\+?x(\d+) : (.*?) -> (?=∀|$)", binders)
    if [int(i) for i, _ in kinds] != list(range(last + 1)) or values != [f"x{i}" for i in range(last)]:
        raise ValueError("unexpected variables of the execution law")
    inputs = f"(Target_3a_inputs{found[3]})" if found[3] else "Target_3a_inputs"
    fuel, memory, sp, room, placed = (f"x{last + i}" for i in range(1, 6))
    arguments = "(" + " +".join(["Bytes_3a_arguments", *values]) + ")" if values else "Bytes_3a_arguments"
    start = (f"(.ByteMachine_3a_Run, ((ByteModel_3a_frame {arguments} +{sp}), ((.ByteMachine_3a_Empty, ()), "
             f"({memory}, ({sp}, ())))))")
    expected = ("Bytes_3a_on__bytes : " + "".join(f"∀+x{i} : {kind} -> " for i, kind in kinds)
                + f"∀+{fuel} : Nat -> ∀+{memory} : (List -.Q2 -Nat) -> ∀+{sp} : Nat -> "
                f"∀+{room} : (ByteModel_3a_Room +{nat(32)} +{memory}) -> "
                f"∀{placed} : (ByteModel_3a_Framed {arguments} +{memory}) -> "
                f"(ByteModel_3a_Answer {answer} +(.{wide[:-2]}, ()) +(ByteMachine_3a_outcome "
                f"(ByteMachine_3a_run (.Succ, ((Nat.add {rounds} {fuel}), ())) Target_3a_code {start})) +{memory} +{sp}) =")
    same = ("Bytes_3a_same__arguments : " + "".join(f"∀+x{i} : {kind} -> " for i, kind in kinds[:-1])
            + f"{{(ByteModel_3a_locals {arguments}) == {inputs} : Wasm_3a_Locals}} =")
    if stated != [expected] or [line for line in lines if line.startswith("Bytes_3a_same__arguments : ")] != [same]:
        raise ValueError("unexpected statement about bytes")
