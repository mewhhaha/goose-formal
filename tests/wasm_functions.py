"""Run whole functions in the Wasm interpreter and in a real engine.

Decode every planned compiler function as for a proof. Give the
interpreter random inputs, lay the same inputs out in linear memory and
compare the results and all of memory. Then change the functions at
random. The interpreter may refuse a changed function, but it must not
give an answer that differs from the engine's.
"""
from concurrent.futures import ThreadPoolExecutor
from importlib.machinery import SourceFileLoader
from importlib.util import module_from_spec, spec_from_loader
import argparse
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))
import private_loops
import table_budgets
import wasm_rules
from trusted.capture import places
from trusted.wasm import leaves, own_proofs

SHARES = 4
FORK = '{$: "Fork", "condition": '
TABLE = "List<&2, List<&2, Nat>>"


def close(text, at):
    """Find the end of an expression in the compiler's output."""
    depth = 0
    while text[at] not in ",)}]" or depth:
        if text[at] == '"':
            at = text.index('"', at + 1)
        depth += (text[at] in "({[") - (text[at] in ")}]")
        at += 1
    return at


def select(text):
    """Take the side of a fork at once. Both would run for each branch of a function."""
    while (start := text.rfind(FORK)) >= 0:
        parts, at = [], start + len(FORK)
        for after in (', "yes": ', ', "no": ', "}"):
            end = close(text, at)
            assert text.startswith(after, end), text[start:start + 200]
            parts.append(text[at:end])
            at = end + len(after)
        text = f"{text[:start]}({parts[0]} ? {parts[1]} : {parts[2]}){text[at:]}"
    return text


def divide(function):
    """Give each case of a large function its own body, so the engine can optimize it."""
    lines = function.rstrip("\n").split("\n")
    head = re.match(r"function (\S+?)\((.*)\) \{$", lines[0])
    first = len(lines) > 1500 and re.match(r"  if \((\w+)\.\$ === ", lines[1])
    if not head or not first:
        return function
    (name, args), subject = head.groups(), first[1]
    case = re.compile(rf'  (?:\}} else )?if \({subject}\.\$ === "(\w+)"\) \{{$')
    cases, body = {}, None
    for line in lines[1:-1]:
        if found := case.match(line):
            body = cases.setdefault(found[1], [])
        elif line == "  } else {":
            body = cases.setdefault("other", [])
        elif line == "  }":
            body = None
        elif body is None:
            return function
        else:
            body.append(line[2:])
    out = [divide("\n".join([f"function {name}__{tag}({args}) {{", *lines, "}\n"])) for tag, lines in cases.items()]
    table = ", ".join(f"{tag}: {name}__{tag}" for tag in cases if tag != "other")
    return "\n".join([*out, f"const {name}_cases = {{__proto__: null, {table}}};", f"function {name}({args}) {{",
                      f"  return ({name}_cases[{subject}.$] ?? {name}__other)({args});", "}\n\n"])


def compile_model(source, folder, root, shortcuts, fast=False):
    """Compile one library and export all its definitions. A fast one runs only one side of a fork."""
    raw = folder / f"{root}.raw.mjs"
    if not raw.exists():
        subprocess.run(["bend", source / f"{root}.bend", "-o", raw], check=True, stdout=subprocess.DEVNULL)
    text = raw.read_text()
    start, end = text.index("// Program\n"), text.index("export default")
    parts = re.split(r"(?m)^(?=function )", text[start:end])
    program = "".join(divide(select(part) if fast else part) for part in parts)
    names = re.findall(r"^function \$([A-Za-z]\w*)\(", program, re.M)
    text = wasm_rules.unbounded(text[:start] + program + "export default 0;\n", shortcuts)
    if root == "Wasm":
        # A list of answers can also be a function that computes each one.
        text, found = re.subn(r"(function \$Semantics_recall\((\w+)[^,]*, (\w+)[^)]*\) \{\n)",
                              r"\1  if (\2.ask) return \2.ask(\3);\n", text)
        assert found == 1, "no rule that finds an answer"
    exports = ", ".join(f"{name}: (...a) => run_loop(${name}(...a))" for name in names if "__" not in name)
    (folder / f"{'Fast' if fast else ''}{root}.mjs").write_text(text.replace("export default 0;\n", f"export default {{{exports}}};\n"))


def constructors(source):
    """Read the names of the fields of every constructor and of the parameters of every function."""
    fields = {}
    for name, prefix in (("Wasm", "W"), ("Semantics", "S")):
        text = (source / f"{name}.bend").read_text()
        for function, body in re.findall(r"^def (\w+)\((.*?)\) ->", text, re.M | re.S):
            fields[f"{prefix}.{function}"] = re.findall(r"(\w+):\s", body)
        for block in text.split("\n\n"):
            if re.search(r"^type \w+ is Data:$", block, re.M):
                for tag, body in re.findall(r"^  (\w+)\{([^{}]*)\}$", block, re.M):
                    fields[f"{prefix}.{tag}"] = re.findall(r"(\w+):\s", body)
    return fields


def load_gooxedo():
    loader = SourceFileLoader("compared_gooxedo", str(ROOT / "gooxedo"))
    cli = module_from_spec(spec_from_loader(loader.name, loader))
    sys.modules[loader.name] = cli  # Dataclasses look up their module.
    loader.exec_module(cli)
    return cli


def decoded_functions(cli, source, requests, folder, partial=False):
    """Write the module. Return code, inputs and interpreter call of each requested function.

    With `partial`, leave out the functions that cannot be decoded.
    """
    source = source.resolve()
    goosew, _ = cli.compiler()
    options, _, ir = cli.checked_ir(goosew, source, 2)
    tables = json.loads(ir)
    cli.run(goosew, *options, source, "--wasm-stats", folder / "stats.json", "-o", folder / "module.wasm")
    module = cli.layout((folder / "module.wasm").read_bytes())
    bindings = cli.checked_indices(tables, module, json.loads((folder / "stats.json").read_text()))
    lookup, paths = cli.Selector(tables), [Path(p).resolve() for p in tables["sources"]]

    def program(capture):
        """The parts of a proof's target. A callee with its own proof adds its own parts."""
        entry = capture.evidence["functions"][0]
        target = cli.decode(tables, capture, paths[entry["source"]], bindings, module)
        # The machine for index arrays needs the entry condition as a premise.
        text = "\n".join(target.modules(capture, *[bool(capture.placed)] * 2))
        found = {name: (params, body.strip()) for name, params, body in
                 re.findall(r"^def (\w+)\((.*)\) -> .*:\n((?: .*\n)*)", text, re.M)}
        records = []
        for pointer, record in zip(capture.record_pointers, capture.records):
            fields = [dict(ordinal=f["ordinal"], offset=f["offset"]) for f in leaves(record)]
            if record.get("variables"):
                moved = {f["offset"]: at for f, (_, at) in zip(record["observed"], places(record, target.metadata["variable_step"]))}
                fields = [dict(ordinal=f["ordinal"], offset=moved[f["offset"]]) for f in leaves(record)]
            records.append(dict(pointer=pointer, fields=fields))
        answers = re.findall(r"(\w+): S\.Atom", found["inputs"][0])
        run = re.search(r"law execution:.*?\{([WS]\..*?) == G\.eval", text, re.S)[1]
        event_fields = None
        if run.startswith("W.emit("):
            keys = ("events", "code", "locals") if capture.emission["allocates"] else ("events", "code")
            event_fields = [capture.emission[k] for k in keys]
        return dict(name=entry["function"], run=run, eventFields=event_fields,
                    params=found["inputs"][0], inputs=found["inputs"][1], records=records,
                    ownerBytes=(capture.writer or {}).get("growth_field", {}).get("bytes", 0),
                    main=target.metadata["function_index"],
                    bodies={i: " ".join(body.code.split()) for i, body in target.bodies.items()},
                    constants={name: body for name, (params, body) in found.items()
                               if not params and name not in ("code", "inputs") and not name.startswith("callee")},
                    known={name: program(next(own_proofs(tables, root, dict(capture.order))))
                           for name, (root, _, _) in zip(answers, capture.known, strict=True)})

    out = []
    for request in requests:
        index = paths.index((source.parent / request["module"]).resolve() if "module" in request else source)
        try:
            out.append(program(lookup.read(request["function"], request.get("params"), index, request.get("general", False),
                                           cli.known_roots(tables, request.get("known", ())))))
        except ValueError:
            if not partial:
                raise
    return out


def arguments(term):
    out, depth, start = [], 0, term.index("(") + 1
    for i, c in enumerate(term):
        depth += (c in "({[") - (c in ")}]")
        if c == "," and depth == 1:
            out.append(term[start:i].strip())
            start = i + 1
    return out


def loop_programs():
    """Take the programs that once deceived a loop or an array update.

    Changes of these reach far more of the shortcuts than changes of a
    compiler function, which are much longer.
    """
    def column(kind, offset=0, rest="W.Unknown{}"):
        return f"W.Column{{{offset}n, {offset}n, W.{kind}{{}}, {rest}}}"

    def record(stride=4, columns=column("Dword")):
        rows = f"W.Rows{{data0, {stride}n, W.Growable{{0n, {columns}}}, p0}}"
        return (f"W.SetAt{{0n, W.Mutable{{record, 0n, W.Entry{{0n, 0n, W.Inline{{{rows}}}, W.Unknown{{}}}}}}, "
                "W.BaseLocals{}}")

    def program(name, term, runner, inputs, params, last="", types="i", returns=True):
        code, bodies = arguments(term)[0], {}
        if call := re.search(r"W\.Call\{W\.Groups\{9n, 0n\}, 2n, ", code):
            end = close(code, call.end())
            bodies["callee"] = code[call.end():end]
            code = f"{code[:call.end()]}callee9(){code[end:]}"
        names = ", ".join(p.split(":")[0] for p in params)
        return dict(name=name, run=f"W.{runner}(code(), inputs({names}), m{last})", params=", ".join(params), inputs=inputs,
                    records=[dict(pointer="record", fields=[dict(ordinal=0, offset=0)])], main=None,
                    bodies={"main": code, **bodies}, constants={}, types=types, returns=returns)

    owner = [f"p0: {TABLE}", "record: Nat", "data0: Nat"]
    rows = f"W.SetAt{{0n, W.Rows{{ptr0, 8n, {column('Word')}, p0}}, W.BaseLocals{{}}}}"
    layouts = ((4, column("Dword")), (1, column("Byte")), (2, column("Halfword")), (8, column("Word")),
               (8, column("Dword", 0, column("Dword", 4))))
    for i, (term, *_) in enumerate(private_loops.stale()):
        yield program(f"stale {i}", term, "run_edits", rows, [f"p0: {TABLE}", "ptr0: Nat"], ", p0", "l")
    for i, (term, *_) in enumerate(private_loops.filled()):
        yield program(f"filled {i}", term, "run_resizes", record(), owner)
    for i, (term, *_) in enumerate(private_loops.unproved()):
        yield program(f"unproved {i}", term, "run_lists", f"W.SetAt{{1n, W.Long{{p1}}, {record()}}}",
                      [*owner, "p1: Nat"], ", 0n", "il")
    for i, ((term, *_), layout) in enumerate(zip(private_loops.layouts(), layouts, strict=True)):
        yield program(f"layouts {i}", term, "run_resizes", record(*layout), owner)
    for i, (term, *_) in enumerate(private_loops.pending()):
        yield program(f"pending {i}", term, "run_lists", record(), owner, ", 0n")
    word = "W.Mutable{record, 0n, W.Entry{0n, 0n, W.Long{p1}, W.Unknown{}}}"
    for i, (term, *_) in enumerate(private_loops.dropped()):
        yield program(f"dropped {i}", term, "run_index", f"W.SetAt{{1n, W.Long{{p0}}, W.SetAt{{0n, {word}, W.BaseLocals{{}}}}}}",
                      ["p0: Nat", "p1: Nat", "record: Nat"], ", Nil{}", "il", False)


def prepare(selfhost, folder, source=ROOT / "src"):
    """Decode all functions. Return the folders of the compiler, of the loops and of each small program."""
    compile_model(source, folder, "Wasm", wasm_rules.SHORTCUTS)
    compile_model(source, folder, "Wasm", wasm_rules.SHORTCUTS, fast=True)
    compile_model(source, folder, "Encode", [])
    (folder / "constructors.json").write_text(json.dumps(constructors(source)))

    def group(name, model="Wasm"):
        work = folder / name
        work.mkdir()
        for link, target in (("Wasm.mjs", f"{model}.mjs"), ("Encode.mjs",) * 2, ("constructors.json",) * 2):
            (work / link).symlink_to(folder / target)
        return work

    def write(work, functions):
        (work / "functions.jsonl").write_text("".join(json.dumps(f) + "\n" for f in functions))
    cli, plan = load_gooxedo(), json.loads((ROOT / "examples/compiler.json").read_text())
    # The long functions would take both sides of thousands of forks.
    compiler, loops = group("compiler", "FastWasm"), group("loops")
    write(compiler, decoded_functions(cli, Path(selfhost) / "main.goose", plan, compiler))
    write(loops, loop_programs())
    (loops / "module.wasm").symlink_to(compiler / "module.wasm")

    # Each kind of proof has a small example, which changes reach better than a compiler function.
    budgets = folder / "budgets.goose"
    budgets.write_text(table_budgets.SOURCE)
    small, count = [], 0
    for i, program in enumerate([budgets, *sorted((ROOT / "examples").rglob("*.goose"))]):
        names = dict.fromkeys(re.findall(r"(?m)^(?:\w+ )*fn (\w+)\(", program.read_text()))
        requests = {name: {"function": name} for name in names}
        if (planned := program.with_name("plan.json")).exists():
            # Read a call with the callee's own proof as the example's proof does.
            requests |= {r["function"]: r for r in json.loads(planned.read_text()) if "known" in r and r["function"] in names}
        # Callers in this folder contain several other functions. The plain model takes both sides
        # of every fork, which doubles its steps for each fork of each call.
        work = group(f"{program.stem}-{i}", "FastWasm" if program.parent.name == "known" else "Wasm")
        functions = decoded_functions(cli, program, list(requests.values()), work, partial=True)
        if functions:
            write(work, functions)
            small.append(work)
            count += len(functions)
    assert count >= 200, f"decoded only {count} functions of the small programs"
    return compiler, loops, small


def compare(folder, share, shares, seed, rounds):
    """Run one share and return its counts. An endless loop in the engine is an error of the interpreter."""
    # A search with more changes may take longer.
    limit = 600 + rounds[1]
    # Nested terms need a deep stack.
    command = ("ulimit -s unlimited 2>/dev/null || ulimit -s $(ulimit -H -s); "
               'exec node --stack-size=30000 "$@"')
    log = folder / f"running-{share}.json"
    try:
        result = subprocess.run(["sh", "-c", command, "sh", ROOT / "tests/wasm_functions.mjs", folder, log,
                                 *map(str, (share, shares, seed, *rounds))], stdout=subprocess.PIPE, text=True, timeout=limit)
    except subprocess.TimeoutExpired:
        raise AssertionError(f"no answer for {log.read_text()}") from None
    assert not result.returncode, f"{folder.name}: {result.stdout}"
    return json.loads(result.stdout)


def report(kind, results, silent_share):
    total = {key: sum(r[key] for r in results) for key in results[0] if key not in ("silent", "unknown")}
    silent = [name for r in results for name in r["silent"]]
    print("{functions} {kind}: no difference to the engine in {answers} answers of the interpreter, {high} of them with "
          "inputs above 2^31. It answered for {accepted} of {changed} changed versions and refused {refused} runs, "
          "{long} took too long and {full} needed more room.".format(kind=kind, **total))
    if silent:
        print(f"No answer without a change: {', '.join(silent)}")
    # Do not stop a batch for each new kind of input, but do not let them pile up.
    unknown = [entry for r in results for entry in r["unknown"].items()]
    for name, why in unknown:
        print(f"NOT COMPARED {name}: {why}")
    # Keep the frame queries, token walk, whole-row returns, known event writer and rehashes covered.
    covered = {"cc_root_component_size", "cc_frame_size", "life_fpw_field_ord",
               "check_binding_at", "check_interval_at", "cg_emit_in_span",
               "life_reads_rehash", "life_list_rehash", "life_summary_reserve",
               "life_span_rehash", "life_typed_rehash"}
    missing = {name for name, why in unknown} & covered
    assert not missing, f"lost interpreter input support for {sorted(missing)}"
    assert len(unknown) <= total["functions"] / 50, "teach tests/wasm_functions.mjs these new kinds of input"
    assert len(silent) <= total["functions"] * silent_share, "too many functions without an answer"
    assert total["high"] >= total["answers"] / 10, "too few answers with inputs above 2^31"
    assert total["accepted"] >= total["changed"] / 10, "too few answers for changed versions"


def check(work, selfhost, rounds=(6, 6, 150), seed=1):
    folder = Path(work) / "wasm_functions"
    folder.mkdir()
    compiler, loops, small = prepare(selfhost, folder)
    same, long, short = rounds
    with ThreadPoolExecutor(SHARES) as pool:
        programs = pool.map(lambda work: compare(work, 0, 1, seed, (16 * same, short)), small)
        broken = pool.map(lambda i: compare(loops, i, SHARES, seed, (same, 8 * short)), range(SHARES))
        functions = pool.map(lambda i: compare(compiler, i, SHARES, seed, (same, long)), range(SHARES))
        report("small functions", list(programs), 0.05)
        report("compiler functions", list(functions), 0.05)
        # The interpreter now refuses many of these loops, but not all their changed versions.
        report("loops that once deceived the interpreter", list(broken), 0.6)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("selfhost", type=Path)
    parser.add_argument("--rounds", type=int, nargs=3, default=(6, 6, 150), metavar=("SAME", "LONG", "SHORT"),
                        help="visits of each function as it is, and changes of each compiler function and each small one")
    parser.add_argument("--seed", type=int, default=1)
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as work:
        check(work, options.selfhost, options.rounds, options.seed)
