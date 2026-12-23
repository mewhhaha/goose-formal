"""Rebuild a trusted selfhost checkout with observation points around optimize_program."""
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile

from . import folds, guards, shift
from .capture import require
from .kernel import nat, vector


# driver_ir prints an integer approximation derived from a float's source
# token. Capture the actual bits separately, including computed constants.
FLOATS = """
fn gooxedo_bits(p: Program&) {
    var out: u8[>..] = [];
    out.push('[');
    for n, i in p.nodes {
        if n.kind == N_FLOAT {
            if out.len > 1 { out.push(','); }
            out.push('['); out.format(i); out.push(','); out.format(n.integer); out.push(']');
        }
    }
    out.append("]\\n"); write_stdout(out);
}
"""


# Snapshot the newly allocated span before opt_node simplifies a copy
# in its caller's context. Include the replacement at the old call ID.
FIELDS = dict(id="i", kind="n.kind", token="n.token", type_id="n.type_id", symbol="n.symbol",
              coerced_type="node_coerced_type(p,i)", left="n.left", right="n.right",
              third="n.third", first="n.first", next="n.next",
              aux="if n.kind == N_FLOAT { -1 } else { node_layout_aux(p,i,n.aux) }",
              integer="n.integer", flags="n.flags & ~F_HAS_EXTRA", origin="node_origin(p,i)",
              scope="n.scope", captures="node_captures(p,i)")


def observe_copies(path):
    text = path.read_text()
    call = "\n    opt_replace(p, o, node, inline_body);"
    require(text.count(call) == 1, "unexpected inliner shape")
    values = " out.push(','); ".join(f"out.format({v});" for v in FIELDS.values())
    code = """
fn gooxedo_copy(p: Program&, site: i64, start: i64) {
    var out: u8[>..] = [];
    out.push('[');
    for pos in start-1..p.nodes.len {
        let i = if pos < start { site } else { pos };
        let n = p.nodes[i];
        if pos >= start { out.push(','); }
        out.push('[');
        FIELDS
        out.push(']');
    }
    out.append("]\\n"); write_stdout(out);
}
"""
    path.write_text("import os;\n" + text.replace(call, call + " gooxedo_copy(p, node, inline_body);")
                    + code.replace("FIELDS", values))


def digest(path):
    with path.open("rb") as file:
        return sha256(file.read()).hexdigest()


def build(tree, work, compiler, cc):
    sources = work / "sources"
    sources.mkdir()
    for path in tree.glob("*.goose"):
        shutil.copyfile(path, sources / path.name)
    shutil.copytree(tree.parent / "native", work / "native")
    driver = sources / "driver.goose"
    text = driver.read_text()
    early = "if o.dump_ir {\n                    driver_ir(p);"
    call = "optimize_program(p); let optimized = clock_ns();"
    require(text.count(early) == text.count(call) == 1, "unexpected driver shape")
    snapshot = "driver_ir(p); gooxedo_bits(p);"
    text = text.replace(early, early.replace("if o.dump_ir", "if o.dump_ir && o.check"))
    text = text.replace(call, f"{snapshot} optimize_program(p); {snapshot} let optimized = clock_ns();")
    driver.write_text(text + FLOATS)
    observe_copies(sources / "optimizer.goose")
    subprocess.run([compiler, "--no-daemon", "sources/main.goose", "--target", "native",
                    "-O2", "-o", "observed.c"], cwd=work, check=True, stdout=subprocess.DEVNULL)
    subprocess.run([cc, "-std=gnu11", "-O0", "observed.c", "-lm", "-ldl", "-pthread", "-o", "observed"],
                   cwd=work, check=True)
    return work / "observed"


def events(file, end):
    while file.tell() < end:
        rows = json.loads(file.readline())
        block, *span = [dict(zip(FIELDS, values, strict=True)) for values in rows]
        yield block, span


def snapshots(work, compiler, observed, source, level, archive):
    args = ["--no-daemon", "--stdlib", compiler.parent / "stdlib", "--library", f"-O{level}", source]
    reference = work / "reference.wasm"
    binary = work / "observed.wasm"
    with (work / "reference.json").open("wb") as file:
        subprocess.run([compiler, *args, "--check", "--dump-ir"], check=True, stdout=file)
    subprocess.run([compiler, *args, "-o", reference], check=True, stdout=subprocess.DEVNULL)
    with (work / "trace").open("wb") as file:
        subprocess.run([observed, *args, "--dump-ir", "-o", binary], check=True, stdout=file)
    require(binary.read_bytes() == reference.read_bytes(), "instrumentation changed Wasm")
    with (work / "trace").open("rb") as file:
        raw = file.readline()
        require(raw == (work / "reference.json").read_bytes(), "instrumentation changed checked IR")
        ir_hash = sha256(raw).hexdigest()
        if level == 2:
            require(ir_hash == archive["ir_sha256"] and digest(binary) == archive["wasm_sha256"],
                    "instrumentation differs from module receipt")
        before = json.loads(raw)
        del raw
        initial_bits = json.loads(file.readline())
        start = file.tell()
        trace_hash = sha256()
        while file.peek(1)[:1] == b"[":
            trace_hash.update(file.readline())
        end = file.tell()
        raw = file.readline()
        output_hash = sha256(raw).hexdigest()
        after = json.loads(raw)
        del raw
        final_bits = json.loads(file.readline())
        require(not file.read(1), "unexpected trace output")
        file.seek(start)
        result = folds.check(before, after, initial_bits, final_bits, events(file, end))
        result["guards"] = guards.collect(after)
    return dict(level=level, checked_sha256=ir_hash, optimized_sha256=output_hash,
                copies_sha256=trace_hash.hexdigest(), wasm_sha256=digest(binary), **result)


def measure(module, compiler, cc, directory):
    archive = json.loads(module.read_bytes())
    require(digest(compiler) == archive["goosew"]["sha256"], "wrong compiler")
    tree, source = Path(archive["tree"]), Path(archive["source"])
    require(source == tree / "main.goose" and archive["optimization"] == 2, "wrong selfhost receipt")
    require(digest(module.parent / "Module.wasm") == archive["wasm_sha256"] and
            digest(module.parent / "Checked.json") == archive["ir_sha256"], "stale module evidence")
    for path, expected in archive["sources_sha256"].items():
        require(digest(Path(path)) == expected, f"source changed: {path}")
    with tempfile.TemporaryDirectory(dir=directory) as folder:
        work = Path(folder)
        observer = build(tree, work, compiler, cc)
        runs = [snapshots(work, compiler, observer, source, level, archive) for level in (0, 2)]
        return dict(driver_sha256=digest(work / "sources/driver.goose"),
                    observer_sha256=digest(work / "sources/optimizer.goose"),
                    module_sha256=digest(module), optimizer_sha256=digest(tree / "optimizer.goose"), runs=runs)


def store_counts(runs):
    counts = set()
    for item in runs:
        group = item["guards"]
        if group["repeats"]:
            counts.add(0)
        counts.update(len(writes) for _, (_, writes) in group["framed"])
    return sorted(counts)


def fixed_bounds(runs):
    bounds = set()
    for item in runs:
        for _, (reason, maximum, extra) in item["guards"]["fixed"]:
            require(reason in ("literal", "u8") and (reason != "u8" or maximum == 255)
                    and type(extra) is int and extra >= 0, "invalid fixed index witness")
            bounds.add(maximum)
    return sorted(bounds)


LIBRARIES = ("Arguments.bend", "Guards.bend", "FactFlow.bend", *shift.LIBRARIES, "Division.bend", "Quotient.bend")


def divisors(runs):
    return sorted({(op, divisor) for item in runs
                   for _, (op, divisor, _, _) in item["guards"]["arithmetic"]})


def proofs(arities, counts=(), bounds=(), divisions=()):
    lines = ["import Base", "import ./Arguments.bend as A", ""]
    if divisions:
        lines.extend(["import ./Quotient.bend as Q", ""])
    if counts or bounds:
        lines.extend(["import ./Guards.bend as G", "import ./FactFlow.bend as B", "",
                      "def whole(+n: Nat, +s: Nat) -> G.Whole(n,s):", "  G.whole(n,s)", "",
                      "def join_guard(+t: Bool, +a: Bool, +b: Bool, +yes: G.Exit, +no: G.Exit) ->",
                      "  G.Join(t,a,b,yes,no):", "  G.join(a,b,t,yes,no)", "",
                      "def range_guard(+negative: Bool, +order: Cmp, +s: Nat) -> G.Range(negative,order,s):",
                      "  G.range(negative,order,s)", "",
                      "def conjunct_guard(+negative: Bool, +order: Cmp, +s: Nat) -> G.Conjunction(negative,order,s):",
                      "  G.conjunct(negative,order,s)", "",
                      "def paired_guard(+a: Nat, +b: Nat, +i: Nat, +s: Nat) -> G.Paired(a,b,i,s):",
                      "  G.paired(a,b,i,s)", "",
                      "def counted_guard(~reads: Nat -> Nat -> Nat -> Bool, ~step: Nat -> Nat -> Nat -> G.Exit,",
                      "                  +turns: Nat, +count: Nat, +i: Nat, +n: Nat, +r: G.Exit) ->",
                      "  G.Counted(~reads,~step,turns,count,i,n,r):",
                      "  G.counted(~reads,~step,turns,count,i,n,r)", "",
                      "def flow_guard(~ok: Nat -> Bool, ~step: Nat -> G.Exit, ~facts: Nat -> Bool,",
                      "               +count: Nat, +r: G.Exit, start: {B.kept(~facts,r) == True{} : Bool},",
                      "               +rules: {B.sound(~ok,~step,~facts,count,r) == True{} : Bool}) -> B.Same(~ok,~step,count,r):",
                      "  B.flow(~ok,~step,~facts,count,r,start,rules)", "",
                      "def flow_chain(+x: Nat, +y: Nat, +z: Nat) -> B.Chain(x,y,z):", "  B.chain(x,y,z)", "",
                      "def flow_under(+x: Nat, +y: Nat, +z: Nat) -> B.Under(x,y,z):", "  B.under(x,y,z)", "",
                      "def flow_step(+x: Nat, +n: Nat) -> B.Step(x,n):", "  B.step(x,n)", "",
                      "def flow_grow(+x: Nat, +n: Nat, +more: Nat) -> B.Grow(x,n,more):", "  B.grow(x,n,more)", ""])
        for maximum in bounds:
            lines.extend([f"def fixed{maximum}(+extra: Nat, +i: Nat, +s: Nat) -> G.Fixed({maximum}n,extra,i,s):",
                          f"  G.fixed({maximum}n,extra,i,s)", ""])
        for n in counts:
            lines.extend([f"def reuse{n}(~step: Nat -> Nat -> G.Exit, +ok: Bool, +s: Nat) ->",
                          f"  G.Reuse(~step,{n}n,ok,s):", f"  G.reuse(~step,{n}n,ok,s)", ""])
    for op, d in divisions:
        law = "Power" if op == "shift" else "Direct"
        arg = f"{d.bit_length()-1}n" if op == "shift" else f"{op == 'mod'}{{}},{d-1}n"
        lines.extend([f"def {op}{d}(+limit: Nat, +x: Nat) -> Q.{law}({arg},limit,x):",
                      f"  Q.{law.lower()}({arg},limit,x)", ""])
    for count in arities:
        order = "[" + ",".join(f"{i}n" for i in range(count)) + "]"
        lines.extend([f"def prefix{count}(~eval: Nat -> Nat -> A.Effect, +s: Nat, +stack: List<&2,Nat>) ->",
                      f"  A.Agreement(~eval,{order},{order},s,stack):",
                      f"  A.inline(~eval,{order},s,stack)", ""])
    return "\n".join(lines)


def audit(arities, proof, counts=(), bounds=(), divisions=()):
    entries = {line for line in proof.read_text().splitlines() if line.startswith("prefix")}
    for count in arities:
        order = vector(nat(i) for i in range(count))
        expected = (f"prefix{count}.qv : ∀+x0 : Nat -> ∀+x1 : (List -.Q2 -Nat) -> "
                    f"(Arguments_3a_Agreement.qv +{order} +{order} +x0 +x1) =")
        require(expected in entries, f"wrong kernel argument order at arity {count}")
    statements = set(proof.read_text().splitlines())
    for op, d in divisions:
        require(type(d) is int and 2 <= d <= 255, "invalid constant divisor")
        if op == "shift":
            require(d & (d - 1) == 0, "non-power shift divisor")
            term = f"Power +{nat(d.bit_length()-1)}"
        else:
            require(op in ("div", "mod") and d & (d - 1), "unexpected division lowering")
            term = f"Direct +(.{op == 'mod'}, ()) +{nat(d-1)}"
        expected = f"{op}{d} : ∀+x0 : Nat -> ∀+x1 : Nat -> (Quotient_3a_{term} +x0 +x1) ="
        require(expected in statements, f"wrong kernel {op} divisor {d}")
    if counts or bounds:
        require("whole : ∀+x0 : Nat -> ∀+x1 : Nat -> (Guards_3a_Whole +x0 +x1) =" in statements,
                "wrong kernel whole slice statement")
        require(("join__guard : ∀+x0 : Bool -> ∀+x1 : Bool -> ∀+x2 : Bool -> ∀+x3 : Guards_3a_Exit -> "
                 "∀+x4 : Guards_3a_Exit -> (Guards_3a_Join +x0 +x1 +x2 +x3 +x4) =") in statements,
                "wrong kernel branch join")
        require(("range__guard : ∀+x0 : Bool -> ∀+x1 : Cmp -> ∀+x2 : Nat -> "
                 "(Guards_3a_Range +x0 +x1 +x2) =") in statements, "wrong kernel range guard")
        require(("conjunct__guard : ∀+x0 : Bool -> ∀+x1 : Cmp -> ∀+x2 : Nat -> "
                 "(Guards_3a_Conjunction +x0 +x1 +x2) =") in statements, "wrong kernel conjunction guard")
        require(("paired__guard : ∀+x0 : Nat -> ∀+x1 : Nat -> ∀+x2 : Nat -> ∀+x3 : Nat -> "
                 "(Guards_3a_Paired +x0 +x1 +x2 +x3) =") in statements, "wrong kernel paired guard")
        require(("counted__guard.qvv : ∀+x0 : Nat -> ∀+x1 : Nat -> ∀+x2 : Nat -> ∀+x3 : Nat -> "
                 "∀+x4 : Guards_3a_Exit -> (Guards_3a_Counted.qvv +x0 +x1 +x2 +x3 +x4) =") in statements, "wrong kernel counted loop")
        require(("flow__guard.qvvv : ∀+x0 : Nat -> ∀+x1 : Guards_3a_Exit -> "
                 "∀x2 : {(FactFlow_3a_kept.qv_1 x1) == (.True, ()) : Bool} -> "
                 "∀+x3 : {(FactFlow_3a_sound.qvvv x0 x1) == (.True, ()) : Bool} -> "
                 "(FactFlow_3a_Same.qvv +x0 +x1) =") in statements, "wrong kernel control flow law")
        for law, count in (("Chain", 3), ("Under", 3), ("Step", 2), ("Grow", 3)):
            args = "".join(f"∀+x{i} : Nat -> " for i in range(count))
            term = " ".join(f"+x{i}" for i in range(count))
            require(f"flow__{law.lower()} : {args}(FactFlow_3a_{law} {term}) =" in statements,
                    f"wrong kernel fact law {law}")
        for maximum in bounds:
            expected = (f"fixed{maximum} : ∀+x0 : Nat -> ∀+x1 : Nat -> ∀+x2 : Nat -> "
                        f"(Guards_3a_Fixed +{nat(maximum)} +x0 +x1 +x2) =")
            require(expected in statements, f"wrong kernel fixed index bound {maximum}")
        for n in counts:
            expected = (f"reuse{n}.qv : ∀+x0 : Bool -> ∀+x1 : Nat -> "
                        f"(Guards_3a_Reuse.qv +{nat(n)} +x0 +x1) =")
            require(expected in statements, f"wrong kernel intervening store count {n}")
