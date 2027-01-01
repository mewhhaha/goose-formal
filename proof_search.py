"""Generate candidate proofs. Every result must pass the ordinary kernel checks."""


from itertools import product
import re


def expand_result(spec):
    """Inline nonrecursive result expressions before constructing a proof request.

    Names are an authoring convenience. The receipt and the kernel see
    only the expanded law, with the ordinary short-circuit evaluation.
    """
    if not isinstance(spec, dict):
        return spec

    def require(ok, message):
        if not ok:
            raise ValueError(f"return definitions: {message}")

    require(spec.keys() == {"define", "result"} and isinstance(spec["define"], list),
            "expected define and result")
    definitions = {}
    remaining = 100_000

    def name(x):
        return isinstance(x, str) and re.fullmatch(r"[a-zA-Z_]\w*", x, re.ASCII)

    def visit(expr, params):
        nonlocal remaining
        remaining -= 1
        require(remaining >= 0, "expansion limit exceeded")
        if type(expr) in (str, bool, int):
            return expr
        require(type(expr) is list and expr and isinstance(expr[0], str), "expected an expression")
        if expr[0] == "arg":
            require(len(expr) == 2 and name(expr[1]) and expr[1] in params, "unbound argument")
            return params[expr[1]]
        if expr[0] == "use":
            require(len(expr) >= 2 and name(expr[1]) and expr[1] in definitions,
                    "unknown or recursive definition")
            names, body = definitions[expr[1]]
            require(len(names) == len(expr) - 2, f"wrong argument count for {expr[1]}")
            # Arguments belong to the caller. Only explicit arg nodes
            # in the saved expression are replaced in the callee.
            values = [visit(x, params) for x in expr[2:]]
            return visit(body, dict(zip(names, values)))
        return [expr[0], *(visit(x, params) for x in expr[1:])]

    for item in spec["define"]:
        require(isinstance(item, list) and len(item) == 3, "expected name, arguments and body")
        key, args, body = item
        require(name(key) and key not in definitions, "invalid or duplicate name")
        require(isinstance(args, list) and all(map(name, args)) and len(set(args)) == len(args),
                "invalid or duplicate argument")
        # No forward references. Compile references to earlier definitions
        # while leaving these formal arguments as explicit placeholders.
        definitions[key] = args, visit(body, {arg: ["arg", arg] for arg in args})
    result = visit(spec["result"], {})
    # Revisit shared argument subtrees to bound the serialized size too.
    return visit(result, {})


def laws(safety, capture, contracts, expected):
    # Reuse the exact quantified totality goal, including its precondition.
    goal = safety.split("\nlaw satisfiable:")[0].split("\nlaw calls:")[0]
    goal = goal.replace("law total:", "law defined:")
    if expected is None:
        return goal
    if not contracts:
        goal = "import ./Goose.bend as G\nimport ./Capture.bend as C\n" + goal
    context = goal.split("law defined:\n")[1].split("  (&answer:")[0]
    args = ", ".join(f"p{i}" for i in range(len(capture.parameters)))
    observed = f"G.eval(expected(), C.inputs({args}), S.Exact{{}})"
    if capture.predicate:
        observed = f"S.predicate({observed})"
    result = "Maybe<&2, Bool>" if capture.predicate else "S.Value"
    return goal + f"""
def expected() -> G.Expr:
  {expected}

law returns:
{context}  {{Model.run({args}) == {observed} : {result}}}
"""


def literals(expr):
    if type(expr) is int and 0 <= expr <= 255:
        yield expr
    if isinstance(expr, list):
        for arg in expr[1:]:
            yield from literals(arg)


def return_proof(capture, names, expected):
    number = names[0] if capture.parameters in ([6], [5], [9], [4], [7], [8]) else None
    flags = [name for name, ty in zip(names, capture.parameters) if ty == 1]
    return reduction(capture, number, flags, literals(expected))


def reduction(capture, number, flags, extra=()):
    # Compute small closed branches and leave an open successor tail.
    # Large constants need no enumeration when conversion suffices.
    if number is not None:
        bound = 1 + max((*extra, *(n["integer"] for n in capture.evidence["nodes"]
                        if n["kind"] == 12 and 0 <= n["integer"] <= 255)), default=-1)
        if bound > 0:
            cases = "".join(f"    case {i}n:\n      {{==}}\n" for i in range(bound))
            return f"  match {number}:\n{cases}    case {bound}n+tail:\n      {{==}}"
    if 0 < len(flags) <= 6:
        body = "  match " + " ".join(flags) + ":\n"
        return body + "\n".join(f"    case {' '.join(pattern)}:\n      {{==}}"
                                for pattern in product(("True{}", "False{}"), repeat=len(flags)))
    return "  {==}"


def indexed(capture):
    """Check one table and one index, optionally with up to two module flags."""
    return (0 in capture.tables and len(capture.globals) <= 2
            and capture.parameters[1:] == [5] + [1] * len(capture.globals))


def row_cases(goal, lemma, claim, attempt, flags):
    """Split all possible signed comparisons and the actual row check.

    Application to the concrete inputs must convert to Model.run. A guess
    that conflates two different indices will fail at that last step.
    """
    cases = []
    orders = ["LT{}", "EQ{}", "GT{}"]
    bits = ["True{}", "False{}"]
    keys = [f"g{i}" for i in range(len(flags))]
    variables = "".join(f", {key}" for key in keys)
    binders = "".join(f", +{key}: Bool" for key in keys)
    args = "".join(f", {name}" for name in flags)
    for inside, lo, hi, *values in product(bits, orders, orders, *([bits] * len(flags))):
        bounds = f"{inside},{lo},{hi}"
        suffix = "".join(f", {value}" for value in values)
        if inside == "False{}" and lo != "LT{}" and hi == "LT{}":
            proof = f"Empty.absurd({goal}({bounds},rows,id{suffix}),valid)"
        else:
            proof = attempt.replace("BOUNDS", bounds).replace("FLAGS", suffix)
        pattern = " ".join([inside, lo, hi, *values])
        cases.append(f"    case {pattern}:\n      {proof}")

    claim = claim.replace("FLAGS", variables)
    pattern = " ".join(["inside", "lo", "hi", *keys])
    prefix = f"""
def {goal}(+inside: Bool, +lo: Cmp, +hi: Cmp, +rows: List<&2,List<&2,Nat>>, +id: Nat{binders}) -> Type:
  {claim}

def {lemma}(+inside: Bool, +lo: Cmp, +hi: Cmp, +rows: List<&2,List<&2,Nat>>, +id: Nat{binders},
            valid: H.Covered(inside,lo,hi)) -> {goal}(inside,lo,hi,rows,id{variables}):
  match {pattern}:
""" + "\n".join(cases) + "\n"
    body = f"{lemma}(Nat.is_lt(p1,size),Z.compare(p1,0n),Z.compare(p1,size),p0,p1{args},H.covered(p1,size))"
    return prefix, body


def row_search(predicate, tree, flags):
    goal = f"H.visit({tree},C.inputs(rows,idFLAGS),inside,lo,hi)"
    if predicate:
        goal = f"S.predicate({goal})"
        result, ty, answer = "Maybe<&2,Bool>", "Bool", "Some{answer}"
        method, decision = "predicate", "test_with"
    else:
        result, ty, answer = "S.Value", "S.Atom", "S.Good{answer}"
        method, decision = "result", "tree_with"
    claim = f"(&answer:{ty} -> {{{goal} == {answer} : {result}}})"
    attempt = f"A.{method}(A.{decision}({tree},C.inputs(rows,idFLAGS),H.Row{{BOUNDS}}))"
    return row_cases("Goal", "checked", claim, attempt, flags)


def samples(capture, requires):
    # Look near constants from the precondition. Bound the effort on
    # large signatures. An unsuccessful search cannot prove existence.
    values = {0, 1}
    for n in literals(requires):
        values.update((max(0, n - 1), n, n + 1))
    choices = []
    for i, t in enumerate(capture.parameters):
        ty = capture.param_type(i)
        if ty == "Bool":
            choices.append(["False{}", "True{}"])
        elif ty == "Nat":
            choices.append([f"{n}n" for n in sorted(values)])
        elif ty == "S.Atom":
            choices.append(["S.EmptyRecord{}"])  # No answers.
        else:
            # A byte-array field is stored in a table slot too, but its
            # witness has a word at each position.
            item = "Nil{}" if ty == "List<&2, List<&2, Nat>>" else "0n"
            choices.append(["Nil{}"] + ["[" + ", ".join([item] * n) + "]"
                                        for n in sorted(values) if 0 < n <= 8])

    # Give every coordinate a chance before trying combinations.
    zero = [c[0] for c in choices]
    yield tuple(zero)
    # A query may read multiple independent tables before testing
    # either row. Try one minimal row in each before the product.
    if len(capture.tables) > 1:
        yield tuple(c[1] if i in capture.tables else c[0] for i, c in enumerate(choices))
    for i, domain in enumerate(choices):
        for x in domain[1:]:
            yield tuple(zero[:i] + [x] + zero[i+1:])
    yield from product(*choices)


def beside_rows(capture, requires):
    """One row in each table beside each small number, for a condition that wants both."""
    def first(i):
        ty = capture.param_type(i)
        if i in capture.tables and ty != "Bool" and ty != "Nat":
            # A table of plain bytes holds a number at each position.
            return "[Nil{}]" if ty == "List<&2, List<&2, Nat>>" else "[0n]"
        return {"Bool": "False{}", "Nat": "0n", "S.Atom": "S.EmptyRecord{}"}.get(ty, "Nil{}")

    rows = [first(i) for i in range(len(capture.parameters))]
    for i in range(len(rows)):
        if capture.param_type(i) == "Nat":
            for n in (1, 2):
                yield tuple(rows[:i] + [f"{n}n"] + rows[i+1:])


def witness(capture, names, requires, fill=None):
    """Let Bend evaluate the original precondition on closed inputs."""
    choices = []
    for sample in samples(capture, requires):
        if sample not in choices:
            choices.append(sample)
        if len(choices) >= 48:
            break

    for sample in beside_rows(capture, requires):
        if sample not in choices:
            choices.append(sample)
    if fill:
        fitting = next(filter(None, map(fill, choices)), None)
        if fitting and fitting not in choices:
            choices.append(fitting)

    fields = [f"{n}: {capture.param_type(i)}" for i, n in enumerate(names)]
    args = ", ".join(names)
    result = "{G.eval(Requires.entry(),C.inputs(" + args + "),S.Exact{}) == S.bit(True{}) : S.Value}"
    answer = "ok"
    for field, name in reversed(list(zip(fields, names))):
        result = f"(&{field} -> {result})"
        answer = f"({name},{answer})"
    trials = ",\n    ".join("Trial{" + ",".join(args) + "}" for args in choices[1:])
    initial = "Trial{" + ",".join(choices[0]) + "}"
    return f"""
type Sample is Data:
  Trial{{{", ".join(fields)}}}

def check(s: Sample) -> S.Value:
  match s:
    case Trial{{{args}}}:
      G.eval(Requires.entry(),C.inputs({args}),S.Exact{{}})

def search(options: List<&2,Sample>) -> Sample:
  match options:
    case Nil{{}}:
      {initial}
    case +x <> xs:
      Bool.pick(Sample,Q.flag(check(x)),x,search(xs))

def pack(+s: Sample, ok: {{check(s) == S.bit(True{{}}) : S.Value}}) ->
  {result}:
  match s:
    case Trial{{{args}}}:
      {answer}

def Safety.satisfiable():
  pack(search([{initial}{", " if trials else ""}{trials}]),{{==}})
"""


def agreement(capture, names, binders, repeat, row, entry, goal, spec, reuse=False):
    # For Boolean arguments and small integer tests prove the equality
    # after case splitting. For a table, reuse the proof of coverage at
    # every access. The caller must supply the actual entry proof.
    summary = "K.enforce(C.tree(),Requires.summaries())"
    if goal == "CallAgreement":
        law, name = "Safety.calls", "check_calls"
        left, right = "K.enforce(C.tree(),Requires.rules())", "C.tree()"
    elif goal == "SummaryAgreement":
        law, name = "Safety.summaries", "check_summaries"
        left, right = summary, "C.tree()"
    else:
        law, name = "L.returns", "check_return"
        left, right = summary if reuse else "C.tree()", "L.expected()"
    guard = "Requires.entry()" if entry else "G.Boolean{True{}}"
    evidence = "allowed" if entry else "{==}"
    args = ", ".join(names)
    expressions = (guard, left, right)
    if row:
        claim = "U.Agree(" + ",\n    ".join(
            f"H.visit({expr},C.inputs(rows,idFLAGS),inside,lo,hi)" for expr in expressions) + ")"
        prefix, check = row_cases(goal, name, claim, "{==}", names[2:])
    else:
        params = ", ".join(f"+{n}: {capture.param_type(i)}" for i, n in enumerate(names))
        values = ",\n    ".join(f"G.eval({expr},C.inputs({args}),S.Exact{{}})" for expr in expressions)
        body = return_proof(capture, names, spec)
        prefix = f"\ndef {name}({params}) ->\n  U.Agree({values}):\n{body}\n"
        check = f"{name}({args})"
    if reuse:
        middle = (guard, "C.tree()", summary, right)
        values = ",".join(f"G.eval({expr},env,S.Exact{{}})" for expr in middle)
        check = f"U.through({values},check_summaries({args}),{check})"
        expressions = (guard, "C.tree()", right)
    method = "same_bit" if capture.predicate and law == "L.returns" else "equal"
    terms = ",\n    ".join(f"G.eval({expr},env,S.Exact{{}})" for expr in expressions)
    return prefix + f"""
def {law}({binders}):
{repeat}  +env = C.inputs({args})
  U.{method}({terms},{evidence},
    {check})
"""


def totality(binders, body, supplied_laws):
    # With a user statement the totality witness belongs to Safety
    # directly. Do not require or inject an extra user law named defined.
    if supplied_laws:
        return f"def Safety.total({binders}):\n{body}"
    return f"""def L.defined({binders}):
{body}

def Safety.total({binders}):
  L.defined({binders})"""


def law_headers(source):
    # Read just enough syntax to choose cases. Bend parses and checks the
    # original file. A missed binder or literal can only cost a proof.
    source = re.sub(r"#[^\n]*", "", source)
    parts = re.split(r"^law ([A-Za-z][A-Za-z0-9_]*):[ \t]*$", source, flags=re.M)
    line_no = 1 + parts[0].count("\n")
    for law, body in zip(parts[1::2], parts[2::2]):
        binders = []
        for line in body.splitlines():
            text = line.strip()
            if not text:
                continue
            if not text.startswith("for "):
                break
            binder = re.fullmatch(r"for\s+[+~-]?([A-Za-z_]\w*)\s*:\s*(.+)", text)
            if not binder:
                raise ValueError(f"expected a binder on its own line in law {law}")
            binders.append(binder.groups())
        yield law, line_no, binders, body
        line_no += body.count("\n")


def law_diagnostic(path, source, error):
    """Use Bend's failure context for hints only, never for a verdict."""
    location = re.search(r"^Location: (\S+)", error, re.M)
    goal = location[1] if location else ""
    if goal.startswith("Target."):
        return f"Could not prove Wasm agreement ({goal}). Inspect Target.bend and the emitted code."
    if goal.startswith("Safety."):
        return f"Could not prove {goal}. Check input preconditions and operations that can fail."
    for law, line_no, binders, _ in law_headers(source):
        if goal != f"L.{law}":
            continue
        message = f"{path}:{line_no}: could not prove law {law}"
        # Only interpret the branch directly above the failing proof term.
        case = re.search(r"^\d+ *\| +case ([^\n:]+):\n\d+>\| +\{==\}", error[location.end():].partition("-->")[0], re.M)
        if case:
            selected = [n for n, ty in binders if ty == "Bool" or (ty == "Nat" and len(binders) == 1)]
            values = case[1].split()
            if selected and len(selected) == len(values):
                context = ", ".join(f"{n} = {v}" for n, v in zip(selected, values))
                message += f" in case {context}"
        return message
    return f"Check the Bend statements in {path}."


def fill_laws(source, capture):
    """Propose ordinary Bend terms, leaving the input statements untouched."""
    proofs = []
    for law, _, binders, body in law_headers(source):
        types = [ty for _, ty in binders]
        args = [f"arg{k}" for k in range(len(types))]
        flags = [name for name, ty in zip(args, types) if ty == "Bool"]
        number = args[0] if types == ["Nat"] else None
        proofs.append(f"def L.{law}({', '.join(args)}):")
        # A law may express <= 57 as < 58. Split past both bounds so that
        # comparison on the remaining open tail can reduce as well.
        extra = (int(n) for n in re.findall(r"\b([0-9]{1,3})n\b", body) if int(n) <= 255)
        proofs.append(reduction(capture, number, flags, extra))
        proofs.append("")
    if not proofs:
        raise ValueError("expected at least one named Bend law")
    return "\n".join(proofs)


def script(capture, contracts, expected, supplied_laws=False):
    names = [f"p{i}" for i in range(len(capture.parameters))]
    entry = contracts and contracts.entry
    calls = contracts and contracts.calls and not (capture.memory and capture.parameters == [12, 5])
    args = ", ".join(names)
    binders = ", ".join(names + (["allowed"] if entry else []))
    decision, proof = ("test", "predicate") if capture.predicate else ("tree", "result")
    row = indexed(capture)
    imports = """import Base
import ./Auto.bend as A
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L
"""
    if entry or row or calls:
        imports += "import ./Semantics.bend as S\n"
    if row:
        imports += "import ./Signed.bend as Z\nimport ./Guard.bend as H\n"

    if entry or calls or (row and expected is not None):
        imports += "import ./Goose.bend as G\nimport ./Assume.bend as U\n"
    if entry or calls:
        imports += "import ./Requires.bend as Requires\n"
    if calls:
        imports += "import ./Contracts.bend as K\n"

    tree = "C.tree()"
    if entry:
        imports += "import ./Query.bend as Q\n"
        other = "G.Boolean{False{}}" if capture.predicate else "G.Integer{0n}"
        tree = f"G.If{{Requires.entry(),C.tree(),{other}}}"

    prefix = ""
    if row:
        prefix, term = row_search(capture.predicate, tree, names[2:])
    else:
        term = f"A.{proof}(A.{decision}({tree},C.inputs({args})))"

    repeat = "".join(f"  +{n} = {n}\n" for n in names) if entry or row else ""
    if row:
        repeat += "  +size = S.rows(p0)\n"
    cond = "G.eval(Requires.entry(),env,S.Exact{})"
    actual = "G.eval(C.tree(),env,S.Exact{})"
    if entry:
        method = "predicate" if capture.predicate else "value"
        term = f"+env = C.inputs({args})\n  U.{method}({cond},{actual},allowed,\n    {term})"

    total = totality(binders, f"{repeat}  {term}", supplied_laws)
    text = f"{imports}{prefix}\n{total}\n"
    if entry:
        text += witness(capture, names, contracts.scope["entry"]["requires"])
    requirements = [contracts.scope["entry"]["requires"]] if entry else []
    reuse = bool(calls and contracts.summaries)
    duplicates = repeat or "".join(f"  +{n} = {n}\n" for n in names)
    if calls:
        rules = [item["requires"] for item in contracts.scope["calls"]]
        text += agreement(capture, names, binders, duplicates, row, entry, "CallAgreement",
                          ["guards", *requirements, *rules])
        if reuse:
            rules += [r["returns"] for r in contracts.scope["calls"] if "returns" in r]
            text += agreement(capture, names, binders, duplicates, row, entry, "SummaryAgreement",
                              ["summaries", *requirements, *rules])
    if expected is not None:
        if entry or row or reuse:
            text += agreement(capture, names, binders, duplicates, row, entry, "ReturnAgreement",
                              ["spec", expected, *requirements], reuse)
        else:
            text += f"\ndef L.returns({binders}):\n{return_proof(capture, names, expected)}\n"
    return text


def table_paths(capture, root, direct):
    """Match a candidate branch layout to a single table lookup."""
    setup = """  +size = S.rows(p0)
  +order = Nat.cmp(p1,size)
  +row = S.row_at(p0,p1)
  +checks = T.checks(Target.code())
"""
    if root.startswith("G.Return{G.Column{"):
        return setup + "  Read.checked(checks,order,S.word(D.column(body,row)))"
    partial = root.startswith("G.If{G.Binary{S.SignedLt{}")
    guarded = root.startswith("G.If{G.Binary{S.Or{}") and "G.Index{" in root
    if (capture.predicate and (partial or guarded) and "G.Let{" in root
            and ("G.Index{" in root or "G.Column{" in root)):
        setup += """  +block = D.no(body)
  +slot = D.slot(block)
  +tail = D.remaining(block)
  +v = A.atom(H.visit(D.initial(block),env,True{},EQ{},LT{}))
  +test = D.decide(tail,G.Bind{slot,S.Good{v},env},row)
  +p : S.Policy = S.Modulo{m}
  +code = Q.load(checks,order,D.run(test))
  +src = S.bind(S.within(Cmp.is_lt(order),S.Good{v}),+x => G.eval(tail,G.Bind{slot,x,env},p))
"""
        if partial:
            return setup + "  D.cutoff(Z.compare(p1,0n),code,src,D.loaded(order,checks,v,slot,tail,env,test,p,{==}))"
        return setup + """  D.fallback(Cmp.is_lt(Z.compare(p1,0n)),Cmp.is_ge(Z.compare(p1,size)),
    S.bit(False{}),code,src,D.loaded(order,checks,v,slot,tail,env,test,p,{==}))"""
    local = root.startswith("G.If{G.Binary{S.Or{}") and "G.Let{" in root
    if len(capture.definitions) == 1 and capture.predicate and not local:
        return setup + "  Q.compiled(D.tests(body,env,row),order,checks,S.Modulo{m})"
    setup += """  +negative = Cmp.is_lt(Z.compare(p1,0n))
  +limit = Z.compare(p1,size)
  +past = Cmp.is_ge(limit)
  +inside = Cmp.is_lt(order)
  +p : S.Policy = S.Modulo{m}
"""
    cutoff = False
    if not capture.predicate:
        setup += """  +value = D.column(D.no(body),row)
  +absent = A.atom(G.eval(D.yes(body),env,S.Exact{}))
"""
        missing = "S.Good{absent}"
        found = "Q.load(checks,order,S.word(value))"
        source = "S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),S.Good{absent},S.within(inside,S.word(value)))"
        proof = "K.lookup_path(negative,past,checks,order,value,absent)"
    elif local:
        setup += """  +rule = D.rule(D.no(body),env,row)
  +value = S.cell(row,0n)
  +absent = G.eval(D.yes(body),env,p)
"""
        missing = "absent"
        found = "Q.load(checks,order,Q.control(K.fill(rule,value),order,0n,Q.Finish{}))"
        source = ("S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),absent,"
                  "K.eval(rule,S.within(inside,S.word(value)),inside,p))")
        proof = "D.local(negative,past,absent,order,checks,value,rule,p,{==})"
    else:
        # A helper reads the first column and returns zero on invalid rows.
        cutoff = root.startswith("G.If{G.Binary{S.SignedLt{}")
        expr = "D.no(body)" if cutoff else "body"
        setup += f"""  +helper = T.helper_checks(Target.code())
  +value = S.cell(row,0n)
  +rule = D.rule({expr},env,row)
"""
        missing = "Q.control(K.fill(rule,0n),order,checks,Q.Finish{})"
        found = "Q.load(helper,order,Q.control(K.fill(rule,value),order,checks,Q.Finish{}))"
        source = "K.eval(rule,K.lookup(negative,past,inside,value),inside,p)"
        proof = "K.compiled(negative,past,helper,order,checks,value,rule,p,{==})"

    actual = f"K.branches(negative,past,{missing},{found})"
    if direct:
        actual = f"S.choose(S.bit(negative),{missing},S.choose(S.bit(Cmp.is_lt(limit)),{found},{missing}))"
        proof = f"D.direct(negative,limit,{missing},\n    {found},\n    {source},\n    {proof})"
    if cutoff:
        setup += "  +test = D.threshold(D.condition(body),env)\n"
        proof = f"D.cutoff(Z.compare(p1,test),{actual},\n    {source},\n    {proof})"
    return setup + "  " + proof


def span_comparison(capture, conditional):
    """Select an editable comparison example by slots and operations.

    The example is an untrusted proof candidate. Verification still
    reconstructs the source, entry, loop and complete Wasm execution.
    """
    if not capture.predicate or len(capture.definitions) != 1:
        return None
    bound = capture.evidence["functions"][0].get("span")
    if bound is None:
        return None
    params = capture.parameters
    if bound == 3 and conditional and params == [12, 5, 5, 12]:
        example = "match-bytes"
        guard = "G.Binary{S.SignedGt{},G.Compute{S.Plus{},False{},G.Name{1n},G.Length{G.Name{3n}}},G.Name{2n}}"
        left = "G.Index{G.Name{0n},G.Compute{S.Plus{},False{},G.Name{1n},G.Name{4n}}}"
        right = "G.Index{G.Name{3n},G.Name{4n}}"
    elif (bound == 0 and not conditional and len(params) == 2
          and all(capture.integer_slices.get(p) == 4 for p in params)):
        example = "specs-order"
        guard = "G.Binary{S.Ne{},G.Length{G.Name{0n}},G.Length{G.Name{1n}}}"
        left = "G.Column{G.Name{0n},G.Pair{G.Name{2n},G.Integer{0n}}}"
        right = "G.Column{G.Name{1n},G.Pair{G.Name{2n},G.Integer{0n}}}"
    else:
        return None
    miss = "G.Block{G.Return{G.Boolean{False{}}}}"
    done = "G.Return{G.Boolean{True{}}}"
    different = f"G.Binary{{S.Ne{{}},{left},{right}}}"
    loop = f"G.Span{{{bound}n,{len(params)}n,{different},{miss},{done}}}"
    tree = f"G.Block{{G.If{{{guard},{miss},{loop}}}}}"
    return example if "".join(capture.definitions[0].split()).endswith(tree) else None


def backend(capture, target=None):
    """Propose a control-flow proof using the captured decision tree."""
    if target and target.metadata.get("static_views"):
        # The path template has no parameters for module data pointers.
        # Let Target.execution split the scalar inputs instead.
        return None
    if capture.reference or capture.writer or 12 in capture.parameters or capture.slice_tables or not capture.results:
        return None
    root = capture.definitions[-1].split("G.Block{", 1)[1]
    imports = ""
    if indexed(capture):
        imports = """import ./Signed.bend as Z
import ./Tables.bend as T
import ./Lookup.bend as Read
import ./TypeQuery.bend as K
import ./Guard.bend as H
import ./Auto.bend as A
"""
        # A br_if after two signed less-than tests skips the fallback
        # on the second success. Dynamic tables often use ge_s and eqz.
        branch = "W.LtS64{},W.Step{W.BrIf{"
        direct = target and any("".join(b.code.split()).count(branch) >= 2
                                for b in target.bodies.values())
        proof = table_paths(capture, root, direct)
    elif capture.tables:
        return None
    elif root.startswith("G.If{") and (capture.projected or
            capture.globals and root.startswith("G.If{G.Binary{S.And{}")):
        proof = "  t = D.tests(D.condition(body),env,Nil{})\n"
        if capture.predicate:
            proof += """  D.paths(t,D.tests(D.yes(body),env,Nil{}),D.tests(D.no(body),env,Nil{}),S.Modulo{m})"""
        else:
            proof += """  +p : S.Policy = S.Modulo{m}
  D.branch(t,G.eval(D.yes(body),env,p),G.eval(D.no(body),env,p),p)"""
    elif capture.predicate and root.startswith("G.Return{G.Not{"):
        proof = "  Q.resumed(D.tests(D.condition(body),env,Nil{}),LT{},0n,Q.Negate{},S.Modulo{m})"
    elif capture.predicate and root.startswith(("G.Return{G.Binary{S.Or{}", "G.Return{G.Binary{S.And{}")):
        proof = "  Q.compiled(D.tests(body,env,Nil{}),LT{},0n,S.Modulo{m})"
    else:
        return None
    names = [f"p{i}" for i in range(len(capture.parameters))]
    binders = ", ".join(names + capture.record_pointers + capture.table_pointers + ["m"])
    repeated = "  +p0 = p0\n  +p1 = p1\n" if capture.tables else ""

    def candidate(arguments):
        args = ", ".join(arguments)
        return f"{repeated}  +body = D.unwrap(C.tree())\n  +env = C.inputs({args})\n{proof}"

    body = candidate(names)
    if 0 < len(capture.globals) <= 3:
        # A br_if may invert the flag at the head of a compound test.
        # Split the flags, leaving other conditions to the branch proof.
        n = len(capture.globals)
        cases = []
        for pattern in product(("True{}", "False{}"), repeat=n):
            case = candidate([*names[:-n], *pattern])
            cases.append(f"    case {' '.join(pattern)}:\n" + "\n".join("    " + line for line in case.splitlines()))
        body = f"  match {' '.join(names[-n:])}:\n" + "\n".join(cases)
    return f"""import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Query.bend as Q
import ./PathSearch.bend as D
import ./Target.bend as Target
{imports}
def Target.execution({binders}):
{body}
"""


def hints(capture, contracts, target):
    """Explain the goals for this projection. No hint changes a premise."""
    yield "Edit LAWS.bend and PROOF.bend. Safety.total must show a successful Model.run for every admitted input."
    if contracts and contracts.entry:
        yield "Safety.satisfiable needs a concrete witness for the entry condition. Keep --contracts when verifying."
    if contracts and contracts.calls:
        yield "Safety.calls checks each executed call. Split on the caller's guards. Keep --contracts when verifying."
    flags = [f"p{i}" for i, t in enumerate(capture.parameters) if t == 1]
    if flags:
        yield f"Split on {', '.join(flags)} to expose the Boolean branches."
    if capture.memory:
        yield "For indexed reads, establish the index bounds before reducing the access."
    if capture.writer or (capture.projected and not capture.results):
        yield "Specify the updated state and which bytes or fields stay unchanged in the result law."
    if any(n["kind"] in (28, 29, 30) for n in capture.evidence["nodes"]):
        yield "For the loop, prove the invariant initially and after a step. Bound the number of steps to rule out exhaustion."
    if target:
        yield "Target.execution must connect the emitted instructions to the model. Keep the same --wasm and -O options."
