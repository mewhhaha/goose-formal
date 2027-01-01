"""Specialize the signed decimal theorem at a compiled format call.

The code, the byte sequence and the local numbers are quoted separately.
The proof checks their agreement, the budget chosen by the interpreter,
and the behavior for any continuation. These hints do not authorize a
different shape of code or assume the answer for any input.
"""
from dataclasses import dataclass
import re

from trusted import layout, wasm

IMPORTS = """import Base
import ./Complement.bend as C
import ./DecimalSite.bend as D
import ./Encode.bend as E
import ./Grid.bend as G
import ./InlineAppend.bend as A
import ./InlineDigits.bend as I
import ./InlineFormat.bend as Format
import ./InlineRun.bend as R
import ./InlineSlice.bend as X
import ./InlineStart.bend as F
import ./InlineTail.bend as T
import ./Semantics.bend as S
import ./Wasm.bend as W
"""


@dataclass(frozen=True)
class Helper:
    append: int
    forward: int
    code: str
    tail: str
    append_bytes: bytes
    forward_code: str
    forward_bytes: bytes

    @classmethod
    def from_target(cls, target):
        """Use the exact helper bodies associated with this caller."""
        runtime = {c["name"]: c for c in target.metadata["callees"] if c.get("runtime")}
        if not {"$append", "$forward"} <= runtime.keys():
            raise ValueError("the decimal proof needs the append and forward helpers")
        append, forward = (runtime[name]["function_index"] for name in ("$append", "$forward"))
        body, child = target.bodies[append], target.bodies[forward]
        cuts = []
        reader = layout.Reader(body.instructions)
        code = wasm.sequence(reader, lambda i: 2 if i == forward else None, cuts=cuts, runtime=True)
        reader.done()
        if code != body.code or f"callee{forward}()" not in code:
            raise ValueError("append has a different call tree")
        ops = cuts[-1][2]
        copy, = (i for i, op in enumerate(ops) if op == "W.Step{W.Copy{}")
        return cls(append, forward, code, wasm.quote_sequence(ops[copy + 1:]), body.instructions,
                   child.code, child.instructions)

    def quote(self):
        return f"""
def callee{self.forward}() -> W.Code:
  {self.forward_code}

def callee{self.append}() -> W.Code:
  {self.code}

def wire_forward() -> {{E.emit(callee{self.forward}(),[11n]) == {wasm.byte_list(self.forward_bytes)} : List<&2,Nat>}}:
  {{==}}

def wire_append() -> {{E.emit(callee{self.append}(),[11n]) == {wasm.byte_list(self.append_bytes)} : List<&2,Nat>}}:
  {{==}}

def after_copy() -> W.Code:
  {self.tail}

def before(+c: A.Call) -> A.Begin(callee{self.append}(),after_copy(),c):
  match c:
    case A.Copy{{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}}: {{==}}

def after(+c: A.Call,+zs: List<&2,Nat>) -> A.End(after_copy(),c,zs):
  match c:
    case A.Copy{{_,_,_,_,_,_,_,_,_,_,_,_,_,_,_}}: {{==}}

def helper() -> A.Helper(callee{self.append}(),after_copy()):
  (+c => before(c),+c => +xs => after(c,xs))
"""


@dataclass(frozen=True)
class Site:
    offset: int
    wire: bytes
    ops: list
    append: int

    def local(self, at, name):
        match = re.fullmatch(r"W\.Step\{W\." + name + r"\{(\d+n)\}", self.ops[at])
        if not match:
            raise ValueError(f"expected a decimal {name} at instruction {at}")
        return match[1]

    def quote(self, label):
        """Keep the loop and the entire signed fragment as separate terms."""
        code = wasm.quote_sequence(self.ops, "tail")
        loop = self.ops[10].removeprefix("W.Loop{")
        return f"""
def loop{label}() -> W.Code:
  {loop}

def code{label}(tail: W.Code) -> W.Code:
  {code}

def bytes{label}() -> List<&2,Nat>:
  {wasm.byte_list(self.wire)}
"""

    def proof(self, label):
        i, j, s, u = self.local(9, "Set"), self.local(0, "Get"), self.local(3, "Tee"), self.local(5, "Get")
        v = self.local(17, "Get")
        args = f"{i},{j},{s},{u},{v}"
        op = self.ops[20].removeprefix("W.Step{")
        if op.startswith("W.Small32{"):
            line = op.replace("W.Small32", "W.Small")
        elif op.startswith("W.Large32{"):
            line = "W.Large{W.number(" + op[len("W.Large32{"):-1] + ")}"
        else:
            raise ValueError("expected a constant source line for append")
        return f"""
def encode{label}() -> {{E.emit(code{label}(W.End{{}}),[]) == bytes{label}() : List<&2,Nat>}}:
  {{==}}

def site{label}() -> R.Site({i},{j},loop{label}()):
  ({{==}}, +ls => +st => first => +m => {{==}})

def formatted{label}(+wide: Bool,+p: D.Site,+r: D.Rest,+tail: W.Code,+ls: W.Locals,
                  +ptr: Nat,+m: Nat,+sp: W.Slot,+xs: List<&2,Nat>,+ys: List<&2,Nat>,+cap: Nat,
                  +top: Nat,+a: Nat,+mem: W.Locals,+x: Nat,
                  loc: {{W.get(ls,{u}) == W.Frame{{a}} : W.Slot}},num: {{W.get(ls,{j}) == I.slot(wide,x) : W.Slot}},
                  dest: {{W.get(ls,{v}) == A.out(ptr,xs,cap) : W.Slot}},
                  budget: G.Le(Nat.add(32n,a),D.budget(p)),room: G.Le(Nat.add(32n,a),top),
                  fit: G.Le(Nat.add(S.count(ys),S.count(S.signed_digits(x))),cap)) ->
  Format.Appended(wide,p,r,{i},{j},{u},F.begun(wide,{i},{j},{s},{u},ls,a,x),tail,
    sp,xs,ys,cap,top,Nat.add(32n,a),mem,S.signed_digits(x),m,
    R.after(p,r,code{label}(tail),T.run(ls,A.complete(sp,xs,ys,cap,top,mem)),m)):
  Format.apply(wide,p,r,{args},loop{label}(),{op},{line},{wasm.groups(self.append)},
    callee{self.append}(),after_copy(),tail,ls,ptr,m,sp,xs,ys,cap,top,a,mem,x,site{label}(),
    ({{==}},{{==}},{{==}},{{==}},{{==}},{{==}},{{==}},{{==}},{{==}},{{==}}),loc,num,dest,
    +addr => +data => +room0 => +at => +by => +locals => +st => k => bound => {{==}},helper(),budget,C.twice(Nat.add(32n,a),1n+top,room),fit)
"""


def sites(instructions, append):
    """Walk instruction boundaries, including inside nested blocks.

    Each format occupies the ten instructions leading up to its loop,
    the loop, the optional minus sign, and the slice passed to append.
    Direct calls outside the selected fragments need no interpretation.
    """
    cuts = []
    reader = layout.Reader(instructions)
    wasm.sequence(reader, lambda i: 4 if i == append else None, cuts=cuts)
    reader.done()
    found = []
    for starts, end, ops in cuts:
        for i, op in enumerate(ops):
            if not op.startswith("W.Loop{") or i < 10 or i + 12 > len(ops):
                continue
            begin, stop = starts[i - 10], (starts + [end])[i + 12]
            found.append(Site(begin, instructions[begin:stop], ops[i - 10:i + 12], append))
    return sorted(found, key=lambda site: site.offset)

# The proof checks this tree again by reduction, including all four writes.
TAGGED = """G.Block{G.Let{0n, G.Append{G.Name{0n}, G.Name{1n}},
    G.Let{0n, G.Push{G.Name{0n}, G.Integer{61n}},
    G.Let{0n, G.Append{G.Name{0n}, G.SignedText{2n}},
    G.Let{0n, G.Push{G.Name{0n}, G.Integer{10n}},
    G.Name{0n}}}}}}"""

TAG_PROOF = """import Base
import ./InlineTag.bend as Tag
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.defined(p0,p1,p2):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  (Tag.result(p0,p1,p2),Tag.source(p0,p1,p2))

def Safety.total(p0,p1,p2):
  L.defined(p0,p1,p2)
"""

LENGTH_FIELD = """G.Block{G.Let{0n, G.Append{G.Name{0n}, G.Name{1n}},
    G.Let{0n, G.Push{G.Name{0n}, G.Integer{61n}},
    G.Let{0n, G.Let{3n, G.Length{G.Name{2n}}, G.Append{G.Name{0n}, G.SignedText{3n}}},
    G.Let{0n, G.Push{G.Name{0n}, G.Integer{58n}},
    G.Let{0n, G.Append{G.Name{0n}, G.Name{2n}},
    G.Let{0n, G.Push{G.Name{0n}, G.Integer{10n}},
    G.Name{0n}}}}}}}}"""


def tag_backend(length):
    """The length comes from a packed view. The integer field takes a scalar."""
    arguments = "p0,p1,p2,ptr0,ptr1" + (",ptr2" if length else "")
    save = "\n  +ptr2 = ptr2" if length else ""
    tail = "Tag.remaining()" if length else "Tag.tail()"
    capacity = "Tag.capacity(p1,p2)" if length else "Tag.capacity(p1)"
    number = "S.count(p2)" if length else "p2"
    wide = "False{}" if length else "True{}"
    return f"""
def linked() -> {{Target.code() == Tag.opened(J.emit(Tag.lead(),code0({tail}))) : W.Code}}:
  {{==}}

def Target.execution({arguments},m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +ptr0 = ptr0
  +ptr1 = ptr1{save}
  +m = m
  +output : S.Value = S.Good{{Tag.result(p0,p1,p2)}}
  +value = Gs.eval(Capture.tree(),Capture.inputs(p0,p1,p2),S.Modulo{{m}})
  %Equal.sym(S.Value,value,output,Tag.source(p0,p1,p2)) :
    {{W.run(Target.code(),Target.inputs({arguments}),m) == _ : S.Value}}
  Tag.written({arguments},m,code0({tail}),linked(),
    formatted0({wide},Tag.site(),Tag.rest(),{tail},Tag.ready({arguments}),
      ptr0,m,W.Saved{{}},p0,Tag.field(p1),{capacity},32n,0n,W.BaseLocals{{}},{number},
      {{==}},{{==}},{{==}},Unit{{}},Unit{{}},Tag.fits(p1,p2)))
"""


def tagged(capture, target):
    """Propose an integer field or a length-prefixed byte field with an inline decimal site."""
    length = capture.parameters == [12, 12, 12]
    if not capture.writer or (not length and capture.parameters != [12, 12, 5]) or capture.results:
        return None
    if target.metadata.get("optimization") != 2 or not capture.definitions:
        return None
    shape = LENGTH_FIELD if length else TAGGED
    if capture.definitions[-1].partition("\n")[2].split() != shape.split():
        return None
    body = target.bodies[target.metadata["function_index"]]
    try:
        helper = Helper.from_target(target)
        site, = sites(body.instructions, helper.append)
        fragment = site.quote(0) + site.proof(0)
    except ValueError:
        # The same source can have a different lowering. Leave that case
        # to the ordinary proof search.
        return None
    imports = IMPORTS + """import ./Capture.bend as Capture
import ./CodeJoin.bend as J
import ./Goose.bend as Gs
import ./InlineTag.bend as Tag
import ./Target.bend as Target
"""
    library = "InlineLength.bend" if length else "InlineTag.bend"
    proof = TAG_PROOF.replace("InlineTag.bend", library)
    imports = imports.replace("InlineTag.bend", library)
    return proof, imports + helper.quote() + fragment + tag_backend(length)


TEXT_IMPORTS = IMPORTS + """import ./Capture.bend as Capture
import ./CodeJoin.bend as J
import ./CodeSplit.bend as Cut
import ./Goose.bend as Gs
import ./InlineLiteral.bend as L
import ./InlineView.bend as V
import ./Target.bend as Target
import ./InlineText.bend as H
import ./InlineLoad.bend as Load
"""

TEXT_VIEWS = """def view(+c: L.Call) ->
  {I.path(L.send(append_body(),c)) == L.written(c) : W.Flow}:
  match c:
    case L.View{_,_,_,_,_,_,_,_,_,_,_,_,_}: {==}
def view_proof() -> L.Helper(append_body()):
  +c => view(c)

def header(+e: V.Input) -> V.Header(H.place(SHAPE),append_body(),e):
  match e:
    case V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}
def call(+e: V.Input) -> V.Call(H.place(SHAPE),append_body(),e):
  match e:
    case V.Input{_,_,_,_,_,_,_,_,_,_,_,_}: {==}
def layout() -> V.Layout(H.place(SHAPE),append_body()):
  (+e => header(e),+e => call(e))

"""

TEXT_SOURCE = """import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
"""


@dataclass(frozen=True)
class Literal:
    """A view identified by the original address in the data section."""
    image: int
    data: list
    address: str


@dataclass(frozen=True)
class Number:
    """The parameter to load and its own scratch space."""
    parameter: int
    offset: int
    forward: str | None


def fields(target, body, stage):
    """Recognize the register layouts of the straight-line writers.

    Each append of a literal occupies 14 operations. A number starts with
    a parameter load (or an access through the stage record), followed by
    the 22 operations of a format site. The first number starts at offset
    zero and needs no addition. The linked theorem checks all the skipped
    operations against the complete code, including every register.
    """
    import proof_machine

    images = {r["address"]: (i, r["bytes"]) for i, r in enumerate(target.metadata["static_views"])}
    ops = proof_machine.sequence(proof_machine.parse(body.code))
    if len(ops) != 23 or ops[20][0] != "W.Block":
        return []
    parts = proof_machine.sequence(ops[20][1][0])
    at, offset, result = 4, 0, []
    while at < len(parts):
        op, args = parts[at]
        if op != "W.Step" or args[0][0] != "W.StaticView":
            return []
        a, b, c, size = (int(n[:-1]) for n in args[0][2])
        image = images.get(a + (b << 7) + (c << 14))
        if image is None or len(image[1]) != size:
            return []
        result.append(Literal(*image, f"{a}n,{b}n,{c}n"))
        at += 14
        if at >= len(parts):
            break
        op, args = parts[at]
        if op != "W.Step":
            return []
        if args[0][0] == "W.StaticView":
            continue
        if args[0][0] != "W.Get":
            return []
        k = int(args[0][2][0][:-1])
        forward = None
        if stage:
            if k != 0 or at + 2 >= len(parts) or parts[at + 2][0] != "W.Call":
                return []
            forward = parts[at + 2][1][2][0]
            if not re.fullmatch(r"callee[0-9]+", forward):
                return []
        elif not 1 <= k <= 3:
            return []
        result.append(Number(k, offset, forward))
        at += (15 if stage else 6) + (2 if offset else 0) + 22
        offset += 32
    return result if at == len(parts) else []


@dataclass(frozen=True)
class Writer:
    """The values already checked in the function and memory signatures."""
    stage: bool
    shape: str
    frame: int
    dest: int
    cap: int
    top: int
    ptr: str
    xs: str
    numbers: str
    arity: int
    views: int = 6

    def load(self, number):
        k, a = number.parameter, number.offset
        if self.stage:
            getter = f"Target.{number.forward}()"
            return f"Load.marks({getter},{a}n)", f"""+ls => +st => +policy => arg => frame =>
        Load.marks_at({getter},record,{a}n,p{k},ls,st,policy,access(),
          +ns => +state => +mode => {{==}},arg,frame)"""
        number_arg = "args" if self.arity == 2 else f"choose{k}(base,ls,args)"
        return f"Load.parameter({self.shape},{k}n,{a}n)", f"""+ls => +st => +policy => args => frame =>
        Load.parameter_at({self.shape},{k}n,{a}n,p{k},ls,st,policy,
          +ns => +state => +mode => {{==}},{number_arg},frame,{{==}})"""

    def script(self, items, append):
        """Compose the proof of each field with that of the remaining body."""
        h, ptr, xs = self.shape, self.ptr, self.xs
        data, count = "[]", 0
        code, proof, defs = [], [], []
        for at, field in enumerate(items):
            tail = f"suffix{at + 1}()"
            if isinstance(field, Literal):
                key, n, image = field.address, len(field.data), field.image
                name = f"text{len(defs)}()"
                defs.append(f"\ndef {name} -> List<&2,Nat>:\n  {wasm.byte_list(field.data)}\n")
                code.append(f"J.emit(V.lead(H.place({h}),{append},{key},{n}n),{tail})")
                proof.append(f"H.literal({h},base,{ptr},{xs},{data},{count}n,{tail},m,output,{append},{key},image{image},"
                             f"{name},layout(),view_proof(),{{==}},Unit{{}},")
                data = f"S.concat({data},{name})"
                count += n
                continue
            start, x = field.offset, f"p{field.parameter}"
            prefix, read = self.load(field)
            code.append(f"J.emit({prefix},code0({tail}))")
            proof.append(f"""H.number({h},base,{ptr},{xs},{data},{count}n,code0({tail}),{tail},m,output,{prefix},{start}n,{x},
      {read},
      +ls => +mem => out => fit => formatted0(H.wide({h}),H.site({h}),H.rest({h}),{tail},H.ready({h},ls,{start}n,{x}),
        {ptr},m,W.Saved{{}},{xs},{data},{self.cap}n,{self.top}n,{start}n,mem,{x},{{==}},{{==}},out,Unit{{}},Unit{{}},fit),Unit{{}},""")
            data = f"S.concat({data},S.signed_digits({x}))"
            count += 21
        proof.append(f"H.last({h},base,{ptr},{xs},output,{count}n,m)" + ")" * len(proof))
        code.append("W.End{}")
        signature = ",".join(f"+{p}: Nat" for p in self.numbers.split(","))
        defs.append(f"\ndef written({signature}) -> List<&2,Nat>:\n  {data}\n")
        parts = "".join(f"\ndef suffix{i}() -> W.Code:\n  {code[i]}\n" for i in reversed(range(len(code))))
        return "".join(defs), parts, "\n    ".join(proof)

    def source(self, output):
        args = ",".join(f"p{i}" for i in range(self.arity))
        keep = "\n".join(f"  +{n} = {n}" for n in args.split(","))
        return TEXT_SOURCE + output + f"""
def L.defined({args}):
{keep}
  (S.Buffer{{{self.xs},written({self.numbers})}},{{==}})

def Safety.total({args}):
  L.defined({args})
"""

    def execution(self, items, output, parts, script):
        """Reduce the prologue, then run each field under its continuation."""
        h, ptr, xs, nums = self.shape, self.ptr, self.xs, self.numbers
        args = [f"p{i}" for i in range(self.arity)] + [ptr]
        if self.stage:
            args.append("record")
            forward, = {f.forward for f in items if isinstance(f, Number)}
            access = f"""
def access() -> Load.Access(Target.{forward}()):
  +ls => +st => +ptr => +x => +m => +tail => {{==}}
"""
            initial = "({==},{==},{==},{==})"
        elif self.arity == 2:
            access = ""
            initial = "({==},{==},{==},{==})"
        else:
            access = "".join(f"""
def choose{k}(+base: W.Locals,+ls: W.Locals,args: H.Inputs(H.Thread{{}},base,ls)) ->
  {{W.get(ls,{k}n) == W.get(base,{k}n) : W.Slot}}:
  (one,two,three) = args
  {var}
""" for k, var in enumerate(("one", "two", "three"), 1))
            initial = "({==},({==},{==},{==}),{==},{==})"

        def run(code, ls):
            if self.stage:
                return (f"W.observe(W.limited_in({code},W.Run{{{ls},W.EmptyStack{{}},W.initial(W.get({ls},1n))}},"
                        f"m,10n,W.allowance({code})))")
            return f"W.run({code},{ls},m)"

        params = ",".join(args[:self.arity])
        types = ",".join(f"+{p}: " + ("List<&2,Nat>" if p == xs else "Nat") for p in args)
        images = [f"image{i}" for i in range(self.views)]
        args.extend(images)
        inputs = ",".join(args)
        types += ",\n          " + ",".join(f"+{name}: Nat" for name in images) + ",+m: Nat"
        intro = "\n".join(f"  +{n} = {n}" for n in [*args, "m"])
        return access + output + parts + f"""
def opened(tail: W.Code) -> W.Code:
  Cut.take(20n,Target.code(),W.Block{{Cut.take(4n,Cut.block(20n,Target.code()),tail),H.closing({h})}})

def linked() -> {{Target.code() == opened(suffix0()) : W.Code}}:
  {{==}}

def ready(ls: W.Locals,ptr: Nat,xs: List<&2,Nat>) -> W.Locals:
  W.SetAt{{{self.dest}n,A.out(ptr,xs,{self.cap}n),W.SetAt{{{self.dest}n,W.Frame{{{self.top}n}},W.SetAt{{{self.frame}n,W.Frame{{0n}},ls}}}}}}

def begin(+tail: W.Code,{types}) ->
  {{{run("opened(tail)", f"Target.inputs({inputs})")} ==
   H.run({h},tail,ready(Target.inputs({inputs}),{ptr},{xs}),{xs},[],W.BaseLocals{{}},m) : S.Value}}:
  {{==}}

def script({types}) ->
  H.Writes({h},Target.inputs({inputs}),
    {ptr},{xs},[],0n,suffix0(),m,written({nums})):
  +base = Target.inputs({inputs})
  +output = written({nums})
  {script}

# Rewrite the code while the body and result are still variables.
# Reducing the whole program here would unfold all the digit loops.
def conclude(+code: W.Code,+body: W.Code,+ls: W.Locals,+m: Nat,+first: S.Value,+answer: S.Value,+actual: S.Value,
             link: {{code == body : W.Code}},
             intro: {{{run("body", "ls")} == first : S.Value}},
             fields: {{first == answer : S.Value}},
             source: {{answer == actual : S.Value}}) ->
  {{{run("code", "ls")} == actual : S.Value}}:
  %Equal.sym(W.Code,code,body,link) : {{{run("_", "ls")} == actual : S.Value}}
  Equal.trans(S.Value,{run("body", "ls")},first,actual,intro,
    Equal.trans(S.Value,first,answer,actual,fields,source))

def Target.execution({inputs},m):
{intro}
  +base = Target.inputs({inputs})
  +ls = ready(base,{ptr},{xs})
  +first = H.run({h},suffix0(),ls,{xs},[],W.BaseLocals{{}},m)
  +out : S.Value = S.Good{{S.Buffer{{{xs},written({nums})}}}}
  conclude(Target.code(),opened(suffix0()),Target.inputs({inputs}),m,
    first,out,Gs.eval(Capture.tree(),Capture.inputs({params}),S.Modulo{{m}}),linked(),
    begin(suffix0(),{inputs},m),
    script({inputs},m)(ls,W.BaseLocals{{}},{initial},Unit{{}}),{{==}})
"""


def formatted(capture, target):
    """Try a straight-line block of static and signed decimal appends."""
    meta = target.metadata
    if not capture.writer or capture.results or meta.get("optimization") != 2:
        return None
    if capture.parameters == [12, 5, 5, 5]:
        writer = Writer(False, "H.Thread{}", 4, 5, 405, 160, "ptr0", "p0", "p1,p2,p3", 4)
    elif capture.parameters == [12, 5]:
        writer = Writer(False, "H.Declarations{}", 2, 3, 582, 160, "ptr0", "p0", "p1", 2, views=10)
    elif capture.parameters == [5, 12] and capture.writer.get("position") == 1:
        writer = Writer(True, "H.Stage{}", 2, 3, 542, 64, "ptr1", "p1", "p0", 2)
    else:
        return None
    if len(meta.get("static_views", [])) != writer.views:
        return None
    if meta.get("spare_bytes") != writer.cap or meta.get("scratch_bytes") != writer.top:
        return None
    body = target.bodies[meta["function_index"]]
    try:
        helper = Helper.from_target(target)
        items = fields(target, body, writer.stage)
        calls = sites(body.instructions, helper.append)
        if (len(calls) != (2 if writer.stage else 5) or len(items) != len(calls) + writer.views
                or sum(isinstance(f, Number) for f in items) != len(calls)
                or any(f.parameter >= writer.arity for f in items if isinstance(f, Number))
                or not all(call.wire == calls[0].wire for call in calls)):
            return None
        # The same theorem for an arbitrary tail covers every use of
        # the fragment, even when its starting frame offset changes.
        fragment = calls[0].quote(0) + calls[0].proof(0)
        append = f"callee{helper.append}()"
        output, parts, script = writer.script(items, append)
        execute = writer.execution(items, output, parts, script)
    except ValueError:
        return None
    views = TEXT_VIEWS.replace("append_body()", append).replace("SHAPE", writer.shape)
    return writer.source(output), TEXT_IMPORTS + helper.quote() + fragment + "\n" + views + execute
