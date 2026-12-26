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

TAG_BACKEND = """
def linked() -> {Target.code() == Tag.opened(J.emit(Tag.lead(),code0(Tag.tail()))) : W.Code}:
  {==}

def Target.execution(p0,p1,p2,ptr0,ptr1,m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +ptr0 = ptr0
  +ptr1 = ptr1
  +m = m
  +output : S.Value = S.Good{Tag.result(p0,p1,p2)}
  +value = Gs.eval(Capture.tree(),Capture.inputs(p0,p1,p2),S.Modulo{m})
  %Equal.sym(S.Value,value,output,Tag.source(p0,p1,p2)) :
    {W.run(Target.code(),Target.inputs(p0,p1,p2,ptr0,ptr1),m) == _ : S.Value}
  Tag.written(p0,p1,p2,ptr0,ptr1,m,code0(Tag.tail()),linked(),
    formatted0(True{},Tag.site(),Tag.rest(),Tag.tail(),Tag.ready(p0,p1,p2,ptr0,ptr1),
      ptr0,m,W.Saved{},p0,Tag.field(p1),Tag.capacity(p1),32n,0n,W.BaseLocals{},p2,
      {==},{==},{==},Unit{},Unit{},Tag.fits(p1,p2)))
"""


def tagged(capture, target):
    """Propose the tag, separator, integer and newline template."""
    if not capture.writer or capture.parameters != [12, 12, 5] or capture.results:
        return None
    if target.metadata.get("optimization") != 2 or not capture.definitions:
        return None
    if capture.definitions[-1].partition("\n")[2].split() != TAGGED.split():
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
    return TAG_PROOF, imports + helper.quote() + fragment + TAG_BACKEND
