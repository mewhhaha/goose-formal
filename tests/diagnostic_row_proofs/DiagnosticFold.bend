import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Goose.bend as G
import ./SelectedFlow.bend as F
import ./CodeJoin.bend as J
import ./DiagnosticCode.bend as Q
import ./DiagnosticLower.bend as L
import ./DiagnosticByte.bend as B

# Each 18-instruction slice includes the checked read and the actual
# inlined block. Prove the result before the next mask or comparison.
def code(s: B.Site) -> W.Code:
  match s:
    case B.CurrentA{}: Q.select(Q.outer(),13n,18n)
    case B.PriorA{}: Q.select(Q.block(Q.outer(),39n),4n,18n)
    case B.CurrentB{}: Q.select(Q.inner(),0n,18n)
    case B.PriorB{}: Q.select(Q.transpose(),9n,18n)

def inline(s: B.Site) -> W.Code:
  match s:
    case B.CurrentA{}: Q.first_byte()
    case B.PriorA{}: Q.prior_byte()
    case B.CurrentB{}: Q.next_byte()
    case B.PriorB{}: Q.older_byte()

def dst(s: B.Site) -> Nat:
  match s:
    case B.CurrentA{}: 17n
    case B.PriorA{}: 18n
    case B.CurrentB{}: 19n
    case B.PriorB{}: 20n

def enter(f: W.Flow,code: W.Code,m: Nat) -> W.Flow:
  W.limited_in(code,f,m,10n,3120n)

def observe(+k: Nat,+f: W.Flow) ->
  {L.output(k,f) == L.output(k,F.path(f)) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: observe(k,yes)
    case W.Fork{False{},yes,no}: observe(k,no)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{v,state}: {==}
    case W.Trap{}: {==}

def through(+k: Nat,+body: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,
            ok: {F.path(f) == g : W.Flow}) ->
  {L.output(k,enter(f,body,m)) == L.output(k,enter(g,body,m)) : S.Value}:
  +left = enter(f,body,m)
  +right = enter(g,body,m)
  %Equal.sym(S.Value,L.output(k,left),L.output(k,F.path(left)),observe(k,left)) :
    {_ == L.output(k,right) : S.Value}
  %Equal.sym(W.Flow,F.path(left),F.path(right),F.exec_in(body,f,m,g,3120n,ok)) :
    {L.output(k,_) == L.output(k,right) : S.Value}
  Equal.sym(S.Value,L.output(k,right),L.output(k,F.path(right)),observe(k,right))

def split(+s: B.Site,+start: W.Flow,+m: Nat) ->
  {enter(start,code(s),m) == enter(enter(start,B.read(s),m),inline(s),m) : W.Flow}:
  match s:
    case B.CurrentA{}:
      J.compose_in(J.prefix(B.read(B.CurrentA{})),Q.first_byte(),start,m,10n,3120n)
    case B.PriorA{}:
      J.compose_in(J.prefix(B.read(B.PriorA{})),Q.prior_byte(),start,m,10n,3120n)
    case B.CurrentB{}:
      J.compose_in(J.prefix(B.read(B.CurrentB{})),Q.next_byte(),start,m,10n,3120n)
    case B.PriorB{}:
      J.compose_in(J.prefix(B.read(B.PriorB{})),Q.older_byte(),start,m,10n,3120n)

def lowered(+s: B.Site,+x: Nat,+m: Nat,ls: W.Locals,rows: W.WordSpans) ->
  {L.inline_code(inline(s),B.register(s),dst(s),x,m,ls,rows) == L.folded(x,m) : S.Value}:
  match s:
    case B.CurrentA{}: L.first(x,m,ls,rows)
    case B.PriorA{}: L.prior(x,m,ls,rows)
    case B.CurrentB{}: L.next(x,m,ls,rows)
    case B.PriorB{}: L.older(x,m,ls,rows)

def start(s: B.Site,j: Nat,p: Nat,xs: List<&2,Nat>,ls: W.Locals,rows: W.WordSpans) -> W.Flow:
  W.Run{B.args(s,j,p,xs,ls),W.EmptyStack{},B.state(rows)}

def result(+s: B.Site,+j: Nat,+p: Nat,+xs: List<&2,Nat>,+ls: W.Locals,+rows: W.WordSpans,+m: Nat,
           +fit: {Nat.is_lt(j,S.count(xs)) == True{} : Bool}) ->
  {L.output(dst(s),enter(start(s,j,p,xs,ls,rows),code(s),m)) ==
   G.eval(B.expr(s),B.env(s,j,xs),S.Modulo{m}) : S.Value}:
  +before = start(s,j,p,xs,ls,rows)
  +locals = B.args(s,j,p,xs,ls)
  +after = B.done(s,j,xs,locals,rows)
  +read = enter(before,B.read(s),m)
  +target = enter(before,code(s),m)
  +loaded = enter(read,inline(s),m)
  +assigned = enter(after,inline(s),m)
  +answer = L.folded(W.byte(xs,j),m)
  %Equal.sym(S.Value,G.eval(B.expr(s),B.env(s,j,xs),S.Modulo{m}),answer,B.source(s,j,xs,m,fit)) :
    {L.output(dst(s),target) == _ : S.Value}
  %Equal.sym(W.Flow,target,loaded,split(s,before,m)) : {L.output(dst(s),_) == answer : S.Value}
  %Equal.sym(S.Value,L.output(dst(s),loaded),L.output(dst(s),assigned),
    through(dst(s),inline(s),read,after,m,B.accessed(s,j,p,xs,ls,rows,m,fit))) : {_ == answer : S.Value}
  lowered(s,W.byte(xs,j),m,W.SetAt{B.sub(s),W.Long{j},locals},rows)
