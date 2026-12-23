import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./NestCode.bend as C
import ./NestFrame.bend as H
import ./NestFlow.bend as N
import ./NestStep.bend as E
import ./NestTail.bend as J
import ./SelectedFlow.bend as F
import ./Target.bend as T
import ./NestSpec.bend as L

def body(child: W.Code, links: Nat) -> W.Code:
  W.relink_as(T.nest_body(),T.nest_index(),4n,child,links)

def early(+answer: Bool, ls: W.Locals) -> W.Flow:
  W.Run{W.SetAt{4n,W.Flag{answer},ls},W.Push{W.Flag{answer},W.EmptyStack{}},W.Plain{W.Saved{}}}

# The locals of the walk before its cursor is set.
def fetched(ls: W.Locals) -> W.Locals:
  match ls:
    case W.SetAt{_,_,rest}: rest
    case other: other

def route(neg: Bool, deep: Cmp, +inside: Cmp, a: Bool, b: Bool, c: Bool, tag: Bool, name: Bool, +no: W.Flow, +skip: W.Flow, hit: W.Flow, +walk: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,neg,no,Bool.pick(W.Flow,Cmp.is_le(deep),Bool.pick(W.Flow,Cmp.is_ge(inside),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(inside),
    Bool.pick(W.Flow,a,skip,Bool.pick(W.Flow,b,skip,Bool.pick(W.Flow,Bool.not(c),
      Bool.pick(W.Flow,Bool.not(tag),walk,Bool.pick(W.Flow,Bool.not(name),walk,hit)),skip))),W.Trap{})),no))

def opened(+a: H.ABI, +xs: List<&2,List<&2,Nat>>, top: Bool, base: W.Locals) -> H.Shape:
  H.Opened{H.rows_in(H.owner(a,xs)),H.header_in(H.owner(a,xs)),top,base}

def enter(+a: H.ABI, +xs: List<&2,List<&2,Nat>>,+i: Nat,+x: Nat,+d: Nat,+m: Nat,+child: W.Code,+links: Nat,+top: Bool,+base: W.Locals) ->
  {F.path(W.nested_exec(body(child,links),H.run(H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)),m)) ==
   route(Cmp.is_lt(Z.compare(i,0n)),Z.compare(d,128n),Nat.cmp(i,S.rows(xs)),L.is_kind(S.row_at(xs,i),3n),L.is_kind(S.row_at(xs,i),43n),L.is_kind(S.row_at(xs,i),1n),
     L.is_kind(S.row_at(xs,i),10n),L.names(S.row_at(xs,i),x),
     early(False{},W.SetAt{5n,W.Saved{},H.params(top,H.owner(a,xs),W.Long{i},W.Long{x},W.Long{d},base)}),
     early(False{},fetched(H.locals(opened(a,xs,top,base),H.owner(a,xs),i,x,d,H.columns(S.row_at(xs,i),H.address(a,i)),S.cell(S.row_at(xs,i),4n)))),
     early(True{},fetched(H.locals(opened(a,xs,top,base),H.owner(a,xs),i,x,d,H.columns(S.row_at(xs,i),H.address(a,i)),S.cell(S.row_at(xs,i),4n)))),
     F.path(H.leave(child,W.nested_exec(W.unroll(links,C.linked(child)),H.run(H.locals(opened(a,xs,top,base),H.owner(a,xs),i,x,d,H.columns(S.row_at(xs,i),H.address(a,i)),S.cell(S.row_at(xs,i),4n))),m),m))) : W.Flow}:
  match a top:
    case H.Memory{e,q,h,more} True{}: {==}
    case H.Memory{e,q,h,more} False{}: {==}
