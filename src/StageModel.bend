import Base
import ./BINDINGS.bend as N
import ./GuardModel.bend as A
import ./ImageTypeExpr.bend as E
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as I
import ./Model.bend as M
import ./RunDispatch.bend as D
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./SharedSize.bend as B
import ./SizeClass.bend as C
import ./SizePlan.bend as P
import ./StageDispatch.bend as Q
import ./StageRule.bend as Rule

def scan(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> D.Call():
  +v => N.guard_model(P.input(xs,ys),v)

def self(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.self_model(P.input(xs,ys),S.word(i)) == R.result(S.Exact{},xs,ys,i) : S.Value}:
  Equal.trans(S.Value,N.self_model(P.input(xs,ys),S.word(i)),D.run(xs,ys,i,scan(xs,ys)),R.result(S.Exact{},xs,ys,i),
    {==},D.agree(S.Exact{},xs,ys,i,scan(xs,ys),sign => live => kind => mode => A.raw(xs,ys,S.cell(S.row_at(ys,i),1n))))

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {N.image_model(P.input(xs,ys),S.word(i)) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  I.raw_model(xs,ys,i,N.image_model(P.input(xs,ys),S.word(i)),{==})

def size(+i: Nat) -> Q.Size():
  pair => +r => N.width(r,S.apply(~S.column,S.member(r,5n),S.apply(~S.pair,S.word(i),S.word(1n))))

# An id beyond the revised rows faults before the size query begins.
def width(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,b: Bool) ->
  {N.width(P.input(xs,zs),S.within(b,S.word(j))) ==
   C.value(xs,Bool.pick(C.Reply,b,X.classify(xs,zs,j,S.Exact{}),C.Failed{})) : S.Value}:
  match b:
    case False{}: {==}
    case True{}: B.classifies(1n+S.rows(zs),1n+S.rows(xs),xs,zs,j)

def again(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  Q.Again(S.Exact{},xs,ys,i,size(i)):
  out => inside => grow => +zs => same => width(xs,zs,S.cell(S.row_at(zs,i),1n),Nat.is_lt(i,S.rows(zs)))

def projection(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == Q.run(xs,ys,S.bits64(id),N.self_model(P.input(xs,ys),S.word64(id)),size(S.bits64(id)),
    N.image_model(P.input(xs,ys),S.word64(id))) : S.Value}:
  {==}

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == Rule.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +a = N.self_model(P.input(xs,ys),S.word(i))
  +b = N.image_model(P.input(xs,ys),S.word(i))
  Equal.trans(S.Value,M.run(xs,ys,id),Q.run(xs,ys,i,a,size(i),b),Rule.result(S.Exact{},xs,ys,i),
    projection(xs,ys,id),Q.agree(S.Exact{},xs,ys,i,a,size(i),b,
      out => inside => grow => self(xs,ys,i),again(xs,ys,i),other => image(xs,ys,i)))
