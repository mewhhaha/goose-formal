import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./MarkRow.bend as K
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def machine(+ys: List<&2,List<&2,Nat>>, +i: Nat, +b: Bool) -> {Q.load(1n,Nat.cmp(i,S.rows(ys)),S.Good{K.kept(ys,i,b)}) == K.keep(ys,i,b) : S.Value}:
  +order = Nat.cmp(i,S.rows(ys))
  +done : S.Value = S.Good{K.kept(ys,i,b)}
  Equal.trans(S.Value,Q.load(1n,order,done),S.within(Cmp.is_lt(order),done),K.keep(ys,i,b),K.once(order,done),
    Equal.sym(S.Value,K.keep(ys,i,b),S.within(Cmp.is_lt(order),done),K.keeps(ys,i,b)))

def execution(+ys: List<&2,List<&2,Nat>>, +i: Nat, b: Bool, +r: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_revised(Target.code(),Target.inputs(ys,i,b,r,d,h),m,ys,1n) == G.eval(C.tree(),C.inputs(ys,i,b),S.Modulo{m}) : S.Value}:
  match b:
    case True{}: machine(ys,i,True{})
    case False{}: machine(ys,i,False{})

def Target.execution(ys,i,b,r,d,h,m):
  +ys = ys
  +i = i
  +r = r
  +d = d
  +h = h
  +m = m
  execution(ys,i,b,r,d,h,m)
