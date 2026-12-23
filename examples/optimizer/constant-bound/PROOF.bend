import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./RowBound.bend as H
import ./ConstantBound.bend as A
import ./ConstantBoundSource.bend as P
import ./ConstantBoundSafety.bend as E

def translation(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat) ->
  {M.run(xs,limit,key) == G.eval(C.tree(),C.inputs(xs,limit,key),S.Exact{}) : S.Value}:
  +goose = G.eval(C.tree(),C.inputs(xs,limit,key),S.Exact{})
  +out = A.result(S.Exact{},xs,limit,S.bits64(key))
  Equal.trans(S.Value,M.run(xs,limit,key),out,goose,P.model(xs,limit,key),
    Equal.sym(S.Value,goose,out,P.source(xs,limit,key,S.Exact{})))

def L.bound(xs,limit,key,ok):
  +xs = xs
  +limit = limit
  +key = key
  +x = S.bits64(key)
  Equal.trans(S.Value,M.run(xs,limit,key),A.result(S.Exact{},xs,limit,x),S.Good{A.answer(A.smallest(xs,limit,x))},
    P.model(xs,limit,key),E.total(xs,limit,x,H.legal(limit,xs,ok)))

def Safety.total(xs,limit,key,ok):
  +xs = xs
  +limit = limit
  +key = key
  (A.answer(A.smallest(xs,limit,S.bits64(key))),L.bound(xs,limit,key,ok))

def Safety.satisfiable():
  ([],0n,0n,{==})
