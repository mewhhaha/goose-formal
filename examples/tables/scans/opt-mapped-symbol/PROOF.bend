import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Positive.bend as P
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./RowBound.bend as H
import ./RowSearch.bend as Q
import ./RowBranch.bend as J

def prefix() -> Bool:
  False{}

def first_pair() -> Bool:
  False{}

def style() -> J.Style:
  J.Mapped{}

def translation(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +base: Nat) ->
  {M.run(xs,limit,key,base) == G.eval(C.tree(),C.inputs(xs,limit,key,base),S.Exact{}) : S.Value}:
  +x = S.bits64(key)
  +e = C.inputs(xs,limit,key,base)
  Q.matched(xs,x,S.bits64(base),e)

def result(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +base: Nat,
           +ok: {G.eval(Req.entry(),C.inputs(xs,limit,key,base),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {Q.model(xs,S.bits64(key),S.bits64(base),C.inputs(xs,limit,key,base)) == S.Good{L.answer(xs,limit,key,base)} : S.Value}:
  +x = S.bits64(key)
  +e = C.inputs(xs,limit,key,base)
  Q.result(xs,limit,x,S.bits64(base),e,{==},{==},P.below(63n,S.bits64(base),H.left(Bool.not(Z.high(63n,S.bits64(base))),H.count(limit,S.rows(xs)),ok)),
    H.same_count(limit,L.end(xs,limit),xs,{==},H.legal(limit,xs,H.right(Bool.not(Z.high(63n,S.bits64(base))),H.count(limit,S.rows(xs)),ok))))

def L.search(xs,limit,key,base,ok):
  result(xs,limit,key,base,ok)

def Safety.total(xs,limit,key,base,ok):
  +xs = xs
  +limit = limit
  +key = key
  +base = base
  (L.answer(xs,limit,key,base),L.search(xs,limit,key,base,ok))

def Safety.satisfiable():
  ([],0n,0n,0n,{==})
