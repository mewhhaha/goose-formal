import Base
import ./Semantics.bend as S
import ./Positive.bend as P
import ./Residue.bend as R
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./RowMatch.bend as F
import ./RowBound.bend as H
import ./RowChoice.bend as Ch
import ./RowSearch.bend as Q
import ./RowBranch.bend as J

def prefix() -> Bool:
  False{}

def first_pair() -> Bool:
  False{}

def style() -> J.Style:
  J.Classified{}

def translation(+xs: List<&2,List<&2,Nat>>, +key: Nat) ->
  {M.run(xs,key) == S.predicate(G.eval(C.tree(),C.inputs(xs,key),S.Exact{})) : Maybe<&2,Bool>}:
  +x = S.bits64(key)
  +e = C.inputs(xs,key)
  Q.flag(Q.model(xs,x,0n,e),Q.captured(xs,x,0n,e,S.Exact{}),Q.matched(xs,x,0n,e))

def result(+xs: List<&2,List<&2,Nat>>, +key: Nat,
           ok: {G.eval(Req.entry(),C.inputs(xs,key),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {Q.model(xs,S.bits64(key),0n,C.inputs(xs,key)) == S.Good{L.answer(xs,key)} : S.Value}:
  +x = S.bits64(key)
  +e = C.inputs(xs,key)
  Q.result(xs,S.rows(xs),x,0n,e,{==},{==},Unit{},
    H.same_count(S.rows(xs),L.end(xs,S.rows(xs)),xs,{==},(P.below(63n,S.rows(xs),ok),R.self(S.rows(xs)))))

def L.search(xs,key,ok):
  +xs = xs
  +key = key
  +x = S.bits64(key)
  +e = C.inputs(xs,key)
  Ch.success(Q.model(xs,x,0n,e),L.answer(xs,key),result(xs,key,ok),
    Ch.present(L.skip(x),0n,S.rows(xs),xs,1n,x,F.Negative{2n}))

def Safety.total(xs,key,ok):
  +xs = xs
  +key = key
  (Ch.flag(L.answer(xs,key)),L.search(xs,key,ok))

def Safety.satisfiable():
  ([],0n,{==})
