import Base
import ./Semantics.bend as S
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
  True{}

def first_pair() -> Bool:
  False{}

def style() -> J.Style:
  J.Borrowed{}

def translation(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat) ->
  {M.run(xs,limit,key) == S.predicate(G.eval(C.tree(),C.inputs(xs,limit,key),S.Exact{})) : Maybe<&2,Bool>}:
  +x = S.bits64(key)
  +e = C.inputs(xs,limit,key)
  Q.flag(Q.model(xs,x,0n,e),Q.captured(xs,x,0n,e,S.Exact{}),Q.matched(xs,x,0n,e))

def result(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat,
           ok: {G.eval(Req.entry(),C.inputs(xs,limit,key),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {Q.model(xs,S.bits64(key),0n,C.inputs(xs,limit,key)) == S.Good{L.answer(xs,limit,key)} : S.Value}:
  +x = S.bits64(key)
  +e = C.inputs(xs,limit,key)
  Q.result(xs,limit,x,0n,e,{==},{==},Unit{},
    H.same_count(limit,L.end(xs,limit),xs,{==},H.legal(limit,xs,ok)))

def L.search(xs,limit,key,ok):
  +xs = xs
  +limit = limit
  +key = key
  +x = S.bits64(key)
  +e = C.inputs(xs,limit,key)
  Ch.success(Q.model(xs,x,0n,e),L.answer(xs,limit,key),result(xs,limit,key,ok),
    Ch.present(L.skip(x),0n,limit,xs,0n,x,F.Negative{1n}))

def Safety.total(xs,limit,key,ok):
  +xs = xs
  +limit = limit
  +key = key
  (Ch.flag(L.answer(xs,limit,key)),L.search(xs,limit,key,ok))

def Safety.satisfiable():
  ([],0n,0n,{==})
