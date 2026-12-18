import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L

import ./DownSweep.bend as DS
import ./DownBound.bend as DB
import ./DownSearch.bend as DW

def raw(+xs: List<&2,List<&2,Nat>>,+n: Nat,+key: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,n,key),p) == DS.start(xs,n,S.bits64(key),p) : S.Value}:
  +i = DS.step(S.word(n),p)
  %DW.walk(1n+S.rows(xs),True{},C.inputs(xs,n,key),i,p) :
    {G.eval(C.tree(),C.inputs(xs,n,key),p) == S.seq(i,_) : S.Value}
  {==}

def model(+xs: List<&2,List<&2,Nat>>,+n: Nat,+key: Nat) ->
  {M.run(xs,n,key) == S.predicate(DS.start(xs,n,S.bits64(key),S.Exact{})) : Maybe<&2,Bool>}:
  +i = DS.step(S.word(n),S.Exact{})
  %DW.walk(1n+S.rows(xs),False{},C.inputs(xs,n,key),i,S.Exact{}) :
    {M.run(xs,n,key) == S.predicate(S.seq(i,_)) : Maybe<&2,Bool>}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>,+n: Nat,+key: Nat) ->
  {M.run(xs,n,key) == S.predicate(G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,n,key),S.Exact{}),DS.start(xs,n,S.bits64(key),S.Exact{}),
    raw(xs,n,key,S.Exact{})) : {M.run(xs,n,key) == S.predicate(_) : Maybe<&2,Bool>}
  model(xs,n,key)

def L.matches(xs,n,key,ok):
  +xs = xs
  +n = n
  +key = key
  %DB.start(xs,n,S.bits64(key),ok) : {M.run(xs,n,key) == S.predicate(_) : Maybe<&2,Bool>}
  model(xs,n,key)

def L.active(xs,n,key,clear,ok):
  +xs = xs
  +n = n
  +key = key
  %DB.active(n,xs,S.bits64(key),DS.previous(n),{==},clear) : {M.run(xs,n,key) == Some{_} : Maybe<&2,Bool>}
  L.matches(xs,n,key,ok)

def Safety.total(xs,n,key,ok):
  +xs = xs
  +n = n
  +key = key
  (DS.result(xs,S.bits64(key),DS.previous(n)),L.matches(xs,n,key,ok))

def Safety.satisfiable():
  ([[0n],[1n]],2n,0n,{==})
