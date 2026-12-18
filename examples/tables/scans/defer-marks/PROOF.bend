import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./LastMark.bend as D
import ./MarkSearch.bend as Q

def translation(+xs: List<&2,List<&2,Nat>>,+key: Nat) ->
  {M.run(xs,key) == G.eval(C.tree(),C.inputs(xs,key),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,key),S.Exact{}),
    D.start(xs,S.bits64(key),L.column(),S.Exact{}),Q.raw(xs,key,S.Exact{})) :
    {M.run(xs,key) == _ : S.Value}
  Q.model(xs,key)

def L.latest(xs,key,ok):
  +xs = xs
  +key = key
  %Equal.sym(S.Value,M.run(xs,key),D.start(xs,S.bits64(key),L.column(),S.Exact{}),Q.model(xs,key)) :
    {_ == S.Good{D.last(S.rows(xs),xs,S.bits64(key),L.column())} : S.Value}
  D.correct(xs,S.bits64(key),L.column(),ok)

def Safety.total(xs,key,ok):
  +xs = xs
  +key = key
  (D.last(S.rows(xs),xs,S.bits64(key),L.column()),L.latest(xs,key,ok))

def Safety.satisfiable():
  ([[7n,11n,13n]],7n,{==})
