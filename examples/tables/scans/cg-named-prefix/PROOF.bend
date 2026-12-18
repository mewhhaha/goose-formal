import Base
import ./Semantics.bend as S
import ./Residue.bend as R
import ./Goose.bend as G
import ./Model.bend as M
import ./Capture.bend as C
import ./Safety.bend as Safety
import ./LAWS.bend as L

import ./RowLatest.bend as Latest

def pair() -> Bool:
  False{}

def result(+xs: List<&2,List<&2,Nat>>, +key: Nat) ->
  {M.run(xs,key) == S.Good{L.answer(xs,key)} : S.Value}:
  Latest.visit(False{},S.Exact{},xs,S.bits64(key),0n,S.rows(xs),C.inputs(xs,key),
    {==},{==},{==},(R.self(S.rows(xs)),R.self(S.rows(xs))))

def source(+xs: List<&2,List<&2,Nat>>, +key: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,key),p) == S.Good{L.answer(xs,key)} : S.Value}:
  Latest.visit(True{},p,xs,S.bits64(key),0n,S.rows(xs),C.inputs(xs,key),
    {==},{==},{==},(R.self(S.rows(xs)),R.self(S.rows(xs))))

def translation(+xs: List<&2,List<&2,Nat>>, +key: Nat) ->
  {M.run(xs,key) == G.eval(C.tree(),C.inputs(xs,key),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,key),S.Exact{}),S.Good{L.answer(xs,key)},source(xs,key,S.Exact{})) :
    {M.run(xs,key) == _ : S.Value}
  result(xs,key)

def L.search(xs,key):
  result(xs,key)

def Safety.total(xs,key):
  +xs = xs
  +key = key
  (L.answer(xs,key),L.search(xs,key))
