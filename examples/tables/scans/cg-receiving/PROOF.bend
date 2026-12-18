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
  True{}

def result(+xs: List<&2,List<&2,Nat>>, +key: Nat, +ordinal: Nat) ->
  {M.run(xs,key,ordinal) == S.Good{L.answer(xs,key,ordinal)} : S.Value}:
  Latest.visit(False{},S.Exact{},xs,S.bits64(key),S.bits64(ordinal),S.rows(xs),C.inputs(xs,key,ordinal),
    {==},{==},{==},(R.self(S.rows(xs)),R.self(S.rows(xs))))

def source(+xs: List<&2,List<&2,Nat>>, +key: Nat, +ordinal: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,key,ordinal),p) == S.Good{L.answer(xs,key,ordinal)} : S.Value}:
  Latest.visit(True{},p,xs,S.bits64(key),S.bits64(ordinal),S.rows(xs),C.inputs(xs,key,ordinal),
    {==},{==},{==},(R.self(S.rows(xs)),R.self(S.rows(xs))))

def translation(+xs: List<&2,List<&2,Nat>>, +key: Nat, +ordinal: Nat) ->
  {M.run(xs,key,ordinal) == G.eval(C.tree(),C.inputs(xs,key,ordinal),S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,key,ordinal),S.Exact{}),S.Good{L.answer(xs,key,ordinal)},source(xs,key,ordinal,S.Exact{})) :
    {M.run(xs,key,ordinal) == _ : S.Value}
  result(xs,key,ordinal)

def L.search(xs,key,ordinal):
  result(xs,key,ordinal)

def Safety.total(xs,key,ordinal):
  +xs = xs
  +key = key
  +ordinal = ordinal
  (L.answer(xs,key,ordinal),L.search(xs,key,ordinal))
