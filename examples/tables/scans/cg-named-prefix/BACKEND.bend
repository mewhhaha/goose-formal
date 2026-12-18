import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./LAWS.bend as L

import ./RowReturn.bend as Exit
import ./RowMemory.bend as Mem

def enter(+xs: List<&2,List<&2,Nat>>, +key: Nat, +ptr: Nat, +data: Nat, +header: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,key,ptr,data,header),m,xs) == S.Good{L.answer(xs,key)} : S.Value}:
  Exit.load(xs,S.bits64(key),0n,Mem.At{ptr,data,header},T.inputs(xs,key,ptr,data,header),m,{==})

def execute(+xs: List<&2,List<&2,Nat>>, +key: Nat, +ptr: Nat, +data: Nat, +header: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,key,ptr,data,header),m,xs) ==
   G.eval(C.tree(),C.inputs(xs,key),S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,key),S.Modulo{m}),S.Good{L.answer(xs,key)},
    User.source(xs,key,S.Modulo{m})) :
    {W.walk(T.code(),T.inputs(xs,key,ptr,data,header),m,xs) == _ : S.Value}
  enter(xs,key,ptr,data,header,m)

def T.execution(xs,key,ptr,data,header,m):
  execute(xs,key,ptr,data,header,m)
