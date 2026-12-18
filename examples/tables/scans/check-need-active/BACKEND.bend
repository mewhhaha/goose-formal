import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./RowSearch.bend as Q
import ./RowBackend.bend as E

import ./RowMemory.bend as Mem

def enter(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +ptr: Nat, +data: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,limit,key,ptr,data),m,xs) ==
   Q.machine(xs,limit,S.bits64(key),0n,S.Modulo{m}) : S.Value}:
  +params = T.inputs(xs,limit,key,ptr,data)
  +p : Mem.Pointers = Mem.At{ptr,data,0n}
  +x = S.bits64(key)
  E.proof(xs,limit,x,0n,p,params,m,
    E.checked(xs,limit,x,0n,p,params,m,W.walk(T.code(),params,m,xs),{==}))

def execute(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +ptr: Nat, +data: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,limit,key,ptr,data),m,xs) ==
   G.eval(C.tree(),C.inputs(xs,limit,key),S.Modulo{m}) : S.Value}:
  +e = C.inputs(xs,limit,key)
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,Q.captured(xs,S.bits64(key),0n,e,p),Q.machine(xs,limit,S.bits64(key),0n,p),
    Q.source(xs,limit,S.bits64(key),0n,e,p,{==},{==})) :
    {W.walk(T.code(),T.inputs(xs,limit,key,ptr,data),m,xs) == _ : S.Value}
  enter(xs,limit,key,ptr,data,m)

def T.execution(xs,limit,key,ptr,data,m):
  execute(xs,limit,key,ptr,data,m)
