import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./RowSearch.bend as Q
import ./RowBackend.bend as E

import ./RowMemory.bend as Mem

def enter(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +base: Nat, +ptr: Nat, +data: Nat, +header: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,limit,key,base,ptr,data,header),m,xs) ==
   Q.machine(xs,limit,S.bits64(key),S.bits64(base),S.Modulo{m}) : S.Value}:
  +params = T.inputs(xs,limit,key,base,ptr,data,header)
  +p : Mem.Pointers = Mem.At{ptr,data,header}
  +x = S.bits64(key)
  E.proof(xs,limit,x,S.bits64(base),p,params,m,
    E.checked(xs,limit,x,S.bits64(base),p,params,m,W.walk(T.code(),params,m,xs),{==}))

def execute(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +key: Nat, +base: Nat, +ptr: Nat, +data: Nat, +header: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,limit,key,base,ptr,data,header),m,xs) ==
   G.eval(C.tree(),C.inputs(xs,limit,key,base),S.Modulo{m}) : S.Value}:
  +e = C.inputs(xs,limit,key,base)
  +p : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,Q.captured(xs,S.bits64(key),S.bits64(base),e,p),Q.machine(xs,limit,S.bits64(key),S.bits64(base),p),
    Q.source(xs,limit,S.bits64(key),S.bits64(base),e,p,{==},{==})) :
    {W.walk(T.code(),T.inputs(xs,limit,key,base,ptr,data,header),m,xs) == _ : S.Value}
  enter(xs,limit,key,base,ptr,data,header,m)

def T.execution(xs,limit,key,base,ptr,data,header,m):
  execute(xs,limit,key,base,ptr,data,header,m)
