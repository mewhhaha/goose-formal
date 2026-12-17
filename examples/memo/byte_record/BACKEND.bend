import Base
import ./ByteEntry.bend as E
import ./ByteSource.bend as P
import ./ByteTests.bend as X
import ./Semantics.bend as S
import ./Target.bend as Target

def body(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool,
         +p: Nat,+d: Nat,+h: Nat,+e: Nat,+a: Nat,+m: Nat) ->
  {E.raw(xs,ys,i,f,p,d,h,e,a,m) == P.eval(xs,ys,i,f,False{},S.Modulo{m}) : S.Value}:
  +policy : S.Policy = S.Modulo{m}
  %Equal.sym(S.Value,P.eval(xs,ys,i,f,False{},policy),X.source(xs,ys,i,f,False{},policy),
     P.reduce(False{},policy,xs,ys,i,f)) :
    {E.raw(xs,ys,i,f,p,d,h,e,a,m) == _ : S.Value}
  E.result(xs,ys,i,f,p,d,h,e,a,m)

def Target.execution(xs,ys,id,f,p,d,h,e,a,m):
  body(xs,ys,S.bits64(id),f,p,d,h,e,a,m)
