import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./ArrayPathSafety.bend as P
import ./LenTarget.bend as Spec
import ./LenTargetSource.bend as Source
import ./LenTargetCalls.bend as Calls

def translation(+text: List<&2,Nat>, +tokens: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
                +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.run(text,tokens,xs,ys,zs,fs,a,b,c,i) == G.eval(C.tree(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{}) : S.Value}:
  +tree = G.eval(C.tree(),C.inputs(text,tokens,xs,ys,zs,fs,a,b,c,i),S.Exact{})
  +out = Spec.result(text,tokens,xs,ys,zs,fs,b,c,i)
  Equal.trans(S.Value,M.run(text,tokens,xs,ys,zs,fs,a,b,c,i),out,tree,Source.agreement(text,tokens,xs,ys,zs,fs,a,b,c,i),
    Equal.sym(S.Value,tree,out,Source.source(text,tokens,xs,ys,zs,fs,a,b,c,i,S.Exact{})))

def L.target(text,tokens,xs,ys,zs,fs,a,b,c,i):
  Source.agreement(text,tokens,xs,ys,zs,fs,a,b,c,i)

def Safety.total(text,tokens,xs,ys,zs,fs,a,b,c,i,ok):
  +out = Spec.result(text,tokens,xs,ys,zs,fs,b,c,i)
  %Equal.sym(S.Value,M.run(text,tokens,xs,ys,zs,fs,a,b,c,i),out,Source.agreement(text,tokens,xs,ys,zs,fs,a,b,c,i)) : P.Total(_)
  Calls.defined(text,tokens,xs,ys,zs,fs,a,b,c,i,ok)

# A node that is neither a call nor a member.
def Safety.satisfiable():
  (Nil{},Nil{},[[0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n]],Nil{},Nil{},Nil{},0n,0n,False{},0n,{==})

def Safety.calls(text,tokens,xs,ys,zs,fs,a,b,c,i,ok):
  Calls.calls(text,tokens,xs,ys,zs,fs,a,b,c,i,ok)
