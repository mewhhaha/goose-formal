import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./ArrayPath.bend as A
import ./ArrayPathModel.bend as Model
import ./ArrayPathTranslation.bend as T
import ./ArrayPathSafety.bend as P
import ./ArrayPathEntry.bend as Entry
import ./ArrayPathCalls.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
                +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.run(xs,ys,zs,fs,a,b,c,i) == G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,M.run(xs,ys,zs,fs,a,b,c,i),A.result(xs,ys,zs,fs,b,c,i),G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),
    Model.agreement(xs,ys,zs,fs,a,b,c,i),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),A.result(xs,ys,zs,fs,b,c,i),
      T.source(xs,ys,zs,fs,a,b,c,i,S.Exact{})))

def L.path(xs,ys,zs,fs,a,b,c,i):
  Model.agreement(xs,ys,zs,fs,a,b,c,i)

def Safety.total(xs,ys,zs,fs,a,b,c,i,ok):
  +out = A.result(xs,ys,zs,fs,b,c,i)
  %Equal.sym(S.Value,M.run(xs,ys,zs,fs,a,b,c,i),out,Model.agreement(xs,ys,zs,fs,a,b,c,i)) : P.Total(_)
  Entry.total(xs,ys,zs,fs,a,b,c,i,ok)

def example(w: (&i: Nat -> P.Holds(G.eval(R.entry(),C.inputs(Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i),S.Exact{})))) ->
  (&xs:List<&2,List<&2,Nat>> -> &ys:List<&2,List<&2,Nat>> -> &zs:List<&2,List<&2,Nat>> -> &fs:List<&2,List<&2,Nat>> ->
    &a:Nat -> &b:Nat -> &c:Bool -> &i:Nat ->
    {G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) == S.bit(True{}) : S.Value}):
  match w:
    case (i,ok): (Nil{},Nil{},Nil{},Nil{},0n,0n,False{},i,ok)

def Safety.satisfiable():
  example(Entry.satisfiable())

def Safety.calls(xs,ys,zs,fs,a,b,c,i,ok):
  N.calls(xs,ys,zs,fs,a,b,c,i)
