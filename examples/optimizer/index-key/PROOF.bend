import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./LAWS.bend as L
import ./Bounds.bend as A
import ./GuardedPath.bend as H
import ./ChildWalk.bend as U
import ./IndexKey.bend as K
import ./IndexKeyModel.bend as Model
import ./IndexKeyTranslation.bend as T
import ./IndexKeySafety.bend as P
import ./IndexKeyCalls.bend as N

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
                +a: Nat, +b: Nat, +c: Bool, +i: Nat) ->
  {M.run(xs,ys,zs,fs,a,b,c,i) == G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,M.run(xs,ys,zs,fs,a,b,c,i),K.result(xs,ys,zs,fs,b,c,i),G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),
    Model.agreement(xs,ys,zs,fs,a,b,c,i),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}),K.result(xs,ys,zs,fs,b,c,i),
      T.source(xs,ys,zs,fs,a,b,c,i,S.Exact{})))

def L.key(xs,ys,zs,fs,a,b,c,i):
  Model.agreement(xs,ys,zs,fs,a,b,c,i)

def split(+x: Bool, +y: Bool, +v: S.Value, ok: {S.choose(S.bit(x),S.bit(y),S.bit(False{})) == S.bit(True{}) : S.Value},
          go: A.Truth(x) -> A.Truth(y) -> H.Total(True{},v)) -> H.Total(True{},v):
  match x:
    case True{}: go(Unit{},D.truth(y,ok))
    case False{}: Empty.absurd(H.Total(True{},v),D.truth(False{},ok))

def Safety.total(xs,ys,zs,fs,a,b,c,i,ok):
  +xs = xs
  +ys = ys
  +zs = zs
  +b = b
  +c = c
  +i = i
  +fs = fs
  +a = a
  +n = S.visits(S.table(xs))
  +out = K.result(xs,ys,zs,fs,b,c,i)
  %Equal.sym(S.Value,M.run(xs,ys,zs,fs,a,b,c,i),out,Model.agreement(xs,ys,zs,fs,a,b,c,i)) : H.Total(True{},_)
  split(U.valid(n,xs,ys,i),S.targets(zs,1n,False{},S.rows(ys)),out,ok,
    nodes => types => P.total(xs,ys,zs,fs,b,c,i,nodes,types))

def example(w: (&i: Nat -> {S.bit(U.valid(1n,[],[],i)) == S.bit(True{}) : S.Value})) ->
  (&xs:List<&2,List<&2,Nat>> -> &ys:List<&2,List<&2,Nat>> -> &zs:List<&2,List<&2,Nat>> -> &fs:List<&2,List<&2,Nat>> ->
    &a:Nat -> &b:Nat -> &c:Bool -> &i:Nat ->
    {G.eval(R.entry(),C.inputs(xs,ys,zs,fs,a,b,c,i),S.Exact{}) == S.bit(True{}) : S.Value}):
  match w:
    case (i,ok): ([],[],[],[],0n,0n,False{},i,%Equal.sym(S.Value,S.bit(U.valid(1n,[],[],i)),S.bit(True{}),ok) :
      {S.choose(_,S.bit(True{}),S.bit(False{})) == S.bit(True{}) : S.Value} {==})

def Safety.satisfiable():
  example(U.empty())

# The first conjunct of the entry condition is the first call's own.
def first(+x: Bool, +y: Bool, ok: {S.choose(S.bit(x),S.bit(y),S.bit(False{})) == S.bit(True{}) : S.Value}) -> {S.bit(x) == S.bit(True{}) : S.Value}:
  match x:
    case True{}: {==}
    case False{}: ok

def Safety.calls(xs,ys,zs,fs,a,b,c,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  N.calls(xs,ys,zs,fs,a,b,c,i,first(U.valid(S.visits(S.table(xs)),xs,ys,i),S.targets(zs,1n,False{},S.rows(ys)),ok))
