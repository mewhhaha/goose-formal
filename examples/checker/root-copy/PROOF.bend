import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Model.bend as M
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootNumber.bend as N
import ./RootStore.bend as R
import ./RootTree.bend as Tree
import ./RootShare.bend as Share
import ./RootOuter.bend as Outer
import ./LAWS.bend as L

def translation(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat) ->
  {M.run(rows,xs,ys,p,q) == G.eval(C.tree(),C.inputs(rows,xs,ys,p,q),S.Exact{}) : S.Value}:
  Tree.translation(rows,xs,ys,p,q)

def result(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, allowed: L.Allowed(rows,xs,ys,p,q)) ->
  {M.run(rows,xs,ys,p,q) == Share.copied(rows,xs,ys,B.low(64n,p),N.index(63n,p),B.low(64n,q),N.index(63n,q)) : S.Value}:
  +a = B.low(64n,p)
  +b = B.low(64n,q)
  Equal.trans(S.Value,M.run(rows,xs,ys,p,q),Outer.around(False{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a)),
    Share.copied(rows,xs,ys,a,N.index(63n,p),b,N.index(63n,q)),Outer.opened(rows,xs,ys,p,q),
    Outer.accepted(False{},rows,xs,ys,a,N.index(63n,p),b,N.index(63n,q),on => N.first(63n,p,on),on => N.second(63n,p,on),on => N.first(63n,q,on),on => N.second(63n,q,on),
      %Outer.condition(rows,xs,ys,p,q) : {_ == S.bit(True{}) : S.Value} allowed))

def L.copied(rows,xs,ys,destination,source,allowed):
  result(rows,xs,ys,destination,source,allowed)

def successful(+run: S.Value, +answer: S.Value, same: {run == answer : S.Value}, good: Share.Answered(answer)) -> (&atom:S.Atom -> {run == S.Good{atom} : S.Value}):
  %Equal.sym(S.Value,run,answer,same) : (&atom:S.Atom -> {_ == S.Good{atom} : S.Value})
    good

def Safety.total(rows,xs,ys,destination,source,allowed):
  +rows = rows
  +xs = xs
  +ys = ys
  +p = destination
  +q = source
  successful(M.run(rows,xs,ys,p,q),Share.copied(rows,xs,ys,B.low(64n,p),N.index(63n,p),B.low(64n,q),N.index(63n,q)),result(rows,xs,ys,p,q,allowed),
    Share.answered(rows,xs,ys,B.low(64n,p),N.index(63n,p),B.low(64n,q),N.index(63n,q)))

# Keys 0 and 0 have no lists in empty tables.
def Safety.satisfiable():
  ([],[],[],0n,0n,{==})
