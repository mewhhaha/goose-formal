import Base
import ./Semantics.bend as S
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Req
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./RootNumber.bend as N
import ./RootStore.bend as R
import ./RootTree.bend as Tree
import ./RootShare.bend as Share
import ./RootOuter.bend as Outer

# With the inputs spelled the way the proofs read them.
def renamed(+e: G.Expr, +one: G.Env, +two: G.Env, +goal: S.Value, same: {one == two : G.Env}, rest: {G.eval(e,two,S.Exact{}) == goal : S.Value}) -> {G.eval(e,one,S.Exact{}) == goal : S.Value}:
  %Equal.sym(G.Env,one,two,same) : {G.eval(e,_,S.Exact{}) == goal : S.Value}
    rest

def either(+checked: Bool, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, ok: {Outer.entry(rows,xs,ys,B.low(64n,p),B.low(64n,q)) == S.bit(True{}) : S.Value}) ->
  {Outer.around(checked,rows,xs,ys,B.low(64n,p),S.word(B.low(64n,q)),R.reads(xs,ys,B.low(64n,q)),R.reads(xs,ys,B.low(64n,p))) ==
   Share.copied(rows,xs,ys,B.low(64n,p),N.index(63n,p),B.low(64n,q),N.index(63n,q)) : S.Value}:
  Outer.accepted(checked,rows,xs,ys,B.low(64n,p),N.index(63n,p),B.low(64n,q),N.index(63n,q),on => N.first(63n,p,on),on => N.second(63n,p,on),on => N.first(63n,q,on),on => N.second(63n,q,on),ok)

def back(+x: S.Value, +y: S.Value, +z: S.Value, one: {x == y : S.Value}, two: {z == y : S.Value}) -> {x == z : S.Value}:
  Equal.trans(S.Value,x,y,z,one,Equal.sym(S.Value,z,y,two))

def met(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, allowed: {G.eval(Req.entry(),C.inputs(rows,xs,ys,p,q),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {Outer.entry(rows,xs,ys,B.low(64n,p),B.low(64n,q)) == S.bit(True{}) : S.Value}:
  %Outer.condition(rows,xs,ys,p,q) : {_ == S.bit(True{}) : S.Value}
    allowed

# Both evaluations have the outcome that the law states.
def Safety.calls(rows,xs,ys,destination,source,allowed):
  +rows = rows
  +xs = xs
  +ys = ys
  +p = destination
  +q = source
  +a = B.low(64n,p)
  +b = B.low(64n,q)
  +ok : {Outer.entry(rows,xs,ys,a,b) == S.bit(True{}) : S.Value} = met(rows,xs,ys,p,q,allowed)
  +env = Tree.plain(Tree.receiver(rows,xs,ys),S.word(a),S.word(b))
  +goal = Share.copied(rows,xs,ys,a,N.index(63n,p),b,N.index(63n,q))
  +plain = Outer.around(False{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a))
  +guarded = Outer.around(True{},rows,xs,ys,a,S.word(b),R.reads(xs,ys,b),R.reads(xs,ys,a))
  +e = K.enforce(C.tree(),Req.rules())
  back(G.eval(e,C.inputs(rows,xs,ys,p,q),S.Exact{}),goal,G.eval(C.tree(),C.inputs(rows,xs,ys,p,q),S.Exact{}),
    renamed(e,C.inputs(rows,xs,ys,p,q),env,goal,Tree.arranged(rows,xs,ys,p,q),
      Equal.trans(S.Value,G.eval(e,env,S.Exact{}),guarded,goal,Outer.entered(rows,xs,ys,a,b,ok),either(True{},rows,xs,ys,p,q,ok))),
    Equal.trans(S.Value,G.eval(C.tree(),C.inputs(rows,xs,ys,p,q),S.Exact{}),plain,goal,
      back(G.eval(C.tree(),C.inputs(rows,xs,ys,p,q),S.Exact{}),Model.run(rows,xs,ys,p,q),plain,
        Equal.sym(S.Value,Model.run(rows,xs,ys,p,q),G.eval(C.tree(),C.inputs(rows,xs,ys,p,q),S.Exact{}),Tree.translation(rows,xs,ys,p,q)),
        Equal.sym(S.Value,Model.run(rows,xs,ys,p,q),plain,Outer.opened(rows,xs,ys,p,q))),either(False{},rows,xs,ys,p,q,ok)))
