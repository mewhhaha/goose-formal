import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Requires.bend as Req
import ./Safety.bend as Safety
import ./RootKeys.bend as Keys
import ./RootStore.bend as R
import ./RootRules.bend as Rules

def checked(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {G.eval(K.enforce(C.tree(),Req.rules()),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) ==
   Rules.shape(rows,xs,ys,B.low(64n,value),B.low(64n,root),B.low(64n,kind),Rules.guarded(Rules.head_rule(B.low(64n,value)),R.reads(xs,ys,B.low(64n,value))),
     Rules.appended(rows,xs,ys,B.low(64n,value),Rules.row(Rules.guarded(Rules.head_rule(B.low(64n,value)),R.reads(xs,ys,B.low(64n,value))),B.low(64n,value),B.low(64n,root),B.low(64n,kind)))) : S.Value}:
  {==}

def plain(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {Rules.shape(rows,xs,ys,B.low(64n,value),B.low(64n,root),B.low(64n,kind),R.reads(xs,ys,B.low(64n,value)),
     R.appended(rows,xs,ys,B.low(64n,value),Rules.row(R.reads(xs,ys,B.low(64n,value)),B.low(64n,value),B.low(64n,root),B.low(64n,kind)))) ==
   G.eval(C.tree(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) : S.Value}:
  {==}

def condition(+rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +value: Nat, +root: Nat, +kind: Nat) ->
  {G.eval(Req.entry(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}) ==
   R.entry(rows,xs,ys,B.low(64n,value),B.low(64n,root),B.low(64n,kind)) : S.Value}:
  {==}

def through(+run: S.Value, +one: S.Value, +two: S.Value, +answer: S.Value, a: {run == one : S.Value}, b: {one == two : S.Value}, c: {two == answer : S.Value}) ->
  {run == answer : S.Value}:
  Equal.trans(S.Value,run,one,answer,a,Equal.trans(S.Value,one,two,answer,b,c))

def Safety.calls(rows,xs,ys,value,root,kind,allowed):
  +rows = rows
  +xs = xs
  +ys = ys
  +value = value
  +root = root
  +kind = kind
  +a = B.low(64n,value)
  +b = B.low(64n,root)
  +c = B.low(64n,kind)
  +head = R.reads(xs,ys,a)
  through(G.eval(K.enforce(C.tree(),Req.rules()),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}),
    Rules.shape(rows,xs,ys,a,b,c,Rules.guarded(Rules.head_rule(a),head),Rules.appended(rows,xs,ys,a,Rules.row(Rules.guarded(Rules.head_rule(a),head),a,b,c))),
    Rules.shape(rows,xs,ys,a,b,c,head,R.appended(rows,xs,ys,a,Rules.row(head,a,b,c))),
    G.eval(C.tree(),C.inputs(rows,xs,ys,value,root,kind),S.Exact{}),
    checked(rows,xs,ys,value,root,kind),
    Rules.agreed(rows,xs,ys,a,b,c,
      R.conjuncts(Keys.fit(a),Keys.fit(b),Keys.fit(c),Keys.fit(S.rows(rows)),S.descending(rows,0n,3n,True{}),
        S.choose(S.bit(Cmp.is_ge(Z.compare(a,0n))),R.side(xs,S.rows(rows),S.word(a)),R.side(ys,S.rows(rows),Keys.decoded(a))),
        %condition(rows,xs,ys,value,root,kind) : {_ == S.bit(True{}) : S.Value} allowed)),
    plain(rows,xs,ys,value,root,kind))
