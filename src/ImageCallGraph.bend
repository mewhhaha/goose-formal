import Base
import ./SizeDecision.bend as Junction
import ./Token.bend as Token
import ./ImageTypeDispatch.bend as U
import ./ImageTypeRule.bend as X
import ./ImageTypeSource.bend as Y
import ./ImageTypeTotal.bend as V
import ./ImageTypeFields.bend as T
import ./ImageTypeCache.bend as K
import ./SizeSafety.bend as Z
import ./SizeTotal.bend as Q
import ./SizeClass.bend as D
import ./SizeGraph.bend as M
import ./ImageGraph.bend as O
import ./Semantics.bend as S

# Project the graph check from the *returned* receiver. A direct
# result preserves the original rows. Classifying a container can
# update the cache in any number of rows before the image search.
def graph(+v: S.Value,i: Nat) -> S.Value:
  +r = S.second(v)
  S.ranked_image(O.shape(),O.arrays(),S.member(r,4n),S.member(r,5n),S.word(i))

def after(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,
          done: {X.classify(xs,ys,i,S.Exact{}) == r : D.Reply},pass: Q.Good(r),
          ok: {O.allowed(xs,ys,i) == True{} : Bool}) ->
  {graph(Y.grade(D.value(xs,r)),i) == S.bit(True{}) : S.Value}:
  match r:
    case D.Failed{}: match pass:
    case D.Sized{+c,+zs}:
      %V.graph(xs,ys,i,c,zs,done,ok) : {S.bit(O.allowed(xs,zs,i)) == S.bit(_) : S.Value}
      {==}

def choose(+b: Bool,+x: S.Value,+y: S.Value,+i: Nat,
           left: {graph(x,i) == S.bit(True{}) : S.Value},right: {graph(y,i) == S.bit(True{}) : S.Value}) ->
  {graph(S.choose(S.bit(b),x,y),i) == S.bit(True{}) : S.Value}:
  match b:
    case True{}: left
    case False{}: right

def remains(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            size: {M.allowed(xs,ys,i) == True{} : Bool},+ok: {O.allowed(xs,ys,i) == True{} : Bool}) ->
  {graph(U.goal(S.Exact{},xs,ys,i),i) == S.bit(True{}) : S.Value}:
  +k = U.key(ys,i)
  +a = Nat.is_eq(k,8n)
  +b = Nat.is_eq(k,9n)
  +r = X.classify(xs,ys,i,S.Exact{})
  +yes = Y.grade(D.value(xs,r))
  +no = K.pair(xs,ys,Some{False{}})
  %Equal.sym(S.Value,T.test(k),S.bit(Bool.or(a,b)),Junction.either(a,b)) :
    {graph(S.choose(_,yes,no),i) == S.bit(True{}) : S.Value}
  choose(Bool.or(a,b),yes,no,i,after(xs,ys,i,r,{==},
    Z.total(V.plan(xs,ys),xs)(ys,D.At{i},D.Class0{},size),ok),
    (%ok : {S.bit(O.allowed(xs,ys,i)) == S.bit(_) : S.Value} {==}))

def enabled(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+zs: List<&2,List<&2,Nat>>,
            size: {M.allowed(xs,ys,i) == True{} : Bool},ok: {O.allowed(xs,ys,i) == True{} : Bool},
            reached: {U.goal(S.Exact{},xs,ys,i) == K.pair(xs,zs,Some{True{}}) : S.Value}) ->
  {O.allowed(xs,zs,i) == True{} : Bool}:
  +b = O.allowed(xs,zs,i)
  Token.enabled(True{},b,Token.yes(S.bit(b),
    (%reached : {graph(_,i) == S.bit(True{}) : S.Value} remains(xs,ys,i,size,ok))))
