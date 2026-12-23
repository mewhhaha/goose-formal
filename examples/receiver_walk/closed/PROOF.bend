import Base
import ./Capture.bend as C
import ./Edges.bend as B
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MarkTail.bend as K
import ./MarkTailSource.bend as P
import ./Model.bend as Model
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +result = K.value(xs,K.result(xs,ys,i))
  +goose = G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})
  Equal.trans(S.Value,Model.run(xs,ys,i),result,goose,P.effect(xs,ys,i),Equal.sym(S.Value,goose,result,P.source(False{},xs,ys,i,S.Exact{})))

def L.effect(xs,ys,i):
  +xs = xs
  +ys = ys
  +i = i
  P.effect(xs,ys,i)

# The inner row's sign decides between its own answer and a longer tail.
def inner(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, first: Bool, a: Bool, second: Bool, tail: K.Reply) -> S.Value:
  K.value(xs,K.publish(K.round(True{},True{},K.Found{False{},ys},first,K.cached(True{},ys,0n),a,second,K.Found{True{},ys},tail,0n),1n))

def L.nested(x,sign,k,a,b):
  +x = x
  +k = k
  +a = a
  +b = b
  +xs : List<&2,List<&2,Nat>> = [[a,b],[k,0n]]
  +ys : List<&2,List<&2,Nat>> = [[x,0n],[1n,0n]]
  +next = K.cell(xs,x,1n)
  +done : S.Value = S.Good{S.Pair{S.Bit{True{}},K.owner(xs,[[x,2n],[1n,2n]])}}
  Equal.trans(S.Value,Model.run(xs,ys,1n),K.value(xs,K.result(xs,ys,1n)),done,P.effect(xs,ys,1n),
    %Equal.sym(Bool,Z.high(63n,x),True{},sign) :
      {inner(xs,ys,Cmp.is_lt(Z.order(_,False{},x,0n)),Nat.is_lt(x,2n),Cmp.is_lt(Z.compare(next,0n)),K.search(1n,xs,ys,next)) == done : S.Value}
    {==})

def Safety.total(xs,ys,i,ok):
  +xs = xs
  +ys = ys
  +i = i
  %Equal.sym(S.Value,Model.run(xs,ys,i),K.value(xs,K.result(xs,ys,i)),P.effect(xs,ys,i)) :
    (&answer:S.Atom -> {_ == S.Good{answer} : S.Value})
  K.defined(K.result(xs,ys,i),xs,K.safe(xs,ys,i,ok))

# One row with no tail in either table.
def alone(+x: Nat, sign: {Z.high(63n,x) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> (&ys:List<&2,List<&2,Nat>> -> (&i:Nat ->
    {G.eval(E.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}))):
  ([[3n,x]],([[x,0n]],(0n,
    %Equal.sym(Bool,Z.high(63n,x),True{},sign) :
      {K.entry(Bool.and(Bool.or(Cmp.is_lt(Z.order(_,False{},x,0n)),Nat.is_lt(x,0n)),True{}),
        Bool.and(Bool.or(Cmp.is_lt(Z.order(_,False{},x,0n)),Nat.is_lt(x,0n)),True{}),True{},True{}) == S.bit(True{}) : S.Value}
    {==})))

def Safety.satisfiable():
  alone(Z.weight(63n),B.min_sign(63n))
