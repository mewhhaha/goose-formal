import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./HeapSpec.bend as L
import ./NestModel.bend as V
import ./HeapAnswer.bend as N
import ./NestTotal.bend as T
import ./HeapTotal.bend as W
import ./Cursor32.bend as D
import ./Bits.bend as B
import ./Decimal.bend as X
import ./Edges.bend as E

def Laws.mentions(xs,i,x,d):
  N.exact(xs,i,x,d)

def translation(+xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat) ->
  {M.run(xs,i,x,d) == S.predicate(G.eval(C.tree(),C.inputs(xs,i,x,d),S.Exact{})) : Maybe<&2,Bool>}:
  +out = L.result(S.Exact{},xs,i,x,d)
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,i,x,d),S.Exact{}),V.value(out),N.source(xs,i,x,d,S.Exact{})) :
    {M.run(xs,i,x,d) == S.predicate(_) : Maybe<&2,Bool>}
  %Equal.sym(Maybe<&2,Bool>,S.predicate(V.value(out)),out,N.answered(out)) : {M.run(xs,i,x,d) == _ : Maybe<&2,Bool>}
  N.exact(xs,i,x,d)

def joined(+a: Bool, +b: Bool, +c: Bool, +f: Bool) ->
  {S.choose(S.bit(a),S.binary(S.And{},S.Exact{},S.choose(S.bit(b),S.bit(True{}),S.bit(c)),S.bit(f)),S.bit(False{})) ==
   S.bit(Bool.and(a,Bool.and(Bool.or(b,c),f))) : S.Value}:
  match a b c:
    case False{} _ _: {==}
    case True{} True{} _: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}

def admitted(+xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat) ->
  {G.eval(Requires.entry(),C.inputs(xs,i,x,d),S.Exact{}) == S.bit(W.entry(xs,S.bits64(i),S.bits64(d))) : S.Value}:
  joined(Bool.not(Cmp.is_lt(Z.compare(S.bits64(d),0n))),Cmp.is_lt(Z.compare(S.bits64(i),0n)),Nat.is_lt(S.bits64(i),S.rows(xs)),T.family(xs))

def Safety.total(xs,i,x,d,allowed):
  +xs = xs
  +i = i
  +x = x
  +d = d
  %Equal.sym(Maybe<&2,Bool>,M.run(xs,i,x,d),L.result(S.Exact{},xs,i,x,d),N.exact(xs,i,x,d)) : T.Answers(_)
  W.total(xs,S.bits64(i),S.bits64(x),S.bits64(d),T.truth(W.entry(xs,S.bits64(i),S.bits64(d)),
    %admitted(xs,i,x,d) : {_ == S.bit(True{}) : S.Value} allowed))

# The smallest i64 is a negative node.
def least(+k: Nat) -> {Z.high(k,B.low(1n+k,Z.weight(k))) == True{} : Bool}:
  %Equal.sym(Nat,B.low(1n+k,Z.weight(k)),Z.weight(k),X.low(1n+k,Z.weight(k),E.min_fit(k))) : {Z.high(k,_) == True{} : Bool}
  E.min_sign(k)

def negative(+x: Nat, sign: {Z.high(63n,S.bits64(x)) == True{} : Bool}) ->
  {G.eval(Requires.entry(),C.inputs([],x,0n,0n),S.Exact{}) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,Z.high(63n,S.bits64(x)),True{},sign) :
    {S.binary(S.And{},S.Exact{},S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},S.bits64(x),0n))),S.bit(True{}),
      S.bit(Nat.is_lt(S.bits64(x),0n))),S.bit(True{})) == S.bit(True{}) : S.Value}
  {==}

# Keep the width abstract. The value has too many digits to expand.
def witness(+k: Nat, same: {k == 63n : Nat}) ->
  (&p0:List<&2, List<&2, Nat>> -> (&p1:Nat -> (&p2:Nat -> (&p3:Nat ->
    {G.eval(Requires.entry(),C.inputs(p0,p1,p2,p3),S.Exact{}) == S.bit(True{}) : S.Value})))):
  ([],(Z.weight(k),(0n,(0n,negative(Z.weight(k),
    %same : {Z.high(_,B.low(1n+_,Z.weight(k))) == True{} : Bool} least(k))))))

def Safety.satisfiable():
  witness(63n,{==})
