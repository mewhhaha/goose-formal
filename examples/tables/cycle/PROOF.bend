import Base
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Model.bend as Model
import ./PathSource.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat) ->
  {Model.run(xs,a) == G.eval(T.tree(),T.inputs(xs,a),S.Exact{}) : S.Value}:
  P.translation(xs,a)

def combine(b: Bool, c: Bool, +i: Nat, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {S.choose(S.choose(S.bit(b),S.bit(c),S.bit(False{})),x,S.word(i)) ==
   Bool.pick(S.Value,Bool.and(b,c),y,S.word(i)) : S.Value}:
  match b c:
    case True{} True{}:
      eq
    case True{} False{}:
      {==}
    case False{} _:
      {==}

def first(sign: Cmp, cell: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_gt(sign)),S.binary(S.SignedGe{},S.Exact{},cell,S.word(0n)),S.bit(False{}))

def compare(sign: Cmp, +inside: Bool, +j: Nat, +i: Nat, +v: S.Value,
            f: @+x:S.Value -> S.Value, ih: {f(S.word(j)) == v : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},first(sign,S.within(inside,S.word(j))),
      S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(j)),S.word(i))),
    S.bind(S.within(inside,S.word(j)),f),S.word(i)) ==
   C.select(Cmp.is_le(sign),inside,Bool.and(Cmp.is_ge(Z.compare(j,0n)),Nat.is_ne(j,i)),i,v) : S.Value}:
  match sign inside:
    case LT{} _:
      {==}
    case EQ{} _:
      {==}
    case GT{} False{}:
      {==}
    case GT{} True{}:
      combine(Cmp.is_ge(Z.compare(j,0n)),Nat.is_ne(j,i),i,f(S.word(j)),v,ih)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat,
            ih: {P.state(n,xs,a,P.next(xs,i)) == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {P.state(1n+n,xs,a,i) == P.spec(1n+n,xs,i) : S.Value}:
  +root = S.put(9n,S.table(xs),S.blank())
  compare(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),P.next(xs,i),i,
    P.spec(n,xs,P.next(xs,i)),+v => Model.walk(n,root,S.word(a),v),ih)

def Laws.resolves(xs,i,ok):
  P.resolves(~advance,xs,i,ok)

def Laws.necessary(xs,i,ok):
  P.necessary(~advance,xs,i,ok)

def Laws.cutoff(n,xs,i):
  P.cutoff(~advance,n,xs,i)

def Safety.total(xs,a,ok):
  +xs = xs
  +a = a
  P.total(xs,a,Model.run(xs,a),Laws.resolves(xs,a,ok))

def Safety.satisfiable():
  ([[0n],[0n]],1n,{==})
