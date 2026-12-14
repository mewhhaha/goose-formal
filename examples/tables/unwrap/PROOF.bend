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

def second(test: S.Gate, inside: Bool, row: List<&2,Nat>) -> S.Value:
  match test:
    case S.TagIs{k,False{},tag}:
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(S.cell(row,k))),S.word(tag))
    case S.BitSet{k,b}:
      flags = S.within(inside,S.word(S.cell(row,k)))
      S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},flags,S.power(b)),S.word(0n))
    case _:
      S.Fault{}

def first(sign: Cmp, inside: Bool, tag: Nat) -> S.Value:
  wide = S.widen32(S.within(inside,S.word(tag)))
  S.choose(S.bit(Cmp.is_ge(sign)),S.binary(S.Eq{},S.Exact{},wide,S.word(18n)),S.bit(False{}))

def compare(sign: Cmp, inside: Bool, +row: List<&2,Nat>, +i: Nat, +v: S.Value,
            f: @+x:S.Value -> S.Value, ih: {f(S.word(S.link(True{},S.cell(row,7n)))) == v : S.Value}) ->
  {S.choose(S.binary(S.And{},S.Exact{},first(sign,inside,S.cell(row,2n)),second(Laws.test(),inside,row)),
    S.bind(S.widen32(S.within(inside,S.word(S.cell(row,7n)))),f),S.word(i)) ==
   C.select(Cmp.is_lt(sign),inside,S.follows(Laws.gate(),i,row),i,v) : S.Value}:
  match sign inside:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} False{}:
      {==}
    case EQ{} True{}:
      combine(Nat.is_eq(S.link(True{},S.cell(row,2n)),18n),S.follows(Laws.test(),i,row),i,
        f(S.word(S.link(True{},S.cell(row,7n)))),v,ih)
    case GT{} True{}:
      combine(Nat.is_eq(S.link(True{},S.cell(row,2n)),18n),S.follows(Laws.test(),i,row),i,
        f(S.word(S.link(True{},S.cell(row,7n)))),v,ih)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat,
            ih: {P.state(n,xs,a,P.next(xs,i)) == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {P.state(1n+n,xs,a,i) == P.spec(1n+n,xs,i) : S.Value}:
  +root = S.put(4n,S.table(xs),S.blank())
  compare(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),i,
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

# The first row is an ordinary node, even though its link is zero.
def Safety.satisfiable():
  ([[0n,0n,3n]],0n,{==})
