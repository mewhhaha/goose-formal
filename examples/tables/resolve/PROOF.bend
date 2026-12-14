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

def compare_tag(b: Bool, +i: Nat, +x: S.Value, +y: S.Value, eq: {x == y : S.Value}) ->
  {S.choose(S.bit(b),x,S.word(i)) == Bool.pick(S.Value,b,y,S.word(i)) : S.Value}:
  match b:
    case True{}:
      eq
    case False{}:
      {==}

def compare(sign: Cmp, inside: Bool, +tag: Nat, +j: Nat, +i: Nat, +v: S.Value,
            f: @+x:S.Value -> S.Value, ih: {f(S.word(j)) == v : S.Value}) ->
  {S.choose(S.choose(S.bit(Cmp.is_ge(sign)),
      S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(tag)),S.word(7n)),S.bit(False{})),
    S.bind(S.within(inside,S.word(j)),f),S.word(i)) ==
   C.select(Cmp.is_lt(sign),inside,Nat.is_eq(tag,7n),i,v) : S.Value}:
  match sign inside:
    case LT{} _:
      {==}
    case EQ{} False{}:
      {==}
    case GT{} False{}:
      {==}
    case EQ{} True{}:
      compare_tag(Nat.is_eq(tag,7n),i,f(S.word(j)),v,ih)
    case GT{} True{}:
      compare_tag(Nat.is_eq(tag,7n),i,f(S.word(j)),v,ih)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat,
            ih: {P.state(n,xs,a,P.next(xs,i)) == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {P.state(1n+n,xs,a,i) == P.spec(1n+n,xs,i) : S.Value}:
  +root = S.put(5n,S.table(xs),S.blank())
  compare(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),S.cell(S.row_at(xs,i),0n),P.next(xs,i),i,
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

# A forward reference ends at a non-reference whose unused link is a self-loop.
def Safety.satisfiable():
  ([[7n,1n],[4n,1n]],0n,{==})
