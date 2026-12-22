import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T

# The signed guard short-circuits the load. On the other path Wasm
# performs an unsigned bounds check before resolving the u64 address.
def branch(+take: Bool,+order: Cmp,+x: Nat,+k: Nat) ->
  {S.choose(S.bit(take),Q.load(1n,order,S.bit(L.marked(x,B.low(6n,k)))),S.bit(False{})) ==
   S.choose(S.bit(take),S.binary(S.Ne{},S.Exact{},
     S.binary(S.BitAnd{64n},S.Exact{},S.within(Cmp.is_lt(order),S.word(x)),
       S.word(B.low(64n,B.shift(B.low(6n,k),1n)))),S.word(0n)),S.bit(False{})) : S.Value}:
  match take order:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def T.execution(xs,cell,record,data,m):
  +xs = xs
  +cell = cell
  +i = S.signed_shift(cell,6n)
  +n = S.rows(xs)
  branch(Cmp.is_lt(Z.compare(i,n)),Nat.cmp(i,n),S.cell(S.row_at(xs,i),0n),B.masked(64n,cell,63n))
