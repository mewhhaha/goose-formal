import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Lookup.bend as D
import ./Query.bend as Q
import ./PROOF.bend as P
import ./Target.bend as Target

def branch(pool: Bool, slices: Bool) -> S.Value:
  S.choose(S.bit(Nat.is_ne(B.place(17n,pool),0n)),
    S.choose(S.bit(Nat.is_eq(B.place(18n,slices),0n)),S.word(1n),S.word(2n)),S.word(0n))

def bits(+pool: Bool, +slices: Bool) ->
  {branch(pool,slices) == S.choose(S.bit(Nat.is_eq(B.place(17n,pool),0n)),S.word(0n),
    S.choose(S.bit(Nat.is_ne(B.place(18n,slices),0n)),S.word(2n),S.word(1n))) : S.Value}:
  match pool slices:
    case False{} _:
      {==}
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}

def body(+order: Cmp, +v: Nat, +p: S.Policy) ->
  {Q.load(1n,order,branch(B.test(17n,v),B.test(18n,v))) ==
   P.inspect(S.within(Cmp.is_lt(order),S.word(v)),p) : S.Value}:
  match order:
    case LT{}:
      bits(B.test(17n,v),B.test(18n,v))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def found(+negative: Bool, +order: Cmp, +v: Nat, +p: S.Policy) ->
  {S.choose(S.bit(Bool.not(negative)),Q.load(1n,order,branch(B.test(17n,v),B.test(18n,v))),S.word(0n)) ==
   S.choose(S.bit(negative),S.word(0n),P.inspect(S.within(Cmp.is_lt(order),S.word(v)),p)) : S.Value}:
  match negative:
    case True{}:
      {==}
    case False{}:
      body(order,v,p)

# Both emitted symbol loads must use the same index and node column.
def chain(+neg: Bool, +first: Cmp, +node: Nat, +nodes: List<&2,List<&2,Nat>>, +p: S.Policy) ->
  {S.choose(S.bit(neg),S.word(0n),
    Q.load(1n,first,S.choose(S.bit(Bool.not(Cmp.is_lt(Z.compare(node,0n)))),
      Q.load(1n,first,Q.load(1n,Nat.cmp(node,S.rows(nodes)),
        branch(B.test(17n,D.field(nodes,node,1n)),B.test(18n,D.field(nodes,node,1n))))),S.word(0n)))) ==
    P.source(neg,Cmp.is_lt(first),node,nodes,p) : S.Value}:
  match neg first:
    case True{} _:
      {==}
    case False{} EQ{}:
      {==}
    case False{} GT{}:
      {==}
    case False{} LT{}:
      found(Cmp.is_lt(Z.compare(node,0n)),Nat.cmp(node,S.rows(nodes)),D.field(nodes,node,1n),p)

def Target.execution(nodes,symbols,id,p,ns,nh,ss,sh,m):
  +id = id
  +symbols = symbols
  chain(Cmp.is_lt(Z.compare(id,0n)),Nat.cmp(id,S.rows(symbols)),D.field(symbols,id,2n),nodes,S.Modulo{m})
