import Base
import ./Bits.bend as B
import ./Memo.bend as M
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target

def result(+empty: Bool, +n: Nat) ->
  {S.choose(S.bit(Bool.not(empty)),S.word(n),S.boundary(True{},0n)) ==
   S.choose(S.bit(empty),S.boundary(True{},0n),S.word(n)) : S.Value}:
  match empty:
    case True{}:
      {==}
    case False{}:
      {==}

def compiled(+n: Nat) -> S.Value:
  S.choose(S.bit(Nat.is_ne(B.masked(64n,n,1n),0n)),S.word(S.signed_shift(n,1n)),S.boundary(True{},0n))

def branch(+hit: Bool, +n: Nat) ->
  {S.choose(S.bit(hit),compiled(n),S.boundary(True{},0n)) ==
   M.decode(S.choose(S.bit(Bool.not(hit)),S.word(0n),S.word(n))) : S.Value}:
  match hit:
    case True{}:
      result(Nat.is_eq(B.masked(64n,n,1n),0n),S.signed_shift(n,1n))
    case False{}:
      {==}

def path(+order: Cmp, +memo: Nat, +tag: Nat, +count: Nat) ->
  {Q.load(1n,order,S.choose(S.bit(Nat.is_eq(S.signed_shift(memo,16n),tag)),
    compiled(M.extract(memo,count)),S.boundary(True{},0n))) ==
   M.decode(M.read(S.within(Cmp.is_lt(order),S.word(memo)),S.word(tag),S.word(count))) : S.Value}:
  match order:
    case LT{}:
      branch(Nat.is_eq(S.signed_shift(memo,16n),tag),M.extract(memo,count))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def Target.execution(xs,id,predicate,record,data,header,m):
  +xs = xs
  +i = S.bits64(id)
  +p = S.bits64(predicate)
  path(Nat.cmp(i,S.rows(xs)),S.cell(S.row_at(xs,i),23n),S.sum(64n,i,1n),S.sum(64n,p,p))
