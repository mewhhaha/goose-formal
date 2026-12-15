import Base
import ./Memo.bend as M
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target

def branch(+hit: Bool, +n: Nat) ->
  {S.choose(S.bit(hit),S.word(n),S.word(0n)) ==
   S.choose(S.bit(Bool.not(hit)),S.word(0n),S.word(n)) : S.Value}:
  match hit:
    case True{}:
      {==}
    case False{}:
      {==}

def path(+order: Cmp, +memo: Nat, +tag: Nat, +count: Nat) ->
  {Q.load(1n,order,S.choose(S.bit(Nat.is_eq(S.signed_shift(memo,16n),tag)),
    S.word(M.extract(memo,count)),S.word(0n))) ==
   M.read(S.within(Cmp.is_lt(order),S.word(memo)),S.word(tag),S.word(count)) : S.Value}:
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
