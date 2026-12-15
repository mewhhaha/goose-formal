import Base
import ./Bits.bend as B
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Tables.bend as T
import ./Target.bend as Target

def branch(+miss: Bool, +answer: S.Value) ->
  {S.choose(S.bit(Bool.not(miss)),answer,S.word(0n)) ==
   S.choose(S.bit(miss),S.word(0n),answer) : S.Value}:
  match miss:
    case True{}:
      {==}
    case False{}:
      {==}

def path(+checks: Nat, +order: Cmp, +tag: Nat, +id: Nat, +flags: Nat, +shift: Nat) ->
  {Q.load(1n,order,S.choose(S.bit(Bool.not(Nat.is_ne(tag,id))),
    Q.load(checks,order,S.word(B.masked(32n,B.high(shift,flags),3n))),S.word(0n))) ==
   S.choose(S.binary(S.Ne{},S.Exact{},S.within(Cmp.is_lt(order),S.word(tag)),S.word(id)),
    S.word(0n),S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,
      S.within(Cmp.is_lt(order),S.word(flags)),S.word(shift)),S.word(3n))) : S.Value}:
  match checks order:
    case 0n LT{}:
      branch(Nat.is_ne(tag,id),S.word(B.masked(32n,B.high(shift,flags),3n)))
    case 1n+n LT{}:
      branch(Nat.is_ne(tag,id),S.word(B.masked(32n,B.high(shift,flags),3n)))
    case _ EQ{}:
      {==}
    case _ GT{}:
      {==}

def Target.execution(xs,id,shift,record,data,header,m):
  +xs = xs
  +id = id
  +row = S.row_at(xs,id)
  path(Nat.sub(T.checks(Target.code()),1n),Nat.cmp(id,S.rows(xs)),S.cell(row,24n),B.low(32n,id),
       S.cell(row,25n),B.low(5n,shift))
