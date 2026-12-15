import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Tables.bend as T
import ./Query.bend as Q

def same(+next: S.Value) -> {next == S.seq(next,next) : S.Value}:
  match next:
    case S.Good{a}:
      {==}
    case S.Fault{}:
      {==}

# The unoptimized body also tests the unsigned bound before storing.
# Both versions still need the same in-bounds index at the store.
def write(+checks: Nat, +order: Cmp, +next: S.Value) ->
  {Q.load(checks,order,next) ==
   S.seq(S.within(Cmp.is_lt(order),next),S.within(Cmp.is_lt(order),next)) : S.Value}:
  match checks order:
    case 0n LT{}:
      same(next)
    case 0n EQ{}:
      {==}
    case 0n GT{}:
      {==}
    case 1n+n LT{}:
      same(next)
    case 1n+n EQ{}:
      {==}
    case 1n+n GT{}:
      {==}

# The compiled br_if exits when the second comparison is false.
def branches(+positive: Bool, +below: Bool, +checks: Nat, +order: Cmp, +old: S.Value, +next: S.Value) ->
  {S.choose(S.bit(positive),
      S.choose(S.bit(Bool.not(below)),old,Q.load(checks,order,next)),old) ==
   S.choose(S.choose(S.bit(positive),S.bit(below),S.bit(False{})),
      S.seq(S.within(Cmp.is_lt(order),next),S.within(Cmp.is_lt(order),next)),old) : S.Value}:
  match positive below:
    case False{} _:
      {==}
    case True{} False{}:
      {==}
    case True{} True{}:
      write(checks,order,next)

def Target.execution(xs,i,ptr,m):
  +xs = xs
  +i = i
  +n = S.count(xs)
  branches(Cmp.is_gt(Z.compare(i,0n)),Cmp.is_lt(Z.compare(i,n)),T.checks(Target.code()),Nat.cmp(i,n),
    S.buffer(xs),S.buffer(S.replace_byte(xs,i,1n)))
