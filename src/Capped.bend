import Base
import ./Countdown.bend as Count
import ./Falling.bend as Falling
import ./SignedMath.bend as M
import ./Recursion.bend as Rec
import ./Semantics.bend as S
import ./Signed.bend as Z

# A loop up to a number that is at most the length of its table. The index
# and the rounds that are left still add up to the length.
def Turn(inside: Cmp, exact: Bool, +at: Nat, +next: Nat, +rest: Nat, +size: Nat) -> Type:
  match inside exact:
    case LT{} True{}:
      Count.Left(rest,next,size) & {Nat.cmp(at,size) == LT{} : Cmp}
    case LT{} False{}:
      Empty
    case _ _:
      Unit

def longer(a: Nat, b: Nat, c: Nat, one: {Nat.cmp(a,b) == LT{} : Cmp}, two: Rec.Yes(Cmp.is_le(Nat.cmp(b,c)))) ->
  {Nat.cmp(a,c) == LT{} : Cmp}:
  match a b c:
    case 0n _ 1n+k: {==}
    case 0n 0n 0n: one
    case 0n 1n+j 0n: Empty.absurd({Nat.cmp(0n,0n) == LT{} : Cmp},Rec.never(two))
    case 1n+i 0n 0n: one
    case 1n+ +i 0n 1n+ +k: Empty.absurd({Nat.cmp(i,k) == LT{} : Cmp},Rec.never(%one : Rec.Yes(Cmp.is_gt(_)) {==}))
    case 1n+i 1n+j 0n: Empty.absurd({GT{} == LT{} : Cmp},Rec.never(two))
    case 1n+i 1n+j 1n+k: longer(i,j,k,one,two)

def inside(+exact: Bool, +at: Nat, +next: Nat, +rest: Nat, +size: Nat, +below: {Nat.cmp(at,size) == LT{} : Cmp},
           turn: Count.Turn(LT{},exact,next,rest,size)) -> Turn(LT{},exact,at,next,rest,size):
  match exact:
    case True{}: (turn,below)
    case False{}: turn

def decided(+order: Cmp, +exact: Bool, +at: Nat, +next: Nat, +rest: Nat, +size: Nat, +end: Nat,
            +same: {Nat.cmp(at,end) == order : Cmp}, +within: Rec.Yes(Cmp.is_le(Nat.cmp(end,size))),
            turn: Count.Turn(Nat.cmp(at,size),exact,next,rest,size)) -> Turn(order,exact,at,next,rest,size):
  match order:
    case LT{}:
      +below = longer(at,end,size,same,within)
      inside(exact,at,next,rest,size,below,
        %below : Count.Turn(_,exact,next,rest,size)
        turn)
    case EQ{}: Unit{}
    case GT{}: Unit{}

def next(+rest: Nat, +at: Nat, +size: Nat, +end: Nat, +small: {Z.high(63n,size) == False{} : Bool},
         +within: {True{} == Cmp.is_le(Nat.cmp(end,size)) : Bool}, +left: {Nat.add(at,rest) == size : Nat}) ->
  Turn(Z.compare(at,end),S.safe(S.Plus{},63n,at,1n),at,S.sum(64n,at,1n),rest,size):
  +le = Equal.sym(Bool,True{},Cmp.is_le(Nat.cmp(end,size)),within)
  +flat = Falling.plain(at,end,
    Falling.positive(63n,at,size,size,small,
      %left : Rec.Yes(Nat.is_le(at,_))
      M.weak(at,rest),
      Falling.same(size)),
    Falling.positive(63n,end,size,size,small,le,Falling.same(size)))
  %Equal.sym(Cmp,Z.compare(at,end),Nat.cmp(at,end),flat) :
    Turn(_,S.safe(S.Plus{},63n,at,1n),at,S.sum(64n,at,1n),rest,size)
  decided(Nat.cmp(at,end),S.safe(S.Plus{},63n,at,1n),at,S.sum(64n,at,1n),rest,size,end,{==},le,Count.next(rest,at,size,small,left))
