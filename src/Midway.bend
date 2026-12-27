import Base
import ./Capped.bend as Capped
import ./Countdown.bend as Count
import ./Falling.bend as Falling
import ./Positive.bend as P
import ./Recursion.bend as Rec
import ./Semantics.bend as S
import ./Signed.bend as Z

# A loop that starts inside a table and goes up to a number that is at most
# its length. It has more rounds than it needs, so the index and the rounds
# that are left add up to at least the length.
def ahead(rest: Nat, +at: Nat, +end: Nat, +size: Nat) -> Bool:
  Bool.and(Nat.is_le(size,Nat.add(at,rest)),
    Bool.and(Bool.not(Z.high(63n,at)),Cmp.is_le(Z.compare(end,size))))

def Ahead(rounds: Nat, +at: Nat, +end: Nat, +size: Nat) -> Data:
  match rounds:
    case 0n:
      Empty
    case 1n+rest:
      Rec.Yes(ahead(rest,at,end,size))

# Before the end, the next index is exact and this one names an element.
def Turn(inside: Cmp, exact: Bool, +at: Nat, +next: Nat, +rest: Nat, +end: Nat, +size: Nat) -> Type:
  match inside exact:
    case LT{} True{}:
      Ahead(rest,next,end,size) & {Nat.cmp(at,size) == LT{} : Cmp}
    case LT{} False{}:
      Empty
    case _ _:
      Unit

def reach(at: Nat, +size: Nat) -> Z.Below(size,1n+Nat.add(at,size)):
  match at:
    case 0n: Count.reflexive(size)
    case 1n+ +i: Count.lower(size,1n+Nat.add(i,size),reach(i,size))

def clear(+b: Bool, no: {b == False{} : Bool}) -> Rec.Yes(Bool.not(b)):
  %Equal.sym(Bool,b,False{},no) : Rec.Yes(Bool.not(_))
  {==}

def start(+size: Nat, +at: Nat, +end: Nat, high: {Z.high(63n,at) == False{} : Bool},
          fits: {Cmp.is_le(Z.compare(end,size)) == True{} : Bool}) -> Ahead(1n+size,at,end,size):
  Falling.join(Nat.is_le(size,Nat.add(at,size)),Bool.and(Bool.not(Z.high(63n,at)),Cmp.is_le(Z.compare(end,size))),
    Falling.least(size,Nat.add(at,size),reach(at,size)),
    Falling.join(Bool.not(Z.high(63n,at)),Cmp.is_le(Z.compare(end,size)),clear(Z.high(63n,at),high),fits))

# The end can be negative, but then no index is below it.
def by_sign(+h: Bool, +at: Nat, +end: Nat, +size: Nat, +same: {Z.high(63n,end) == h : Bool},
            +low: {Z.high(63n,at) == False{} : Bool}, +small: {Z.high(63n,size) == False{} : Bool},
            +below: {Z.compare(at,end) == LT{} : Cmp}, +fits: Rec.Yes(Cmp.is_le(Z.compare(end,size)))) ->
  {Nat.cmp(at,size) == LT{} : Cmp}:
  match h:
    case False{}:
      Capped.longer(at,end,size,
        %Falling.plain(at,end,low,same) : {_ == LT{} : Cmp}
        below,
        %Falling.plain(end,size,same,small) : Rec.Yes(Cmp.is_le(_))
        fits)
    case True{}:
      wrong : {GT{} == LT{} : Cmp} =
        %low : {Z.order(_,True{},at,end) == LT{} : Cmp}
        %same : {Z.order(Z.high(63n,at),_,at,end) == LT{} : Cmp}
        below
      Empty.absurd({Nat.cmp(at,size) == LT{} : Cmp},Rec.never(%wrong : Rec.Yes(Cmp.is_gt(_)) {==}))

def after(at: Nat, size: Nat, below: {Nat.cmp(at,size) == LT{} : Cmp}) -> Rec.Yes(Nat.is_le(Nat.add(at,1n),size)):
  match at size:
    case 0n 0n: Empty.absurd(Rec.Yes(Nat.is_le(1n,0n)),Rec.never(%below : Rec.Yes(Cmp.is_eq(_)) {==}))
    case 0n 1n+k: Count.zero_low(k)
    case 1n+ +i 0n: Empty.absurd(Rec.Yes(Nat.is_le(1n+Nat.add(i,1n),0n)),Rec.never(%below : Rec.Yes(Cmp.is_gt(_)) {==}))
    case 1n+i 1n+k: after(i,k,below)

def beyond(at: Nat, size: Nat, below: {Nat.cmp(at,size) == LT{} : Cmp}, most: Rec.Yes(Nat.is_le(size,Nat.add(at,0n)))) -> Empty:
  match at size:
    case 0n 0n: Rec.never(%below : Rec.Yes(Cmp.is_eq(_)) {==})
    case 0n 1n+k: Rec.never(most)
    case 1n+i 0n: Rec.never(%below : Rec.Yes(Cmp.is_gt(_)) {==})
    case 1n+i 1n+k: beyond(i,k,below,most)

def onward(rest: Nat, +at: Nat, +end: Nat, +size: Nat, most: Rec.Yes(Nat.is_le(size,Nat.add(at,rest))),
           below: {Nat.cmp(at,size) == LT{} : Cmp}, high: {Z.high(63n,Nat.add(at,1n)) == False{} : Bool},
           fits: Rec.Yes(Cmp.is_le(Z.compare(end,size)))) -> Ahead(rest,Nat.add(at,1n),end,size):
  match rest:
    case 0n: beyond(at,size,below,most)
    case 1n+ +r:
      +next = Nat.add(at,1n)
      Falling.join(Nat.is_le(size,Nat.add(next,r)),Bool.and(Bool.not(Z.high(63n,next)),Cmp.is_le(Z.compare(end,size))),
        %Equal.sym(Nat,Nat.add(Nat.add(at,1n),r),Nat.add(at,1n+r),Count.shift(at,r)) : Rec.Yes(Nat.is_le(size,_))
        most,
        Falling.join(Bool.not(Z.high(63n,next)),Cmp.is_le(Z.compare(end,size)),clear(Z.high(63n,next),high),fits))

def inside(+rest: Nat, +at: Nat, +end: Nat, +size: Nat, +below: {Nat.cmp(at,size) == LT{} : Cmp},
           +high: {Z.high(63n,Nat.add(at,1n)) == False{} : Bool}, most: Rec.Yes(Nat.is_le(size,Nat.add(at,rest))),
           fits: Rec.Yes(Cmp.is_le(Z.compare(end,size)))) ->
  Turn(LT{},S.safe(S.Plus{},63n,at,1n),at,S.sum(64n,at,1n),rest,end,size):
  %Equal.sym(Bool,S.safe(S.Plus{},63n,at,1n),True{},P.safe(63n,at,1n,Count.bounded(Nat.add(at,1n),high))) :
    Turn(LT{},_,at,S.sum(64n,at,1n),rest,end,size)
  %Equal.sym(Nat,S.sum(64n,at,1n),Nat.add(at,1n),
      P.residue(64n,at,1n,P.extend(63n,Nat.add(at,1n),Count.bounded(Nat.add(at,1n),high)))) :
    Turn(LT{},True{},at,_,rest,end,size)
  (onward(rest,at,end,size,most,below,high,fits),below)

def decided(+order: Cmp, +rest: Nat, +at: Nat, +end: Nat, +size: Nat, +same: {Z.compare(at,end) == order : Cmp},
            +small: {Z.high(63n,size) == False{} : Bool}, +most: Rec.Yes(Nat.is_le(size,Nat.add(at,rest))),
            +low: {Z.high(63n,at) == False{} : Bool}, +fits: Rec.Yes(Cmp.is_le(Z.compare(end,size)))) ->
  Turn(order,S.safe(S.Plus{},63n,at,1n),at,S.sum(64n,at,1n),rest,end,size):
  match order:
    case LT{}:
      +below = by_sign(Z.high(63n,end),at,end,size,{==},low,small,same,fits)
      inside(rest,at,end,size,below,
        Falling.positive(63n,Nat.add(at,1n),size,size,small,after(at,size,below),Falling.same(size)),most,fits)
    case EQ{}: Unit{}
    case GT{}: Unit{}

def next(+rest: Nat, +at: Nat, +end: Nat, +size: Nat, +small: {Z.high(63n,size) == False{} : Bool},
         +ok: Ahead(1n+rest,at,end,size)) ->
  Turn(Z.compare(at,end),S.safe(S.Plus{},63n,at,1n),at,S.sum(64n,at,1n),rest,end,size):
  +later = Falling.second(Nat.is_le(size,Nat.add(at,rest)),Bool.and(Bool.not(Z.high(63n,at)),Cmp.is_le(Z.compare(end,size))),ok)
  decided(Z.compare(at,end),rest,at,end,size,{==},small,
    Falling.first(Nat.is_le(size,Nat.add(at,rest)),Bool.and(Bool.not(Z.high(63n,at)),Cmp.is_le(Z.compare(end,size))),ok),
    Falling.flat(Z.high(63n,at),Falling.first(Bool.not(Z.high(63n,at)),Cmp.is_le(Z.compare(end,size)),later)),
    Falling.second(Bool.not(Z.high(63n,at)),Cmp.is_le(Z.compare(end,size)),later))

# A scan can start after a prefix and still have the whole table as its upper bound.
def same(+size: Nat, +h: {Z.high(63n,size) == False{} : Bool}) ->
  {Cmp.is_le(Z.compare(size,size)) == True{} : Bool}:
  %Equal.sym(Cmp,Z.compare(size,size),Nat.cmp(size,size),Falling.plain(size,size,h,h)) :
    {Cmp.is_le(_) == True{} : Bool}
  Falling.same(size)
