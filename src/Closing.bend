import Base
import ./Bits.bend as B
import ./Countdown.bend as Count
import ./Falling.bend as F
import ./Positive.bend as P
import ./Recursion.bend as Rec
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedMath.bend as M
import ./Threshold.bend as T

# A loop that removes rows by copying the last one over them. In each round
# either the index goes up or the end goes down, so the gap between them
# closes. The end is below the index plus the rounds that are left.
def closing(+n: Nat, +i: Nat, +e: Nat, +size: Nat) -> Bool:
  Bool.and(Nat.is_le(i,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,n))))

def Closing(+n: Nat, +i: Nat, +e: Nat, +size: Nat) -> Data:
  Rec.Yes(closing(n,i,e,size))

# The same facts behind the test that the index is below the end.
def inside(+r: Nat, +i: Nat, +e: Nat, +size: Nat) -> Bool:
  Bool.and(Nat.is_lt(i,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,1n+r))))

def Inside(+r: Nat, +i: Nat, +e: Nat, +size: Nat) -> Data:
  Rec.Yes(inside(r,i,e,size))

def Turn(test: Cmp, +r: Nat, +i: Nat, +e: Nat, +size: Nat) -> Data:
  match test:
    case LT{}: Inside(r,i,e,size)
    case _: Unit

def zero(e: Nat) -> Rec.Yes(Nat.is_le(0n,e)):
  match e:
    case 0n: {==}
    case 1n+i: {==}

def upto(+size: Nat, +e: Nat, rows: {Z.high(63n,size) == False{} : Bool}, clear: {Z.high(63n,e) == False{} : Bool},
         limit: {Cmp.is_le(Z.compare(e,size)) == True{} : Bool}) -> Rec.Yes(Nat.is_le(e,size)):
  %F.plain(e,size,clear,rows) : Rec.Yes(Cmp.is_le(_))
  limit

def start(+size: Nat, +e: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +clear: {Z.high(63n,e) == False{} : Bool},
          +limit: {Cmp.is_le(Z.compare(e,size)) == True{} : Bool}) -> Closing(1n+size,0n,e,size):
  +low = upto(size,e,rows,clear,limit)
  F.join(Nat.is_le(0n,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,1n+size)),zero(e),
    F.join(Nat.is_le(e,size),Nat.is_lt(e,1n+size),low,
      %Equal.sym(Bool,Nat.is_lt(e,1n+size),Nat.is_le(e,size),Z.closed(e,size)) : Rec.Yes(_) low))

# Without a round left there is no gap, and then the index is not up to the end.
def apart(i: Nat, e: Nat, a: Rec.Yes(Nat.is_le(i,e)), b: Rec.Yes(Nat.is_lt(e,Nat.add(i,0n)))) -> Empty:
  match i e:
    case 0n 0n: Rec.never(b)
    case 0n 1n+j: Rec.never(b)
    case 1n+k 0n: Rec.never(a)
    case 1n+k 1n+j: apart(k,j,a,b)

def one(+n: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Closing(n,i,e,size)) -> Rec.Yes(Nat.is_le(i,e)):
  F.first(Nat.is_le(i,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,n))),ok)

def rest(+n: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Closing(n,i,e,size)) ->
  Rec.Yes(Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,n)))):
  F.second(Nat.is_le(i,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,n))),ok)

def two(+n: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Closing(n,i,e,size)) -> Rec.Yes(Nat.is_le(e,size)):
  F.first(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,n)),rest(n,i,e,size,ok))

def three(+n: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Closing(n,i,e,size)) -> Rec.Yes(Nat.is_lt(e,Nat.add(i,n))):
  F.second(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,n)),rest(n,i,e,size,ok))

def none(+i: Nat, +e: Nat, +size: Nat, +ok: Closing(0n,i,e,size)) -> Empty:
  apart(i,e,one(0n,i,e,size,ok),three(0n,i,e,size,ok))

def passed(+c: Cmp, +r: Nat, +i: Nat, +e: Nat, +size: Nat, same: {Nat.cmp(i,e) == c : Cmp}, +ok: Closing(1n+r,i,e,size)) ->
  Turn(c,r,i,e,size):
  match c:
    case LT{}:
      F.join(Nat.is_lt(i,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,1n+r))),
        %Equal.sym(Cmp,Nat.cmp(i,e),LT{},same) : Rec.Yes(Cmp.is_lt(_)) {==},
        rest(1n+r,i,e,size,ok))
    case EQ{}: Unit{}
    case GT{}: Unit{}

def turn(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +ok: Closing(1n+r,i,e,size)) ->
  Turn(Z.compare(i,e),r,i,e,size):
  %Equal.sym(Cmp,Z.compare(i,e),Nat.cmp(i,e),F.plain(i,e,
    F.positive(63n,i,e,size,rows,one(1n+r,i,e,size,ok),two(1n+r,i,e,size,ok)),
    F.positive(63n,e,size,size,rows,two(1n+r,i,e,size,ok),F.same(size)))) : Turn(_,r,i,e,size)
  passed(Nat.cmp(i,e),r,i,e,size,{==},ok)

def under(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) -> Rec.Yes(Nat.is_lt(i,e)):
  F.first(Nat.is_lt(i,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,1n+r))),ok)

def bounds(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) ->
  Rec.Yes(Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,1n+r)))):
  F.second(Nat.is_lt(i,e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,1n+r))),ok)

def most(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) -> Rec.Yes(Nat.is_le(e,size)):
  F.first(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,1n+r)),bounds(r,i,e,size,ok))

def near(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) -> Rec.Yes(Nat.is_lt(e,Nat.add(i,1n+r))):
  F.second(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(i,1n+r)),bounds(r,i,e,size,ok))

# The index is a row of the table.
def low(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) -> Z.Below(i,size):
  T.grow(i,e,size,F.below(i,e,under(r,i,e,size,ok)),F.most(e,size,most(r,i,e,size,ok)))

def row(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) -> {Nat.is_lt(i,size) == True{} : Bool}:
  R.smaller(i,size,low(r,i,e,size,ok))

def raised(i: Nat, size: Nat, fit: Z.Below(i,size)) -> Z.Below(Nat.add(i,1n),1n+size):
  match i size:
    case 0n 0n: fit
    case 0n 1n+s: Unit{}
    case 1n+j 0n: Empty.absurd(Z.Below(Nat.add(1n+j,1n),1n),fit)
    case 1n+j 1n+s: raised(j,s,fit)

def above(+k: Nat, +i: Nat, +size: Nat, rows: {Z.high(k,size) == False{} : Bool}, fit: Z.Below(i,size)) ->
  Z.Below(Nat.add(i,1n),Z.weight(k)):
  T.grow(Nat.add(i,1n),1n+size,Z.weight(k),raised(i,size,fit),F.small(k,size,rows))

def room(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +ok: Inside(r,i,e,size)) ->
  Z.Below(Nat.add(i,1n),Z.weight(63n)):
  above(63n,i,size,rows,low(r,i,e,size,ok))

# The next index is exact.
def next(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +ok: Inside(r,i,e,size)) ->
  {S.safe(S.Plus{},63n,i,1n) == True{} : Bool}:
  P.safe(63n,i,1n,room(r,i,e,size,rows,ok))

def nothing(i: Nat) -> {Nat.is_lt(i,0n) == False{} : Bool}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def least(+i: Nat, e: Nat, ok: Rec.Yes(Nat.is_lt(i,e))) -> Rec.Yes(Nat.is_le(1n+i,e)):
  match e:
    case 0n: Empty.absurd(Rec.Yes(Nat.is_le(1n+i,0n)),Rec.never(%nothing(i) : Rec.Yes(_) ok))
    case 1n+ +j:
      %Z.closed(i,j) : Rec.Yes(_)
      ok

def up(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +ok: Inside(r,i,e,size)) ->
  Closing(r,S.sum(64n,i,1n),e,size):
  %Equal.sym(Nat,S.sum(64n,i,1n),Nat.add(i,1n),
    P.residue(64n,i,1n,P.extend(63n,Nat.add(i,1n),room(r,i,e,size,rows,ok)))) : Closing(r,_,e,size)
  F.join(Nat.is_le(Nat.add(i,1n),e),Bool.and(Nat.is_le(e,size),Nat.is_lt(e,Nat.add(Nat.add(i,1n),r))),
    %Equal.sym(Nat,Nat.add(i,1n),1n+i,Count.plus(i)) : Rec.Yes(Nat.is_le(_,e))
    least(i,e,under(r,i,e,size,ok)),
    %Equal.sym(Nat,Nat.add(Nat.add(i,1n),r),Nat.add(i,1n+r),Count.shift(i,r)) :
      Rec.Yes(Bool.and(Nat.is_le(e,size),Nat.is_lt(e,_)))
    bounds(r,i,e,size,ok))

def lowered(+r: Nat, +i: Nat, +w: Nat, +size: Nat, +ok: Inside(r,i,1n+w,size)) -> Closing(r,i,w,size):
  F.join(Nat.is_le(i,w),Bool.and(Nat.is_le(w,size),Nat.is_lt(w,Nat.add(i,r))),
    %Z.closed(i,w) : Rec.Yes(_)
    under(r,i,1n+w,size,ok),
    F.join(Nat.is_le(w,size),Nat.is_lt(w,Nat.add(i,r)),
      F.least(w,size,B.lower(w,1n+size,F.most(1n+w,size,most(r,i,1n+w,size,ok)))),
      %Count.onward(i,r) : Rec.Yes(Nat.is_lt(1n+w,_))
      near(r,i,1n+w,size,ok)))

def down(+r: Nat, +i: Nat, e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) -> Closing(r,i,S.difference(64n,e,1n),size):
  match e:
    case 0n: Empty.absurd(Closing(r,i,S.difference(64n,0n,1n),size),Rec.never(%nothing(i) : Rec.Yes(_) under(r,i,0n,size,ok)))
    case 1n+ +w:
      %Equal.sym(Nat,S.difference(64n,w,0n),w,F.whole(64n,w)) : Closing(r,i,_,size)
      lowered(r,i,w,size,ok)

# The next end is exact and a row of the table.
def live(+r: Nat, +i: Nat, +e: Nat, +size: Nat, +rows: {Z.high(63n,size) == False{} : Bool}, +ok: Inside(r,i,e,size)) ->
  {S.safe(S.Minus{},63n,e,1n) == True{} : Bool}:
  F.safe(0n,e,F.begin(0n,e,{==},F.positive(63n,e,size,size,rows,most(r,i,e,size,ok),F.same(size))))

def last(+r: Nat, +i: Nat, e: Nat, +size: Nat, +ok: Inside(r,i,e,size)) ->
  {Nat.is_lt(S.difference(64n,e,1n),size) == True{} : Bool}:
  match e:
    case 0n:
      Empty.absurd({Nat.is_lt(S.difference(64n,0n,1n),size) == True{} : Bool},Rec.never(%nothing(i) : Rec.Yes(_) under(r,i,0n,size,ok)))
    case 1n+ +w:
      %Equal.sym(Nat,S.difference(64n,w,0n),w,F.whole(64n,w)) : {Nat.is_lt(_,size) == True{} : Bool}
      R.smaller(w,size,F.most(1n+w,size,most(r,i,1n+w,size,ok)))
