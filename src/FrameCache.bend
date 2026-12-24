import Base
import ./Bits.bend as B
import ./FlagField.bend as F
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as D

# Bit 21 marks a cached frame size. Column 26 holds all 64 bits of it, so
# a hit returns exactly the number that the miss stored.
def hit(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(Nat.is_eq(M.tag(ys,i),B.low(32n,i)),B.test(21n,M.bits(ys,i)))

def cached(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),26n)

# A mismatched tag drops every cache bit of the row before publication.
def stored(ys: List<&2,List<&2,Nat>>,+i: Nat,n: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(C.prepared(ys,i),i,26n,n)

def mark(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,i,25n,F.marked_word(21n,M.bits(ys,i)))

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,n: Nat) -> List<&2,List<&2,Nat>>:
  mark(stored(ys,i,n),i)

def write(+i: Nat,r: C.Reply) -> C.Reply:
  match r:
    case C.Failed{}: C.Failed{}
    case C.Width{+n,+ys}:
      Bool.pick(C.Reply,Nat.is_lt(i,S.rows(ys)),C.Width{n,changed(ys,i,n)},C.Failed{})

def query(+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat,miss: C.Reply) -> C.Reply:
  Bool.pick(C.Reply,X.outside(i,ys),C.Width{0n,ys},
    Bool.pick(C.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      Bool.pick(C.Reply,hit(ys,i),C.Width{cached(ys,i),ys},write(i,miss)),C.Failed{}))
