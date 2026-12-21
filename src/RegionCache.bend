import Base
import ./Bits.bend as B
import ./FlagField.bend as F
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D

# A miss returns its full i64 result. A later hit sign-extends the
# stored i32, including when bit 31 of the cached width is set.
type Reply is Data:
  Failed{}
  Width{answer: Nat, rows: List<&2,List<&2,Nat>>}

def value(xs: List<&2,List<&2,Nat>>,r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Width{w,ys}: S.Good{S.Pair{S.Word{w},D.record(xs,ys)}}

def hit(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(Nat.is_eq(M.tag(ys,i),B.low(32n,i)),B.test(20n,M.bits(ys,i)))

def cached(ys: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(ys,i),27n))

# Prepare on the store returned by the last child. A mismatched tag
# invalidates every cache bit in that row before publication.
def prepared(ys: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,List<&2,Nat>>:
  M.clean(ys,i,B.low(32n,i))

def stored(ys: List<&2,List<&2,Nat>>,+i: Nat,w: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(prepared(ys,i),i,27n,B.low(32n,w))

def mark(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(ys,i,25n,F.marked_word(20n,M.bits(ys,i)))

def changed(ys: List<&2,List<&2,Nat>>,+i: Nat,w: Nat) -> List<&2,List<&2,Nat>>:
  mark(stored(ys,i,w),i)

# The identifier and the width undergo independent signed conversions.
# Exact evaluation faults on a width outside i32. Modulo keeps its low
# 32 bits. Neither mode treats a failed child as a width of zero.
def write(p: S.Policy,+i: Nat,r: Reply) -> Reply:
  match r:
    case Failed{}: Failed{}
    case Width{+w,+ys}:
      Bool.pick(Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,w)),
        Width{w,changed(ys,i,w)},Failed{})

def query(+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat,miss: Reply) -> Reply:
  Bool.pick(Reply,X.outside(i,ys),Width{0n,ys},
    Bool.pick(Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),
      Bool.pick(Reply,hit(ys,i),Width{cached(ys,i),ys},write(p,i,miss)),Failed{}))
