import Base
import ./Bits.bend as B
import ./ClassWrite.bend as W
import ./FlagField.bend as F
import ./FrameCache.bend as K
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./Revision.bend as R
import ./Semantics.bend as S
import ./SizeFrame.bend as H
import ./TailRule.bend as U

# Publication starts on the table returned by the children. Resetting a
# stale tag, storing the frame and setting bit 21 affect just this row.
def other(+ys: U.Rows(),+i: Nat,+j: Nat,+w: Nat,+apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {S.row_at(K.changed(ys,i,w),j) == S.row_at(ys,j) : List<&2,Nat>}:
  +key = B.low(32n,i)
  +mid = K.stored(ys,i,w)
  +out = K.changed(ys,i,w)
  %W.cleaned(ys,i,j,key,Nat.is_ne(M.tag(ys,i),key),apart) : {S.row_at(out,j) == _ : List<&2,Nat>}
  %W.other(C.prepared(ys,i),i,j,26n,w,apart) : {S.row_at(out,j) == _ : List<&2,Nat>}
  W.other(mid,i,j,25n,F.marked_word(21n,M.bits(mid,i)),apart)

def tag(+ys: U.Rows(),+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {Nat.is_eq(M.tag(K.changed(ys,i,w),i),B.low(32n,i)) == True{} : Bool}:
  +key = B.low(32n,i)
  +base = C.prepared(ys,i)
  +mid = K.stored(ys,i,w)
  +out = K.changed(ys,i,w)
  %Equal.sym(Nat,M.tag(out,i),M.tag(mid,i),H.field(mid,i,i,24n,25n,F.marked_word(21n,M.bits(mid,i)),Unit{})) :
    {Nat.is_eq(_,key) == True{} : Bool}
  %Equal.sym(Nat,M.tag(mid,i),M.tag(base,i),H.field(base,i,i,24n,26n,w,Unit{})) :
    {Nat.is_eq(_,key) == True{} : Bool}
  E.positive(Nat.is_eq(M.tag(base,i),key),W.tag(ys,i,key,Nat.is_ne(M.tag(ys,i),key),ok,{==}))

def flags(+ys: U.Rows(),+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {M.bits(K.changed(ys,i,w),i) == B.value(F.marked(21n,10n,M.bits(C.prepared(ys,i),i))) : Nat}:
  +base = C.prepared(ys,i)
  +mid = K.stored(ys,i,w)
  +out = K.changed(ys,i,w)
  +valid = R.length(base,i,26n,w,E.ready(ys,i,ok))
  %H.field(base,i,i,25n,26n,w,Unit{}) :
    {M.bits(out,i) == B.value(F.marked(21n,10n,_)) : Nat}
  %F.frame(21n,10n,M.bits(mid,i)) : {M.bits(out,i) == B.value(_) : Nat}
  R.read(mid,i,25n,F.marked_word(21n,M.bits(mid,i)),R.active(Nat.is_lt(i,S.rows(mid)),valid))

def hit(+ys: U.Rows(),+i: Nat,+w: Nat,+ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {K.hit(K.changed(ys,i,w),i) == True{} : Bool}:
  +out = K.changed(ys,i,w)
  +bits = M.bits(C.prepared(ys,i),i)
  %Equal.sym(Bool,Nat.is_eq(M.tag(out,i),B.low(32n,i)),True{},tag(ys,i,w,ok)) :
    {Bool.and(_,B.test(21n,M.bits(out,i))) == True{} : Bool}
  %Equal.sym(Nat,M.bits(out,i),B.value(F.marked(21n,10n,bits)),flags(ys,i,w,ok)) :
    {B.test(21n,_) == True{} : Bool}
  E.raised(21n,bits,B.digits(10n,B.high(22n,bits)))

# No narrowing of the answer, even when it exceeds a signed i32.
def exact(+ys: U.Rows(),+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {K.cached(K.changed(ys,i,w),i) == w : Nat}:
  +base = C.prepared(ys,i)
  +mid = K.stored(ys,i,w)
  +out = K.changed(ys,i,w)
  Equal.trans(Nat,S.cell(S.row_at(out,i),26n),S.cell(S.row_at(mid,i),26n),w,
    H.field(mid,i,i,26n,25n,F.marked_word(21n,M.bits(mid,i)),Unit{}),
    R.read(base,i,26n,w,R.active(Nat.is_lt(i,S.rows(base)),E.ready(ys,i,ok))))
