import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./ClassWrite.bend as W
import ./FlagField.bend as F
import ./Mask.bend as K
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Narrowing.bend as N
import ./RegionCache.bend as C
import ./Revision.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./SizeTotal.bend as U

# Prepare, width and flag stores all leave the number of rows unchanged.
def ready(+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {Nat.is_lt(i,S.rows(C.prepared(ys,i))) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(C.prepared(ys,i)),S.rows(ys),I.size(ys,i,B.low(32n,i))) :
    {Nat.is_lt(i,_) == True{} : Bool}
  ok

def other(+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+w: Nat,+apart: {Nat.is_eq(i,j) == False{} : Bool}) ->
  {S.row_at(C.changed(ys,i,w),j) == S.row_at(ys,j) : List<&2,Nat>}:
  +key = B.low(32n,i)
  +mid = C.stored(ys,i,w)
  +out = C.changed(ys,i,w)
  %W.cleaned(ys,i,j,key,Nat.is_ne(M.tag(ys,i),key),apart) : {S.row_at(out,j) == _ : List<&2,Nat>}
  %W.other(C.prepared(ys,i),i,j,27n,B.low(32n,w),apart) : {S.row_at(out,j) == _ : List<&2,Nat>}
  W.other(mid,i,j,25n,F.marked_word(20n,M.bits(mid,i)),apart)

def unaltered(+q: H.Probe) -> Bool:
  match q:
    case H.Count{}: True{}
    case H.Cell{n,+k}: Bool.and(Nat.is_ne(k,27n),Nat.is_ne(k,26n))
    case H.Width{_}: False{}
    case H.Frame{_}: False{}
    case H.Tail{_}: False{}

def near(+a: Bool,+b: Bool,ok: A.Truth(Bool.and(a,b))) -> A.Truth(a):
  match a:
    case True{}: Unit{}
    case False{}: match ok:

def width(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,ok: A.Truth(unaltered(q))) ->
  {H.read(q,S.replaced(ys,i,27n,w)) == H.read(q,ys) : Nat}:
  match q:
    case H.Count{}: M.length(ys,i,27n,w)
    case H.Cell{n,+k}:
      H.field(ys,i,n,k,27n,w,near(Nat.is_ne(k,27n),Nat.is_ne(k,26n),ok))
    case H.Width{_}: match ok:
    case H.Frame{_}: match ok:
    case H.Tail{_}: match ok:

def stable(+q: H.Probe) -> Bool:
  Bool.and(H.stable(q),unaltered(q))

def first(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def second(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> A.Truth(b):
  match a:
    case True{}: %Equal.sym(Bool,b,True{},ok) : A.Truth(_) Unit{}
    case False{}: U.impossible(A.Truth(b),ok)

def changed(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,safe: {stable(q) == True{} : Bool}) ->
  {H.read(q,C.changed(ys,i,w)) == H.read(q,ys) : Nat}:
  +safe = safe
  b = second(H.stable(q),unaltered(q),safe)
  +keep = first(H.stable(q),unaltered(q),safe)
  +key = B.low(32n,i)
  +first = S.replaced(ys,i,24n,key)
  +reset = M.reset(ys,i,key)
  +base = C.prepared(ys,i)
  +mid = C.stored(ys,i,w)
  +out = C.changed(ys,i,w)
  %H.choose(q,ys,reset,Nat.is_ne(M.tag(ys,i),key),
    Equal.trans(Nat,H.read(q,reset),H.read(q,first),H.read(q,ys),
      H.bits(q,first,i,0n,H.convert(q,keep)),H.tag(q,ys,i,key,H.convert(q,keep)))) : {H.read(q,out) == _ : Nat}
  %width(q,base,i,B.low(32n,w),b) : {H.read(q,out) == _ : Nat}
  H.bits(q,mid,i,F.marked_word(20n,M.bits(mid,i)),H.convert(q,keep))

# The read barrier checks the prepared tag and the one bit just set.
def positive(+b: Bool,ok: {Bool.not(b) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Equal.sym(Bool,True{},False{},ok)

def tag(+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {Nat.is_eq(M.tag(C.changed(ys,i,w),i),B.low(32n,i)) == True{} : Bool}:
  +key = B.low(32n,i)
  +base = C.prepared(ys,i)
  +mid = C.stored(ys,i,w)
  +out = C.changed(ys,i,w)
  %Equal.sym(Nat,M.tag(out,i),M.tag(mid,i),H.field(mid,i,i,24n,25n,F.marked_word(20n,M.bits(mid,i)),Unit{})) :
    {Nat.is_eq(_,key) == True{} : Bool}
  %Equal.sym(Nat,M.tag(mid,i),M.tag(base,i),H.field(base,i,i,24n,27n,B.low(32n,w),Unit{})) :
    {Nat.is_eq(_,key) == True{} : Bool}
  positive(Nat.is_eq(M.tag(base,i),key),W.tag(ys,i,key,Nat.is_ne(M.tag(ys,i),key),ok,{==}))

# Marked is the old low 20 bits, a one, then the old high 11 bits.
# Here the old bits are from the prepared row, zero on a stale tag.
def flags(+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {M.bits(C.changed(ys,i,w),i) == B.value(F.marked(20n,11n,M.bits(C.prepared(ys,i),i))) : Nat}:
  +base = C.prepared(ys,i)
  +mid = C.stored(ys,i,w)
  +out = C.changed(ys,i,w)
  +valid = R.length(base,i,27n,B.low(32n,w),ready(ys,i,ok))
  %H.field(base,i,i,25n,27n,B.low(32n,w),Unit{}) :
    {M.bits(out,i) == B.value(F.marked(20n,11n,_)) : Nat}
  %F.frame(20n,11n,M.bits(mid,i)) : {M.bits(out,i) == B.value(_) : Nat}
  R.read(mid,i,25n,F.marked_word(20n,M.bits(mid,i)),R.active(Nat.is_lt(i,S.rows(mid)),valid))

def raised(+k: Nat,+x: Nat,+tail: List<&2,Bool>) ->
  {B.test(k,B.value(B.prefix_bits(k,x,True{} <> tail))) == True{} : Bool}:
  match k:
    case 0n: K.one(B.value(tail))
    case 1n+ +m:
      +rest = B.prefix_bits(m,B.half(x),True{} <> tail)
      +bit = B.odd(x)
      %Equal.sym(Nat,B.value(bit <> rest),B.push(bit,B.value(rest)),B.prepend(bit,rest)) :
        {B.test(m,B.half(_)) == True{} : Bool}
      %Equal.sym(Nat,B.half(B.push(bit,B.value(rest))),B.value(rest),K.rest(bit,B.value(rest))) :
        {B.test(m,_) == True{} : Bool}
      raised(m,B.half(x),tail)

def hit(+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {C.hit(C.changed(ys,i,w),i) == True{} : Bool}:
  +out = C.changed(ys,i,w)
  +bits = M.bits(C.prepared(ys,i),i)
  %Equal.sym(Bool,Nat.is_eq(M.tag(out,i),B.low(32n,i)),True{},tag(ys,i,w,ok)) :
    {Bool.and(_,B.test(20n,M.bits(out,i))) == True{} : Bool}
  %Equal.sym(Nat,M.bits(out,i),B.value(F.marked(20n,11n,bits)),flags(ys,i,w,ok)) :
    {B.test(20n,_) == True{} : Bool}
  raised(20n,bits,B.digits(11n,B.high(21n,bits)))

def raw(+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {S.cell(S.row_at(C.changed(ys,i,w),i),27n) == B.low(32n,w) : Nat}:
  +base = C.prepared(ys,i)
  +mid = C.stored(ys,i,w)
  +out = C.changed(ys,i,w)
  Equal.trans(Nat,S.cell(S.row_at(out,i),27n),S.cell(S.row_at(mid,i),27n),B.low(32n,w),
    H.field(mid,i,i,27n,25n,F.marked_word(20n,M.bits(mid,i)),Unit{}),
    R.read(base,i,27n,B.low(32n,w),R.active(Nat.is_lt(i,S.rows(base)),ready(ys,i,ok))))

def readback(+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {C.cached(C.changed(ys,i,w),i) == B.extend(31n,32n,B.low(32n,w)) : Nat}:
  %raw(ys,i,w,ok) : {C.cached(C.changed(ys,i,w),i) == B.extend(31n,32n,_) : Nat}
  {==}

def exact(+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          fits: {D.valid_key(S.Exact{},w) == True{} : Bool}) ->
  {C.cached(C.changed(ys,i,w),i) == w : Nat}:
  +v = B.extend(31n,32n,B.low(32n,w))
  Equal.trans(Nat,C.cached(C.changed(ys,i,w),i),v,w,readback(ys,i,w,ok),
    Q.identical(v,w,%N.signed32(w) : A.Truth(_) %Equal.sym(Bool,S.fits32(S.word(w)),True{},fits) : A.Truth(_) Unit{}))
