import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./FlagField.bend as F
import ./FrameCache.bend as K
import ./Grid.bend as L
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as J
import ./Mask.bend as Q
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./Semantics.bend as S
import ./SizeFrame.bend as H
import ./TailRule.bend as R
import ./TwoBits.bend as T

# A frame lives in its own column under bit 21, a width under bit 20 and an
# answer about the tail under bits 24 and 25. Setting one bit of the word
# leaves every other bit, so none of these entries disturbs another one.
def kept(+m: Nat,+more: Nat,+x: Nat) ->
  {B.test(m,B.value(B.digits(Nat.add(m,1n+more),x))) == B.test(m,x) : Bool}:
  match m:
    case 0n:
      +b = B.odd(x)
      +rest = B.digits(more,B.half(x))
      %Equal.sym(Nat,B.value(b <> rest),B.push(b,B.value(rest)),B.prepend(b,rest)) : {B.odd(_) == b : Bool}
      Q.low_bit(b,B.value(rest))
    case 1n+ +n:
      +b = B.odd(x)
      +rest = B.digits(Nat.add(n,1n+more),B.half(x))
      Equal.trans(Bool,B.test(1n+n,B.value(b <> rest)),B.test(n,B.value(rest)),B.test(n,B.half(x)),
        H.next_bit(n,b,rest),kept(n,more,B.half(x)))

def over(+k: Nat,+m: Nat,+more: Nat,+x: Nat) ->
  {B.test(Nat.add(k,1n+m),B.value(F.marked(k,Nat.add(m,1n+more),x))) == B.test(Nat.add(k,1n+m),x) : Bool}:
  match k:
    case 0n:
      +rest = B.digits(Nat.add(m,1n+more),B.half(x))
      Equal.trans(Bool,B.test(1n+m,B.value(True{} <> rest)),B.test(m,B.value(rest)),B.test(m,B.half(x)),
        H.next_bit(m,True{},rest),kept(m,more,B.half(x)))
    case 1n+ +n:
      +rest = F.marked(n,Nat.add(m,1n+more),B.half(x))
      +j = Nat.add(n,1n+m)
      Equal.trans(Bool,B.test(1n+j,B.value(B.odd(x) <> rest)),B.test(j,B.value(rest)),B.test(j,B.half(x)),
        H.next_bit(j,B.odd(x),rest),over(n,m,more,B.half(x)))

def under(+j: Nat,+m: Nat,+x: Nat,+tail: List<&2,Bool>) ->
  {B.test(j,B.value(B.prefix_bits(Nat.add(j,1n+m),x,tail))) == B.test(j,x) : Bool}:
  match j:
    case 0n:
      +b = B.odd(x)
      +rest = B.prefix_bits(m,B.half(x),tail)
      %Equal.sym(Nat,B.value(b <> rest),B.push(b,B.value(rest)),B.prepend(b,rest)) : {B.odd(_) == b : Bool}
      Q.low_bit(b,B.value(rest))
    case 1n+ +n:
      +b = B.odd(x)
      +rest = B.prefix_bits(Nat.add(n,1n+m),B.half(x),tail)
      Equal.trans(Bool,B.test(1n+n,B.value(b <> rest)),B.test(n,B.value(rest)),B.test(n,B.half(x)),
        H.next_bit(n,b,rest),under(n,m,B.half(x),tail))

def set_word(+bit: Nat,+k: Nat,+extra: Nat,+x: Nat,
             ok: {B.test(bit,B.value(F.marked(k,extra,x))) == B.test(bit,x) : Bool}) ->
  {B.test(bit,B.value(F.raise_bit(k,extra,x))) == B.test(bit,x) : Bool}:
  %Equal.sym(List<&2,Bool>,F.raise_bit(k,extra,x),F.marked(k,extra,x),F.frame(k,extra,x)) :
    {B.test(bit,B.value(_)) == B.test(bit,x) : Bool}
  ok

def wide_frame(+x: Nat) -> {B.test(21n,F.marked_word(20n,x)) == B.test(21n,x) : Bool}:
  set_word(21n,20n,11n,x,over(20n,0n,10n,x))

def wide_tail(+x: Nat) -> {B.test(25n,F.marked_word(20n,x)) == B.test(25n,x) : Bool}:
  set_word(25n,20n,11n,x,over(20n,4n,6n,x))

def deep_width(+x: Nat) -> {B.test(20n,F.marked_word(21n,x)) == B.test(20n,x) : Bool}:
  set_word(20n,21n,10n,x,under(20n,0n,x,True{} <> B.digits(10n,B.high(22n,x))))

def deep_tail(+x: Nat) -> {B.test(25n,F.marked_word(21n,x)) == B.test(25n,x) : Bool}:
  set_word(25n,21n,10n,x,over(21n,3n,6n,x))

# A stored word whose own bit stays: the step shared by both stores.
def marks(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+safe: {H.observable(q) == True{} : Bool},
          same: H.Needs(q,v,M.bits(ys,i))) -> {H.read(q,S.replaced(ys,i,25n,v)) == H.read(q,ys) : Nat}:
  match q:
    case H.Count{}: M.length(ys,i,25n,v)
    case H.Cell{+j,+k}: H.bits(H.Cell{j,k},ys,i,v,H.convert(H.Cell{j,k},safe))
    case H.Width{+j}: H.flags(ys,i,j,B.low(32n,j),v,same)
    case H.Frame{+j}:
      +new = S.row_at(S.replaced(ys,i,25n,v),j)
      +old = S.row_at(ys,j)
      H.picked(H.gate(B.low(32n,j),21n,new),H.gate(B.low(32n,j),21n,old),S.frame_size(S.cell(new,26n)),S.frame_size(S.cell(old,26n)),
        H.gated(ys,i,j,B.low(32n,j),21n,v,same),H.charged(S.cell(new,26n),S.cell(old,26n),H.field(ys,i,j,26n,25n,v,Unit{})))
    case H.Tail{+j}:
      H.picked(H.gate(B.low(32n,j),25n,S.row_at(S.replaced(ys,i,25n,v),j)),H.gate(B.low(32n,j),25n,S.row_at(ys,j)),1n,1n,
        H.gated(ys,i,j,B.low(32n,j),25n,v,same),{==})

def paired(+x: Bool,+y: Bool,+u: Bool,+v: Bool,a: {x == u : Bool},b: {y == v : Bool}) -> {Bool.and(x,y) == Bool.and(u,v) : Bool}:
  %a : {Bool.and(x,y) == Bool.and(_,v) : Bool}
  %b : {Bool.and(x,y) == Bool.and(x,_) : Bool}
  {==}

def keyed(+a: Nat,+b: Nat,+key: Nat,same: {a == b : Nat}) -> {Nat.is_eq(a,key) == Nat.is_eq(b,key) : Bool}:
  %same : {Nat.is_eq(a,key) == Nat.is_eq(_,key) : Bool}
  {==}

def tested(+a: Nat,+b: Nat,+bit: Nat,same: {a == b : Nat}) -> {B.test(bit,a) == B.test(bit,b) : Bool}:
  %same : {B.test(bit,a) == B.test(bit,_) : Bool}
  {==}

# A write to another column than the tag and the word keeps every gate.
def gate_of(+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+k: Nat,+v: Nat,+key: Nat,+bit: Nat,
            tag: H.Apart(24n,k),word: H.Apart(25n,k)) ->
  {H.gate(key,bit,S.row_at(S.replaced(ys,i,k,v),j)) == H.gate(key,bit,S.row_at(ys,j)) : Bool}:
  +new = S.row_at(S.replaced(ys,i,k,v),j)
  +old = S.row_at(ys,j)
  paired(Nat.is_eq(S.cell(new,24n),key),B.test(bit,S.cell(new,25n)),Nat.is_eq(S.cell(old,24n),key),B.test(bit,S.cell(old,25n)),
    keyed(S.cell(new,24n),S.cell(old,24n),key,H.field(ys,i,j,24n,k,v,tag)),
    tested(S.cell(new,25n),S.cell(old,25n),bit,H.field(ys,i,j,25n,k,v,word)))

# What a stored width leaves alone, and what a stored frame does.
def wide(+q: H.Probe) -> Bool:
  match q:
    case H.Count{}: True{}
    case H.Cell{n,+k}: E.stable(H.Cell{n,k})
    case H.Width{_}: False{}
    case H.Frame{_}: True{}
    case H.Tail{_}: True{}

def deep(+q: H.Probe) -> Bool:
  match q:
    case H.Count{}: True{}
    case H.Cell{n,+k}: E.stable(H.Cell{n,k})
    case H.Width{_}: True{}
    case H.Frame{_}: False{}
    case H.Tail{_}: True{}

def wide_seen(+q: H.Probe,ok: {wide(q) == True{} : Bool}) -> {H.observable(q) == True{} : Bool}:
  match q:
    case H.Count{}: {==}
    case H.Cell{+j,+k}: E.first(H.stable(H.Cell{j,k}),E.unaltered(H.Cell{j,k}),ok)
    case H.Width{_}: {==}
    case H.Frame{_}: {==}
    case H.Tail{_}: {==}

def wide_mark(+q: H.Probe,+x: Nat,ok: {wide(q) == True{} : Bool}) -> H.Needs(q,F.marked_word(20n,x),x):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: J.absurd({B.test(20n,F.marked_word(20n,x)) == B.test(20n,x) : Bool},J.impossible(ok))
    case H.Frame{_}: wide_frame(x)
    case H.Tail{_}: wide_tail(x)

def near(+a: Bool,+b: Bool,+c: Bool,ok: {Bool.and(a,Bool.and(b,c)) == True{} : Bool}) -> A.Truth(b):
  match a b:
    case True{} True{}: Unit{}
    case True{} False{}: J.absurd(A.Truth(False{}),J.impossible(ok))
    case False{} _: J.absurd(A.Truth(b),J.impossible(ok))

def width(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+safe: {wide(q) == True{} : Bool}) ->
  {H.read(q,S.replaced(ys,i,27n,w)) == H.read(q,ys) : Nat}:
  match q:
    case H.Count{}: M.length(ys,i,27n,w)
    case H.Cell{+j,+k}: H.field(ys,i,j,k,27n,w,near(H.stable(H.Cell{j,k}),Nat.is_ne(k,27n),Nat.is_ne(k,26n),safe))
    case H.Width{+j}: J.absurd({H.read(H.Width{j},S.replaced(ys,i,27n,w)) == H.read(H.Width{j},ys) : Nat},J.impossible(safe))
    case H.Frame{+j}:
      +new = S.row_at(S.replaced(ys,i,27n,w),j)
      +old = S.row_at(ys,j)
      H.picked(H.gate(B.low(32n,j),21n,new),H.gate(B.low(32n,j),21n,old),S.frame_size(S.cell(new,26n)),S.frame_size(S.cell(old,26n)),
        gate_of(ys,i,j,27n,w,B.low(32n,j),21n,Unit{},Unit{}),
        H.charged(S.cell(new,26n),S.cell(old,26n),H.field(ys,i,j,26n,27n,w,Unit{})))
    case H.Tail{+j}:
      H.picked(H.gate(B.low(32n,j),25n,S.row_at(S.replaced(ys,i,27n,w),j)),H.gate(B.low(32n,j),25n,S.row_at(ys,j)),1n,1n,
        gate_of(ys,i,j,27n,w,B.low(32n,j),25n,Unit{},Unit{}),{==})

def region(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+safe: {wide(q) == True{} : Bool}) ->
  {H.read(q,C.changed(ys,i,w)) == H.read(q,ys) : Nat}:
  +base = C.prepared(ys,i)
  +mid = C.stored(ys,i,w)
  +word = M.bits(mid,i)
  Equal.trans(Nat,H.read(q,C.changed(ys,i,w)),H.read(q,mid),H.read(q,ys),
    marks(q,mid,i,F.marked_word(20n,word),wide_seen(q,safe),wide_mark(q,word,safe)),
    Equal.trans(Nat,H.read(q,mid),H.read(q,base),H.read(q,ys),width(q,base,i,B.low(32n,w),safe),H.prepared(q,ys,i,wide_seen(q,safe))))

def charge_of(+a: Nat,+b: Nat,same: {a == b : Nat}) -> {S.region_charge(a) == S.region_charge(b) : Nat}:
  %same : {S.region_charge(a) == S.region_charge(_) : Nat}
  {==}

def far(+a: Bool,+b: Bool,+c: Bool,ok: {Bool.and(a,Bool.and(b,c)) == True{} : Bool}) -> A.Truth(c):
  match a b:
    case True{} True{}: %Equal.sym(Bool,c,True{},ok) : A.Truth(_) Unit{}
    case True{} False{}: J.absurd(A.Truth(c),J.impossible(ok))
    case False{} _: J.absurd(A.Truth(c),J.impossible(ok))

# The frame column is no tag, no word and no width.
def column(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,+safe: {deep(q) == True{} : Bool}) ->
  {H.read(q,S.replaced(ys,i,26n,n)) == H.read(q,ys) : Nat}:
  match q:
    case H.Count{}: M.length(ys,i,26n,n)
    case H.Cell{+j,+k}:
      H.field(ys,i,j,k,26n,n,far(H.stable(H.Cell{j,k}),Nat.is_ne(k,27n),Nat.is_ne(k,26n),safe))
    case H.Width{+j}:
      +new = S.row_at(S.replaced(ys,i,26n,n),j)
      +old = S.row_at(ys,j)
      H.picked(H.gate(B.low(32n,j),20n,new),H.gate(B.low(32n,j),20n,old),S.region_charge(S.cell(new,27n)),S.region_charge(S.cell(old,27n)),
        gate_of(ys,i,j,26n,n,B.low(32n,j),20n,Unit{},Unit{}),
        charge_of(S.cell(new,27n),S.cell(old,27n),H.field(ys,i,j,27n,26n,n,Unit{})))
    case H.Frame{+j}: J.absurd({H.read(H.Frame{j},S.replaced(ys,i,26n,n)) == H.read(H.Frame{j},ys) : Nat},J.impossible(safe))
    case H.Tail{+j}:
      H.picked(H.gate(B.low(32n,j),25n,S.row_at(S.replaced(ys,i,26n,n),j)),H.gate(B.low(32n,j),25n,S.row_at(ys,j)),1n,1n,
        gate_of(ys,i,j,26n,n,B.low(32n,j),25n,Unit{},Unit{}),{==})

def deep_seen(+q: H.Probe,ok: {deep(q) == True{} : Bool}) -> {H.observable(q) == True{} : Bool}:
  match q:
    case H.Count{}: {==}
    case H.Cell{+j,+k}: E.first(H.stable(H.Cell{j,k}),E.unaltered(H.Cell{j,k}),ok)
    case H.Width{_}: {==}
    case H.Frame{_}: {==}
    case H.Tail{_}: {==}

def deep_mark(+q: H.Probe,+x: Nat,ok: {deep(q) == True{} : Bool}) -> H.Needs(q,F.marked_word(21n,x),x):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: deep_width(x)
    case H.Frame{_}: J.absurd({B.test(21n,F.marked_word(21n,x)) == B.test(21n,x) : Bool},J.impossible(ok))
    case H.Tail{_}: deep_tail(x)

def framed(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,+safe: {deep(q) == True{} : Bool}) ->
  {H.read(q,K.changed(ys,i,n)) == H.read(q,ys) : Nat}:
  +base = C.prepared(ys,i)
  +mid = K.stored(ys,i,n)
  +word = M.bits(mid,i)
  Equal.trans(Nat,H.read(q,K.changed(ys,i,n)),H.read(q,mid),H.read(q,ys),
    marks(q,mid,i,F.marked_word(21n,word),deep_seen(q,safe),deep_mark(q,word,safe)),
    Equal.trans(Nat,H.read(q,mid),H.read(q,base),H.read(q,ys),column(q,base,i,n,safe),H.prepared(q,ys,i,deep_seen(q,safe))))
