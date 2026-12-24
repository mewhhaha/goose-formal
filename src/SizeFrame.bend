import Base
import ./Mask.bend as K
import ./MaskPacking.bend as P
import ./Bits.bend as B
import ./Bounds.bend as A
import ./MemoRows.bend as M
import ./MemoInsert.bend as I
import ./SizeClass.bend as D
import ./TwoBits.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z

# Observe the number of types, a cell outside the two memo columns, the
# charge for a matching width or frame cache entry, or a stored answer
# that a record ends in a growing tail.
type Probe is Data:
  Count{}
  Cell{row: Nat,key: Nat}
  Width{row: Nat}
  Frame{row: Nat}
  Tail{row: Nat}

# Whether one bit of a cache word is set under the right tag.
def gate(+key: Nat,+bit: Nat,+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,24n),key),B.test(bit,S.cell(row,25n)))

def read(q: Probe,+ys: List<&2,List<&2,Nat>>) -> Nat:
  match q:
    case Count{}: S.rows(ys)
    case Width{+j}: S.region_cached(S.WidthColumns{24n,25n,20n,27n},S.row_at(ys,j),j)
    case Cell{i,k}: S.cell(S.row_at(ys,i),k)
    case Frame{+j}: Bool.pick(Nat,gate(B.low(32n,j),21n,S.row_at(ys,j)),S.frame_size(S.cell(S.row_at(ys,j),26n)),0n)
    case Tail{+j}: Bool.pick(Nat,gate(B.low(32n,j),25n,S.row_at(ys,j)),1n,0n)

def Apart(j: Nat,k: Nat) -> Type:
  A.Truth(Nat.is_ne(j,k))

def Stable(q: Probe) -> Type:
  match q:
    case Count{}: Unit
    case Width{_}: Empty
    case Frame{_}: Empty
    case Tail{_}: Empty
    case Cell{i,+k}: Apart(k,24n) & Apart(k,25n)

def Held(q: Probe,old: Nat,r: D.Reply) -> Type:
  match r:
    case D.Failed{}: Unit
    case D.Sized{c,ys}: {read(q,ys) == old : Nat}

def preserve(+j: Nat,+k: Nat,+row: List<&2,Nat>,+v: Nat,apart: Apart(j,k)) ->
  {S.cell(S.set_cell(row,k,v),j) == S.cell(row,j) : Nat}:
  match j k row:
    case 0n 0n _: match apart:
    case 0n 1n+n Nil{}: {==}
    case 0n 1n+n h <> t: {==}
    case 1n+n 0n Nil{}: {==}
    case 1n+n 0n h <> t: {==}
    case 1n+n 1n+m Nil{}: preserve(n,m,Nil{},v,apart)
    case 1n+n 1n+m h <> t: preserve(n,m,t,v,apart)

def field(+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,+j: Nat,+k: Nat,+v: Nat,apart: Apart(j,k)) ->
  {S.cell(S.row_at(S.replaced(ys,i,k,v),n),j) == S.cell(S.row_at(ys,n),j) : Nat}:
  match ys i n:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: preserve(j,k,h,v,apart)
    case h <> t 0n 1n+m: {==}
    case h <> t 1n+l 0n: {==}
    case h <> t 1n+l 1n+m: field(t,l,m,j,k,v,apart)

def tag(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,safe: Stable(q)) ->
  {read(q,S.replaced(ys,i,24n,v)) == read(q,ys) : Nat}:
  match q:
    case Width{_}: match safe:
    case Frame{_}: match safe:
    case Tail{_}: match safe:
    case Count{}: M.length(ys,i,24n,v)
    case Cell{n,k}:
      (a,b) = safe
      field(ys,i,n,k,24n,v,a)

def bits(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,safe: Stable(q)) ->
  {read(q,S.replaced(ys,i,25n,v)) == read(q,ys) : Nat}:
  match q:
    case Width{_}: match safe:
    case Frame{_}: match safe:
    case Tail{_}: match safe:
    case Count{}: M.length(ys,i,25n,v)
    case Cell{n,k}:
      (a,b) = safe
      field(ys,i,n,k,25n,v,b)

def stable(q: Probe) -> Bool:
  match q:
    case Width{_}: False{}
    case Frame{_}: False{}
    case Tail{_}: False{}
    case Count{}: True{}
    case Cell{i,+k}: Bool.and(Nat.is_ne(k,24n),Nat.is_ne(k,25n))

def pair(a: Bool,b: Bool,yes: A.Truth(Bool.and(a,b))) -> A.Truth(a) & A.Truth(b):
  match a:
    case True{}: (Unit{},yes)
    case False{}: match yes:

def convert(+q: Probe,ok: {stable(q) == True{} : Bool}) -> Stable(q):
  match q:
    case Count{}: Unit{}
    case Width{_}: %Equal.sym(Bool,False{},True{},ok) : A.Truth(_) Unit{}
    case Frame{_}: %Equal.sym(Bool,False{},True{},ok) : A.Truth(_) Unit{}
    case Tail{_}: %Equal.sym(Bool,False{},True{},ok) : A.Truth(_) Unit{}
    case Cell{i,+k}:
      pair(Nat.is_ne(k,24n),Nat.is_ne(k,25n),
        (%Equal.sym(Bool,stable(Cell{i,k}),True{},ok) : A.Truth(_) Unit{}))

def choose(+q: Probe,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+miss: Bool,
           same: {read(q,zs) == read(q,ys) : Nat}) ->
  {read(q,Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys)) == read(q,ys) : Nat}:
  match miss:
    case True{}: same
    case False{}: {==}

# Each two-bit update leaves the old top part of the word intact.
# Width uses flag 20, above both the class (0-1) and image (2-3).
def next_bit(+k: Nat,+b: Bool,+tail: List<&2,Bool>) ->
  {B.test(1n+k,B.value(b <> tail)) == B.test(k,B.value(tail)) : Bool}:
  %Equal.sym(Nat,B.value(b <> tail),B.push(b,B.value(tail)),B.prepend(b,tail)) :
    {B.test(1n+k,_) == B.test(k,B.value(tail)) : Bool}
  %K.rest(b,B.value(tail)) : {B.test(1n+k,B.push(b,B.value(tail))) == B.test(k,_) : Bool}
  {==}

def upper(+k: Nat,+more: Nat,+x: Nat) -> List<&2,Bool>:
  +n = Nat.add(k,1n+more)
  B.union(B.digits(n,x),B.digits(n,0n))

def upper_bit(+k: Nat,+more: Nat,+x: Nat) ->
  {B.test(k,B.value(upper(k,more,x))) == B.test(k,x) : Bool}:
  match k:
    case 0n:
      +b = Bool.or(B.odd(x),False{})
      +t = B.union(B.digits(more,B.half(x)),B.digits(more,0n))
      %Equal.sym(Nat,B.value(b <> t),B.push(b,B.value(t)),B.prepend(b,t)) :
        {B.odd(_) == B.odd(x) : Bool}
      Equal.trans(Bool,B.odd(B.push(b,B.value(t))),b,B.odd(x),K.low_bit(b,B.value(t)),P.retain(B.odd(x)))
    case 1n+ +n:
      +b = Bool.or(B.odd(x),False{})
      +t = upper(n,more,B.half(x))
      Equal.trans(Bool,B.test(1n+n,B.value(upper(1n+n,more,x))),B.test(n,B.value(t)),B.test(n,B.half(x)),
        next_bit(n,b,t),upper_bit(n,more,B.half(x)))

def outer_bit(+k: Nat,+n: Nat,+more: Nat,+x: Nat,+v: Nat,small: {B.half(B.half(v)) == 0n : Nat}) ->
  {B.test(Nat.add(k,2n+n),B.value(U.patch(Nat.add(k,2n+Nat.add(n,1n+more)),k,x,v))) ==
   B.test(Nat.add(k,2n+n),x) : Bool}:
  match k:
    case 0n:
      +rest = B.half(B.half(x))
      +t = upper(n,more,rest)
      +b = B.odd(B.half(v))
      +a = B.odd(v)
      +width = Nat.add(n,1n+more)
      %Equal.sym(Nat,B.half(B.half(v)),0n,small) :
        {B.test(2n+n,B.value(a <> b <> B.union(B.digits(width,rest),B.digits(width,_)))) == B.test(2n+n,x) : Bool}
      Equal.trans(Bool,B.test(2n+n,B.value(a <> b <> t)),B.test(1n+n,B.value(b <> t)),B.test(n,rest),
        next_bit(1n+n,a,b <> t),Equal.trans(Bool,B.test(1n+n,B.value(b <> t)),B.test(n,B.value(t)),B.test(n,rest),
          next_bit(n,b,t),upper_bit(n,more,rest)))
    case 1n+ +m:
      +tail = U.patch(Nat.add(m,2n+Nat.add(n,1n+more)),m,B.half(x),v)
      +bit = Nat.add(m,2n+n)
      Equal.trans(Bool,B.test(1n+bit,B.value(B.odd(x) <> tail)),B.test(bit,B.value(tail)),B.test(bit,B.half(x)),
        next_bit(bit,B.odd(x),tail),outer_bit(m,n,more,B.half(x),v,small))

def high_bit(+k: Nat,+n: Nat,+x: Nat,+v: Nat,small: {B.half(B.half(v)) == 0n : Nat}) ->
  {B.test(Nat.add(k,2n+n),B.value(U.patch(Nat.add(k,2n+Nat.add(n,12n)),k,x,v))) ==
   B.test(Nat.add(k,2n+n),x) : Bool}:
  outer_bit(k,n,11n,x,v,small)

def charge(+key: Nat,+row: List<&2,Nat>) -> Nat:
  Bool.pick(Nat,Bool.and(Nat.is_eq(S.cell(row,24n),key),B.test(20n,S.cell(row,25n))),
    S.region_charge(S.cell(row,27n)),0n)

def stored(k: Nat,+row: List<&2,Nat>,+v: Nat) ->
  {S.cell(S.set_cell(row,k,v),k) == v : Nat}:
  match k row:
    case 0n Nil{}: {==}
    case 0n _ <> _: {==}
    case 1n+n Nil{}: stored(n,Nil{},v)
    case 1n+n _ <> t: stored(n,t,v)

def flags(+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+key: Nat,+v: Nat,
          same: {B.test(20n,v) == B.test(20n,M.bits(ys,i)) : Bool}) ->
  {charge(key,S.row_at(S.replaced(ys,i,25n,v),j)) == charge(key,S.row_at(ys,j)) : Nat}:
  match ys i j:
    case Nil{} _ _: {==}
    case +r <> _ 0n 0n:
      +out = S.set_cell(r,25n,v)
      +t = Nat.is_eq(S.cell(out,24n),key)
      +h = B.test(20n,S.cell(out,25n))
      %preserve(24n,25n,r,v,Unit{}) :
        {charge(key,out) == Bool.pick(Nat,Bool.and(Nat.is_eq(_,key),B.test(20n,S.cell(r,25n))),S.region_charge(S.cell(r,27n)),0n) : Nat}
      %same :
        {charge(key,out) == Bool.pick(Nat,Bool.and(t,_),S.region_charge(S.cell(r,27n)),0n) : Nat}
      %stored(25n,r,v) :
        {charge(key,out) == Bool.pick(Nat,Bool.and(t,B.test(20n,_)),S.region_charge(S.cell(r,27n)),0n) : Nat}
      %preserve(27n,25n,r,v,Unit{}) :
        {charge(key,out) == Bool.pick(Nat,Bool.and(t,h),S.region_charge(_),0n) : Nat}
      {==}
    case _ <> _ 0n 1n+_: {==}
    case _ <> _ 1n+_ 0n: {==}
    case _ <> +t 1n+ +a 1n+ +b: flags(t,a,b,key,v,same)

# A stale cache already contributes zero, even if its old flag was set.
# Replacing the tag and clearing all the flags cannot create a width hit.
def empty(+test: Bool,+w: Nat) ->
  {Bool.pick(Nat,Bool.and(test,False{}),w,0n) == 0n : Nat}:
  match test:
    case True{}: {==}
    case False{}: {==}

def negative(+t: Bool,stale: {Bool.not(t) == True{} : Bool}) -> {t == False{} : Bool}:
  match t:
    case True{}: Equal.sym(Bool,False{},True{},stale)
    case False{}: {==}

def clean_row(+row: List<&2,Nat>,+key: Nat,+miss: Bool,
              stale: {Nat.is_ne(S.cell(row,24n),key) == miss : Bool}) ->
  {charge(key,Bool.pick(List<&2,Nat>,miss,S.set_cell(S.set_cell(row,24n,key),25n,0n),row)) ==
   charge(key,row) : Nat}:
  match miss:
    case False{}: {==}
    case True{}:
      +a = S.set_cell(row,24n,key)
      +b = S.set_cell(a,25n,0n)
      +test = Nat.is_eq(S.cell(b,24n),key)
      +w = S.region_charge(S.cell(b,27n))
      +t = Nat.is_eq(S.cell(row,24n),key)
      %Equal.sym(Bool,t,False{},negative(t,stale)) :
        {charge(key,b) == Bool.pick(Nat,Bool.and(_,B.test(20n,S.cell(row,25n))),S.region_charge(S.cell(row,27n)),0n) : Nat}
      %Equal.sym(Nat,S.cell(b,25n),0n,stored(25n,a,0n)) :
        {Bool.pick(Nat,Bool.and(test,B.test(20n,_)),w,0n) == 0n : Nat}
      empty(test,w)

def clean(+miss: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Nat,+b: Nat,
          stale: {Nat.is_ne(M.tag(ys,i),a) == miss : Bool},
          agree: @+same: {i == j : Nat} -> {a == b : Nat}) ->
  {charge(b,S.row_at(Bool.pick(List<&2,List<&2,Nat>>,miss,M.reset(ys,i,a),ys),j)) ==
   charge(b,S.row_at(ys,j)) : Nat}:
  match miss ys i j:
    case False{} _ _ _: {==}
    case True{} Nil{} _ _: {==}
    case True{} +r <> _ 0n 0n:
      %agree({==}) : {charge(_,S.set_cell(S.set_cell(r,24n,a),25n,0n)) == charge(_,r) : Nat}
      clean_row(r,a,True{},stale)
    case True{} _ <> _ 0n 1n+_: {==}
    case True{} _ <> _ 1n+_ 0n: {==}
    case True{} _ <> +t 1n+ +x 1n+ +y:
      clean(True{},t,x,y,a,b,stale,+same => agree(%same : {1n+x == 1n+_ : Nat} {==}))



# The same two steps for one bit of any other cache entry.
def gated(+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+key: Nat,+bit: Nat,+v: Nat,
          same: {B.test(bit,v) == B.test(bit,M.bits(ys,i)) : Bool}) ->
  {gate(key,bit,S.row_at(S.replaced(ys,i,25n,v),j)) == gate(key,bit,S.row_at(ys,j)) : Bool}:
  match ys i j:
    case Nil{} _ _: {==}
    case +r <> _ 0n 0n:
      +out = S.set_cell(r,25n,v)
      %preserve(24n,25n,r,v,Unit{}) :
        {gate(key,bit,out) == Bool.and(Nat.is_eq(_,key),B.test(bit,S.cell(r,25n))) : Bool}
      %same : {gate(key,bit,out) == Bool.and(Nat.is_eq(S.cell(out,24n),key),_) : Bool}
      %stored(25n,r,v) : {gate(key,bit,out) == Bool.and(Nat.is_eq(S.cell(out,24n),key),B.test(bit,_)) : Bool}
      {==}
    case _ <> _ 0n 1n+_: {==}
    case _ <> _ 1n+_ 0n: {==}
    case _ <> +t 1n+ +a 1n+ +b: gated(t,a,b,key,bit,v,same)

def nothing(bit: Nat) -> {B.test(bit,0n) == False{} : Bool}:
  match bit:
    case 0n: {==}
    case 1n+n: nothing(n)

def never(+a: Bool) -> {Bool.and(a,False{}) == False{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def reset_gate(+row: List<&2,Nat>,+key: Nat,+bit: Nat,+miss: Bool,
               stale: {Nat.is_ne(S.cell(row,24n),key) == miss : Bool}) ->
  {gate(key,bit,Bool.pick(List<&2,Nat>,miss,S.set_cell(S.set_cell(row,24n,key),25n,0n),row)) == gate(key,bit,row) : Bool}:
  match miss:
    case False{}: {==}
    case True{}:
      +a = S.set_cell(row,24n,key)
      +b = S.set_cell(a,25n,0n)
      +test = Nat.is_eq(S.cell(b,24n),key)
      +t = Nat.is_eq(S.cell(row,24n),key)
      %Equal.sym(Bool,t,False{},negative(t,stale)) : {gate(key,bit,b) == Bool.and(_,B.test(bit,S.cell(row,25n))) : Bool}
      %Equal.sym(Nat,S.cell(b,25n),0n,stored(25n,a,0n)) : {Bool.and(test,B.test(bit,_)) == False{} : Bool}
      %Equal.sym(Bool,B.test(bit,0n),False{},nothing(bit)) : {Bool.and(test,_) == False{} : Bool}
      never(test)

def cleaned(+miss: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Nat,+b: Nat,+bit: Nat,
            stale: {Nat.is_ne(M.tag(ys,i),a) == miss : Bool},agree: @+same: {i == j : Nat} -> {a == b : Nat}) ->
  {gate(b,bit,S.row_at(Bool.pick(List<&2,List<&2,Nat>>,miss,M.reset(ys,i,a),ys),j)) == gate(b,bit,S.row_at(ys,j)) : Bool}:
  match miss ys i j:
    case False{} _ _ _: {==}
    case True{} Nil{} _ _: {==}
    case True{} +r <> _ 0n 0n:
      %agree({==}) : {gate(_,bit,S.set_cell(S.set_cell(r,24n,a),25n,0n)) == gate(_,bit,r) : Bool}
      reset_gate(r,a,bit,True{},stale)
    case True{} _ <> _ 0n 1n+_: {==}
    case True{} _ <> _ 1n+_ 0n: {==}
    case True{} _ <> +t 1n+ +x 1n+ +y:
      cleaned(True{},t,x,y,a,b,bit,stale,+same => agree(%same : {1n+x == 1n+_ : Nat} {==}))

# A raw write to a tag or a flags column need not preserve Width.
# The paired update is stronger than either individual store.
def observable(q: Probe) -> Bool:
  match q:
    case Width{_}: True{}
    case Frame{_}: True{}
    case Tail{_}: True{}
    case Count{}: True{}
    case Cell{i,+k}: Bool.and(Nat.is_ne(k,24n),Nat.is_ne(k,25n))

def accepted(+q: Probe,ok: {stable(q) == True{} : Bool}) -> {observable(q) == True{} : Bool}:
  match q:
    case Width{_}: {==}
    case Frame{_}: {==}
    case Tail{_}: {==}
    case Count{}: ok
    case Cell{_,_}: ok

def revised(+ys: List<&2,List<&2,Nat>>,+i: Nat,v: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(M.clean(ys,i,B.low(32n,i)),i,25n,v)

def plain(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,
          +safe: {stable(q) == True{} : Bool}) ->
  {read(q,revised(ys,i,v)) == read(q,ys) : Nat}:
  +key = B.low(32n,i)
  +a = S.replaced(ys,i,24n,key)
  +b = M.reset(ys,i,key)
  +z = M.clean(ys,i,key)
  Equal.trans(Nat,read(q,revised(ys,i,v)),read(q,z),read(q,ys),bits(q,z,i,v,convert(q,safe)),
    choose(q,ys,b,Nat.is_ne(M.tag(ys,i),key),
      Equal.trans(Nat,read(q,b),read(q,a),read(q,ys),bits(q,a,i,0n,convert(q,safe)),tag(q,ys,i,key,convert(q,safe)))))

# The bit of its own cache entry is all that a probe asks of a new word.
def Needs(q: Probe,+new: Nat,+old: Nat) -> Type:
  match q:
    case Count{}: Unit
    case Cell{_,_}: Unit
    case Width{_}: {B.test(20n,new) == B.test(20n,old) : Bool}
    case Frame{_}: {B.test(21n,new) == B.test(21n,old) : Bool}
    case Tail{_}: {B.test(25n,new) == B.test(25n,old) : Bool}

def bit_kept(+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+bit: Nat,+v: Nat,
             same: {B.test(bit,v) == B.test(bit,M.bits(M.clean(ys,i,B.low(32n,i)),i)) : Bool}) ->
  {gate(B.low(32n,j),bit,S.row_at(revised(ys,i,v),j)) == gate(B.low(32n,j),bit,S.row_at(ys,j)) : Bool}:
  +a = B.low(32n,i)
  +b = B.low(32n,j)
  +base = M.clean(ys,i,a)
  Equal.trans(Bool,gate(b,bit,S.row_at(revised(ys,i,v),j)),gate(b,bit,S.row_at(base,j)),gate(b,bit,S.row_at(ys,j)),
    gated(base,i,j,b,bit,v,same),cleaned(Nat.is_ne(M.tag(ys,i),a),ys,i,j,a,b,bit,{==},+eq => %eq : {a == B.low(32n,_) : Nat} {==}))

def picked(+a: Bool,+b: Bool,+x: Nat,+y: Nat,test: {a == b : Bool},value: {x == y : Nat}) ->
  {Bool.pick(Nat,a,x,0n) == Bool.pick(Nat,b,y,0n) : Nat}:
  %test : {Bool.pick(Nat,a,x,0n) == Bool.pick(Nat,_,y,0n) : Nat}
  %value : {Bool.pick(Nat,a,x,0n) == Bool.pick(Nat,a,_,0n) : Nat}
  {==}

def charged(+x: Nat,+y: Nat,same: {x == y : Nat}) -> {S.frame_size(x) == S.frame_size(y) : Nat}:
  %same : {S.frame_size(x) == S.frame_size(_) : Nat}
  {==}

# Cleaning a row under its new tag drops nothing that a probe could see.
def cleared(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ok: {stable(q) == True{} : Bool}) ->
  {read(q,M.clean(ys,i,B.low(32n,i))) == read(q,ys) : Nat}:
  +key = B.low(32n,i)
  +a = S.replaced(ys,i,24n,key)
  +b = M.reset(ys,i,key)
  choose(q,ys,b,Nat.is_ne(M.tag(ys,i),key),
    Equal.trans(Nat,read(q,b),read(q,a),read(q,ys),bits(q,a,i,0n,convert(q,ok)),tag(q,ys,i,key,convert(q,ok))))

def prepared(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+safe: {observable(q) == True{} : Bool}) ->
  {read(q,M.clean(ys,i,B.low(32n,i))) == read(q,ys) : Nat}:
  match q:
    case Count{}: cleared(Count{},ys,i,{==})
    case Cell{+j,+k}: cleared(Cell{j,k},ys,i,safe)
    case Width{+j}:
      +a = B.low(32n,i)
      clean(Nat.is_ne(M.tag(ys,i),a),ys,i,j,a,B.low(32n,j),{==},+eq => %eq : {a == B.low(32n,_) : Nat} {==})
    case Frame{+j}:
      +a = B.low(32n,i)
      +new = S.row_at(M.clean(ys,i,a),j)
      +old = S.row_at(ys,j)
      picked(gate(B.low(32n,j),21n,new),gate(B.low(32n,j),21n,old),S.frame_size(S.cell(new,26n)),S.frame_size(S.cell(old,26n)),
        cleaned(Nat.is_ne(M.tag(ys,i),a),ys,i,j,a,B.low(32n,j),21n,{==},+eq => %eq : {a == B.low(32n,_) : Nat} {==}),
        charged(S.cell(new,26n),S.cell(old,26n),cleared(Cell{j,26n},ys,i,{==})))
    case Tail{+j}:
      +a = B.low(32n,i)
      picked(gate(B.low(32n,j),25n,S.row_at(M.clean(ys,i,a),j)),gate(B.low(32n,j),25n,S.row_at(ys,j)),1n,1n,
        cleaned(Nat.is_ne(M.tag(ys,i),a),ys,i,j,a,B.low(32n,j),25n,{==},+eq => %eq : {a == B.low(32n,_) : Nat} {==}),{==})

def update(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,
           safe: {observable(q) == True{} : Bool},same: Needs(q,v,M.bits(M.clean(ys,i,B.low(32n,i)),i))) ->
  {read(q,revised(ys,i,v)) == read(q,ys) : Nat}:
  match q:
    case Count{}: plain(Count{},ys,i,v,safe)
    case Cell{+j,+k}: plain(Cell{j,k},ys,i,v,safe)
    case Width{+j}:
      +a = B.low(32n,i)
      +b = B.low(32n,j)
      +base = M.clean(ys,i,a)
      +q : Probe = Width{j}
      Equal.trans(Nat,read(q,revised(ys,i,v)),read(q,base),read(q,ys),
        flags(base,i,j,b,v,same),
        clean(Nat.is_ne(M.tag(ys,i),a),ys,i,j,a,b,{==},+eq => %eq : {a == B.low(32n,_) : Nat} {==}))
    case Frame{+j}:
      +new = S.row_at(revised(ys,i,v),j)
      +old = S.row_at(ys,j)
      picked(gate(B.low(32n,j),21n,new),gate(B.low(32n,j),21n,old),S.frame_size(S.cell(new,26n)),S.frame_size(S.cell(old,26n)),
        bit_kept(ys,i,j,21n,v,same),charged(S.cell(new,26n),S.cell(old,26n),plain(Cell{j,26n},ys,i,v,{==})))
    case Tail{+j}:
      picked(gate(B.low(32n,j),25n,S.row_at(revised(ys,i,v),j)),gate(B.low(32n,j),25n,S.row_at(ys,j)),1n,1n,
        bit_kept(ys,i,j,25n,v,same),{==})

def small(+c: D.Class) -> {B.half(B.half(1n+D.size(c))) == 0n : Nat}:
  match c:
    case D.Class0{}: {==}
    case D.Class1{}: {==}
    case D.Class2{}: {==}

def classed(+q: Probe,+old: Nat,+c: D.Class) -> Needs(q,B.value(U.patch(32n,0n,old,1n+D.size(c))),old):
  match q:
    case Count{}: Unit{}
    case Cell{_,_}: Unit{}
    case Width{_}: high_bit(0n,18n,old,1n+D.size(c),small(c))
    case Frame{_}: outer_bit(0n,19n,10n,old,1n+D.size(c),small(c))
    case Tail{_}: outer_bit(0n,23n,6n,old,1n+D.size(c),small(c))

def published(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,
              safe: {observable(q) == True{} : Bool}) ->
  {read(q,D.changed(ys,i,c)) == read(q,ys) : Nat}:
  +old = M.bits(M.clean(ys,i,B.low(32n,i)),i)
  +code : Nat = 1n+D.size(c)
  update(q,ys,i,B.value(U.patch(32n,0n,old,code)),safe,classed(q,old,c))

def changed(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,
            safe: {stable(q) == True{} : Bool}) ->
  {read(q,D.changed(ys,i,c)) == read(q,ys) : Nat}:
  published(q,ys,i,c,accepted(q,safe))

def keep(+q: Probe,+old: Nat,+test: Bool,+yes: D.Reply,+no: D.Reply,l: Held(q,old,yes),r: Held(q,old,no)) ->
  Held(q,old,Bool.pick(D.Reply,test,yes,no)):
  match test:
    case True{}: l
    case False{}: r

def write(+q: Probe,+old: Nat,+i: Nat,+r: D.Reply,safe: {observable(q) == True{} : Bool},held: Held(q,old,r)) ->
  Held(q,old,D.write(i,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +z = D.changed(ys,i,c)
      keep(q,old,Nat.is_lt(i,S.rows(ys)),D.Sized{c,z},D.Failed{},
        Equal.trans(Nat,read(q,z),read(q,ys),old,published(q,ys,i,c,safe),held),Unit{})

def override(+q: Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,held: Held(q,old,r)) ->
  Held(q,old,D.override(xs,i,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +held : {read(q,ys) == old : Nat} = held
      +row = S.row_at(ys,i)
      +d = S.cell(row,3n)
      +active = Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d))
      +promoted = Bool.pick(D.Class,D.root(S.row_at(xs,d)),D.Class2{},c)
      +in_range = Nat.is_lt(d,S.rows(xs))
      +inside = Nat.is_lt(i,S.rows(ys))
      +changed = Bool.pick(D.Reply,in_range,D.Sized{promoted,ys},D.Failed{})
      +simple : D.Reply = D.Sized{c,ys}
      +branch = Bool.pick(D.Reply,active,changed,simple)
      keep(q,old,Nat.is_eq(D.size(c),0n),simple,Bool.pick(D.Reply,inside,branch,D.Failed{}),held,
        keep(q,old,inside,branch,D.Failed{},
          keep(q,old,active,changed,simple,
            keep(q,old,in_range,D.Sized{promoted,ys},D.Failed{},held,Unit{}),held),Unit{}))

def hit(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,+hit: Maybe<&2,D.Class>,
        safe: {observable(q) == True{} : Bool},held: Held(q,read(q,ys),r)) ->
  Held(q,read(q,ys),D.select(hit,ys,i,r)):
  match hit:
    case Some{c}: {==}
    case None{}: write(q,read(q,ys),i,r,safe,held)

def decide(+q: Probe,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+action: D.Decision,
           ih: @+j: D.Cursor -> @+a: D.Class -> Held(q,read(q,ys),D.run(s,p,xs,ys,j,a))) ->
  Held(q,read(q,ys),D.decide(xs,ys,i,action,+j => +a => D.run(s,p,xs,ys,j,a))):
  match action:
    case D.Direct{c}: {==}
    case D.Fields{+j,+a}:
      override(q,read(q,ys),xs,i,D.run(s,p,xs,ys,j,a),ih(j,a))

def query(+q: Probe,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,safe: {observable(q) == True{} : Bool},
          ih: @+j: D.Cursor -> @+a: D.Class -> Held(q,read(q,ys),D.run(s,p,xs,ys,j,a))) ->
  Held(q,read(q,ys),D.query(p,xs,ys,i,+j => +a => D.run(s,p,xs,ys,j,a))):
  +kind = D.choose(xs,S.row_at(ys,i))
  +old = read(q,ys)
  +stored = D.lookup(ys,i)
  +answer = D.decide(xs,ys,i,kind,+j => +a => D.run(s,p,xs,ys,j,a))
  +r = D.select(stored,ys,i,answer)
  +test = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  keep(q,old,Cmp.is_lt(Z.compare(i,0n)),D.Sized{D.Class0{},ys},Bool.pick(D.Reply,test,r,D.Failed{}),{==},
    keep(q,old,test,r,D.Failed{},hit(q,ys,i,answer,stored,safe,decide(q,s,p,xs,ys,i,kind,ih)),Unit{}))

def join(+q: Probe,+old: Nat,+a: D.Class,+r: D.Reply,ok: Held(q,old,r)) ->
  Held(q,old,D.join(a,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{c,ys}: ok

def onward(+q: Probe,+old: Nat,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           +row: List<&2,Nat>,+r: D.Reply,ok: Held(q,old,r),
           ih: @+ys: List<&2,List<&2,Nat>> -> @+j: D.Cursor -> @+a: D.Class ->
             Held(q,read(q,ys),D.run(s,p,xs,ys,j,a))) ->
  Held(q,old,D.onward(r,row,+ys => +j => +a => D.run(s,p,xs,ys,j,a))):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +j : D.Cursor = D.At{D.wide(row,6n)}
      %ok : Held(q,_,D.run(s,p,xs,ys,j,c))
      ih(ys,j,c)

def visit(+q: Probe,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,
          ih: @+i: Nat -> Held(q,read(q,ys),D.run(sub,p,xs,ys,D.At{i},D.Class0{})),
          next: @+zs: List<&2,List<&2,Nat>> -> @+j: D.Cursor -> @+level: D.Class ->
            Held(q,read(q,zs),D.run(rest,p,xs,zs,j,level))) ->
  Held(q,read(q,ys),D.run(S.Visit{sub,rest},p,xs,ys,at,a)):
  match at:
    case D.Outside{}: Unit{}
    case D.NoFields{}: {==}
    case D.At{+i}:
      +old = read(q,ys)
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +child = D.run(sub,p,xs,ys,D.At{k},D.Class0{})
      +skip : D.Reply = D.Sized{a,ys}
      +test = D.active(row)
      +change = Bool.pick(D.Reply,test,D.join(a,child),skip)
      +r = D.onward(change,row,+zs => +j => +level => D.run(rest,p,xs,zs,j,level))
      +inside = Nat.is_lt(i,S.rows(xs))
      keep(q,old,D.nonnegative(i),Bool.pick(D.Reply,inside,r,D.Failed{}),skip,
        keep(q,old,inside,r,D.Failed{},
          onward(q,old,rest,p,xs,row,change,
            keep(q,old,test,D.join(a,child),skip,join(q,old,a,child,ih(k)),{==}),next),Unit{}),{==})

def observe(+s: S.Schedule,+q: Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,+safe: {observable(q) == True{} : Bool}) ->
  Held(q,read(q,ys),D.run(s,p,xs,ys,at,a)):
  match s:
    case S.NoChild{}: Unit{}
    case S.Exhausted{}: Unit{}
    case S.Query{+fields}:
      match at:
        case D.At{+i}: query(q,fields,p,xs,ys,i,safe,+j => +seed => observe(fields,q,p,xs,ys,j,seed,safe))
        case D.NoFields{}: Unit{}
        case D.Outside{}: Unit{}
    case S.Visit{+sub,+rest}:
      visit(q,sub,rest,p,xs,ys,at,a,+i => observe(sub,q,p,xs,ys,D.At{i},D.Class0{},safe),
        +out => +j => +level => observe(rest,q,p,xs,out,j,level,safe))

def frame(+s: S.Schedule,+q: Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,+safe: {stable(q) == True{} : Bool}) ->
  Held(q,read(q,ys),D.run(s,p,xs,ys,at,a)):
  observe(s,q,p,xs,ys,at,a,accepted(q,safe))
