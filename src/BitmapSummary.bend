import Base
import ./BitmapMask.bend as M
import ./Bits.bend as B
import ./Bounds.bend as A
import ./MaskPacking.bend as P
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Trailing.bend as T

def word(xs: List<&2,List<&2,Nat>>,i: Nat) -> Nat:
  S.cell(S.row_at(xs,i),0n)

def base(g: Nat) -> Nat:
  B.shift(6n,g)

def found(g: Nat,v: Nat) -> Nat:
  Nat.add(base(g),S.trailing(64n,v))

def live(+xs: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(Nat.is_lt(i,S.rows(xs)),Nat.is_ne(word(xs,i),0n))

def flags(xs: List<&2,List<&2,Nat>>,g: Nat) -> List<&2,Bool>:
  S.bitmap_flags(64n,xs,base(g))

def truth(+b: Bool,ok: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_) Unit{}

def yes(+b: Bool,ok: A.Truth(b)) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def no(+b: Bool,ok: A.Truth(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case True{}: match ok:
    case False{}: {==}

def head(a: Bool,b: Bool,ok: A.Truth(Bool.and(a,b))) -> A.Truth(a):
  match a:
    case True{}: Unit{}
    case False{}: match ok:

def tail(a: Bool,b: Bool,ok: A.Truth(Bool.and(a,b))) -> A.Truth(b):
  match a:
    case True{}: ok
    case False{}: match ok:

# Extract one row of the independently checked directory. Each entry
# covers exactly 64 slots, with out-of-table slots contributing false.
def more(+xs: List<&2,List<&2,Nat>>,+y: List<&2,Nat>,+rest: List<&2,List<&2,Nat>>,+g: Nat,
         ok: A.Truth(S.bitmap_groups(xs,y <> rest,g))) -> A.Truth(S.bitmap_groups(xs,rest,1n+g)):
  +same = Nat.is_eq(S.cell(y,0n),B.value(flags(xs,g)))
  +next = S.bitmap_groups(xs,rest,1n+g)
  tail(same,next,tail(Nat.is_lt(base(g),S.rows(xs)),Bool.and(same,next),ok))

def entry(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+start: Nat,+i: Nat,
          ok: A.Truth(S.bitmap_groups(xs,ys,start)),inside: Z.Below(i,S.rows(ys))) ->
  {word(ys,i) == B.value(flags(xs,Nat.add(i,start))) : Nat}:
  match ys i:
    case Nil{} _:
      Empty.absurd({word([],i) == B.value(flags(xs,Nat.add(i,start))) : Nat},B.impossible(i,inside))
    case +y <> +rest 0n:
      +v = S.cell(y,0n)
      +bits = B.value(flags(xs,start))
      +same = Nat.is_eq(v,bits)
      +next = S.bitmap_groups(xs,rest,1n+start)
      Q.identical(v,bits,head(same,next,tail(Nat.is_lt(base(start),S.rows(xs)),Bool.and(same,next),ok)))
    case +y <> +rest 1n++j:
      %A.right_succ(j,start) : {word(rest,j) == B.value(flags(xs,_)) : Nat}
      entry(xs,rest,1n+start,j,more(xs,y,rest,start,ok),inside)

def packed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
           ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys))) ->
  {word(ys,g) == B.value(flags(xs,g)) : Nat}:
  %A.right_zero(g) : {word(ys,g) == B.value(flags(xs,_)) : Nat}
  entry(xs,ys,0n,g,truth(S.bitmap_groups(xs,ys,0n),ok),inside)

def digits(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
           ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys))) ->
  {B.digits(64n,word(ys,g)) == flags(xs,g) : List<&2,Bool>}:
  %Equal.sym(Nat,word(ys,g),B.value(flags(xs,g)),packed(xs,ys,g,ok,inside)) :
    {B.digits(64n,_) == flags(xs,g) : List<&2,Bool>}
  P.digits_value(flags(xs,g))

def width(n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat) ->
  {B.width(S.bitmap_flags(n,xs,i)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n++k:
      %width(k,xs,1n+i) : {1n+B.width(S.bitmap_flags(k,xs,1n+i)) == 1n+_ : Nat}
      {==}

def packed_fits(+n: Nat,+bits: List<&2,Bool>,size: {B.width(bits) == n : Nat}) ->
  Z.Below(B.value(bits),Z.weight(n)):
  %size : Z.Below(B.value(bits),Z.weight(_))
  B.bounded(bits)

def fits(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
         ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys))) ->
  Z.Below(word(ys,g),Z.weight(64n)):
  %Equal.sym(Nat,word(ys,g),B.value(flags(xs,g)),packed(xs,ys,g,ok,inside)) :
    Z.Below(_,Z.weight(64n))
  packed_fits(64n,flags(xs,g),width(64n,xs,base(g)))

def later(+x: Nat,+y: Nat,off: {Nat.is_lt(x,y) == False{} : Bool}) ->
  {Nat.is_lt(1n+x,y) == False{} : Bool}:
  match x y:
    case _ 0n: {==}
    case 0n 1n++j: Empty.absurd({Nat.is_lt(1n,1n+j) == False{} : Bool},%off : A.Truth(_) Unit{})
    case 1n+i 1n+j: later(i,j,off)

def beyond(n: Nat,+x: Nat,+y: Nat,off: {Nat.is_lt(x,y) == False{} : Bool}) ->
  {Nat.is_lt(Nat.add(n,x),y) == False{} : Bool}:
  match n:
    case 0n: off
    case 1n++i: later(Nat.add(i,x),y,beyond(i,x,y,off))

# Exhaustion may happen immediately after the masked word, before the
# first summary load, or on the increment following the final group.
def end_at(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+start: Nat,+i: Nat,
           ok: A.Truth(S.bitmap_groups(xs,ys,start)),end: {Nat.is_lt(i,S.rows(ys)) == False{} : Bool}) ->
  {Nat.is_lt(base(Nat.add(i,start)),S.rows(xs)) == False{} : Bool}:
  match ys i:
    case Nil{} _:
      %Equal.sym(Nat,base(Nat.add(i,start)),Nat.add(base(i),base(start)),B.shift_sum(6n,i,start)) :
        {Nat.is_lt(_,S.rows(xs)) == False{} : Bool}
      beyond(base(i),base(start),S.rows(xs),no(Nat.is_lt(base(start),S.rows(xs)),ok))
    case _ <> _ 0n:
      Empty.absurd({Nat.is_lt(base(start),S.rows(xs)) == False{} : Bool},%end : A.Truth(_) Unit{})
    case +y <> +rest 1n++j:
      %A.right_succ(j,start) : {Nat.is_lt(base(_),S.rows(xs)) == False{} : Bool}
      end_at(xs,rest,1n+start,j,more(xs,y,rest,start,ok),end)

def exhausted(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
              ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},end: {Nat.is_lt(g,S.rows(ys)) == False{} : Bool}) ->
  {Nat.is_lt(base(g),S.rows(xs)) == False{} : Bool}:
  %A.right_zero(g) : {Nat.is_lt(base(_),S.rows(xs)) == False{} : Bool}
  end_at(xs,ys,0n,g,truth(S.bitmap_groups(xs,ys,0n),ok),end)

# A bit of the summary corresponds to the actual row in the data
# array, even in the final group. With no row the bit must be clear.
def flag_at(n: Nat,+xs: List<&2,List<&2,Nat>>,+start: Nat,+i: Nat,inside: Z.Below(i,n)) ->
  {B.at(i,S.bitmap_flags(n,xs,start)) == live(xs,Nat.add(start,i)) : Bool}:
  match n i:
    case 0n _:
      Empty.absurd({B.at(i,[]) == live(xs,Nat.add(start,i)) : Bool},B.impossible(i,inside))
    case 1n++m 0n:
      %Equal.sym(Nat,Nat.add(start,0n),start,A.right_zero(start)) :
        {live(xs,start) == live(xs,_) : Bool}
      {==}
    case 1n++m 1n++j:
      %Equal.sym(Nat,Nat.add(start,1n+j),1n+Nat.add(start,j),A.right_succ(start,j)) :
        {B.at(j,S.bitmap_flags(m,xs,1n+start)) == live(xs,_) : Bool}
      flag_at(m,xs,1n+start,j,inside)

def skip_at(k: Nat,+bits: List<&2,Bool>,+i: Nat) ->
  {B.at(i,B.skip(k,bits)) == B.at(Nat.add(k,i),bits) : Bool}:
  match k bits:
    case 0n _: {==}
    case 1n+m Nil{}:
      match i:
        case 0n: {==}
        case 1n+j: {==}
    case 1n+m _ <> rest: skip_at(m,rest,i)

def read(+xs: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,+i: Nat,inside: Z.Below(Nat.add(k,i),64n)) ->
  {B.at(i,B.skip(k,flags(xs,g))) == live(xs,Nat.add(base(g),Nat.add(k,i))) : Bool}:
  Equal.trans(Bool,B.at(i,B.skip(k,flags(xs,g))),B.at(Nat.add(k,i),flags(xs,g)),
    live(xs,Nat.add(base(g),Nat.add(k,i))),skip_at(k,flags(xs,g),i),flag_at(64n,xs,base(g),Nat.add(k,i),inside))

# Keep the word width symbolic while substituting the summary relation.
def rank_bits(+w: Nat,+k: Nat,+x: Nat,+bits: List<&2,Bool>,fit: Z.Below(k,w),
              eq: {B.digits(w,x) == bits : List<&2,Bool>}) ->
  {S.trailing(w,M.clear(w,k,x)) == Nat.add(k,T.first(B.skip(k,bits))) : Nat}:
  %eq : {S.trailing(w,M.clear(w,k,x)) == Nat.add(k,T.first(B.skip(k,_))) : Nat}
  M.first(w,k,x,fit)

def empty_bits(+w: Nat,+k: Nat,+x: Nat,+bits: List<&2,Bool>,fit: Z.Below(k,w),
               eq: {B.digits(w,x) == bits : List<&2,Bool>}) ->
  {Nat.is_eq(M.clear(w,k,x),0n) == B.uniform(False{},B.skip(k,bits)) : Bool}:
  %eq : {Nat.is_eq(M.clear(w,k,x),0n) == B.uniform(False{},B.skip(k,_)) : Bool}
  M.empty(w,k,x,fit)

# Both the first masked group and a later whole group search the list
# of nonempty data words, in order, starting at the retained suffix.
def first(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,
          ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys)),fit: Z.Below(k,64n)) ->
  {S.trailing(64n,M.clear(64n,k,word(ys,g))) == Nat.add(k,T.first(B.skip(k,flags(xs,g)))) : Nat}:
  rank_bits(64n,k,word(ys,g),flags(xs,g),fit,digits(xs,ys,g,ok,inside))

def empty(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,
          ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys)),fit: Z.Below(k,64n)) ->
  {Nat.is_eq(M.clear(64n,k,word(ys,g)),0n) == B.uniform(False{},B.skip(k,flags(xs,g))) : Bool}:
  empty_bits(64n,k,word(ys,g),flags(xs,g),fit,digits(xs,ys,g,ok,inside))

def plain_first(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
                ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys))) ->
  {S.trailing(64n,word(ys,g)) == T.first(flags(xs,g)) : Nat}:
  %digits(xs,ys,g,ok,inside) : {S.trailing(64n,word(ys,g)) == T.first(_) : Nat}
  T.scan(64n,word(ys,g))

def plain_empty(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
                ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys))) ->
  {Nat.is_eq(word(ys,g),0n) == B.uniform(False{},flags(xs,g)) : Bool}:
  %Equal.sym(Nat,word(ys,g),B.value(flags(xs,g)),packed(xs,ys,g,ok,inside)) :
    {Nat.is_eq(_,0n) == B.uniform(False{},flags(xs,g)) : Bool}
  M.zero(flags(xs,g))

def select(+xs: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,+v: Nat,
           +rank: {S.trailing(64n,v) == Nat.add(k,T.first(B.skip(k,flags(xs,g)))) : Nat},
           zero: {Nat.is_eq(v,0n) == B.uniform(False{},B.skip(k,flags(xs,g))) : Bool},
           bound: Z.Below(S.trailing(64n,v),64n),hit: {Nat.is_eq(v,0n) == False{} : Bool}) ->
  {live(xs,found(g,v)) == True{} : Bool}:
  +bits = B.skip(k,flags(xs,g))
  +i = T.first(bits)
  %Equal.sym(Nat,S.trailing(64n,v),Nat.add(k,i),rank) : {live(xs,Nat.add(base(g),_)) == True{} : Bool}
  %read(xs,g,k,i,%rank : Z.Below(_,64n) bound) : {_ == True{} : Bool}
  %Equal.sym(Bool,B.at(i,bits),Bool.not(B.uniform(False{},bits)),M.hit(bits)) : {_ == True{} : Bool}
  %zero : {Bool.not(_) == True{} : Bool}
  %Equal.sym(Bool,Nat.is_eq(v,0n),False{},hit) : {Bool.not(_) == True{} : Bool}
  {==}

def below(+x: Nat,+n: Nat,lt: {Nat.is_lt(x,n) == True{} : Bool}) -> Z.Below(x,n):
  R.below(x,n,truth(Nat.is_lt(x,n),lt))

def masked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,
           +ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys)),fit: Z.Below(k,64n),
           +hit: {Nat.is_eq(M.clear(64n,k,word(ys,g)),0n) == False{} : Bool}) ->
  {live(xs,found(g,M.clear(64n,k,word(ys,g)))) == True{} : Bool}:
  +n = S.rows(ys)
  +at = R.smaller(g,n,inside)
  +low = R.smaller(k,64n,fit)
  select(xs,g,k,M.clear(64n,k,word(ys,g)),
    first(xs,ys,g,k,ok,below(g,n,at),below(k,64n,low)),
    empty(xs,ys,g,k,ok,below(g,n,at),below(k,64n,low)),
    M.masked_bound(64n,k,word(ys,g),below(k,64n,low),hit),hit)

def plain(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
          +ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},inside: Z.Below(g,S.rows(ys)),
          +hit: {Nat.is_eq(word(ys,g),0n) == False{} : Bool}) ->
  {live(xs,found(g,word(ys,g))) == True{} : Bool}:
  +n = S.rows(ys)
  +at = R.smaller(g,n,inside)
  select(xs,g,0n,word(ys,g),
    plain_first(xs,ys,g,ok,below(g,n,at)),plain_empty(xs,ys,g,ok,below(g,n,at)),
    M.bound(64n,word(ys,g),fits(xs,ys,g,ok,below(g,n,at)),hit),hit)

def decompose(+xs: List<&2,List<&2,Nat>>,+i: Nat,+ok: {live(xs,i) == True{} : Bool}) ->
  {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} & {Nat.is_eq(word(xs,i),0n) == False{} : Bool}:
  +in_range = Nat.is_lt(i,S.rows(xs))
  +nz = Nat.is_ne(word(xs,i),0n)
  (yes(in_range,head(in_range,nz,truth(live(xs,i),ok))),
   no(Nat.is_eq(word(xs,i),0n),tail(in_range,nz,truth(live(xs,i),ok))))

def word_at(+xs: List<&2,List<&2,Nat>>,+i: Nat,ok: A.Truth(S.bitmap_words(xs)),inside: Z.Below(i,S.rows(xs))) ->
  A.Truth(Bool.not(Z.high(64n,word(xs,i)))):
  match xs i:
    case Nil{} _:
      Empty.absurd(A.Truth(Bool.not(Z.high(64n,word([],i)))),B.impossible(i,inside))
    case +x <> +rest 0n:
      head(Bool.not(Z.high(64n,S.cell(x,0n))),S.bitmap_words(rest),ok)
    case +x <> +rest 1n+j:
      word_at(rest,j,tail(Bool.not(Z.high(64n,S.cell(x,0n))),S.bitmap_words(rest),ok),inside)

def data_fits(+xs: List<&2,List<&2,Nat>>,+i: Nat,ok: {S.bitmap_words(xs) == True{} : Bool},inside: Z.Below(i,S.rows(xs))) ->
  Z.Below(word(xs,i),Z.weight(64n)):
  R.below(word(xs,i),Z.weight(64n),%Z.within(64n,word(xs,i)) : A.Truth(_)
    word_at(xs,i,truth(S.bitmap_words(xs),ok),inside))

# Distances here count words from the start of the retained suffix.
# A hit cannot pass another nonempty word. A miss skips only clear
# words and padding, all the way up to the next group.
def earlier(+xs: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,+i: Nat,
            inside: Z.Below(Nat.add(k,i),64n),prior: Z.Below(i,T.first(B.skip(k,flags(xs,g))))) ->
  {live(xs,Nat.add(base(g),Nat.add(k,i))) == False{} : Bool}:
  %read(xs,g,k,i,inside) : {_ == False{} : Bool}
  M.before(i,B.skip(k,flags(xs,g)),prior)

def all_clear(+bits: List<&2,Bool>,+i: Nat,empty: {B.uniform(False{},bits) == True{} : Bool}) ->
  {B.at(i,bits) == False{} : Bool}:
  match bits i:
    case Nil{} 0n: {==}
    case Nil{} 1n+_: {==}
    case True{} <> +rest _:
      Empty.absurd({B.at(i,True{} <> rest) == False{} : Bool},truth(False{},empty))
    case False{} <> _ 0n: {==}
    case False{} <> rest 1n+j: all_clear(rest,j,empty)

def skipped(+xs: List<&2,List<&2,Nat>>,+g: Nat,+k: Nat,+i: Nat,
            inside: Z.Below(Nat.add(k,i),64n),miss: {B.uniform(False{},B.skip(k,flags(xs,g))) == True{} : Bool}) ->
  {live(xs,Nat.add(base(g),Nat.add(k,i))) == False{} : Bool}:
  %read(xs,g,k,i,inside) : {_ == False{} : Bool}
  all_clear(B.skip(k,flags(xs,g)),i,miss)

def next_group(+g: Nat) -> {base(1n+g) == Nat.add(base(g),64n) : Nat}:
  %A.swap(64n,base(g)) : {base(1n+g) == _ : Nat}
  {==}

def progress(+g: Nat,+k: Nat,inside: Z.Below(k,64n)) ->
  Z.Below(Nat.add(base(g),k),base(1n+g)):
  %Equal.sym(Nat,base(1n+g),Nat.add(base(g),64n),next_group(g)) : Z.Below(Nat.add(base(g),k),_)
  A.offset_below(base(g),k,64n,inside)

# The directory contains exactly the groups that intersect the data
# table. Consequently its length can bound the scan without omitting
# a data word or adding an entirely out-of-bounds group.
def exists_at(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+start: Nat,+i: Nat,
              ok: A.Truth(S.bitmap_groups(xs,ys,start)),inside: Z.Below(i,S.rows(ys))) ->
  {Nat.is_lt(base(Nat.add(i,start)),S.rows(xs)) == True{} : Bool}:
  match ys i:
    case Nil{} _:
      Empty.absurd({Nat.is_lt(base(Nat.add(i,start)),S.rows(xs)) == True{} : Bool},B.impossible(i,inside))
    case +y <> +rest 0n:
      +here = Nat.is_lt(base(start),S.rows(xs))
      +same = Nat.is_eq(S.cell(y,0n),B.value(flags(xs,start)))
      yes(here,head(here,Bool.and(same,S.bitmap_groups(xs,rest,1n+start)),ok))
    case +y <> +rest 1n++j:
      %A.right_succ(j,start) : {Nat.is_lt(base(_),S.rows(xs)) == True{} : Bool}
      exists_at(xs,rest,1n+start,j,more(xs,y,rest,start,ok),inside)

def covers(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,+inside: Bool,
           ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},test: {Nat.is_lt(g,S.rows(ys)) == inside : Bool}) ->
  {Nat.is_lt(base(g),S.rows(xs)) == inside : Bool}:
  match inside:
    case False{}: exhausted(xs,ys,g,ok,test)
    case True{}:
      %A.right_zero(g) : {Nat.is_lt(base(_),S.rows(xs)) == True{} : Bool}
      exists_at(xs,ys,0n,g,truth(S.bitmap_groups(xs,ys,0n),ok),below(g,S.rows(ys),test))

def coverage(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+g: Nat,
             ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool}) ->
  {Nat.is_lt(g,S.rows(ys)) == Nat.is_lt(base(g),S.rows(xs)) : Bool}:
  +inside = Nat.is_lt(g,S.rows(ys))
  Equal.sym(Bool,Nat.is_lt(base(g),S.rows(xs)),inside,covers(xs,ys,g,inside,ok,{==}))
