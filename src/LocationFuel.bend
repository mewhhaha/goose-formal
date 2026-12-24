import Base
import ./Arithmetic.bend as Add
import ./Bounds.bend as A
import ./Grid.bend as G
import ./LocationTrip.bend as Q
import ./Residue.bend as R
import ./RowBound.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W

# A model row can hold a start beyond every 64-bit word. The cursor is a
# word after one visit, so the text beyond the last word is never read.
def Inside(+w: Nat,+i: Nat) -> Data: {Nat.is_lt(i,Z.weight(w)) == True{} : Bool}

def wraps(+w: Nat,+i: Nat) -> Inside(w,S.sum(w,i,1n)):
  %Equal.sym(Nat,S.sum(w,i,1n),Nat.mod(Nat.add(i,1n),Z.weight(w)),Add.addition(w,i,1n)) : {Nat.is_lt(_,Z.weight(w)) == True{} : Bool}
  R.smaller(Nat.mod(Nat.add(i,1n),Z.weight(w)),Z.weight(w),R.fits(Z.mask(w),Nat.add(i,1n)))

def none(x: Nat,p: Z.Below(x,0n)) -> Empty:
  match x:
    case 0n: p
    case 1n+i: p

# The first n bytes read like the whole text below n.
def reads(n: Nat,+xs: List<&2,Nat>,+i: Nat,p: Z.Below(i,n)) -> {W.byte(S.take_bytes(n,xs),i) == W.byte(xs,i) : Nat}:
  match n xs i:
    case 0n _ _: Empty.absurd({W.byte(S.take_bytes(0n,xs),i) == W.byte(xs,i) : Nat},none(i,p))
    case 1n+k Nil{} _: {==}
    case 1n+k x <> t 0n: {==}
    case 1n+k x <> t 1n+j: reads(k,t,j,p)

def counts(n: Nat,xs: List<&2,Nat>,i: Nat,p: Z.Below(i,n)) -> {Nat.is_lt(i,S.count(S.take_bytes(n,xs))) == Nat.is_lt(i,S.count(xs)) : Bool}:
  match n xs i:
    case 0n _ 0n: match p:
    case 0n _ 1n+_: match p:
    case 1n+k Nil{} _: {==}
    case 1n+k x <> t 0n: {==}
    case 1n+k x <> t 1n+j: counts(k,t,j,p)

def shadow(n: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+word: Inside(1n+w,i)) ->
  {Q.trip(n,w,S.take_bytes(Z.weight(1n+w),text),l,c,i,e) == Q.trip(n,w,text,l,c,i,e) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +size = Z.weight(1n+w)
      +cut = S.take_bytes(size,text)
      +a = Q.ended(w,i,e)
      +last : S.Value = S.Good{S.Pair{S.Word{l},S.Word{c}}}
      +next = S.sum(1n+w,i,1n)
      +c1 = S.sum(1n+w,c,1n)
      +l1 = S.sum(1n+w,l,1n)
      +u = Q.trip(k,w,cut,l,c1,next,e)
      +v = Q.trip(k,w,cut,l1,1n,next,e)
      +want = Q.trip(1n+k,w,text,l,c,i,e)
      %Equal.sym(Bool,Q.within(cut,i),Q.within(text,i),counts(size,text,i,H.less(i,size,word))) :
        {Q.pick(a,_,Q.breaks(cut,i),last,u,v) == want : S.Value}
      %Equal.sym(Nat,W.byte(cut,i),W.byte(text,i),reads(size,text,i,H.less(i,size,word))) :
        {Q.pick(a,Q.within(text,i),Nat.is_eq(_,10n),last,u,v) == want : S.Value}
      Q.agree(a,Q.within(text,i),Q.breaks(text,i),last,u,v,Q.trip(k,w,text,l,c1,next,e),Q.trip(k,w,text,l1,1n,next,e),
        ok => (shadow(k,w,text,l,c1,next,e,wraps(1n+w,i)),shadow(k,w,text,l1,1n,next,e,wraps(1n+w,i))))

# A text longer than every word can address is read in 1 + 2^(1+w) visits.
def spare(+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+y: Nat,+word: Inside(1n+w,i),
          size: {S.count(S.take_bytes(Z.weight(1n+w),text)) == Z.weight(1n+w) : Nat}) ->
  {Q.trip(1n+Z.weight(1n+w),w,text,l,c,i,e) == Q.trip(1n+Nat.add(Z.weight(1n+w),y),w,text,l,c,i,e) : S.Value}:
  +h = Z.weight(1n+w)
  +cut = S.take_bytes(h,text)
  %shadow(1n+h,w,text,l,c,i,e,word) : {_ == Q.trip(1n+Nat.add(h,y),w,text,l,c,i,e) : S.Value}
  %shadow(1n+Nat.add(h,y),w,text,l,c,i,e,word) : {Q.trip(1n+h,w,cut,l,c,i,e) == _ : S.Value}
  %size : {Q.trip(1n+_,w,cut,l,c,i,e) == Q.trip(1n+Nat.add(_,y),w,cut,l,c,i,e) : S.Value}
  Q.settled(y,w,cut,l,c,i,e,word)

# A slice inside the text has exactly its length.
def taken(n: Nat,xs: List<&2,Nat>,p: G.Le(n,S.count(xs))) -> {S.count(S.take_bytes(n,xs)) == n : Nat}:
  match n xs:
    case 0n _: {==}
    case 1n+i Nil{}: Empty.absurd({S.count(S.take_bytes(1n+i,[])) == 1n+i : Nat},none(i,p))
    case 1n+ +i x <> +t: %taken(i,t,p) : {1n+S.count(S.take_bytes(i,t)) == 1n+_ : Nat}
      {==}

def floor(i: Nat,h: Nat,no: {Nat.is_lt(i,h) == False{} : Bool}) -> G.Le(h,i):
  match i h:
    case 0n 0n: Unit{}
    case 1n+j 0n: Unit{}
    case 0n 1n+ +k: Empty.absurd(G.Le(1n+k,0n),%no : A.Truth(_) Unit{})
    case 1n+j 1n+k: floor(j,k,no)

def rest(m: Nat,y: Nat,le: G.Le(y,m)) -> {Nat.add(y,Nat.sub(m,y)) == m : Nat}:
  match m y:
    case 0n 0n: {==}
    case 1n+i 0n: {==}
    case 0n 1n+j: Empty.absurd({Nat.add(1n+j,Nat.sub(0n,1n+j)) == 0n : Nat},none(j,le))
    case 1n+ +i 1n+ +j: %rest(i,j,le) : {1n+Nat.add(j,Nat.sub(i,j)) == 1n+_ : Nat}
      {==}

def above(+h: Nat,+i: Nat,+n: Nat,+no: {Nat.is_lt(i,h) == False{} : Bool},yes: A.Truth(Nat.is_lt(i,n))) -> G.Le(1n+h,n):
  G.chain(1n+h,1n+i,n,floor(i,h,no),R.below(i,n,yes))

def beyond(+h: Nat,+i: Nat,+n: Nat,+no: {Nat.is_lt(i,h) == False{} : Bool},yes: A.Truth(Nat.is_lt(i,n))) -> G.Le(h,n):
  A.weaken(h,n,above(h,i,n,no,yes))

# With more bytes than words, any larger number of visits changes nothing.
def plenty(+x: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+n: Nat,+word: Inside(1n+w,i),
           +size: {S.count(S.take_bytes(Z.weight(1n+w),text)) == Z.weight(1n+w) : Nat},
           large: {Nat.add(1n+Z.weight(1n+w),Nat.sub(n,1n+Z.weight(1n+w))) == n : Nat}) ->
  {Q.trip(n,w,text,l,c,i,e) == Q.trip(Nat.add(n,x),w,text,l,c,i,e) : S.Value}:
  +h = Z.weight(1n+w)
  +y = Nat.sub(n,1n+h)
  %large : {Q.trip(_,w,text,l,c,i,e) == Q.trip(Nat.add(_,x),w,text,l,c,i,e) : S.Value}
  %Equal.sym(Nat,Nat.add(Nat.add(h,y),x),Nat.add(h,Nat.add(y,x)),G.assoc(h,y,x)) :
    {Q.trip(1n+Nat.add(h,y),w,text,l,c,i,e) == Q.trip(1n+_,w,text,l,c,i,e) : S.Value}
  %spare(w,text,l,c,i,e,y,word,size) : {_ == Q.trip(1n+Nat.add(h,Nat.add(y,x)),w,text,l,c,i,e) : S.Value}
  spare(w,text,l,c,i,e,Nat.add(y,x),word,size)

def split(+b: Bool,+x: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat,+eq: {Nat.is_lt(i,Z.weight(1n+w)) == b : Bool}) ->
  {Q.trip(1n+S.count(text),w,text,l,c,i,e) == Q.trip(1n+Nat.add(S.count(text),x),w,text,l,c,i,e) : S.Value}:
  match b:
    case True{}: Q.settled(x,w,text,l,c,i,e,eq)
    case False{}:
      +n = S.count(text)
      +h = Z.weight(1n+w)
      +next = S.sum(1n+w,i,1n)
      +c1 = S.sum(1n+w,c,1n)
      +l1 = S.sum(1n+w,l,1n)
      +on = wraps(1n+w,i)
      Q.agree(Q.ended(w,i,e),Q.within(text,i),Q.breaks(text,i),S.Good{S.Pair{S.Word{l},S.Word{c}}},
        Q.trip(n,w,text,l,c1,next,e),Q.trip(n,w,text,l1,1n,next,e),Q.trip(Nat.add(n,x),w,text,l,c1,next,e),Q.trip(Nat.add(n,x),w,text,l1,1n,next,e),
        +ok =>
          +size = taken(h,text,beyond(h,i,n,eq,Q.right(Q.ended(w,i,e),Q.within(text,i),ok)))
          +large = rest(n,1n+h,above(h,i,n,eq,Q.right(Q.ended(w,i,e),Q.within(text,i),ok)))
          (plenty(x,w,text,l,c1,next,e,n,on,size,large),plenty(x,w,text,l1,1n,next,e,n,on,size,large)))

# One visit for each byte and a last one suffice from every start.
def enough(+x: Nat,+w: Nat,+text: List<&2,Nat>,+l: Nat,+c: Nat,+i: Nat,+e: Nat) ->
  {Q.trip(1n+S.count(text),w,text,l,c,i,e) == Q.trip(1n+Nat.add(S.count(text),x),w,text,l,c,i,e) : S.Value}:
  split(Nat.is_lt(i,Z.weight(1n+w)),x,w,text,l,c,i,e,{==})
