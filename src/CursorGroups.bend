import Base
import ./Residue.bend as R
import ./RowBound.bend as H
import ./Token.bend as Tk
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Leb.bend as D
import ./Sleb.bend as T

# Connect the projected loop to the separately proved canonical
# encodings and their decoders.
def flip(+s: Bool,+b: Bool) ->
  {Bool.pick(Bool,s,Bool.not(b),b) == C.flip(s,b) : Bool}:
  match s:
    case True{}: {==}
    case False{}: {==}

def word(n: Nat,+s: Bool,+x: Nat) ->
  {S.leb_word(n,s,x) == C.word(n,s,x) : Nat}:
  match n:
    case 0n: {==}
    case 1n+i:
      +i = i
      %flip(s,B.odd(x)) : {S.leb_word(1n+i,s,x) == B.push(_,C.word(i,s,B.half(x))) : Nat}
      %word(i,s,B.half(x)) : {S.leb_word(1n+i,s,x) == B.push(Bool.pick(Bool,s,Bool.not(B.odd(x)),B.odd(x)),_) : Nat}
      {==}

def byte(+lo: Nat,+q: Nat,+rest: List<&2,Nat>) ->
  {S.group_byte(lo,q,rest) == D.emit(lo,q,rest) : List<&2,Nat>}:
  match q:
    case 0n: {==}
    case 1n+y: {==}

def unsigned(n: Nat,+x: Nat) ->
  {S.group_tail(n,7n,False{},x) == D.encode(n,x) : List<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+i:
      +i = i
      +q = B.high(7n,x)
      +lo = S.leb_word(7n,False{},x)
      %unsigned(i,q) : {S.group_tail(1n+i,7n,False{},x) == D.emit(B.low(7n,x),q,_) : List<&2,Nat>}
      +tail = S.group_tail(i,7n,False{},q)
      %C.plain(7n,x) : {S.group_tail(1n+i,7n,False{},x) == D.emit(_,q,tail) : List<&2,Nat>}
      %word(7n,False{},x) : {S.group_tail(1n+i,7n,False{},x) == D.emit(_,q,tail) : List<&2,Nat>}
      byte(lo,q,tail)

def signed(n: Nat,+s: Bool,+x: Nat) ->
  {S.group_tail(n,6n,s,x) == T.encode(n,s,x) : List<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+i:
      +i = i
      +q = B.high(7n,x)
      +hi = B.high(6n,x)
      %signed(i,s,q) : {S.group_tail(1n+i,6n,s,x) == D.emit(C.word(7n,s,x),hi,_) : List<&2,Nat>}
      +tail = S.group_tail(i,6n,s,q)
      %word(7n,s,x) : {S.group_tail(1n+i,6n,s,x) == D.emit(_,hi,tail) : List<&2,Nat>}
      byte(S.leb_word(7n,s,x),hi,tail)

def bytes(signed_: Bool,+x: Nat) -> List<&2,Nat>:
  match signed_:
    case True{}: T.bytes(x)
    case False{}: D.encode(10n,B.low(64n,x))

def encoded(+mode: Bool,+x: Nat) ->
  {S.immediate(mode,x) == bytes(mode,x) : List<&2,Nat>}:
  match mode:
    case False{}: unsigned(10n,B.low(64n,x))
    case True{}:
      +s = B.test(63n,x)
      %word(64n,s,x) : {S.immediate(True{},x) == T.encode(10n,s,_) : List<&2,Nat>}
      signed(10n,s,S.leb_word(64n,s,x))

def bounded(+mode: Bool,+x: Nat) -> Z.Below(S.count(bytes(mode,x)),11n):
  match mode:
    case True{}: T.size(10n,B.test(63n,x),C.word(64n,B.test(63n,x),x))
    case False{}: D.size(10n,B.low(64n,x))

# An independent bulk description of the post-state. Retain the
# entire prefix, replace exactly the given bytes and keep the suffix.
def drop(n: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  match n xs:
    case 0n rest: rest
    case 1n+i Nil{}: Nil{}
    case 1n+i b <> rest: drop(i,rest)

def fill(+ds: List<&2,Nat>,at: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  match at xs:
    case 0n rest: S.concat(ds,drop(S.count(ds),rest))
    case 1n+i Nil{}: Nil{}
    case 1n+i b <> rest: b <> fill(ds,i,rest)

def patch(ds: List<&2,Nat>,xs: List<&2,Nat>,at: Nat) -> List<&2,Nat>:
  fill(ds,at,xs)

def result(+ds: List<&2,Nat>,xs: List<&2,Nat>,+at: Nat) -> S.Atom:
  +ys = patch(ds,xs,at)
  S.Pair{S.View{0n,S.count(ys),ys},S.Word{Nat.add(S.count(ds),at)}}

def empty(+xs: List<&2,Nat>,+at: Nat) ->
  {patch(Nil{},xs,at) == xs : List<&2,Nat>}:
  match xs at:
    case rest 0n: {==}
    case Nil{} 1n+i: {==}
    case b <> rest 1n+i:
      +b = b
      +rest = rest
      %empty(rest,i) : {b <> patch(Nil{},rest,i) == b <> _ : List<&2,Nat>}
      {==}

def impossible(n: Nat,p: Z.Below(n,0n)) -> Empty:
  match n:
    case 0n: p
    case 1n+x: p

# Assume room for every group. The induction moves the cursor by
# one, retaining each freshly written byte in front of the remainder.
def step(+b: Nat,+ds: List<&2,Nat>,+xs: List<&2,Nat>,+at: Nat,
         fits: Z.Below(Nat.add(S.count(ds),at),S.count(xs))) ->
  {patch(ds,S.replace_byte(xs,at,b),1n+at) == patch(b <> ds,xs,at) : List<&2,Nat>}:
  match xs at:
    case Nil{} _:
      Empty.absurd({patch(ds,S.replace_byte(Nil{},at,b),1n+at) == patch(b <> ds,Nil{},at) : List<&2,Nat>},
        impossible(Nat.add(S.count(ds),at),fits))
    case h <> rest 0n: {==}
    case h <> rest 1n+i:
      +h = h
      +i = i
      +rest = rest
      room : Z.Below(Nat.add(S.count(ds),i),S.count(rest)) = %A.right_succ(S.count(ds),i) : Z.Below(_,1n+S.count(rest)) fits
      %step(b,ds,rest,i,room) :
        {h <> patch(ds,S.replace_byte(rest,i,b),1n+i) == h <> _ : List<&2,Nat>}
      {==}

def replace_size(+xs: List<&2,Nat>,+at: Nat,+b: Nat) ->
  {S.count(xs) == S.count(S.replace_byte(xs,at,b)) : Nat}:
  match xs at:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case h <> t 1n+i:
      +t = t
      %replace_size(t,i,b) : {1n+S.count(t) == 1n+_ : Nat}
      {==}

def finish(+xs: List<&2,Nat>,at: Nat) -> S.Atom:
  S.Pair{S.View{0n,S.count(xs),xs},S.Word{at}}

def move(+b: Nat,+rest: List<&2,Nat>,+xs: List<&2,Nat>,+at: Nat,
         proof: Z.Below(Nat.add(S.count(rest),at),S.count(xs)) & Z.Below(Nat.add(S.count(rest),at),S.count(xs)),
         ih: Z.Below(Nat.add(S.count(rest),1n+at),1n+S.count(S.replace_byte(xs,at,b))) ->
           {S.write_groups(rest,S.replace_byte(xs,at,b),1n+at) == S.Good{result(rest,S.replace_byte(xs,at,b),1n+at)} : S.Value}) ->
  {S.write_groups(b <> rest,xs,at) == S.Good{result(b <> rest,xs,at)} : S.Value}:
  (here,there) = proof
  +n = S.count(rest)
  +ys = S.replace_byte(xs,at,b)
  %step(b,rest,xs,at,here) :
    {S.write_groups(rest,ys,1n+at) == S.Good{finish(_,1n+Nat.add(n,at))} : S.Value}
  %A.right_succ(n,at) : {S.write_groups(rest,ys,1n+at) == S.Good{finish(patch(rest,ys,1n+at),_)} : S.Value}
  ih(
    %Equal.sym(Nat,Nat.add(n,1n+at),1n+Nat.add(n,at),A.right_succ(n,at)) :
      Z.Below(_,1n+S.count(ys))
    %replace_size(xs,at,b) : Z.Below(1n+Nat.add(n,at),1n+_) there)

def complete(+ds: List<&2,Nat>,+xs: List<&2,Nat>,+at: Nat,
             room: Z.Below(Nat.add(S.count(ds),at),1n+S.count(xs))) ->
  {S.write_groups(ds,xs,at) == S.Good{result(ds,xs,at)} : S.Value}:
  match ds:
    case Nil{}:
      %Equal.sym(List<&2,Nat>,patch(Nil{},xs,at),xs,empty(xs,at)) :
        {S.write_groups(Nil{},xs,at) == S.Good{finish(_,at)} : S.Value}
      {==}
    case b <> rest:
      +b = b
      +rest = rest
      move(b,rest,xs,at,C.twice(Nat.add(S.count(rest),at),S.count(xs),room),
        fits => complete(rest,S.replace_byte(xs,at,b),1n+at,fits))

def reserve(n: Nat,m: Nat,+at: Nat,+limit: Nat,small: Z.Below(n,1n+m),
            room: Z.Below(Nat.add(m,at),limit)) -> Z.Below(Nat.add(n,at),limit):
  match n m:
    case 0n 0n: room
    case 0n 1n+i:
      +i = i
      reserve(0n,i,at,limit,Unit{},B.lower(Nat.add(i,at),limit,room))
    case 1n+j 0n: Empty.absurd(Z.Below(Nat.add(1n+j,at),limit),B.impossible(j,small))
    case 1n+j 1n+i:
      match limit:
        case 0n: match room:
        case 1n+k: reserve(j,i,at,k,small,room)

def allowed(+b: Bool,v: S.Value,proof: {S.bit(b) == S.bit(True{}) : S.Value}) ->
  {S.within(b,v) == v : S.Value}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({S.Fault{} == v : S.Value},Tk.yes(S.bit(False{}),proof))

def valid(+mode: Bool,+xs: List<&2,Nat>,+at: Nat,+x: Nat,
          +ok: {S.bit(Nat.is_lt(9n+at,S.count(xs))) == S.bit(True{}) : S.Value}) ->
  {S.slice_groups(mode,S.view(xs),S.word(at),S.word(x)) == S.Good{result(bytes(mode,x),xs,at)} : S.Value}:
  +ds = bytes(mode,x)
  +b = Nat.is_lt(9n+at,S.count(xs))
  %Equal.sym(List<&2,Nat>,S.immediate(mode,x),ds,encoded(mode,x)) :
    {S.within(b,S.write_groups(_,xs,at)) == S.Good{result(ds,xs,at)} : S.Value}
  Equal.trans(S.Value,S.within(b,S.write_groups(ds,xs,at)),S.write_groups(ds,xs,at),S.Good{result(ds,xs,at)},
    allowed(b,S.write_groups(ds,xs,at),ok),
    complete(ds,xs,at,reserve(S.count(ds),10n,at,1n+S.count(xs),bounded(mode,x),
      R.below(9n+at,S.count(xs),H.holds(b,ok)))))

def take(n: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  match n xs:
    case 0n _: Nil{}
    case 1n+i Nil{}: Nil{}
    case 1n+i b <> rest: b <> take(i,rest)

def span(at: Nat,end: Nat,xs: List<&2,Nat>) -> List<&2,Nat>:
  match at end xs:
    case 0n n data: take(n,data)
    case 1n+i 1n+j b <> rest: span(i,j,rest)
    case _ _ _: Nil{}

def emitted(at: Nat,result: S.Value) -> List<&2,Nat>:
  match result:
    case S.Good{S.Pair{S.View{0n,n,xs},S.Word{end}}}: span(at,end,xs)
    case _: Nil{}

def prefix(+ds: List<&2,Nat>,+tail: List<&2,Nat>) ->
  {take(S.count(ds),S.concat(ds,tail)) == ds : List<&2,Nat>}:
  match ds:
    case Nil{}: {==}
    case b <> rest:
      +b = b
      +rest = rest
      %prefix(rest,tail) : {b <> take(S.count(rest),S.concat(rest,tail)) == b <> _ : List<&2,Nat>}
      {==}

def region(+ds: List<&2,Nat>,+at: Nat,+xs: List<&2,Nat>,ok: Z.Below(at,1n+S.count(xs))) ->
  {span(at,Nat.add(S.count(ds),at),patch(ds,xs,at)) == ds : List<&2,Nat>}:
  match at xs:
    case 0n rest:
      +rest = rest
      %Equal.sym(Nat,Nat.add(S.count(ds),0n),S.count(ds),A.right_zero(S.count(ds))) :
        {take(_,patch(ds,rest,0n)) == ds : List<&2,Nat>}
      prefix(ds,drop(S.count(ds),rest))
    case 1n+i Nil{}:
      Empty.absurd({span(1n+i,Nat.add(S.count(ds),1n+i),patch(ds,Nil{},1n+i)) == ds : List<&2,Nat>},
        B.impossible(i,ok))
    case 1n+i b <> rest:
      +i = i
      +rest = rest
      %Equal.sym(Nat,Nat.add(S.count(ds),1n+i),1n+Nat.add(S.count(ds),i),A.right_succ(S.count(ds),i)) :
        {span(1n+i,_,patch(ds,b <> rest,1n+i)) == ds : List<&2,Nat>}
      region(ds,i,rest,ok)

def written(+mode: Bool,+xs: List<&2,Nat>,+at: Nat,+x: Nat,
            +ok: {S.bit(Nat.is_lt(9n+at,S.count(xs))) == S.bit(True{}) : S.Value}) ->
  {emitted(at,S.slice_groups(mode,S.view(xs),S.word(at),S.word(x))) == bytes(mode,x) : List<&2,Nat>}:
  +ds = bytes(mode,x)
  %Equal.sym(S.Value,S.slice_groups(mode,S.view(xs),S.word(at),S.word(x)),
    S.Good{result(ds,xs,at)},valid(mode,xs,at,x,ok)) : {emitted(at,_) == ds : List<&2,Nat>}
  region(ds,at,xs,reserve(0n,10n,at,1n+S.count(xs),Unit{},
    R.below(9n+at,S.count(xs),H.holds(Nat.is_lt(9n+at,S.count(xs)),ok))))
