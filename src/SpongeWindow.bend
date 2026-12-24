import Base
import ./Bounds.bend as A
import ./ByteCursor.bend as Y
import ./Semantics.bend as S
import ./SpongeLoad.bend as L
import ./SpongeRun.bend as R
import ./Wasm.bend as W

# Part of a larger text, given by its bytes. A caller passes the whole
# text with an offset and a length. Every read inside the part finds the
# byte that the list of its own bytes holds.
def part(+lo: Nat, +xs: List<&2,Nat>, +data: List<&2,Nat>) -> S.Value:
  S.Good{S.View{lo,S.count(xs),data}}

def cut(+lo: Nat, +n: Nat, +data: List<&2,Nat>) -> List<&2,Nat>:
  S.take_bytes(n,S.drop_bytes(lo,data))

def Cut(+lo: Nat, +xs: List<&2,Nat>, +data: List<&2,Nat>) -> Data:
  {cut(lo,S.count(xs),data) == xs : List<&2,Nat>}

def taken(n: Nat, data: List<&2,Nat>, i: Nat) ->
  {S.within(Nat.is_lt(i,n),S.fetch(data,i)) == S.within(Nat.is_lt(i,n),S.fetch(S.take_bytes(n,data),i)) : S.Value}:
  match n data i:
    case 0n _ 0n: {==}
    case 0n _ 1n+j: {==}
    case 1n+k Nil{} _: {==}
    case 1n+k h <> t 0n: {==}
    case 1n+k h <> t 1n+j: taken(k,t,j)

def empty(n: Nat) -> {S.take_bytes(n,Nil{}) == Nil{} : List<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+k: {==}

def moved(+n: Nat, lo: Nat, data: List<&2,Nat>, +i: Nat) ->
  {S.within(Nat.is_lt(i,n),S.fetch(data,Nat.add(lo,i))) ==
    S.within(Nat.is_lt(i,n),S.fetch(S.take_bytes(n,S.drop_bytes(lo,data)),i)) : S.Value}:
  match lo data:
    case 0n +xs: taken(n,xs,i)
    case 1n+l Nil{}:
      %Equal.sym(List<&2,Nat>,S.take_bytes(n,Nil{}),Nil{},empty(n)) :
        {S.within(Nat.is_lt(i,n),S.Fault{}) == S.within(Nat.is_lt(i,n),S.fetch(_,i)) : S.Value}
      {==}
    case 1n+l h <> t: moved(n,l,t,i)

def loaded(+lo: Nat, +xs: List<&2,Nat>, +data: List<&2,Nat>, +ok: Cut(lo,xs,data), +i: Nat) ->
  {L.load(part(lo,xs,data),S.word(i)) == Y.loaded(xs,i) : S.Value}:
  +go = L.load(part(lo,xs,data),S.word(i))
  %ok : {go == S.widen_unsigned(S.within(Nat.is_lt(i,S.count(xs)),S.fetch(_,i))) : S.Value}
  %moved(S.count(xs),lo,data,i) : {go == S.widen_unsigned(_) : S.Value}
  {==}

def checked(+lo: Nat, +xs: List<&2,Nat>, +data: List<&2,Nat>, +ok: Cut(lo,xs,data), +i: Nat) ->
  {L.load(part(lo,xs,data),S.word(i)) == L.byte(R.held(xs,i),W.byte(xs,i)) : S.Value}:
  Equal.trans(S.Value,L.load(part(lo,xs,data),S.word(i)),Y.loaded(xs,i),L.byte(R.held(xs,i),W.byte(xs,i)),
    loaded(lo,xs,data,ok,i),L.checked(xs,i))

def gathered(+p: S.Policy, +lo: Nat, +xs: List<&2,Nat>, +data: List<&2,Nat>, +ok: Cut(lo,xs,data), +at: Nat) ->
  {L.block(p,part(lo,xs,data),S.word(at)) == R.every(xs,at,S.word(R.block(xs,at))) : S.Value}:
  +go = L.block(p,part(lo,xs,data),S.word(at))
  +v = part(lo,xs,data)
  +y0 = L.load(v,S.word(at))
  +y1 = L.load(v,S.word(Nat.add(at,1n)))
  +y2 = L.load(v,S.word(Nat.add(at,2n)))
  +y3 = L.load(v,S.word(Nat.add(at,3n)))
  +y4 = L.load(v,S.word(Nat.add(at,4n)))
  +y5 = L.load(v,S.word(Nat.add(at,5n)))
  +y6 = L.load(v,S.word(Nat.add(at,6n)))
  +x1 = Y.loaded(xs,Nat.add(at,1n))
  +x2 = Y.loaded(xs,Nat.add(at,2n))
  +x3 = Y.loaded(xs,Nat.add(at,3n))
  +x4 = Y.loaded(xs,Nat.add(at,4n))
  +x5 = Y.loaded(xs,Nat.add(at,5n))
  +x6 = Y.loaded(xs,Nat.add(at,6n))
  +x7 = Y.loaded(xs,Nat.add(at,7n))
  %L.gathered(p,xs,at) : {go == _ : S.Value}
  %loaded(lo,xs,data,ok,at) : {go == L.eight(p,_,x1,x2,x3,x4,x5,x6,x7) : S.Value}
  %loaded(lo,xs,data,ok,Nat.add(at,1n)) : {go == L.eight(p,y0,_,x2,x3,x4,x5,x6,x7) : S.Value}
  %loaded(lo,xs,data,ok,Nat.add(at,2n)) : {go == L.eight(p,y0,y1,_,x3,x4,x5,x6,x7) : S.Value}
  %loaded(lo,xs,data,ok,Nat.add(at,3n)) : {go == L.eight(p,y0,y1,y2,_,x4,x5,x6,x7) : S.Value}
  %loaded(lo,xs,data,ok,Nat.add(at,4n)) : {go == L.eight(p,y0,y1,y2,y3,_,x5,x6,x7) : S.Value}
  %loaded(lo,xs,data,ok,Nat.add(at,5n)) : {go == L.eight(p,y0,y1,y2,y3,y4,_,x6,x7) : S.Value}
  %loaded(lo,xs,data,ok,Nat.add(at,6n)) : {go == L.eight(p,y0,y1,y2,y3,y4,y5,_,x7) : S.Value}
  %loaded(lo,xs,data,ok,Nat.add(at,7n)) : {go == L.eight(p,y0,y1,y2,y3,y4,y5,y6,_) : S.Value}
  {==}

# The part has as many bytes as its bounds say when it fits in the text.
def sized(lo: Nat, n: Nat, data: List<&2,Nat>, ok: A.Truth(Nat.is_le(Nat.add(lo,n),S.count(data)))) ->
  {S.count(S.take_bytes(n,S.drop_bytes(lo,data))) == n : Nat}:
  match lo n data:
    case 0n 0n _: {==}
    case 0n 1n+k Nil{}:
      match ok:
    case 0n 1n+k h <> t:
      %sized(0n,k,t,ok) : {1n+S.count(S.take_bytes(k,t)) == 1n+_ : Nat}
      {==}
    case 1n+l _ Nil{}:
      match ok:
    case 1n+l k h <> t: sized(l,k,t,ok)

def whole(+n: Nat, +lo: Nat, +data: List<&2,Nat>, +size: {S.count(cut(lo,n,data)) == n : Nat}) -> Cut(lo,cut(lo,n,data),data):
  %Equal.sym(Nat,S.count(cut(lo,n,data)),n,size) : {S.take_bytes(_,S.drop_bytes(lo,data)) == cut(lo,n,data) : List<&2,Nat>}
  {==}

# The whole text is a part of itself.
def full(xs: List<&2,Nat>) -> Cut(0n,xs,xs):
  match xs:
    case Nil{}: {==}
    case +h <> +t:
      %full(t) : {h <> S.take_bytes(S.count(t),t) == h <> _ : List<&2,Nat>}
      {==}
