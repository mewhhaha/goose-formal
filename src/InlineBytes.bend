import Base
import ./Bounds.bend as A
import ./DecimalSite.bend as D
import ./DecimalWhole.bend as E
import ./Grid.bend as G
import ./InlineDigits.bend as I
import ./Semantics.bend as S
import ./Slices.bend as L
import ./Threshold.bend as H
import ./Wasm.bend as W

# The bytes were written from right to left. Fetching the remaining
# bytes must skip every earlier address, including shadowed scratch data.
def past(n: Nat,+gap: Nat,+at: Nat,+b: Nat,+mem: W.Locals) ->
  {W.fetch(n,1n+Nat.add(gap,at),W.SetAt{at,W.Small{b},mem}) ==
   W.fetch(n,1n+Nat.add(gap,at),mem) : W.Slot}:
  match n:
    case 0n: {==}
    case 1n++k:
      +p : Nat = 1n+Nat.add(gap,at)
      +ns : W.Locals = W.SetAt{at,W.Small{b},mem}
      +other = I.reverse(p,at,E.apart(gap,at))
      %Equal.sym(W.Slot,W.get(ns,p),W.get(mem,p),I.skip(at,p,mem,W.Small{b},other)) :
        {W.cons_byte(_,W.fetch(k,1n+p,ns)) == W.fetch(1n+k,p,mem) : W.Slot}
      %Equal.sym(W.Slot,W.fetch(k,1n+p,ns),W.fetch(k,1n+p,mem),past(k,1n+gap,at,b,mem)) :
        {W.cons_byte(W.get(mem,p),_) == W.fetch(1n+k,p,mem) : W.Slot}
      {==}

def read(+xs: List<&2,Nat>,+at: Nat,+mem: W.Locals) ->
  {W.fetch(S.count(xs),at,D.digits(xs,at,mem)) == W.Parcel{xs} : W.Slot}:
  match xs:
    case Nil{}: {==}
    case +b <> +ys:
      +n = S.count(ys)
      +ns = D.digits(ys,1n+at,mem)
      +all : W.Locals = W.SetAt{at,W.Small{b},ns}
      %Equal.sym(W.Slot,W.get(all,at),W.Small{b},I.same(at,W.Small{b},ns)) :
        {W.cons_byte(_,W.fetch(n,1n+at,all)) == W.Parcel{b <> ys} : W.Slot}
      %Equal.sym(W.Slot,W.fetch(n,1n+at,all),W.fetch(n,1n+at,ns),past(n,0n,at,b,ns)) :
        {W.cons_byte(W.Small{b},_) == W.Parcel{b <> ys} : W.Slot}
      %Equal.sym(W.Slot,W.fetch(n,1n+at,ns),W.Parcel{ys},read(ys,1n+at,mem)) :
        {W.cons_byte(W.Small{b},_) == W.Parcel{b <> ys} : W.Slot}
      {==}

def size(+n: Nat,+at: Nat,+end: Nat,span: {Nat.add(n,at) == end : Nat}) ->
  {Nat.add(at,n) == end : Nat}:
  Equal.trans(Nat,Nat.add(at,n),Nat.add(n,at),end,A.swap(at,n),span)

def width(+n: Nat,+at: Nat,+end: Nat,span: {Nat.add(n,at) == end : Nat}) ->
  {Nat.sub(end,at) == n : Nat}:
  %size(n,at,end,span) : {Nat.sub(_,at) == n : Nat}
  L.cancel(at,n)

def inside(+n: Nat,+at: Nat,+end: Nat,span: {Nat.add(n,at) == end : Nat}) ->
  {Nat.is_le(at,end) == True{} : Bool}:
  %size(n,at,end,span) : {Nat.is_le(at,_) == True{} : Bool}
  L.ordered(at,n)

def checked(+xs: List<&2,Nat>,+at: Nat,+top: Nat,+mem: W.Locals,
            fits: G.Le(Nat.add(at,S.count(xs)),top)) ->
  {Bool.pick(W.Slot,Nat.is_le(Nat.add(at,S.count(xs)),top),
     W.fetch(S.count(xs),at,D.digits(xs,at,mem)),W.Unknown{}) == W.Parcel{xs} : W.Slot}:
  +n = S.count(xs)
  %Equal.sym(Bool,Nat.is_le(Nat.add(at,n),top),True{},H.le(Nat.add(at,n),top,fits)) :
    {Bool.pick(W.Slot,_,W.fetch(n,at,D.digits(xs,at,mem)),W.Unknown{}) == W.Parcel{xs} : W.Slot}
  read(xs,at,mem)

def gathered(+xs: List<&2,Nat>,at: Nat,+top: Nat,+mem: W.Locals,buf: I.Buffer,
             fits: G.Le(Nat.add(at,S.count(xs)),top)) ->
  {W.block_load(S.count(xs),W.Frame{at},I.state(buf,top,D.digits(xs,at,mem))) == W.Parcel{xs} : W.Slot}:
  match at buf:
    case 0n I.Output{_,_,_,_,_,_}: checked(xs,0n,top,mem,fits)
    case 1n+a I.Output{_,_,_,_,_,_}: checked(xs,1n+a,top,mem,fits)

# The exact byte count passed to memory.copy is obtained by subtracting
# frame addresses. Reading this range succeeds for any previous contents.
def loaded(+xs: List<&2,Nat>,+at: Nat,+end: Nat,+top: Nat,+mem: W.Locals,+buf: I.Buffer,
           +span: {Nat.add(S.count(xs),at) == end : Nat},room: G.Le(end,top)) ->
  {W.block_load(Nat.sub(end,at),W.Frame{at},I.state(buf,top,D.digits(xs,at,mem))) == W.Parcel{xs} : W.Slot}:
  +n = S.count(xs)
  %Equal.sym(Nat,Nat.sub(end,at),n,width(n,at,end,span)) :
    {W.block_load(_,W.Frame{at},I.state(buf,top,D.digits(xs,at,mem))) == W.Parcel{xs} : W.Slot}
  gathered(xs,at,top,mem,buf,
    %Equal.sym(Nat,Nat.add(at,n),end,size(n,at,end,span)) : G.Le(_,top) room)
