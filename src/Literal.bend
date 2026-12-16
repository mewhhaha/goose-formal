import Base
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Division.bend as D
import ./Residue.bend as R
import ./Slices.bend as L

# A digit d leaves room for at most floor((maximum-d)/radix)
# copies of the radix. Compare before multiplying in the machine.
def cancel(+pad: Nat, +x: Nat, +y: Nat) ->
  {Nat.is_le(Nat.add(pad,x),Nat.add(pad,y)) == Nat.is_le(x,y) : Bool}:
  match pad:
    case 0n: {==}
    case 1n+n: cancel(n,x,y)

def short(+r: Nat, +m: Nat, +x: Nat, h: Z.Below(r,1n+m)) ->
  {Nat.is_le(Nat.add(1n+m,x),r) == False{} : Bool}:
  match r m:
    case 0n _: {==}
    case 1n+i 0n: Empty.absurd({Nat.is_le(1n+x,1n+i) == False{} : Bool},B.impossible(i,h))
    case 1n+i 1n+j: short(i,j,x,h)

def compare(+m: Nat, +x: Nat, +q: Nat, +r: Nat, h: Z.Below(r,1n+m)) ->
  {Nat.is_le(Nat.mul(x,1n+m),Nat.add(Nat.mul(q,1n+m),r)) == Nat.is_le(x,q) : Bool}:
  match x q:
    case 0n 0n:
      match r:
        case 0n: {==}
        case 1n+_: {==}
    case 0n 1n+_: {==}
    case 1n+i 0n: short(r,m,Nat.mul(i,1n+m),h)
    case 1n+i 1n+j:
      +a = Nat.mul(i,1n+m)
      +b = Nat.mul(j,1n+m)
      %Equal.sym(Nat,Nat.add(Nat.add(1n+m,b),r),Nat.add(1n+m,Nat.add(b,r)),B.associate(1n+m,b,r)) : {Nat.is_le(Nat.add(1n+m,a),_) == Nat.is_le(i,j) : Bool}
      %compare(m,i,j,r,h) : {Nat.is_le(Nat.add(1n+m,a),Nat.add(1n+m,Nat.add(b,r))) == _ : Bool}
      cancel(1n+m,a,Nat.add(b,r))

def bound(+m: Nat, +room: Nat, +x: Nat,
          split: {room == D.total(m,Nat.div(room,1n+m),Nat.mod(room,1n+m)) : Nat} &
            Z.Below(Nat.mod(room,1n+m),1n+m)) ->
  {Nat.is_le(Nat.mul(x,1n+m),room) == Nat.is_le(x,Nat.div(room,1n+m)) : Bool}:
  (eq,h) = split
  +q = Nat.div(room,1n+m)
  +r = Nat.mod(room,1n+m)
  %Equal.sym(Nat,room,D.total(m,q,r),eq) : {Nat.is_le(Nat.mul(x,1n+m),_) == Nat.is_le(x,q) : Bool}
  %A.swap(Nat.mul(q,1n+m),r) : {Nat.is_le(Nat.mul(x,1n+m),_) == Nat.is_le(x,q) : Bool}
  compare(m,x,q,r,h)

def Threshold(+m: Nat, +d: Nat, +room: Nat, +x: Nat) -> Type:
  +maximum = Nat.add(d,room)
  {Nat.is_le(Nat.add(d,Nat.mul(x,1n+m)),maximum) ==
   Nat.is_le(x,Nat.div(Nat.sub(maximum,d),1n+m)) : Bool}

def threshold(+m: Nat, +d: Nat, +room: Nat, +x: Nat) -> Threshold(m,d,room,x):
  +v = Nat.mul(x,1n+m)
  %Equal.sym(Nat,Nat.sub(Nat.add(d,room),d),room,L.cancel(d,room)) :
    {Nat.is_le(Nat.add(d,v),Nat.add(d,room)) == Nat.is_le(x,Nat.div(_,1n+m)) : Bool}
  %bound(m,room,x,D.magnitude(room,m)) : {Nat.is_le(Nat.add(d,v),Nat.add(d,room)) == _ : Bool}
  cancel(d,v,room)

# Each i64 operation wraps separately. Reduction of the intermediate
# product preserves its residue, even on an overflowing input.
def machine(+maximum: Nat, product: Nat, d: Nat) -> Nat:
  Nat.mod(Nat.add(Nat.mod(product,1n+maximum),d),1n+maximum)

def wrapped(+maximum: Nat, +p: Nat, +d: Nat) ->
  {machine(maximum,p,d) == Nat.mod(Nat.add(d,p),1n+maximum) : Nat}:
  %A.swap(p,d) : {machine(maximum,p,d) == Nat.mod(_,1n+maximum) : Nat}
  R.right(maximum,d,Nat.mod(p,1n+maximum),p,R.reduce(maximum,p))

def Exact(+m: Nat, +d: Nat, +maximum: Nat, +x: Nat) -> Type:
  +product = Nat.mul(x,1n+m)
  @small:Z.Below(Nat.add(d,product),1n+maximum) ->
    {machine(maximum,product,d) == Nat.add(d,product) : Nat}

def exact(+m: Nat, +d: Nat, +maximum: Nat, +x: Nat) -> Exact(m,d,maximum,x):
  small =>
    +p = Nat.mul(x,1n+m)
    %R.exact(maximum,Nat.add(d,p),small) : {machine(maximum,p,d) == _ : Nat}
    wrapped(maximum,p,d)

# The prefix invariant covers the entire digit sequence, including
# leading zeroes. Every accepted step must fit the chosen word.
def value(+m: Nat, digits: List<&2,Nat>, x: Nat) -> Nat:
  match digits:
    case Nil{}: x
    case d <> rest: value(m,rest,Nat.add(d,Nat.mul(x,1n+m)))

def loop(+m: Nat, +maximum: Nat, digits: List<&2,Nat>, x: Nat) -> Nat:
  match digits:
    case Nil{}: x
    case d <> rest: loop(m,maximum,rest,machine(maximum,Nat.mul(x,1n+m),d))

def Fits(+m: Nat, +maximum: Nat, digits: List<&2,Nat>, x: Nat) -> Type:
  match digits:
    case Nil{}: Unit
    case +d <> rest:
      +y = Nat.add(d,Nat.mul(x,1n+m))
      Z.Below(y,1n+maximum) & Fits(m,maximum,rest,y)

def Scan(+m: Nat, +maximum: Nat, +digits: List<&2,Nat>, +x: Nat) -> Type:
  @ok:Fits(m,maximum,digits,x) ->
   {loop(m,maximum,digits,x) == value(m,digits,x) : Nat}

def scan(+m: Nat, +maximum: Nat, +digits: List<&2,Nat>, +x: Nat, ok: Fits(m,maximum,digits,x)) ->
  {loop(m,maximum,digits,x) == value(m,digits,x) : Nat}:
  match digits:
    case Nil{}: {==}
    case +d <> +rest:
      (small,more) = ok
      +y = Nat.add(d,Nat.mul(x,1n+m))
      %Equal.sym(Nat,machine(maximum,Nat.mul(x,1n+m),d),y,exact(m,d,maximum,x,small)) :
        {loop(m,maximum,rest,_) == value(m,rest,y) : Nat}
      scan(m,maximum,rest,y,more)
