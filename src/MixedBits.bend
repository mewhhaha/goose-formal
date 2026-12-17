import Base
import ./Bounds.bend as A
import ./Bits.bend as B
import ./Bitwise.bend as M
import ./Complement.bend as C
import ./Conversion.bend as V
import ./Signed.bend as Z

# Signed left operands are extended before the i64 OR. In an i64
# compound assignment it is the unsigned byte on the right that widens.
def machine(left: Bool, width: Nat, x: Nat, other: Nat) -> Nat:
  match left:
    case True{}: M.machine(M.Either{},width,x,other)
    case False{}: M.machine(M.Either{},width,other,x)

def source(left: Bool, width: Nat, x: Nat, other: Nat) -> Nat:
  match left:
    case True{}: M.source(M.Either{},width,x,other)
    case False{}: M.source(M.Either{},width,other,x)

def either(+left: Bool, +width: Nat, +x: Nat, +other: Nat) ->
  {B.low(width,machine(left,width,x,other)) == source(left,width,x,other) : Nat}:
  match left:
    case True{}:
      %A.right_zero(width) : {B.low(width,machine(True{},_,x,other)) == source(True{},width,x,other) : Nat}
      M.certify(M.Either{},width,0n,x,other)
    case False{}:
      %A.right_zero(width) : {B.low(width,machine(False{},_,x,other)) == source(False{},width,x,other) : Nat}
      M.certify(M.Either{},width,0n,other,x)

def Wide(+top: Nat, +extra: Nat, +unsigned: Bool, +left: Bool) -> Type:
  @+pad:Nat -> @+sign:Bool -> @+x:Nat -> @+other:Nat ->
  V.Domain(unsigned,Nat.add(pad,top),sign,x) ->
  {B.low(1n+Nat.add(Nat.add(pad,top),extra),machine(left,1n+Nat.add(Nat.add(pad,top),extra),
      V.convert(V.widening(unsigned,Nat.add(pad,top),extra),C.word(1n+Nat.add(pad,top),sign,x)),other)) ==
   source(left,1n+Nat.add(Nat.add(pad,top),extra),C.word(1n+Nat.add(Nat.add(pad,top),extra),sign,x),other) : Nat}

def wide(+top: Nat, +extra: Nat, +unsigned: Bool, +left: Bool) -> Wide(top,extra,unsigned,left):
  +pad => +s => +x => +y => valid =>
    +n = Nat.add(pad,top)
    +w : Nat = 1n+Nat.add(n,extra)
    %Equal.sym(Nat,V.convert(V.widening(unsigned,n,extra),C.word(1n+n,s,x)),C.word(w,s,x),
       V.extend(unsigned,n,extra,s,x,valid)) :
      {B.low(w,machine(left,w,_,y)) == source(left,w,C.word(w,s,x),y) : Nat}
    either(left,w,C.word(w,s,x),y)

# The right operand is a nonnegative constant. The range premise is
# discharged at its source site before instantiating the operator model.
def Small(+op: M.Op, +width: Nat, +extra: Nat, +carrier: Nat) -> Type:
  @+pad:Nat -> @+x:Nat -> @+y:Nat -> Z.Below(y,Z.weight(Nat.add(pad,width))) ->
  {B.low(Nat.add(pad,width),M.machine(op,Nat.add(Nat.add(pad,width),carrier),x,
    B.low(Nat.add(pad,width),C.word(Nat.add(Nat.add(pad,width),extra),False{},y)))) ==
   M.source(op,Nat.add(pad,width),x,y) : Nat}

def small(+op: M.Op, +width: Nat, +extra: Nat, +carrier: Nat) -> Small(op,width,extra,carrier):
  +pad => +x => +y => valid =>
    +w = Nat.add(pad,width)
    +old = C.word(Nat.add(w,extra),False{},y)
    %Equal.sym(Nat,B.low(w,old),C.word(w,False{},y),C.lower(w,extra,False{},y)) :
      {B.low(w,M.machine(op,Nat.add(w,carrier),x,_)) == M.source(op,w,x,y) : Nat}
    %Equal.sym(Nat,C.word(w,False{},y),B.low(w,y),C.plain(w,y)) :
      {B.low(w,M.machine(op,Nat.add(w,carrier),x,_)) == M.source(op,w,x,y) : Nat}
    %Equal.sym(Nat,B.low(w,y),y,B.recover(w,y,valid)) :
      {B.low(w,M.machine(op,Nat.add(w,carrier),x,_)) == M.source(op,w,x,y) : Nat}
    M.certify(op,w,carrier,x,y)
