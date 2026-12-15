import Base
import ./Signed.bend as Z

# End carries the recorded total byte size. For an ordinal past the
# last field, use the empty interval [size, size).
type Record is Data:
  End{size: Nat}
  Field{offset: Nat, width: Nat, rest: Record}

def size(xs: Record) -> Nat:
  match xs:
    case End{n}: n
    case Field{at,w,tail}: size(tail)

def start(xs: Record, i: Nat) -> Nat:
  match xs i:
    case End{n} _: n
    case Field{at,w,tail} 0n: at
    case Field{at,w,tail} 1n+j: start(tail,j)

def stop(xs: Record, i: Nat) -> Nat:
  match xs i:
    case End{n} _: n
    case Field{at,w,tail} 0n: Nat.add(w,at)
    case Field{at,w,tail} 1n+j: stop(tail,j)

# Recompute offsets and final size from the storage widths alone.
def pack(xs: Record, +base: Nat) -> Record:
  match xs:
    case End{n}: End{base}
    case Field{at,+w,tail}: Field{base,w,pack(tail,Nat.add(w,base))}

def Le(x: Nat, y: Nat) -> Type:
  Z.Below(x,1n+y)

def refl(x: Nat) -> Le(x,x):
  match x:
    case 0n: Unit{}
    case 1n+i: refl(i)

def lower(x: Nat, y: Nat, ok: Z.Below(x,y)) -> Le(x,y):
  match x y:
    case 0n _: Unit{}
    case 1n+i 0n:
      match ok:
    case 1n+i 1n+j: lower(i,j,ok)

def shrink(+w: Nat, +base: Nat, +limit: Nat, ok: Le(Nat.add(w,base),limit)) ->
  Le(base,limit):
  match w:
    case 0n: ok
    case 1n+ +k: shrink(k,base,limit,lower(Nat.add(k,base),limit,ok))

def total(+xs: Record, +base: Nat) -> Le(base,size(pack(xs,base))):
  match xs:
    case End{n}: refl(base)
    case Field{at,+w,+tail}:
      +base = base
      +next = Nat.add(w,base)
      shrink(w,base,size(pack(tail,next)),total(tail,next))

def after(+xs: Record, +base: Nat, +i: Nat) -> Le(base,start(pack(xs,base),i)):
  match xs i:
    case End{n} _: refl(base)
    case Field{at,w,tail} 0n: refl(base)
    case Field{at,+w,+tail} 1n+ +j:
      +base = base
      +next = Nat.add(w,base)
      shrink(w,base,start(pack(tail,next),j),after(tail,next,j))

def Bounds(+xs: Record, +i: Nat, gap: Nat) -> Type:
  Le(stop(xs,i),size(xs)) & Le(stop(xs,i),start(xs,Nat.add(i,1n+gap)))

def ordered(+xs: Record, +base: Nat, +i: Nat, +gap: Nat) ->
  Bounds(pack(xs,base),i,gap):
  match xs i:
    case End{n} _:
      +base = base
      (refl(base),refl(base))
    case Field{at,w,+tail} 0n:
      +next = Nat.add(w,base)
      (total(tail,next),after(tail,next,gap))
    case Field{at,w,tail} 1n+j:
      ordered(tail,Nat.add(w,base),j,gap)

def Safe(+xs: Record) -> Type:
  @+i:Nat -> @+gap:Nat -> Bounds(xs,i,gap)

law certify:
  for +xs: Record
  for exact: {pack(xs,0n) == xs : Record}
  Safe(xs)

def certify(xs,exact):
  +xs = xs
  %exact : Safe(_)
  +i => +gap => ordered(xs,0n,i,gap)
