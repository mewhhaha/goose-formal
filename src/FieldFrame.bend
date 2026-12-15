import Base
import ./Layout.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z

# Read the byte at either address after replacing the other one.
# This uses the interpreter's actual operations, including out-of-range
# reads. Neither direction assumes that the two bytes are different.
def Stable(+memory: List<&2,Nat>, +x: Nat, +y: Nat, +value: Nat) -> Type:
  {S.fetch(S.replace_byte(memory,x,value),y) == S.fetch(memory,y) : S.Value} &
  {S.fetch(S.replace_byte(memory,y,value),x) == S.fetch(memory,x) : S.Value}

def distinct(+memory: List<&2,Nat>, +x: Nat, +y: Nat, +value: Nat,
             before: Z.Below(x,y)) -> Stable(memory,x,y,value):
  match memory x y:
    case Nil{} _ _: ({==},{==})
    case h <> t 0n 0n:
      match before:
    case h <> t 1n+i 0n:
      match before:
    case h <> t 0n 1n+j: ({==},{==})
    case h <> t 1n+i 1n+j: distinct(t,i,j,value,before)

def shift(base: Nat, x: Nat, y: Nat, before: Z.Below(x,y)) ->
  Z.Below(Nat.add(base,x),Nat.add(base,y)):
  match base:
    case 0n: before
    case 1n+n: shift(n,x,y,before)

def chain(x: Nat, y: Nat, z: Nat, first: Z.Below(x,y), second: L.Le(y,z)) -> Z.Below(x,z):
  match x y z:
    case 0n 0n _:
      match first:
    case 1n+i 0n _:
      match first:
    case _ 1n+0n 0n:
      match second:
    case _ 1n+1n+j 0n:
      match second:
    case 0n 1n+j 1n+k: Unit{}
    case 1n+i 1n+j 1n+k: chain(i,j,k,first,second)

def Protected(+xs: L.Record) -> Type:
  @+i:Nat -> @+gap:Nat -> @+base:Nat -> @+x:Nat -> @+y:Nat ->
  @+memory:List<&2,Nat> -> @+value:Nat ->
  Z.Below(x,L.stop(xs,i)) -> L.Le(L.start(xs,Nat.add(i,1n+gap)),y) ->
  Stable(memory,Nat.add(base,x),Nat.add(base,y),value)

law preserve:
  for +xs: L.Record
  for safe: L.Safe(xs)
  Protected(xs)

def preserve(xs,safe):
  +xs = xs
  +i => +gap => +base => +x => +y => +memory => +value => left => right =>
    distinct(memory,Nat.add(base,x),Nat.add(base,y),value,
      shift(base,x,y,chain(x,L.start(xs,Nat.add(i,1n+gap)),y,
        chain(x,L.stop(xs,i),L.start(xs,Nat.add(i,1n+gap)),left,
          Pair.snd(L.Le(L.stop(xs,i),L.size(xs)),L.Le(L.stop(xs,i),L.start(xs,Nat.add(i,1n+gap))),
            safe(i,gap))),right)))
