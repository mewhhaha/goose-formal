import Base
import ./LAWS.bend as L
import ./BitmapChange.bend as D
import ./IdleGrowth.bend as I
import ./Model.bend as Model
import ./PairWrites.bend as P
import ./Revision.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def first(a: Bool, b: Bool, all: {a == True{} : Bool} & {b == True{} : Bool}) -> {a == True{} : Bool}:
  (p,_) = all
  p

def rest(a: Bool, b: Bool, all: {a == True{} : Bool} & {b == True{} : Bool}) -> {b == True{} : Bool}:
  (_,q) = all
  q

def small() -> {Z.high(63n,64n) == False{} : Bool}:
  {==}

def L.reserve(xs,ys,word,bit,group_bit,ok):
  +xs = xs
  +ys = ys
  +i = S.bits64(word)
  +j = P.group(i)
  +x = S.bits64(bit)
  +y = S.bits64(group_bit)
  +ok = ok
  +in = Nat.is_lt(i,S.rows(xs))
  +map = S.bitmap_valid(xs,ys,i)
  +inside = first(in,map,P.both(in,map,ok))
  +valid = rest(in,map,P.both(in,map,ok))
  +out : S.Value = S.Good{L.final(xs,ys,i,x,y)}
  %Equal.sym(S.Value,I.growing(64n,Z.compare(S.rows(xs),i),S.Exact{},xs,ys,i,j,x,y,S.EmptyRecord{}),P.marking(xs,ys,i,j,x,y,S.EmptyRecord{}),
     I.idle(64n,xs,ys,i,j,x,y,S.EmptyRecord{},I.times(S.rows(ys)),small(),inside,I.parts(xs,ys,i,valid))) : {_ == out : S.Value}
  P.mark_result(xs,ys,i,j,x,y,(inside,I.covered(xs,ys,i,inside,I.parts(xs,ys,i,valid))),S.EmptyRecord{})

def Safety.total(xs,ys,word,bit,group_bit,ok):
  +xs = xs
  +ys = ys
  +i = word
  +x = bit
  +y = group_bit
  (L.final(xs,ys,S.bits64(i),S.bits64(x),S.bits64(y)),L.reserve(xs,ys,i,x,y,ok))

def Safety.satisfiable():
  ([[0n],[8n]],([[2n]],(1n,(1n,(2n,{==})))))
