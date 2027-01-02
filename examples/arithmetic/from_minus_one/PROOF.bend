import Base
import ./Complement.bend as C
import ./Cursor32.bend as I
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOffset.bend as O
import ./Sequence.bend as Q

def L.complement(x,valid):
  +x = x
  O.invert(31n,x,C.twice(x,Z.weight(32n),valid))

def entry(+x: Nat, valid: Z.Below(x,Z.weight(32n))) ->
  {S.bit(Nat.is_eq(S.sum(32n,x,0n),x)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Nat,S.sum(32n,x,0n),x,O.canonical(32n,x,valid)) :
    {S.bit(Nat.is_eq(_,x)) == S.bit(True{}) : S.Value}
  Equal.cong(Bool,S.Value,flag => S.bit(flag),Nat.is_eq(x,x),True{},Q.reflexive(x))

def complete(+x: Nat, bounds: Z.Below(x,Z.weight(32n)) & Z.Below(x,Z.weight(32n))) ->
  {S.choose(S.bit(Nat.is_eq(S.sum(32n,x,0n),x)),Model.run(x),S.Fault{}) ==
   S.word(O.expected(32n,x)) : S.Value}:
  (p,q) = bounds
  %Equal.sym(S.Value,S.bit(Nat.is_eq(S.sum(32n,x,0n),x)),S.bit(True{}),entry(x,p)) :
    {S.choose(_,Model.run(x),S.Fault{}) == S.word(O.expected(32n,x)) : S.Value}
  L.complement(x,q)

def L.all_inputs(x,valid):
  +x = x
  complete(x,C.twice(x,Z.weight(32n),valid))

def Safety.total(x,allowed):
  +x = x
  +same = Nat.is_eq(S.sum(32n,x,0n),x)
  valid = O.fits(32n,x,Q.identical(S.sum(32n,x,0n),x,I.truth(same,allowed)))
  (S.Word{O.expected(32n,x)},L.complement(x,valid))

def Safety.satisfiable():
  (0n,entry(0n,Unit{}))
