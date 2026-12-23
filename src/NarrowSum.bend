import Base
import ./Arithmetic.bend as A
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Shift.bend as H
import ./Signed.bend as Z

# Compiled code adds two narrow values at 32 bits and keeps the low bits.
# Discarding the carry early or late gives the same sum.
law reduced:
  for +n: Nat
  for +k: Nat
  for +a: Nat
  for +b: Nat
  {B.low(n,S.sum(Nat.add(n,k),a,b)) == S.sum(n,a,b) : Nat}

def reduced(n,k,a,b):
  +t = Nat.add(a,b)
  +w = Nat.add(n,k)
  %Equal.sym(Nat,S.sum(w,a,b),Nat.mod(t,Z.weight(w)),A.addition(w,a,b)) :
    {B.low(n,_) == S.sum(n,a,b) : Nat}
  %Equal.sym(Nat,S.sum(n,a,b),Nat.mod(t,Z.weight(n)),A.addition(n,a,b)) :
    {B.low(n,Nat.mod(t,Z.weight(w))) == _ : Nat}
  %Equal.sym(Nat,Nat.mod(t,Z.weight(w)),B.low(w,t),H.low(w,t)) :
    {B.low(n,_) == Nat.mod(t,Z.weight(n)) : Nat}
  %Equal.sym(Nat,Nat.mod(t,Z.weight(n)),B.low(n,t),H.low(n,t)) :
    {B.low(n,B.low(w,t)) == _ : Nat}
  M.lower(n,k,t)

def byte(+a: Nat, +b: Nat) -> {B.low(8n,S.sum(32n,a,b)) == S.sum(8n,a,b) : Nat}:
  reduced(8n,24n,a,b)
