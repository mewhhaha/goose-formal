import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./DownSweep.bend as DS
import ./Sequence.bend as E
import ./RowBound.bend as H
import ./RowReverse.bend as Rev
import ./Token.bend as Tk
import ./SlotAppend.bend as A

# The key lands in row n, whether that row was spare or is new.
def fresh(+xs: List<&2,List<&2,Nat>>, +x: Nat) -> {DS.field(A.appended(xs,x),S.rows(xs)) == x : Nat}:
  match xs:
    case Nil{}: {==}
    case h <> t: fresh(t,x)

def reused(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, inside: Z.Below(n,S.rows(xs))) ->
  {DS.field(S.replaced(xs,n,0n,x),n) == x : Nat}:
  match xs n:
    case Nil{} 0n: match inside:
    case Nil{} 1n+k: match inside:
    case [] <> t 0n: {==}
    case (h <> u) <> t 0n: {==}
    case h <> t 1n+k: reused(t,k,x,inside)

# Rows below n are not touched by either write.
def older(+xs: List<&2,List<&2,Nat>>, +x: Nat, +i: Nat, inside: Z.Below(i,S.rows(xs))) ->
  {S.row_at(A.appended(xs,x),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match xs i:
    case Nil{} 0n: match inside:
    case Nil{} 1n+k: match inside:
    case h <> t 0n: {==}
    case h <> t 1n+k: older(t,x,k,inside)

def other(+xs: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +i: Nat, below: Z.Below(i,n)) ->
  {S.row_at(S.replaced(xs,n,0n,x),i) == S.row_at(xs,i) : List<&2,Nat>}:
  match xs n i:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: match below:
    case h <> t 0n 1n+k: match below:
    case h <> t 1n+m 0n: {==}
    case h <> t 1n+m 1n+k: other(t,m,x,k,below)
