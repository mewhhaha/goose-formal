import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M

def symbol(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.value(xs,i,11n)

def parent(ys: List<&2,List<&2,Nat>>, symbol: Nat) -> Nat:
  D.value(ys,D.wide(symbol),7n)

def found(neg: Bool, inside: Bool, hit: Bool, token: Nat, value: Nat, more: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,S.word(token),S.within(inside,Bool.pick(S.Value,hit,S.word(value),more)))

def step(neg: Bool, inside: Bool, token: Nat, rest: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,S.word(token),S.within(inside,rest))

# A missing symbol ends the search. If the owner matches, return
# the token of the current function before following that owner.
def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +j = symbol(xs,i)
      +next = parent(ys,j)
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),token,
        found(Cmp.is_lt(Z.compare32(j,0n)),Nat.is_lt(D.wide(j),S.rows(ys)),Nat.is_eq(next,owner),
          token,D.wide(D.value(xs,i,3n)),scan(k,xs,ys,next,owner,token)))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +owner: Nat, +token: Nat) -> S.Value:
  scan(1n+S.rows(xs),xs,ys,i,owner,token)

law cutoff:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +owner: Nat
  for +token: Nat
  {M.run(xs,ys,i,owner,token) == result(xs,ys,i,owner,token) : S.Value}
