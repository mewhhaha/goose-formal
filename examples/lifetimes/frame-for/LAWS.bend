import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./Bits.bend as Bit

# Walk toward the caller. A matching owner wins even at the island.
# Reaching the island or leaving the frame chain keeps the initial frame.
def step(+positive: Bool, inside: Bool, hit: Bool, stop: Bool, +f: Nat, i: Nat, rest: S.Value) -> S.Value:
  Bool.pick(S.Value,positive,S.within(inside,Bool.pick(S.Value,hit,S.word(i),
    Bool.pick(S.Value,stop,S.word(f),rest))),S.word(f))

def scan(n: Nat, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +owner: Nat, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      step(Cmp.is_gt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(ys)),Nat.is_eq(D.value(ys,i,0n),owner),
        Nat.is_eq(i,island),f,i,scan(k,ys,f,island,owner,D.value(ys,i,1n)))

def decide(global: Bool, negative: Bool, answer: S.Value) -> S.Value:
  Bool.pick(S.Value,Bool.or(global,negative),S.word(0n),answer)

def flags(xs: List<&2,List<&2,Nat>>, key: Nat) -> Bool:
  Nat.is_ne(Bit.masked(64n,D.value(xs,key,5n),2n),0n)

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +f: Nat, +island: Nat, +key: Nat) -> S.Value:
  +owner = D.value(xs,key,7n)
  S.within(Nat.is_lt(key,S.rows(xs)),decide(flags(xs,key),Cmp.is_lt(Z.compare(owner,0n)),
    scan(1n+S.rows(ys),ys,f,island,owner,f)))

law frame:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +f: Nat
  for +island: Nat
  for +key: Nat
  {M.run(xs,ys,f,island,key) == result(xs,ys,f,island,key) : S.Value}
