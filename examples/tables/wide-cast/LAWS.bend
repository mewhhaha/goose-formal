import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./Model.bend as M
import ./Bits.bend as Bit

def link(xs: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  D.wide(D.value(xs,i,7n))

def unsigned(flags: Nat) -> Bool:
  Nat.is_ne(Bit.masked(64n,flags,1n),0n)

# Compare destination width against source width. Moving from
# unsigned to signed requires one more bit. The reverse never qualifies.
def widening(src: Bool, dst: Bool, order: Cmp) -> Bool:
  match src dst:
    case True{} True{}: Cmp.is_ge(order)
    case True{} False{}: Cmp.is_gt(order)
    case False{} False{}: Cmp.is_ge(order)
    case False{} True{}: False{}

def cast(+ys: List<&2,List<&2,Nat>>, +d: Nat, +s: Nat) -> Bool:
  widening(unsigned(D.value(ys,s,5n)),unsigned(D.value(ys,d,5n)),Z.compare(D.value(ys,d,2n),D.value(ys,s,2n)))

def decide(dneg: Bool, sneg: Bool, di: Bool, si: Bool, dint: Bool, sint: Bool, wide: Bool, +i: Nat, v: S.Value) -> S.Value:
  Bool.pick(S.Value,Bool.or(dneg,sneg),S.word(i),
    S.within(di,Bool.pick(S.Value,dint,
      S.within(si,Bool.pick(S.Value,Bool.and(sint,wide),v,S.word(i))),S.word(i))))

def types(+ys: List<&2,List<&2,Nat>>, +dst: Nat, +src: Nat, i: Nat, v: S.Value) -> S.Value:
  +d = D.wide(dst)
  +s = D.wide(src)
  decide(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),
    Nat.is_lt(d,S.rows(ys)),Nat.is_lt(s,S.rows(ys)),Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),
    cast(ys,d,s),i,v)

def step(neg: Bool, inside: Bool, cast: Bool, left_neg: Bool, child: Bool, +i: Nat, v: S.Value) -> S.Value:
  Bool.pick(S.Value,neg,S.word(i),S.within(inside,Bool.pick(S.Value,Bool.and(cast,Bool.not(left_neg)),
    S.within(child,v),S.word(i))))

def scan(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+k:
      +j = link(xs,i)
      step(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(D.wide(D.value(xs,i,2n)),45n),
        Cmp.is_lt(Z.compare32(D.value(xs,i,7n),0n)),Nat.is_lt(j,S.rows(xs)),i,
        types(ys,D.value(xs,i,10n),D.value(xs,j,10n),i,scan(k,xs,ys,j)))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  scan(1n+S.rows(xs),xs,ys,i)

law unwrap:
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  {M.run(xs,ys,i) == result(xs,ys,i) : S.Value}
