import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./ListLinks.bend as L
import ./Target.bend as Target

def Target.execution(xs,first,last,node,r,a,b,d,h,m):
  +xs = xs
  +first = first
  +last = last
  +node = node
  +old = L.pair(S.table(xs),L.pair(S.word(first),S.word(last)))
  +empty = L.pair(S.table(xs),L.pair(S.word(node),S.word(node)))
  +ends = L.pair(S.word(first),S.word(node))
  +written = L.pair(S.set_row(xs,last,6n,B.low(32n,node)),ends)
  +guard = L.guarded(Nat.cmp(last,S.rows(xs)),written)
  L.branch(L.sign(node),S.choose(S.bit(Cmp.is_ge(L.sign(first))),guard,empty),old,
    S.choose(S.bit(Cmp.is_lt(L.sign(first))),empty,written),old,
    L.branch(L.sign(first),guard,empty,written,empty,L.checked(xs,last,6n,B.low(32n,node),ends),{==}),{==})
