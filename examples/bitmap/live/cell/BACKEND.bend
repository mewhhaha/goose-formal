import Base
import ./LiveCell.bend as V
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def on(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat, +k: Nat) ->
  {P.guard(Nat.cmp(k,S.rows(cs)),S.choose(S.bit(V.differs(Bool.not(Nat.is_eq(V.flag(cs,k),0n)),True{})),
     S.choose(S.bit(Nat.is_lt(k,S.rows(cs))),V.turned_on(xs,ys,cs,clock,k,P.group(k),P.group(P.group(k)),V.mask(k),V.mask(P.group(k))),S.Fault{}),
     S.Good{V.record(xs,ys,cs,clock)})) ==
   V.setting(S.word(S.sum(64n,clock,1n)),xs,ys,cs,clock,k,P.group(k),P.group(P.group(k)),V.mask(k),V.mask(P.group(k)),True{}) : S.Value}:
  V.on(xs,ys,cs,clock,k,P.group(k),V.mask(k),V.mask(P.group(k)))

def off(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat, +k: Nat) ->
  {P.guard(Nat.cmp(k,S.rows(cs)),S.choose(S.bit(V.differs(Bool.not(Nat.is_eq(V.flag(cs,k),0n)),False{})),
     S.choose(S.bit(Nat.is_lt(k,S.rows(cs))),V.turned_off(xs,ys,cs,clock,k,P.group(k),P.group(P.group(k)),V.mask(k),V.mask(P.group(k))),S.Fault{}),
     S.Good{V.record(xs,ys,cs,clock)})) ==
   V.setting(S.word(S.sum(64n,clock,1n)),xs,ys,cs,clock,k,P.group(k),P.group(P.group(k)),V.mask(k),V.mask(P.group(k)),False{}) : S.Value}:
  V.off(xs,ys,cs,clock,k,P.group(k),V.mask(k),V.mask(P.group(k)))

# Wrapping arithmetic makes this theorem cover all 64-bit patterns.
def Target.execution(xs,ys,cs,clock,k,live,record,words,groups,cells,m):
  match live:
    case True{}: on(xs,ys,cs,clock,S.bits64(k))
    case False{}: off(xs,ys,cs,clock,S.bits64(k))
