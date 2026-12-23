import Base
import ./LiveCell.bend as V
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def turned_on(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
              +clock: Nat, +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat) -> S.Value:
  P.guard(Nat.cmp(i,S.rows(xs)),P.guard(Nat.cmp(j,S.rows(ys)),
    S.Good{P.owner(P.edited(P.Mark{},xs,i,x),P.edited(P.Mark{},ys,j,y),V.rest(V.marked(cs,k,True{}),S.sum(64n,clock,1n)))}))

def turned_off(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
               +clock: Nat, +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat) -> S.Value:
  +zs = P.edited(P.Clear{},xs,i,x)
  +rest = V.rest(V.marked(cs,k,False{}),S.sum(64n,clock,1n))
  P.guard(Nat.cmp(i,S.rows(xs)),S.choose(S.bit(Nat.is_lt(i,S.rows(zs))),
    S.choose(S.bit(Bool.not(Nat.is_eq(P.cell(zs,i),0n))),S.Good{P.owner(zs,ys,rest)},
      P.guard(Nat.cmp(j,S.rows(ys)),S.Good{P.owner(zs,P.edited(P.Clear{},ys,j,y),rest)})),S.Fault{}))

def on(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
       +clock: Nat, +k: Nat, +i: Nat, +x: Nat, +y: Nat) ->
  {P.guard(Nat.cmp(k,S.rows(cs)),S.choose(S.bit(V.differs(Bool.not(Nat.is_eq(V.flag(cs,k),0n)),True{})),
     S.choose(S.bit(Nat.is_lt(k,S.rows(cs))),turned_on(xs,ys,cs,clock,k,i,P.group(i),x,y),S.Fault{}),S.Good{V.record(xs,ys,cs,clock)})) ==
   V.setting(S.word(S.sum(64n,clock,1n)),xs,ys,cs,clock,k,i,P.group(i),x,y,True{}) : S.Value}:
  +j = P.group(i)
  +next = S.sum(64n,clock,1n)
  V.compiled(turned_on(xs,ys,cs,clock,k,i,j,x,y),xs,ys,cs,clock,next,k,i,j,x,y,True{},
    P.mark_machine(xs,ys,i,j,x,y,V.rest(V.marked(cs,k,True{}),next)))

def off(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
        +clock: Nat, +k: Nat, +i: Nat, +x: Nat, +y: Nat) ->
  {P.guard(Nat.cmp(k,S.rows(cs)),S.choose(S.bit(V.differs(Bool.not(Nat.is_eq(V.flag(cs,k),0n)),False{})),
     S.choose(S.bit(Nat.is_lt(k,S.rows(cs))),turned_off(xs,ys,cs,clock,k,i,P.group(i),x,y),S.Fault{}),S.Good{V.record(xs,ys,cs,clock)})) ==
   V.setting(S.word(S.sum(64n,clock,1n)),xs,ys,cs,clock,k,i,P.group(i),x,y,False{}) : S.Value}:
  +j = P.group(i)
  +next = S.sum(64n,clock,1n)
  V.compiled(turned_off(xs,ys,cs,clock,k,i,j,x,y),xs,ys,cs,clock,next,k,i,j,x,y,False{},
    P.clear_machine(xs,ys,i,j,x,y,V.rest(V.marked(cs,k,False{}),next)))

# Wrapping arithmetic makes this theorem cover all 64-bit patterns.
def Target.execution(xs,ys,cs,clock,k,i,x,y,live,record,words,groups,cells,m):
  match live:
    case True{}: on(xs,ys,cs,clock,S.bits64(k),S.bits64(i),S.bits64(x),S.bits64(y))
    case False{}: off(xs,ys,cs,clock,S.bits64(k),S.bits64(i),S.bits64(x),S.bits64(y))
