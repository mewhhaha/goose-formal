import Base
import ./LAWS.bend as L
import ./LiveCell.bend as V
import ./PairWrites.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def Checks(a: Bool, b: Bool, c: Bool, d: Bool) -> Type:
  {a == True{} : Bool} & ({b == True{} : Bool} & ({c == True{} : Bool} & {d == True{} : Bool}))

def checks(+a: Bool, +b: Bool, +c: Bool, +d: Bool,
           ok: {S.choose(S.bit(a),S.choose(S.bit(b),S.choose(S.bit(c),S.bit(d),S.bit(False{})),S.bit(False{})),S.bit(False{})) ==
                S.bit(True{}) : S.Value}) -> Checks(a,b,c,d):
  match a b:
    case True{} True{}: ({==},({==},P.both(c,d,ok)))
    case True{} False{}: Empty.absurd(Checks(True{},False{},c,d),T.yes(S.bit(False{}),ok))
    case False{} +b: Empty.absurd(Checks(False{},b,c,d),T.yes(S.bit(False{}),ok))

def closed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat,
           +k: Nat, +i: Nat, +j: Nat, +x: Nat, +y: Nat, +live: Bool,
           ok: Checks(Nat.is_lt(k,S.rows(cs)),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,clock,1n))) ->
  {V.setting(S.checked(S.safe(S.Plus{},63n,clock,1n),S.sum(64n,clock,1n)),xs,ys,cs,clock,k,i,j,x,y,live) ==
   S.Good{V.outcome(xs,ys,cs,clock,k,i,j,x,y,live)} : S.Value}:
  (a,(b,(c,d))) = ok
  +safe = S.safe(S.Plus{},63n,clock,1n)
  +next = S.sum(64n,clock,1n)
  %Equal.sym(S.Value,S.checked(safe,next),S.word(next),V.advanced(safe,next,d)) :
    {V.setting(_,xs,ys,cs,clock,k,i,j,x,y,live) == S.Good{V.outcome(xs,ys,cs,clock,k,i,j,x,y,live)} : S.Value}
  V.result(xs,ys,cs,clock,k,i,j,x,y,live,(a,(b,c)))

def L.set_live(xs,ys,cs,clock,k,i,x,y,live,ok):
  +xs = xs
  +ys = ys
  +cs = cs
  +clock = clock
  +a = S.bits64(k)
  +b = S.bits64(i)
  +j = P.group(b)
  closed(xs,ys,cs,clock,a,b,j,S.bits64(x),S.bits64(y),live,
    checks(Nat.is_lt(a,S.rows(cs)),Nat.is_lt(b,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,clock,1n),ok))

def Safety.total(xs,ys,cs,clock,k,i,x,y,live,ok):
  +xs = xs
  +ys = ys
  +cs = cs
  +clock = clock
  +k = k
  +i = i
  +x = x
  +y = y
  +live = live
  (L.final(xs,ys,cs,clock,k,i,x,y,live),L.set_live(xs,ys,cs,clock,k,i,x,y,live,ok))

def Safety.satisfiable():
  ([[0n]],([[0n]],([[0n,0n,0n,0n]],(0n,(0n,(0n,(1n,(1n,(True{},{==})))))))))
