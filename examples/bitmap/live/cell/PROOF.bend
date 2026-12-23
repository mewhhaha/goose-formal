import Base
import ./LAWS.bend as L
import ./BitmapChange.bend as C
import ./Bits.bend as B
import ./LiveCell.bend as V
import ./PairWrites.bend as P
import ./Model.bend as Model
import ./Revision.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T
import ./Trailing.bend as D

def Checks(a: Bool, b: Bool, c: Bool, d: Bool) -> Type:
  {a == True{} : Bool} & ({b == True{} : Bool} & ({c == True{} : Bool} & {d == True{} : Bool}))

def checks(+a: Bool, +b: Bool, +c: Bool, +d: Bool,
           ok: {S.choose(S.bit(a),S.choose(S.bit(b),S.choose(S.bit(c),S.bit(d),S.bit(False{})),S.bit(False{})),S.bit(False{})) ==
                S.bit(True{}) : S.Value}) -> Checks(a,b,c,d):
  match a b:
    case True{} True{}: ({==},({==},P.both(c,d,ok)))
    case True{} False{}: Empty.absurd(Checks(True{},False{},c,d),T.yes(S.bit(False{}),ok))
    case False{} +b: Empty.absurd(Checks(False{},b,c,d),T.yes(S.bit(False{}),ok))

def second(a: Bool, b: Bool, c: Bool, d: Bool, all: Checks(a,b,c,d)) -> {b == True{} : Bool}:
  (_,(ok,_)) = all
  ok

# A masked index always fits the six bits of a shift count.
def count(+k: Nat) ->
  {S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,k,63n))) == S.word(B.masked(64n,k,63n)) : S.Value}:
  %D.count(k) : {S.within(Bool.not(_),S.word(B.masked(64n,k,63n))) == S.word(B.masked(64n,k,63n)) : S.Value}
  {==}

def shifted(n: S.Value) -> S.Value:
  S.binary(S.ShiftLeft{64n},S.Exact{},S.word(1n),S.apply(~S.narrow,S.word(6n),n))

# The model with the two shift counts and the new clock kept apart.
def body(next: S.Value, +first: S.Value, +second: S.Value, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>,
         +clock: Nat, +k: Nat, +i: Nat, +j: Nat, +live: Bool) -> S.Value:
  +old : S.Value = S.Good{V.record(xs,ys,cs,clock)}
  +r = S.update(next,old,3n)
  S.choose(V.equal(V.read(cs,k),live),old,
    S.seq(r,S.chain(S.update(S.apply(~S.revise,S.member(r,2n),S.apply(~S.pair,S.word(k),S.apply(~S.pair,S.word(2n),
      S.choose(S.bit(live),S.word(1n),S.word(0n))))),r,2n),+r =>
      S.bind(shifted(first),+bit => S.choose(S.bit(live),
        S.chain(S.update(S.apply(~S.revise,S.member(r,0n),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),
          S.binary(S.BitOr{64n},S.Exact{},P.read(S.member(r,0n),i),bit)))),r,0n),+r =>
          S.update(S.apply(~S.revise,S.member(r,1n),S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.word(0n),
            S.binary(S.BitOr{64n},S.Exact{},P.read(S.member(r,1n),j),shifted(second))))),r,1n)),
        S.chain(S.update(S.apply(~S.revise,S.member(r,0n),S.apply(~S.pair,S.word(i),S.apply(~S.pair,S.word(0n),
          S.binary(S.AndNot64{},S.Exact{},P.read(S.member(r,0n),i),bit)))),r,0n),+r =>
          S.choose(P.zero(S.member(r,0n),i),
            S.update(S.apply(~S.revise,S.member(r,1n),S.apply(~S.pair,S.word(j),S.apply(~S.pair,S.word(0n),
              S.binary(S.AndNot64{},S.Exact{},P.read(S.member(r,1n),j),shifted(second))))),r,1n),r)))))))

def closed(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +cs: List<&2,List<&2,Nat>>, +clock: Nat, +k: Nat, +live: Bool,
           ok: Checks(Nat.is_lt(k,S.rows(cs)),Nat.is_lt(P.group(k),S.rows(xs)),Nat.is_lt(P.group(P.group(k)),S.rows(ys)),
                      S.safe(S.Plus{},63n,clock,1n))) ->
  {body(S.checked(S.safe(S.Plus{},63n,clock,1n),S.sum(64n,clock,1n)),S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,k,63n))),
     S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,P.group(k),63n))),xs,ys,cs,clock,k,P.group(k),P.group(P.group(k)),live) ==
   S.Good{L.final(xs,ys,cs,clock,k,live)} : S.Value}:
  (a,(b,(c,d))) = ok
  +safe = S.safe(S.Plus{},63n,clock,1n)
  +next = S.sum(64n,clock,1n)
  +i = P.group(k)
  +j = P.group(i)
  +first = S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,k,63n)))
  +second = S.checked_signed(S.Exact{},6n,S.word(B.masked(64n,i,63n)))
  +out : S.Value = S.Good{L.final(xs,ys,cs,clock,k,live)}
  %Equal.sym(S.Value,S.checked(safe,next),S.word(next),V.advanced(safe,next,d)) :
    {body(_,first,second,xs,ys,cs,clock,k,i,j,live) == out : S.Value}
  %Equal.sym(S.Value,first,S.word(B.masked(64n,k,63n)),count(k)) :
    {body(S.word(next),_,second,xs,ys,cs,clock,k,i,j,live) == out : S.Value}
  %Equal.sym(S.Value,second,S.word(B.masked(64n,i,63n)),count(i)) :
    {body(S.word(next),S.word(B.masked(64n,k,63n)),_,xs,ys,cs,clock,k,i,j,live) == out : S.Value}
  V.result(xs,ys,cs,clock,k,i,j,V.mask(k),V.mask(i),live,(a,(b,c)))

def L.set_cell(xs,ys,cs,clock,cell,live,ok):
  +xs = xs
  +ys = ys
  +cs = cs
  +clock = clock
  +k = S.bits64(cell)
  +i = P.group(k)
  +j = P.group(i)
  closed(xs,ys,cs,clock,k,live,
    checks(Nat.is_lt(k,S.rows(cs)),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,clock,1n),ok))

def L.scannable(xs,ys,cs,clock,cell,live,after,ok,valid):
  +xs = xs
  +ys = ys
  +cs = cs
  +clock = clock
  +cell = cell
  +live = live
  +after = after
  +ok = ok
  +k = S.bits64(cell)
  +i = P.group(k)
  +j = P.group(i)
  %Equal.sym(S.Value,Model.run(xs,ys,cs,clock,cell,live),S.Good{L.final(xs,ys,cs,clock,k,live)},L.set_cell(xs,ys,cs,clock,cell,live,ok)) :
    {C.scanned(_,after) == S.bit(True{}) : S.Value}
  C.outcome(V.differs(Bool.not(Nat.is_eq(V.flag(cs,k),0n)),live),live,xs,ys,after,i,k,
    V.rest(V.marked(cs,k,live),S.sum(64n,clock,1n)),V.rest(cs,clock),
    R.bound(S.bitmap_valid(xs,ys,after),valid),
    second(Nat.is_lt(k,S.rows(cs)),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,clock,1n),
      checks(Nat.is_lt(k,S.rows(cs)),Nat.is_lt(i,S.rows(xs)),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,clock,1n),ok)))

def Safety.total(xs,ys,cs,clock,cell,live,ok):
  +xs = xs
  +ys = ys
  +cs = cs
  +clock = clock
  +cell = cell
  +live = live
  (L.final(xs,ys,cs,clock,S.bits64(cell),live),L.set_cell(xs,ys,cs,clock,cell,live,ok))

def Safety.satisfiable():
  ([[0n]],([[0n]],([[0n,0n,0n,0n]],(0n,(0n,(True{},{==}))))))
