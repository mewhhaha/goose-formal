import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Positive.bend as P
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./BucketIndex.bend as Bi

# A descending loop starts at the length. Its signed test runs
# before subtracting one, including on an empty table.
def answer(+n: Nat, xs: List<&2,List<&2,Nat>>, +q: F.Query) -> S.Atom:
  Bool.pick(S.Atom,Z.high(63n,n),F.fallback(q),F.last(n,xs,q))

def clear(+i: Nat, ok: {Z.high(63n,1n+i) == False{} : Bool}) ->
  {Z.high(63n,i) == False{} : Bool}:
  bound = P.below(63n,1n+i,
    %Equal.sym(Bool,Z.high(63n,1n+i),False{},ok) :
      {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value} {==})
  D.clear(63n,i,B.lower(i,Z.weight(63n),bound))

def previous(+k: Nat, +i: Nat, p: S.Policy, +ok: {Z.high(2n+k,1n+i) == False{} : Bool}) ->
  {S.calculate_at(2n+k,S.Minus{},False{},p,S.word(1n+i),S.word(1n)) == S.word(i) : S.Value}:
  match p:
    case S.Exact{}: Bi.predecessor(k,i,ok)
    case S.Modulo{m}:
      %Bi.same(3n+k,i) : {S.word(S.difference(3n+k,i,0n)) == S.word(_) : S.Value}
      {==}

def stop(+i: Nat, xs: List<&2,List<&2,Nat>>, +q: F.Query, negative: {Z.high(63n,1n+i) == True{} : Bool}) ->
  {S.Good{F.fallback(q)} == S.Good{answer(1n+i,xs,q)} : S.Value}:
  %Equal.sym(Bool,Z.high(63n,1n+i),True{},negative) : {S.Good{F.fallback(q)} ==
    S.Good{Bool.pick(S.Atom,_,F.fallback(q),F.last(1n+i,xs,q))} : S.Value} {==}

def step(+i: Nat, +xs: List<&2,List<&2,Nat>>, +q: F.Query, +tail: S.Value,
         +ok: {Z.high(63n,1n+i) == False{} : Bool},
         ih: {tail == S.Good{answer(i,xs,q)} : S.Value}) ->
  {F.decide(q,S.row_at(xs,i),tail) == S.Good{answer(1n+i,xs,q)} : S.Value}:
  +row = S.row_at(xs,i)
  older : {tail == S.Good{F.last(i,xs,q)} : S.Value} =
    %clear(i,ok) : {tail == S.Good{Bool.pick(S.Atom,_,F.fallback(q),F.last(i,xs,q))} : S.Value}
    ih
  %Equal.sym(Bool,Z.high(63n,1n+i),False{},ok) :
    {F.decide(q,row,tail) == S.Good{Bool.pick(S.Atom,_,F.fallback(q),F.last(1n+i,xs,q))} : S.Value}
  F.chosen(q,row,tail,F.last(i,xs,q),older)
