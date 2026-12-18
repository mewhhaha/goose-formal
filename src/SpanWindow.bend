import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Token.bend as Tk
import ./RowRange.bend as D
import ./RowBound.bend as H
import ./SpanInput.bend as F
import ./SpanRead.bend as Read
import ./SpanCount.bend as N

def enabled(b: Bool, proof: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},Tk.yes(S.bit(False{}),proof))

def clear(+k: Nat,+x: Nat,fit: Z.Below(x,Z.weight(k))) ->
  {Bool.not(Z.high(k,x)) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(k,x),False{},D.clear(k,x,fit)) : {Bool.not(_) == True{} : Bool} {==}

def walk(+buf: List<&2,Nat>, +at: Nat, +pat: List<&2,Nat>,
         +fits: {S.bit(Bool.not(Z.high(63n,Nat.add(at,S.count(pat))))) == S.bit(True{}) : S.Value},
         room: {S.bit(Nat.is_le(Nat.add(at,S.count(pat)),S.count(buf))) == S.bit(True{}) : S.Value}) ->
  {N.scan(1n+S.count(pat),F.Pattern{buf,at,pat},S.word(0n)) ==
   S.bit(F.all(S.count(pat),0n,F.Pattern{buf,at,pat})) : S.Value}:
  +n = S.count(pat)
  +end = Nat.add(at,n)
  +small = Bool.not(Z.high(63n,end))
  +inside = Nat.is_le(end,S.count(buf))
  admit : {Bool.and(small,inside) == True{} : Bool} =
    %Equal.sym(Bool,small,True{},enabled(small,fits)) : {Bool.and(_,inside) == True{} : Bool}
    enabled(inside,room)
  N.all(F.Pattern{buf,at,pat},admit,
    clear(63n,n,A.second_addend(at,n,Z.weight(63n),P.below(63n,end,fits))))

# A short window must return false without reading the buffer.
def checked(c: Cmp,+buf: List<&2,Nat>,+at: Nat,+pat: List<&2,Nat>,
            fits: {S.bit(Bool.not(Z.high(63n,Nat.add(at,S.count(pat))))) == S.bit(True{}) : S.Value},
            ok: {S.choose(S.bit(Cmp.is_gt(c)),S.bit(True{}),
               S.bit(Nat.is_le(Nat.add(at,S.count(pat)),S.count(buf)))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_gt(c)),S.bit(False{}),N.scan(1n+S.count(pat),F.Pattern{buf,at,pat},S.word(0n))) ==
   S.bit(Bool.and(Cmp.is_le(c),F.all(S.count(pat),0n,F.Pattern{buf,at,pat}))) : S.Value}:
  match c:
    case LT{}: walk(buf,at,pat,fits,ok)
    case EQ{}: walk(buf,at,pat,fits,ok)
    case GT{}: {==}

def result(buf: List<&2,Nat>,+at: Nat,to: Nat,+pat: List<&2,Nat>) -> Bool:
  +n = S.count(pat)
  Bool.and(Cmp.is_le(Z.compare(Nat.add(at,n),to)),F.all(n,0n,F.Pattern{buf,at,pat}))

def allowed(buf: List<&2,Nat>,+at: Nat,to: Nat,pat: List<&2,Nat>) -> S.Value:
  +n = S.count(pat)
  +end = Nat.add(at,n)
  S.choose(S.bit(Bool.not(Z.high(63n,end))),
    S.choose(F.guard(S.Exact{},at,n,to),S.bit(True{}),S.bit(Nat.is_le(end,S.count(buf)))),S.bit(False{}))

def compare(+buf: List<&2,Nat>,+at: Nat,+to: Nat,+pat: List<&2,Nat>,
            +ok: {allowed(buf,at,to,pat) == S.bit(True{}) : S.Value}) ->
  {F.matches(buf,at,to,pat,S.Exact{}) == S.bit(result(buf,at,to,pat)) : S.Value}:
  +n = S.count(pat)
  +end = Nat.add(at,n)
  +guard = F.guard(S.Exact{},at,n,to)
  +room = S.bit(Nat.is_le(end,S.count(buf)))
  +fits = H.left(Bool.not(Z.high(63n,end)),S.choose(guard,S.bit(True{}),room),ok)
  r = H.right(Bool.not(Z.high(63n,end)),S.choose(guard,S.bit(True{}),room),ok)
  +cmp = Z.compare(end,to)
  +sum = S.calculate(S.Plus{},False{},S.Exact{},S.word(at),S.word(n))
  +test : {guard == S.bit(Cmp.is_gt(cmp)) : S.Value} =
    %Equal.sym(S.Value,sum,S.word(end),Read.offset(at,n,P.below(63n,end,fits))) :
      {S.binary(S.SignedGt{},S.Exact{},_,S.word(to)) == S.bit(Cmp.is_gt(cmp)) : S.Value} {==}
  %Equal.sym(S.Value,guard,S.bit(Cmp.is_gt(cmp)),test) :
    {S.choose(_,S.bit(False{}),N.scan(1n+n,F.Pattern{buf,at,pat},S.word(0n))) ==
     S.bit(result(buf,at,to,pat)) : S.Value}
  checked(cmp,buf,at,pat,fits,
    %test : {S.choose(_,S.bit(True{}),room) == S.bit(True{}) : S.Value} r)
