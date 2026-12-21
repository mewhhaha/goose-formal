import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./FormalEntry.bend as E
import ./FormalGuard.bend as T
import ./FormalLimit.bend as L
import ./FormalPath.bend as P
import ./FormalPrefix.bend as F
import ./Goose.bend as G
import ./Requires.bend as Q
import ./RowBound.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SymbolThreshold.bend as H
import ./Token.bend as K

# A failed subtraction cannot discharge a successful condition.
def counted(safe: Bool,+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,
            ok: F.Yes(T.query(xs,f,S.checked(safe,n)))) ->
  P.valid(xs,f,n):
  match safe:
    case True{}: F.valid(xs,f,n,ok)
    case False{}: Empty.absurd(P.valid(xs,f,n),K.yes(S.Fault{},ok))

def local(safe: Bool,+s: Nat,+x: Nat,
          ok: F.Yes(S.calculate(S.Plus{},True{},S.Exact{},S.word(s),S.checked(safe,x)))) ->
  {S.safe(S.Plus{},63n,s,x) == True{} : Bool}:
  match safe:
    case True{}:
      +good = S.safe(S.Plus{},63n,s,x)
      L.yes(good,D.holds(good,ok))
    case False{}: Empty.absurd({S.safe(S.Plus{},63n,s,x) == True{} : Bool},K.yes(S.Fault{},ok))

def branch(a: Cmp,b: Cmp,+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: Nat,
           ok: F.Yes(S.choose(S.bit(Cmp.is_ge(a)),S.bit(True{}),
             S.choose(S.bit(Cmp.is_le(b)),T.query(xs,f,S.calculate(S.Minus{},False{},S.Exact{},S.word(q),S.word(e))),
               T.add(s,e))))) ->
  E.premise(a,b,xs,s,f,e,q):
  match a b:
    case LT{} GT{}: local(S.bound_safe(S.Minus{},63n,True{},0n,e),s,E.offset(e),ok)
    case LT{} LT{}: counted(S.safe(S.Minus{},63n,q,e),xs,f,S.difference(64n,q,e),ok)
    case LT{} EQ{}: counted(S.safe(S.Minus{},63n,q,e),xs,f,S.difference(64n,q,e),ok)
    case EQ{} _: Unit{}
    case GT{} _: Unit{}

def admit(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: Nat,
          same: {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) ==
            T.check(xs,S.bits64(s),S.bits64(f),S.bits64(e),S.word(q)) : S.Value},
          ok: {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  E.allowed(xs,s,f,e,q):
  +x = S.bits64(e)
  branch(Z.compare(x,0n),Z.compare(x,q),xs,S.bits64(s),S.bits64(f),x,q,
    %same : {_ == S.bit(True{}) : S.Value} ok)

def bridge(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+g: List<&2,Nat>,+h: List<&2,Nat>,
           same: {Q.entry() == T.quote(g) : G.Expr},
           value: {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude(g)) == S.word(B.value(B.expand(h,64n))) : S.Value},
           ok: {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  E.allowed(xs,s,f,e,B.value(B.expand(h,64n))):
  admit(xs,s,f,e,B.value(B.expand(h,64n)),T.verified(xs,s,f,e,g,B.value(B.expand(h,64n)),same,value),ok)

def accepted(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,
             ok: {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  E.allowed(xs,s,f,e,B.value(B.expand(H.groups(),64n))):
  bridge(xs,s,f,e,[64n,4n,61n],H.groups(),T.captured(),H.threshold(),ok)
