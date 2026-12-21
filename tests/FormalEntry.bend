import Base
import ./Capture.bend as Capture
import ./Goose.bend as Goose
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./FormalLimit.bend as L
import ./FormalPath.bend as P
import ./FormalSource.bend as U
import ./FormalSubtract.bend as D
import ./Model.bend as M
import ./Residue.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedGroups.bend as G
import ./SignedMath.bend as Math
import ./SymbolThreshold.bend as H

def offset(e: Nat) -> Nat:
  S.bound_result(S.Minus{},64n,True{},0n,e)

# Branches carry only their own obligations. The result is specified
# independently by indexing the last reached row or by word arithmetic.
def premise(a: Cmp,b: Cmp,xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,e: Nat,q: Nat) -> Type:
  match a b:
    case LT{} GT{}: {S.safe(S.Plus{},63n,s,offset(e)) == True{} : Bool}
    case LT{} _: P.valid(xs,f,S.difference(64n,q,e))
    case _ _: Unit

def answer(a: Cmp,b: Cmp,xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,e: Nat,q: Nat) -> Nat:
  match a b:
    case LT{} GT{}: S.sum(64n,s,offset(e))
    case LT{} _: P.result(xs,f,S.difference(64n,q,e))
    case _ _: e

def fallback(s: Nat,e: Nat) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},S.word(s),
    S.calculate(S.Minus{},False{},S.Exact{},S.boundary(True{},0n),S.word(e)))

def minus_one(+k: Nat,+e: Nat,valid: Z.Below(e,Z.weight(1n+k)),neg: {Z.high(k,e) == True{} : Bool}) ->
  {S.safe(S.Minus{},k,Z.mask(1n+k),e) == True{} : Bool}:
  D.safe(k,Z.mask(1n+k),e,R.self(Z.mask(1n+k)),valid,G.highest(k),neg)

def edge(+k: Nat,+e: Nat,+bits: Nat,zero: {bits == 0n : Nat},width: {Nat.sub(64n,bits) == 1n+k : Nat},
         valid: Z.Below(e,Z.weight(1n+k)),neg: {Z.high(k,e) == True{} : Bool}) ->
  {S.bound_safe(S.Minus{},k,True{},bits,e) == True{} : Bool}:
  Equal.trans(Bool,S.bound_safe(S.Minus{},k,True{},bits,e),S.safe(S.Minus{},k,B.boundary(True{},bits),e),True{},
    Math.literal_safe(S.Minus{},k,True{},bits,e),
    %Equal.sym(Nat,Nat.sub(64n,bits),1n+k,width) : {S.safe(S.Minus{},k,B.shift(bits,Z.mask(_)),e) == True{} : Bool}
    %Equal.sym(Nat,bits,0n,zero) : {S.safe(S.Minus{},k,B.shift(_,Z.mask(1n+k)),e) == True{} : Bool}
    minus_one(k,e,valid,neg))

def base(+e: Nat,valid: Z.Below(e,Z.weight(64n)),neg: {Z.high(63n,e) == True{} : Bool}) ->
  {S.bound_safe(S.Minus{},63n,True{},0n,e) == True{} : Bool}:
  edge(63n,e,0n,{==},{==},valid,neg)

def local(+s: Nat,+e: Nat,valid: Z.Below(e,Z.weight(64n)),neg: {Z.high(63n,e) == True{} : Bool},
          add: {S.safe(S.Plus{},63n,s,offset(e)) == True{} : Bool}) ->
  {fallback(s,e) == S.word(S.sum(64n,s,offset(e))) : S.Value}:
  +safe = S.bound_safe(S.Minus{},63n,True{},0n,e)
  %Equal.sym(Bool,safe,True{},base(e,valid,neg)) :
    {S.calculate(S.Plus{},False{},S.Exact{},S.word(s),S.checked(_,offset(e))) == S.word(S.sum(64n,s,offset(e))) : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,s,offset(e)),True{},add) :
    {S.checked(_,S.sum(64n,s,offset(e))) == S.word(S.sum(64n,s,offset(e))) : S.Value}
  {==}

def bind(+xs: List<&2,List<&2,Nat>>,f: Nat,n: S.Value) -> S.Value:
  S.bind(n,+v => S.bind(U.seed(xs,f),+state => M.walk(1n+S.rows(xs),S.table(xs),v,state)))

def arm(xs: List<&2,List<&2,Nat>>,f: Nat,e: Nat,q: S.Value) -> S.Value:
  bind(xs,f,S.calculate(S.Minus{},False{},S.Exact{},q,S.word(e)))

def counted(+xs: List<&2,List<&2,Nat>>,+f: Nat,+e: Nat,+q: Nat,
            valid: Z.Below(e,Z.weight(64n)),range: Z.Below(q,Z.weight(64n)) & Z.Below(q,Z.weight(64n)),
            +neg: {Z.high(63n,e) == True{} : Bool},+low: {Z.high(63n,q) == True{} : Bool},
            le: A.Truth(Cmp.is_le(Z.compare(e,q))),ok: P.valid(xs,f,S.difference(64n,q,e))) ->
  {arm(xs,f,e,S.word(q)) == S.word(P.result(xs,f,S.difference(64n,q,e))) : S.Value}:
  (p,r) = range
  +n = S.difference(64n,q,e)
  +safe = S.safe(S.Minus{},63n,q,e)
  %Equal.sym(Bool,safe,True{},D.safe(63n,q,e,p,valid,low,neg)) :
    {bind(xs,f,S.checked(_,n)) == S.word(P.result(xs,f,n)) : S.Value}
  P.exact(xs,f,n,D.fit(63n,q,e,r,low,neg,le),ok)

def route(a: Cmp,b: Cmp,+xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,+e: Nat,q: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(a)),S.word(e),
    S.choose(S.bit(Cmp.is_le(b)),arm(xs,f,e,S.word(q)),fallback(s,e)))

def split(+a: Cmp,+b: Cmp,+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: Nat,
          ok: premise(a,b,xs,s,f,e,q),
          go: A.Truth(Cmp.is_lt(a)) -> A.Truth(Cmp.is_le(b)) ->
              P.valid(xs,f,S.difference(64n,q,e)) ->
              {arm(xs,f,e,S.word(q)) == S.word(P.result(xs,f,S.difference(64n,q,e))) : S.Value},
          other: A.Truth(Cmp.is_lt(a)) -> {S.safe(S.Plus{},63n,s,offset(e)) == True{} : Bool} ->
                 {fallback(s,e) == S.word(S.sum(64n,s,offset(e))) : S.Value}) ->
  {route(a,b,xs,s,f,e,q) == S.word(answer(a,b,xs,s,f,e,q)) : S.Value}:
  match a b:
    case LT{} GT{}: other(Unit{})(ok)
    case LT{} LT{}: go(Unit{})(Unit{})(ok)
    case LT{} EQ{}: go(Unit{})(Unit{})(ok)
    case EQ{} _: {==}
    case GT{} _: {==}

def decide(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: Nat,
           eq: Z.Below(e,Z.weight(64n)) & Z.Below(e,Z.weight(64n)),range: Z.Below(q,Z.weight(64n)),
           low: {Z.high(63n,q) == True{} : Bool},
           ok: premise(Z.compare(e,0n),Z.compare(e,q),xs,s,f,e,q)) ->
  {route(Z.compare(e,0n),Z.compare(e,q),xs,s,f,e,q) ==
     S.word(answer(Z.compare(e,0n),Z.compare(e,q),xs,s,f,e,q)) : S.Value}:
  (u,v) = eq
  split(Z.compare(e,0n),Z.compare(e,q),xs,s,f,e,q,ok,
    lt => le => path => counted(xs,f,e,q,u,C.twice(q,Z.weight(64n),range),D.negative(63n,e,lt),low,le,path),
    lt => add => local(s,e,v,D.negative(63n,e,lt),add))

def select(+xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,+e: Nat,+q: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(e,0n))),S.word(e),
    S.choose(S.binary(S.SignedLe{},S.Exact{},S.word(e),q),arm(xs,f,e,q),fallback(s,e)))

def routed(+g: List<&2,Nat>,+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: Nat,
           neg: {U.minus(g) == S.word(q) : S.Value}) ->
  {U.invoked(g,U.inputs(xs),S.word(s),S.word(f),S.word(e)) ==
    route(Z.compare(e,0n),Z.compare(e,q),xs,s,f,e,q) : S.Value}:
  +test = Cmp.is_ge(Z.compare(e,0n))
  %neg : {U.invoked(g,U.inputs(xs),S.word(s),S.word(f),S.word(e)) == select(xs,s,f,e,_) : S.Value}
  U.sign(g,U.inputs(xs),S.word(s),S.word(f),S.word(e),test)

def allowed(xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,+e: Nat,+q: Nat) -> Type:
  premise(Z.compare(S.bits64(e),0n),Z.compare(S.bits64(e),q),xs,S.bits64(s),S.bits64(f),S.bits64(e),q)

def expected(xs: List<&2,List<&2,Nat>>,s: Nat,f: Nat,+e: Nat,+q: Nat) -> Nat:
  answer(Z.compare(S.bits64(e),0n),Z.compare(S.bits64(e),q),xs,S.bits64(s),S.bits64(f),S.bits64(e),q)

def from_words(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+g: List<&2,Nat>,+q: Nat,
               value: {U.minus(g) == S.word(q) : S.Value},
               emitted: {M.run(xs,s,f,e) == U.invoked(g,U.inputs(xs),S.word64(s),S.word64(f),S.word64(e)) : S.Value},
               fit: Z.Below(q,Z.weight(64n)),neg: {Z.high(63n,q) == True{} : Bool},
               ok: allowed(xs,s,f,e,q)) ->
  {M.run(xs,s,f,e) == S.word(expected(xs,s,f,e,q)) : S.Value}:
  +x = B.low(64n,e)
  +y = S.bits64(s)
  +z = S.bits64(f)
  +out = S.word(expected(xs,s,f,e,q))
  +call = U.invoked(g,U.inputs(xs),S.word64(s),S.word64(f),S.word64(e))
  Equal.trans(S.Value,M.run(xs,s,f,e),call,out,emitted,
    Equal.trans(S.Value,call,route(Z.compare(x,0n),Z.compare(x,q),xs,y,z,x,q),out,
      routed(g,xs,y,z,x,q,value),
      decide(xs,y,z,x,q,C.twice(B.low(64n,e),Z.weight(64n),B.low_fits(64n,e)),fit,neg,ok)))

# Check both the signed Wasm payload and the source negation without
# expanding either word into a unary literal during elaboration.
def bridge(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+g: List<&2,Nat>,+h: List<&2,Nat>,
           value: {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude(g)) == S.word(B.value(B.expand(h,64n))) : S.Value},
           emitted: {M.run(xs,s,f,e) == U.invoked(g,U.inputs(xs),S.word64(s),S.word64(f),S.word64(e)) : S.Value},
           width: {B.width(B.expand(h,64n)) == 64n : Nat},tag: A.Truth(B.at(63n,B.expand(h,64n))),
           ok: allowed(xs,s,f,e,B.value(B.expand(h,64n)))) ->
  {M.run(xs,s,f,e) == S.word(expected(xs,s,f,e,B.value(B.expand(h,64n)))) : S.Value}:
  from_words(xs,s,f,e,g,B.value(B.expand(h,64n)),value,emitted,L.fit(h,width),L.high(h,tag),ok)

def exact(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,
          ok: allowed(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) ->
  {M.run(xs,s,f,e) == S.word(expected(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) : S.Value}:
  bridge(xs,s,f,e,[64n,4n,61n],H.groups(),H.threshold(),{==},{==},Unit{},ok)

def source(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,
           ok: allowed(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) ->
  {Goose.eval(Capture.tree(),Capture.inputs(xs,s,f,e),S.Exact{}) ==
    S.word(expected(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) : S.Value}:
  +eval = Goose.eval(Capture.tree(),Capture.inputs(xs,s,f,e),S.Exact{})
  Equal.trans(S.Value,eval,M.run(xs,s,f,e),S.word(expected(xs,s,f,e,B.value(B.expand(H.groups(),64n)))),
    Equal.sym(S.Value,M.run(xs,s,f,e),eval,U.translation(xs,s,f,e)),exact(xs,s,f,e,ok))

def carry(-model: S.Value,-machine: S.Value,+v: Nat,ok: {model == S.word(v) : S.Value},
          transfer: @answer:S.Atom -> {model == S.Good{answer} : S.Value} ->
                     {machine == S.Good{answer} : S.Value}) ->
  {machine == S.word(v) : S.Value}:
  transfer(S.Word{v})(ok)
