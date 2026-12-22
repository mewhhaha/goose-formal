import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Complement.bend as Two
import ./FormalEntry.bend as E
import ./FormalGuard.bend as T
import ./FormalLimit.bend as L
import ./FormalPath.bend as P
import ./FormalPrefix.bend as F
import ./FormalSubtract.bend as D
import ./Goose.bend as G
import ./Requires.bend as Q
import ./Residue.bend as R
import ./RowBound.bend as RB
import ./RowRange.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SymbolThreshold.bend as H

# Conversely the Boolean contract accepts every valid prefix. In
# particular, it imposes no constraints on rows outside that prefix.
def inside(+x: Nat,+b: Bool,sign: {Z.high(63n,x) == False{} : Bool},ok: {b == True{} : Bool}) ->
  F.Yes(F.gate(Z.high(63n,x),x,b)):
  %Equal.sym(Bool,Z.high(63n,x),False{},sign) : F.Yes(F.gate(_,x,b))
  %Equal.sym(Bool,Nat.is_ge(x,0n),True{},L.yes(Nat.is_ge(x,0n),L.nonnegative(x))) :
    F.Yes(S.choose(S.bit(_),S.bit(b),S.bit(False{})))
  %Equal.sym(Bool,b,True{},ok) : F.Yes(S.bit(_))
  {==}

def indexed(+xs: List<&2,List<&2,Nat>>,+j: Nat,+v: S.Value,ok: P.index(xs,j),rest: F.Yes(v)) ->
  F.Yes(F.check(T.test(S.Lt{},S.word(j),S.table(xs)),v)):
  (sign,small) = ok
  +b = Nat.is_lt(j,S.rows(xs))
  %Equal.sym(S.Value,F.gate(Z.high(63n,j),j,b),S.bit(True{}),inside(j,b,sign,R.smaller(j,S.rows(xs),small))) :
    F.Yes(F.check(_,v))
  rest

def done(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,eq: {n == i : Nat},ok: P.index(xs,j)) ->
  F.Yes(F.run(k,xs,n,i,j)):
  +b = Nat.is_lt(i,n)
  indexed(xs,j,F.turn(b,k,xs,n,i,j),ok,
    %Equal.sym(Bool,b,False{},%Equal.sym(Nat,n,i,eq) : {Nat.is_lt(i,_) == False{} : Bool} R.same(i)) :
      F.Yes(F.turn(_,k,xs,n,i,j))
    {==})

def step(+k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
         lt: {Nat.is_lt(i,n) == True{} : Bool},ok: P.index(xs,j),rest: F.Yes(F.run(k,xs,n,1n+i,P.read(xs,j,6n)))) ->
  F.Yes(F.run(1n+k,xs,n,i,j)):
  (sign,small) = ok
  +sign = sign
  +ltj = R.smaller(j,S.rows(xs),small)
  indexed(xs,j,F.turn(Nat.is_lt(i,n),1n+k,xs,n,i,j),(sign,RB.less(j,S.rows(xs),ltj)),
    %Equal.sym(Bool,Nat.is_lt(i,n),True{},lt) : F.Yes(F.turn(_,1n+k,xs,n,i,j))
    %Equal.sym(S.Value,F.go(1n+k,xs,n,i,j),F.run(k,xs,n,1n+i,P.read(xs,j,6n)),
      F.advance(k,xs,n,i,j,(sign,RB.less(j,S.rows(xs),ltj)))) : F.Yes(_)
    rest)

def walk(d: Nat,k: Nat,+xs: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,
         +eq: {n == Nat.add(i,d) : Nat},bound: Z.Below(d,1n+k),path: P.prefix(d,xs,j)) ->
  F.Yes(F.run(k,xs,n,i,j)):
  match d k:
    case 0n +r: done(r,xs,n,i,j,Equal.trans(Nat,n,Nat.add(i,0n),i,eq,A.right_zero(i)),path)
    case 1n+ +t 0n: Empty.absurd(F.Yes(F.run(0n,xs,n,i,j)),B.impossible(t,bound))
    case 1n+ +t 1n+ +r:
      (head,tail) = path
      step(r,xs,n,i,j,
        %Equal.sym(Nat,n,Nat.add(i,1n+t),eq) : {Nat.is_lt(i,_) == True{} : Bool} R.more(i,t),
        head,walk(t,r,xs,n,1n+i,P.read(xs,j,6n),P.forward(i,t,n,eq),bound,tail))

def query(+xs: List<&2,List<&2,Nat>>,+f: Nat,+n: Nat,fit: Z.Below(n,Z.weight(63n)),ok: P.valid(xs,f,n)) ->
  F.Yes(T.query(xs,f,S.word(n))):
  (room,rest) = ok
  (first,path) = rest
  (sign,small) = first
  +sign = sign
  +lt = R.smaller(f,S.rows(xs),small)
  +size = S.rows(xs)
  +bound = R.smaller(n,1n+size,room)
  +b = Nat.is_le(n,size)
  %Equal.sym(S.Value,F.gate(Z.high(63n,n),n,b),S.bit(True{}),
    inside(n,b,W.clear(63n,n,fit),%Z.closed(n,size) : {_ == True{} : Bool} bound)) :
    F.Yes(F.check(_,F.initial(xs,f,n)))
  indexed(xs,f,F.begin(xs,f,n),(sign,RB.less(f,size,lt)),
    %Equal.sym(S.Value,F.begin(xs,f,n),F.run(size,xs,n,0n,P.read(xs,f,4n)),
      F.seed(xs,f,n,(sign,RB.less(f,size,lt)))) : F.Yes(_)
    walk(n,size,xs,n,0n,P.read(xs,f,4n),{==},RB.less(n,1n+size,bound),path))

def counted(+xs: List<&2,List<&2,Nat>>,+f: Nat,+e: Nat,+q: Nat,
            valid: Z.Below(e,Z.weight(64n)),range: Z.Below(q,Z.weight(64n)) & Z.Below(q,Z.weight(64n)),
            +neg: {Z.high(63n,e) == True{} : Bool},+low: {Z.high(63n,q) == True{} : Bool},
            le: A.Truth(Cmp.is_le(Z.compare(e,q))),ok: P.valid(xs,f,S.difference(64n,q,e))) ->
  F.Yes(T.query(xs,f,S.calculate(S.Minus{},False{},S.Exact{},S.word(q),S.word(e)))):
  (p,r) = range
  +n = S.difference(64n,q,e)
  %Equal.sym(Bool,S.safe(S.Minus{},63n,q,e),True{},D.safe(63n,q,e,p,valid,low,neg)) :
    F.Yes(T.query(xs,f,S.checked(_,n)))
  query(xs,f,n,D.fit(63n,q,e,r,low,neg,le),ok)

def local(+s: Nat,+e: Nat,valid: Z.Below(e,Z.weight(64n)),neg: {Z.high(63n,e) == True{} : Bool},
          add: {S.safe(S.Plus{},63n,s,E.offset(e)) == True{} : Bool}) ->
  F.Yes(T.add(s,e)):
  %Equal.sym(Bool,S.bound_safe(S.Minus{},63n,True{},0n,e),True{},E.base(e,valid,neg)) :
    F.Yes(S.calculate(S.Plus{},True{},S.Exact{},S.word(s),S.checked(_,E.offset(e))))
  %Equal.sym(Bool,S.safe(S.Plus{},63n,s,E.offset(e)),True{},add) : F.Yes(S.bit(_))
  {==}

def split(+a: Cmp,+b: Cmp,+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: Nat,
          ok: E.premise(a,b,xs,s,f,e,q),
          go: A.Truth(Cmp.is_lt(a)) -> A.Truth(Cmp.is_le(b)) ->
              P.valid(xs,f,S.difference(64n,q,e)) ->
              F.Yes(T.query(xs,f,S.calculate(S.Minus{},False{},S.Exact{},S.word(q),S.word(e)))),
          other: A.Truth(Cmp.is_lt(a)) -> {S.safe(S.Plus{},63n,s,E.offset(e)) == True{} : Bool} -> F.Yes(T.add(s,e))) ->
  F.Yes(S.choose(S.bit(Cmp.is_ge(a)),S.bit(True{}),
    S.choose(S.bit(Cmp.is_le(b)),T.query(xs,f,S.calculate(S.Minus{},False{},S.Exact{},S.word(q),S.word(e))),
      T.add(s,e)))):
  match a b:
    case LT{} GT{}: other(Unit{})(ok)
    case LT{} LT{}: go(Unit{})(Unit{})(ok)
    case LT{} EQ{}: go(Unit{})(Unit{})(ok)
    case EQ{} _: {==}
    case GT{} _: {==}

def decide(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+q: Nat,
           pair: Z.Below(e,Z.weight(64n)) & Z.Below(e,Z.weight(64n)),range: Z.Below(q,Z.weight(64n)),
           low: {Z.high(63n,q) == True{} : Bool},
           ok: E.premise(Z.compare(e,0n),Z.compare(e,q),xs,s,f,e,q)) ->
  F.Yes(T.check(xs,s,f,e,S.word(q))):
  (u,v) = pair
  split(Z.compare(e,0n),Z.compare(e,q),xs,s,f,e,q,ok,
    lt => le => path => counted(xs,f,e,q,u,Two.twice(q,Z.weight(64n),range),D.negative(63n,e,lt),low,le,path),
    lt => add => local(s,e,v,D.negative(63n,e,lt),add))

def bridge(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,+g: List<&2,Nat>,+h: List<&2,Nat>,
           same: {Q.entry() == T.quote(g) : G.Expr},
           value: {S.calculate(S.Minus{},False{},S.Exact{},S.word(0n),S.magnitude(g)) == S.word(B.value(B.expand(h,64n))) : S.Value},
           width: {B.width(B.expand(h,64n)) == 64n : Nat},tag: A.Truth(B.at(63n,B.expand(h,64n))),
           ok: E.allowed(xs,s,f,e,B.value(B.expand(h,64n)))) ->
  {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) == S.bit(True{}) : S.Value}:
  +q = B.value(B.expand(h,64n))
  +check = T.check(xs,S.bits64(s),S.bits64(f),S.bits64(e),S.word(q))
  Equal.trans(S.Value,G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}),check,S.bit(True{}),
    T.verified(xs,s,f,e,g,q,same,value),
    decide(xs,S.bits64(s),S.bits64(f),B.low(64n,e),q,Two.twice(B.low(64n,e),Z.weight(64n),B.low_fits(64n,e)),
      L.fit(h,width),L.high(h,tag),ok))

def accepts(+xs: List<&2,List<&2,Nat>>,+s: Nat,+f: Nat,+e: Nat,
            ok: E.allowed(xs,s,f,e,B.value(B.expand(H.groups(),64n)))) ->
  {G.eval(Q.entry(),C.inputs(xs,s,f,e),S.Exact{}) == S.bit(True{}) : S.Value}:
  bridge(xs,s,f,e,[64n,4n,61n],H.groups(),T.captured(),H.threshold(),{==},Unit{},ok)
