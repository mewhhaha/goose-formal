import Base
import ./NodeMachine.bend as M
import ./NodeWalk.bend as P
import ./PROOF.bend as U
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def jump(a: Bool, b: Bool, c: Bool, +v: S.Value) -> S.Value:
  S.choose(S.bit(a),v,S.choose(S.bit(b),v,S.choose(S.bit(Bool.not(c)),S.word(0n),v)))

def route(sign: Cmp, order: Cmp, x: Bool, y: Bool, a: Bool, b: Bool, c: Bool, v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.word(0n),
    Q.load(1n,order,S.choose(S.bit(x),S.word(1n),S.choose(S.bit(Bool.not(y)),jump(a,b,c,v),S.word(1n)))))

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, again: S.Value) -> S.Value:
  +k = P.tag(S.row_at(xs,i))
  route(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(k,22n),Nat.is_eq(k,23n),
    Nat.is_eq(k,21n),Nat.is_eq(k,18n),Nat.is_eq(k,45n),again)

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {M.run(limit,0n,xs,p,d,h,m,i,ls) == one(xs,i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
         +i: Nat, +ls: W.Locals) ->
  {M.run(limit,1n+n,xs,p,d,h,m,i,ls) ==
    one(xs,i,M.run(limit,n,xs,p,d,h,m,P.next(xs,i),M.registers(xs,p,d,h,i,ls))) : S.Value}:
  {==}

def choose(a: Bool, b: Bool, c: Bool, +v: S.Value) ->
  {jump(a,b,c,v) == Bool.pick(S.Value,U.any(a,b,c),v,S.word(0n)) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def correct(sign: Cmp, order: Cmp, x: Bool, y: Bool, +a: Bool, +b: Bool, +c: Bool, +v: S.Value) ->
  {route(sign,order,x,y,a,b,c,v) == U.goal(sign,Cmp.is_lt(order),x,y,U.any(a,b,c),v) : S.Value}:
  match sign order x y:
    case LT{} _ _ _: {==}
    case EQ{} EQ{} _ _: {==}
    case GT{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case GT{} GT{} _ _: {==}
    case EQ{} LT{} True{} _: {==}
    case GT{} LT{} True{} _: {==}
    case EQ{} LT{} False{} True{}: {==}
    case GT{} LT{} False{} True{}: {==}
    case EQ{} LT{} False{} False{}: choose(a,b,c,v)
    case GT{} LT{} False{} False{}: choose(a,b,c,v)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {one(xs,i,v) == P.spec(1n+n,xs,i) : S.Value}:
  +k = P.tag(S.row_at(xs,i))
  %P.advance(n,xs,i,v,ih) : {one(xs,i,v) == _ : S.Value}
  correct(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(k,22n),Nat.is_eq(k,23n),
    Nat.is_eq(k,21n),Nat.is_eq(k,18n),Nat.is_eq(k,45n),v)

def first(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat, +i: Nat, +ls: W.Locals) ->
  {M.run(limit,0n,xs,p,d,h,m,i,ls) == P.spec(1n,xs,i) : S.Value}:
  %advance(0n,xs,i,S.Fault{},{==}) : {M.run(limit,0n,xs,p,d,h,m,i,ls) == _ : S.Value}
  stop(limit,xs,p,d,h,m,i,ls)

def again(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
          +i: Nat, +ls: W.Locals,
          ih: {M.run(limit,n,xs,p,d,h,m,P.next(xs,i),M.registers(xs,p,d,h,i,ls)) ==
               P.spec(1n+n,xs,P.next(xs,i)) : S.Value}) ->
  {M.run(limit,1n+n,xs,p,d,h,m,i,ls) == P.spec(2n+n,xs,i) : S.Value}:
  %advance(1n+n,xs,i,M.run(limit,n,xs,p,d,h,m,P.next(xs,i),M.registers(xs,p,d,h,i,ls)),ih) :
    {M.run(limit,1n+n,xs,p,d,h,m,i,ls) == _ : S.Value}
  step(limit,n,xs,p,d,h,m,i,ls)

def Target.execution(xs,a,p,d,h,m):
  M.execute(~first,~again,xs,a,p,d,h,m)
