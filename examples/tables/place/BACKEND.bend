import Base
import ./NodeMachine.bend as M
import ./NodeWalk.bend as P
import ./PROOF.bend as U
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def jump(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +again: S.Value) -> S.Value:
  S.choose(S.bit(a),again,S.choose(S.bit(b),again,S.choose(S.bit(c),again,
    S.choose(S.bit(Bool.not(d)),S.boundary(True{},1n),again))))

def route(sign: Cmp, order: Cmp, hit: Bool, a: Bool, b: Bool, c: Bool, d: Bool, sym: Nat, v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),S.boundary(True{},1n),
    Q.load(1n,order,S.choose(S.bit(Bool.not(hit)),jump(a,b,c,d,v),S.word(sym))))

def one(+xs: List<&2,List<&2,Nat>>, +i: Nat, again: S.Value) -> S.Value:
  +r = S.row_at(xs,i)
  +k = P.tag(r)
  route(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(k,17n),
    Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),U.symbol(r),again)

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, p: Nat, d: Nat, h: Nat, m: Nat, +i: Nat, ls: W.Locals) ->
  {M.run(limit,0n,xs,p,d,h,m,i,ls) == one(xs,i,S.Fault{}) : S.Value}:
  {==}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +p: Nat, +d: Nat, +h: Nat, +m: Nat,
         +i: Nat, +ls: W.Locals) ->
  {M.run(limit,1n+n,xs,p,d,h,m,i,ls) ==
    one(xs,i,M.run(limit,n,xs,p,d,h,m,P.next(xs,i),M.registers(xs,p,d,h,i,ls))) : S.Value}:
  {==}

def choose(a: Bool, b: Bool, c: Bool, d: Bool, +v: S.Value) ->
  {jump(a,b,c,d,v) == Bool.pick(S.Value,U.any(a,b,c,d),v,S.boundary(True{},1n)) : S.Value}:
  match a b c d:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{}: {==}

def correct(sign: Cmp, order: Cmp, hit: Bool, +a: Bool, +b: Bool, +c: Bool, +d: Bool, +sym: Nat, +v: S.Value) ->
  {route(sign,order,hit,a,b,c,d,sym,v) ==
   U.goal(sign,Cmp.is_lt(order),hit,U.any(a,b,c,d),sym,v) : S.Value}:
  match sign order hit:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case GT{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} True{}: {==}
    case GT{} LT{} True{}: {==}
    case EQ{} LT{} False{}: choose(a,b,c,d,v)
    case GT{} LT{} False{}: choose(a,b,c,d,v)

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +v: S.Value,
            ih: {v == P.spec(n,xs,P.next(xs,i)) : S.Value}) ->
  {one(xs,i,v) == P.spec(1n+n,xs,i) : S.Value}:
  +r = S.row_at(xs,i)
  +k = P.tag(r)
  %P.advance(n,xs,i,v,ih) : {one(xs,i,v) == _ : S.Value}
  correct(Z.compare(i,0n),Nat.cmp(i,S.rows(xs)),Nat.is_eq(k,17n),
    Nat.is_eq(k,21n),Nat.is_eq(k,22n),Nat.is_eq(k,23n),Nat.is_eq(k,18n),U.symbol(r),v)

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
