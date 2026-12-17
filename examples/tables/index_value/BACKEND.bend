import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

def probe(has: Bool, +order: Cmp, integer: Bool, index: Bool, j: Nat, +fallback: Nat) -> S.Value:
  S.choose(S.bit(has),Q.load(1n,order,S.choose(S.bit(integer),Q.load(1n,order,
    S.choose(S.bit(Bool.not(index)),S.word(fallback),S.word(j))),S.word(fallback))),S.word(fallback))

def select(+has: Bool, +order: Cmp, +integer: Bool, +index: Bool, +j: Nat, +fallback: Nat) ->
  {probe(has,order,integer,index,j,fallback) == L.select(has,Cmp.is_lt(order),integer,index,j,fallback) : S.Value}:
  match has order integer index:
    case False{} _ _ _: {==}
    case True{} GT{} _ _: {==}
    case True{} EQ{} _ _: {==}
    case True{} LT{} False{} _: {==}
    case True{} LT{} True{} False{}: {==}
    case True{} LT{} True{} True{}: {==}

def inspect(+ys: List<&2,List<&2,Nat>>, +t: Nat, fallback: Nat) -> S.Value:
  +j = B.extend(31n,32n,t)
  probe(Cmp.is_ge(Z.compare32(t,0n)),Nat.cmp(j,S.rows(ys)),Nat.is_eq(L.kind(ys,j),3n),
    Cmp.is_ge(Z.compare(L.key(ys,j),0n)),j,fallback)

def route(+sign: Cmp, +order: Cmp, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(Cmp.is_lt(sign)),no,Q.load(1n,order,yes)) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),no,S.within(Cmp.is_lt(order),yes)) : S.Value}:
  match sign order:
    case LT{} _: {==}
    case EQ{} LT{}: {==}
    case GT{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case GT{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} GT{}: {==}

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +fallback: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(i,0n))),S.word(fallback),
    Q.load(1n,Nat.cmp(i,S.rows(xs)),inspect(ys,L.ty(xs,i),fallback)))

def target(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +fallback: Nat) ->
  {machine(xs,ys,i,fallback) == L.result(xs,ys,i,fallback) : S.Value}:
  +t = L.ty(xs,i)
  +j = B.extend(31n,32n,t)
  +sign = Z.compare(i,0n)
  +order = Nat.cmp(i,S.rows(xs))
  %select(Cmp.is_ge(Z.compare32(t,0n)),Nat.cmp(j,S.rows(ys)),Nat.is_eq(L.kind(ys,j),3n),
    Cmp.is_ge(Z.compare(L.key(ys,j),0n)),j,fallback) :
    {machine(xs,ys,i,fallback) ==
      Bool.pick(S.Value,Cmp.is_lt(sign),S.word(fallback),S.within(Cmp.is_lt(order),_)) : S.Value}
  route(sign,order,inspect(ys,t,fallback),S.word(fallback))

def Target.execution(xs,ys,i,fallback,record,data0,header0,data1,header1,m):
  +xs = xs
  +ys = ys
  +i = i
  +fallback = fallback
  +result = L.result(xs,ys,i,fallback)
  +model = Model.run(xs,ys,i,fallback)
  Equal.trans(S.Value,machine(xs,ys,i,fallback),result,model,
    target(xs,ys,i,fallback),Equal.sym(S.Value,model,result,L.lookup(xs,ys,i,fallback)))
