import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

def path(negative: Bool, past: Bool, +order: Cmp, is_fn: Bool, element: Nat) -> S.Value:
  S.choose(S.bit(negative),S.word(0n),
    S.choose(S.bit(Bool.not(past)),Q.load(0n,order,
      S.choose(S.bit(Bool.not(Bool.not(is_fn))),Q.load(1n,order,S.word(element)),S.word(0n))),
      S.word(0n)))

def tested(+order: Cmp, +is_fn: Bool, +e: Nat) ->
  {path(False{},Cmp.is_ge(order),order,is_fn,e) ==
    S.word(L.select(False{},False{},Cmp.is_lt(order),is_fn,e)) : S.Value}:
  match order is_fn:
    case EQ{} _: {==}
    case GT{} _: {==}
    case LT{} True{}: {==}
    case LT{} False{}: {==}

def choose(+neg: Bool, +huge: Bool, +j: Nat, +n: Nat, +is_fn: Bool, +e: Nat) ->
  {path(Cmp.is_lt(Z.order(neg,False{},j,0n)),Cmp.is_ge(Z.order(neg,huge,j,n)),Nat.cmp(j,n),is_fn,e) ==
    S.word(L.select(neg,huge,Nat.is_lt(j,n),is_fn,e)) : S.Value}:
  match neg huge j:
    case True{} _ _: {==}
    case False{} True{} 0n: {==}
    case False{} True{} 1n+i: {==}
    case False{} False{} 0n: tested(Nat.cmp(0n,n),is_fn,e)
    case False{} False{} 1n+i: tested(Nat.cmp(1n+i,n),is_fn,e)

def read(+order: Cmp, +ys: List<&2,List<&2,Nat>>, +j: Nat) -> S.Value:
  +n = S.rows(ys)
  +row = S.row_at(ys,j)
  Q.load(1n,order,path(Cmp.is_lt(Z.compare(j,0n)),Cmp.is_ge(Z.compare(j,n)),
    Nat.cmp(j,n),Nat.is_eq(S.cell(row,0n),10n),S.cell(row,1n)))

def lookup(+order: Cmp, +ys: List<&2,List<&2,Nat>>, +j: Nat) ->
  {read(order,ys,j) == S.within(Cmp.is_lt(order),S.word(L.answer(ys,j))) : S.Value}:
  match order:
    case EQ{}: {==}
    case GT{}: {==}
    case LT{}:
      +n = S.rows(ys)
      +row = S.row_at(ys,j)
      choose(Z.high(63n,j),Z.high(63n,n),j,n,Nat.is_eq(S.cell(row,0n),10n),S.cell(row,1n))

def Target.execution(xs,ys,i,record,d,h,e,a,m):
  +xs = xs
  +ys = ys
  +i = i
  +order = Nat.cmp(i,S.rows(xs))
  +j = B.extend(31n,32n,L.ty(xs,i))
  +model = Model.run(xs,ys,i)
  +result = L.result(xs,ys,i)
  Equal.trans(S.Value,read(order,ys,j),result,model,lookup(order,ys,j),
    Equal.sym(S.Value,model,result,L.lookup(xs,ys,i)))
