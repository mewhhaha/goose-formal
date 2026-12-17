import Base
import ./Bits.bend as B
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T
import ./TypeQuery.bend as K

def select(+valid: Bool, +inside: Bool, +k: Nat, +element: Nat) -> S.Value:
  kind : S.Value = S.Good{Bool.pick(S.Atom,valid,S.Word{k},S.Word{0n})}
  S.choose(S.binary(S.Ne{},S.Exact{},kind,S.word(10n)),S.word(0n),S.within(inside,S.word(element)))

def selected(+is_fn: Bool, +element: Nat) ->
  {S.choose(S.bit(Bool.not(is_fn)),S.word(0n),S.word(element)) ==
   S.word(Bool.pick(Nat,is_fn,element,0n)) : S.Value}:
  match is_fn:
    case True{}: {==}
    case False{}: {==}

def choose(+neg: Bool, +huge: Bool, +inside: Bool, +k: Nat, +element: Nat) ->
  {select(K.valid(neg,huge,inside),inside,k,element) ==
    S.word(L.select(neg,huge,inside,Nat.is_eq(k,10n),element)) : S.Value}:
  match neg huge inside:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: selected(Nat.is_eq(k,10n),element)

def query(+ys: List<&2,List<&2,Nat>>, +v: S.Value) -> S.Value:
  +j = S.widen32(v)
  +types = S.table(ys)
  +p : S.Policy = S.Exact{}
  kind = S.seq(j,S.choose(S.binary(S.Or{},p,S.binary(S.SignedLt{},p,j,S.word(0n)),
    S.binary(S.SignedGe{},p,j,S.length(types))),S.word(0n),
    S.apply(~S.column,types,S.apply(~S.pair,j,S.word(0n)))))
  S.seq(v,S.choose(S.binary(S.Ne{},p,kind,S.word(10n)),S.word(0n),
    S.apply(~S.column,types,S.apply(~S.pair,j,S.word(1n)))))

def lookup(+inside: Bool, +ys: List<&2,List<&2,Nat>>, +t: Nat) ->
  {query(ys,S.within(inside,S.word(t))) ==
   S.within(inside,S.word(L.answer(ys,B.extend(31n,32n,t)))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +j = B.extend(31n,32n,t)
      +n = S.rows(ys)
      +k = S.cell(S.row_at(ys,j),0n)
      +e = S.cell(S.row_at(ys,j),1n)
      +neg = Z.high(63n,j)
      +huge = Z.high(63n,n)
      +ok = Nat.is_lt(j,n)
      %Equal.sym(S.Value,K.lookup(Cmp.is_lt(Z.compare(j,0n)),Cmp.is_ge(Z.compare(j,n)),ok,k),
        S.Good{Bool.pick(S.Atom,K.valid(neg,huge,ok),S.Word{k},S.Word{0n})},
        K.lookup_safe(neg,huge,j,n,k,S.Word{0n})) :
        {S.choose(S.binary(S.Ne{},S.Exact{},_,S.word(10n)),S.word(0n),S.within(ok,S.word(e))) ==
          S.word(L.answer(ys,j)) : S.Value}
      choose(neg,huge,ok,k,e)

def L.lookup(xs,ys,i):
  +xs = xs
  +i = i
  lookup(Nat.is_lt(i,S.rows(xs)),ys,L.ty(xs,i))

def present(+ok: Bool, +answer: Nat, allowed: T.Active(S.bit(ok))) ->
  {S.within(ok,S.word(answer)) == S.word(answer) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match allowed:

def Safety.total(xs,ys,i,allowed):
  +xs = xs
  +ys = ys
  +i = i
  +answer = L.answer(ys,B.extend(31n,32n,L.ty(xs,i)))
  (S.Word{answer},Equal.trans(S.Value,Model.run(xs,ys,i),L.result(xs,ys,i),S.word(answer),
    L.lookup(xs,ys,i),present(Nat.is_lt(i,S.rows(xs)),answer,T.yes(S.bit(Nat.is_lt(i,S.rows(xs))),allowed))))

def Safety.satisfiable():
  ([[0n]],[],0n,{==})
