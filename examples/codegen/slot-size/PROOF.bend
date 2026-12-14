import Base
import ./LAWS.bend as L
import ./Lookup.bend as D
import ./Query.bend as Q
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K
import ./TypeRow.bend as R
import ./TypeSize.bend as Y

def rule(length: Nat) -> K.Rule:
  K.BothOf{K.KindIs{7n},K.Read{Q.Nonnegative{length}}}

def relative(neg: Bool, past: Bool, +hit: Bool, tag: Nat, length: Nat, p: S.Policy) -> S.Value:
  K.eval(rule(length),K.lookup(neg,past,hit,tag),hit,p)

def source(neg: Bool, past: Bool, +hit: Bool, tag: Nat, +length: Nat, rest: S.Value, +p: S.Policy) -> S.Value:
  ref = relative(neg,past,hit,tag,length,p)
  S.choose(S.binary(S.And{},p,ref,Q.source(Q.EqualTo{length,0n},hit,p)),S.word(10n),rest)

def nonzero(+valid: Bool, +size: Nat) ->
  {S.choose(S.choose(S.bit(valid),S.bit(False{}),S.bit(False{})),S.word(10n),S.word(size)) ==
   S.word(size) : S.Value}:
  match valid:
    case True{}:
      {==}
    case False{}:
      {==}

def chosen(+ref: Bool, +len: Nat, +size: Nat) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.choose(S.bit(ref),S.bit(Cmp.is_ge(Z.compare(len,0n))),S.bit(False{})),
     S.bit(Nat.is_eq(len,0n))),S.word(10n),S.word(size)) ==
   S.word(Bool.pick(Nat,Bool.and(ref,Nat.is_eq(len,0n)),10n,size)) : S.Value}:
  match ref len:
    case False{} _:
      {==}
    case True{} 0n:
      {==}
    case True{} 1n+n:
      nonzero(Cmp.is_ge(Z.compare(1n+n,0n)),size)

def select(+neg: Bool, +past: Bool, +hit: Bool, +tag: Nat, +len: Nat, +size: Nat, ok: R.Legal(neg,past,hit)) ->
  {source(neg,past,hit,tag,len,S.word(size),S.Exact{}) ==
   S.word(Bool.pick(Nat,Bool.and(R.present(neg,past),Bool.and(Nat.is_eq(tag,7n),Nat.is_eq(len,0n))),
     10n,size)) : S.Value}:
  match neg past hit:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} False{}:
      match ok:
    case False{} False{} True{}:
      chosen(Nat.is_eq(tag,7n),len,size)

def L.slot(xs,id,wide):
  +xs = xs
  +id = id
  +wide = wide
  +size = S.rows(xs)
  +neg = R.negative(id)
  +past = R.past(id,size)
  +hit = D.inside(xs,id)
  +tag = D.field(xs,id,0n)
  +len = D.field(xs,id,11n)
  +rest = Y.source(Y.small(id),neg,past,hit,S.row_at(xs,id),wide,S.Exact{})
  %Equal.sym(S.Value,rest,S.word(Y.answer(xs,id,wide)),Y.measured(xs,id,wide)) :
    {source(neg,past,hit,tag,len,_,S.Exact{}) == S.word(L.answer(xs,id,wide)) : S.Value}
  select(neg,past,hit,tag,len,Y.answer(xs,id,wide),R.legal(id,size))

def Safety.total(xs,id,wide):
  +xs = xs
  +id = id
  +wide = wide
  (S.Word{L.answer(xs,id,wide)},L.slot(xs,id,wide))
