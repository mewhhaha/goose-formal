import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Refine.bend as R
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def source(has: Bool, +inside: Bool, +k: Nat, +key: Nat, j: Nat, fallback: Nat) -> S.Value:
  +p : S.Policy = S.Exact{}
  test = S.binary(S.Eq{},p,S.within(inside,S.word(k)),S.word(3n))
  key_ok = S.binary(S.SignedGe{},p,S.within(inside,S.word(key)),S.word(0n))
  S.choose(S.binary(S.And{},p,S.binary(S.And{},p,S.bit(has),test),key_ok),S.word(j),S.word(fallback))

def filter(+integer: Bool, +index: Bool, +j: Nat, +fallback: Nat) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(integer),S.bit(index)),S.word(j),S.word(fallback)) ==
   L.select(True{},True{},integer,index,j,fallback) : S.Value}:
  match integer index:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def checked(+has: Bool, +inside: Bool, +k: Nat, +key: Nat, +j: Nat, +fallback: Nat) ->
  {source(has,inside,k,key,j,fallback) ==
   L.select(has,inside,Nat.is_eq(k,3n),Cmp.is_ge(Z.compare(key,0n)),j,fallback) : S.Value}:
  match has inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: filter(Nat.is_eq(k,3n),Cmp.is_ge(Z.compare(key,0n)),j,fallback)

def follow(+ys: List<&2,List<&2,Nat>>, +v: S.Value, +fallback: Nat) -> S.Value:
  +p : S.Policy = S.Exact{}
  +j = S.widen32(v)
  +tab = S.table(ys)
  k = S.apply(~S.column,tab,S.apply(~S.pair,j,S.word(0n)))
  key = S.apply(~S.column,tab,S.apply(~S.pair,j,S.word(14n)))
  present = S.binary(S.SignedGe32{},p,v,S.word(0n))
  ok = S.binary(S.And{},p,present,S.binary(S.Eq{},p,k,S.word(3n)))
  S.seq(v,S.choose(S.binary(S.And{},p,ok,S.binary(S.SignedGe{},p,key,S.word(0n))),j,S.word(fallback)))

def read(+sign: Cmp, +inside: Bool, +ys: List<&2,List<&2,Nat>>, +t: Nat, +fallback: Nat) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),follow(ys,S.within(inside,S.word(t)),fallback),S.word(fallback)) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.word(fallback),S.within(inside,L.found(ys,t,fallback))) : S.Value}:
  match sign inside:
    case LT{} _: {==}
    case EQ{} False{}: {==}
    case GT{} False{}: {==}
    case EQ{} True{}:
      +j = B.extend(31n,32n,t)
      checked(Cmp.is_ge(Z.compare32(t,0n)),Nat.is_lt(j,S.rows(ys)),L.kind(ys,j),L.key(ys,j),j,fallback)
    case GT{} True{}:
      +j = B.extend(31n,32n,t)
      checked(Cmp.is_ge(Z.compare32(t,0n)),Nat.is_lt(j,S.rows(ys)),L.kind(ys,j),L.key(ys,j),j,fallback)

def L.lookup(xs,ys,i,fallback):
  +xs = xs
  +i = i
  read(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),ys,L.ty(xs,i),fallback)

def gate(+sign: Cmp, +inside: Bool, +t: Nat, count: Nat) -> S.Value:
  +p : S.Policy = S.Exact{}
  +read = S.within(inside,S.word(t))
  S.binary(S.Or{},p,S.bit(Cmp.is_lt(sign)),
    S.binary(S.And{},p,S.bit(inside),
      S.binary(S.Or{},p,S.binary(S.SignedLt32{},p,read,S.word(0n)),
        S.binary(S.Lt{},p,S.widen32(read),S.word(count)))))

def permitted(+sign: Cmp, +inside: Bool, +integer: Bool, +index: Bool, +j: Nat, +fallback: Nat,
              ok: T.Active(S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(sign)),S.bit(inside)))) ->
  R.Defined(L.select(Cmp.is_ge(sign),inside,integer,index,j,fallback)):
  match sign inside:
    case LT{} _: Unit{}
    case EQ{} False{}: match ok:
    case GT{} False{}: match ok:
    case EQ{} True{}: Unit{}
    case GT{} True{}: Unit{}

def safe(+sign: Cmp, +inside: Bool, +ys: List<&2,List<&2,Nat>>, +t: Nat, +fallback: Nat,
         ok: T.Active(gate(sign,inside,t,S.rows(ys)))) ->
  R.Defined(Bool.pick(S.Value,Cmp.is_lt(sign),S.word(fallback),S.within(inside,L.found(ys,t,fallback)))):
  match sign inside:
    case LT{} _: Unit{}
    case EQ{} False{}: match ok:
    case GT{} False{}: match ok:
    case EQ{} True{}:
      +j = B.extend(31n,32n,t)
      permitted(Z.compare32(t,0n),Nat.is_lt(j,S.rows(ys)),Nat.is_eq(L.kind(ys,j),3n),
        Cmp.is_ge(Z.compare(L.key(ys,j),0n)),j,fallback,ok)
    case GT{} True{}:
      +j = B.extend(31n,32n,t)
      permitted(Z.compare32(t,0n),Nat.is_lt(j,S.rows(ys)),Nat.is_eq(L.kind(ys,j),3n),
        Cmp.is_ge(Z.compare(L.key(ys,j),0n)),j,fallback,ok)

def Safety.total(xs,ys,i,fallback,ok):
  +xs = xs
  +ys = ys
  +i = i
  +fallback = fallback
  R.value_result(Model.run(xs,ys,i,fallback),
    %Equal.sym(S.Value,Model.run(xs,ys,i,fallback),L.result(xs,ys,i,fallback),L.lookup(xs,ys,i,fallback)) : R.Defined(_)
    safe(Z.compare(i,0n),Nat.is_lt(i,S.rows(xs)),ys,L.ty(xs,i),fallback,
      T.yes(G.eval(E.entry(),C.inputs(xs,ys,i,fallback),S.Exact{}),ok)))

def Safety.satisfiable():
  ([[0n]],[[3n]],0n,9n,{==})
