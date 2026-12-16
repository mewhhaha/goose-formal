import Base
import ./Token.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./LAWS.bend as L
import ./Safety.bend as Safety

def fetch(+xs: List<&2,Nat>, +i: Nat, hit: T.Active(S.bit(Nat.is_lt(i,S.count(xs))))) ->
  {S.within(Nat.is_lt(i,S.count(xs)),S.fetch(xs,i)) == S.word(L.nth(xs,i)) : S.Value}:
  match xs i:
    case Nil{} 0n: match hit:
    case Nil{} 1n+j: match hit:
    case h <> t 0n: {==}
    case h <> t 1n+j: fetch(t,j,hit)

def select(+xs: List<&2,Nat>, +i: Nat, +past: Bool,
           ok: T.Active(S.choose(S.bit(past),S.bit(True{}),S.bit(Nat.is_lt(i,S.count(xs)))))) ->
  {S.choose(S.bit(past),S.word(0n),S.within(Nat.is_lt(i,S.count(xs)),S.fetch(xs,i))) ==
   S.word(Bool.pick(Nat,past,0n,L.nth(xs,i))) : S.Value}:
  match past:
    case True{}: {==}
    case False{}: fetch(xs,i,ok)

def permitted(+xs: List<&2,Nat>, +i: S.Value, end: Nat, safe: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(safe),S.binary(S.Or{},S.Exact{},
    S.binary(S.SignedGe{},S.Exact{},i,S.word(end)),S.binary(S.Lt{},S.Exact{},i,S.word(S.count(xs)))))

def checked(+xs: List<&2,Nat>, +i: Nat, +end: Nat, +safe: Bool,
            ok: T.Active(permitted(xs,S.checked(safe,i),end,safe))) ->
  {S.choose(S.binary(S.SignedGe{},S.Exact{},S.checked(safe,i),S.word(end)),S.word(0n),
    S.apply(~S.index,S.view(xs),S.checked(safe,i))) == S.word(L.value(xs,i,end)) : S.Value}:
  match safe:
    case False{}: match ok:
    case True{}: select(xs,i,Cmp.is_ge(Z.compare(i,end)),ok)

def L.lookahead(xs,at,end,off,ok):
  +xs = xs
  +at = at
  +end = end
  +b = S.bits64(off)
  +i = S.sum(64n,at,b)
  +safe = S.safe(S.Plus{},63n,at,b)
  checked(xs,i,end,safe,T.yes(permitted(xs,S.checked(safe,i),end,safe),ok))

def Safety.total(xs,at,end,off,ok):
  +xs = xs
  +at = at
  +end = end
  +off = off
  (S.Word{L.peek(xs,at,end,off)},L.lookahead(xs,at,end,off,ok))

def Safety.satisfiable():
  (Nil{},(0n,(0n,(0n,{==}))))
