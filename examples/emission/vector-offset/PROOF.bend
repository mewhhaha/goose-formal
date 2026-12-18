import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def last(+past: Bool,+fits: Bool,+x: Nat,+y: Nat,
         ok: T.Active(S.choose(S.bit(past),S.bit(fits),S.bit(True{})))) ->
  {S.choose(S.bit(past),S.checked(fits,y),S.word(x)) == S.word(Bool.pick(Nat,past,y,x)) : S.Value}:
  match past fits:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: {==}

def past(v: S.Value,size: Nat) -> S.Value:
  S.binary(S.SignedGt{},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},v,S.word(16n)),S.word(size))

def guard(+v: S.Value,+size: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.calculate(S.Plus{},True{},S.Exact{},v,S.word(16n)),
    S.choose(past(v,size),S.bit(S.safe(S.Minus{},63n,size,16n)),S.bit(True{})))

def select(+v: S.Value,+size: Nat) -> S.Value:
  S.seq(v,S.choose(past(v,size),S.calculate(S.Minus{},False{},S.Exact{},S.word(size),S.word(16n)),v))

def add(+fits: Bool,+x: Nat,+size: Nat,
        ok: T.Active(S.choose(S.bit(fits),S.choose(S.binary(S.SignedGt{},S.Exact{},S.checked(fits,S.sum(64n,x,16n)),S.word(size)),
          S.bit(S.safe(S.Minus{},63n,size,16n)),S.bit(True{})),S.bit(False{})))) ->
  {S.choose(S.binary(S.SignedGt{},S.Exact{},S.checked(fits,S.sum(64n,x,16n)),S.word(size)),
    S.calculate(S.Minus{},False{},S.Exact{},S.word(size),S.word(16n)),S.word(x)) == S.word(L.offset(x,size)) : S.Value}:
  match fits:
    case False{}: match ok:
    case True{}:
      last(Cmp.is_gt(Z.compare(S.sum(64n,x,16n),size)),S.safe(S.Minus{},63n,size,16n),x,S.difference(64n,size,16n),ok)

def product(+fits: Bool,+x: Nat,+size: Nat,
            ok: T.Active(S.choose(S.bit(fits),guard(S.checked(fits,x),size),S.bit(False{})))) ->
  {select(S.checked(fits,x),size) == S.word(L.offset(x,size)) : S.Value}:
  match fits:
    case False{}: match ok:
    case True{}: add(S.safe(S.Plus{},63n,x,16n),x,size,ok)

def L.window(chunk,size,ok):
  +x = S.bits64(chunk)
  +s = S.bits64(size)
  +fits = S.product_fits(x,16n)
  +v = S.multiply(64n,x,16n)
  product(fits,v,s,T.yes(S.choose(S.bit(fits),guard(S.checked(fits,v),s),S.bit(False{})),ok))

def Safety.total(chunk,size,ok):
  +chunk = chunk
  +size = size
  (S.Word{L.start(chunk,size)},L.window(chunk,size,ok))

def Safety.satisfiable():
  (0n,(16n,{==}))
