import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Semantics.bend as S

def halve(+v: S.Value, +a: Nat, b: Nat, before: {v == S.word(B.high(1n,a)) : S.Value},
          ok: {a == b : Nat}) -> {v == S.word(B.half(b)) : S.Value}:
  %ok : {v == S.word(B.half(_)) : S.Value}
  before

def L.finalize(h):
  +h = h
  +part = B.high(29n,h)
  (halve(Model.run(h),H.shifted(64n,L.prime(),31n,h,part),
    H.finish(64n,31n,H.mix(64n,B.value(L.prime()),h,part)),{==},
    H.mixed(64n,L.prime(),31n,h,part)),
   H.reduced(63n,31n,H.mix(64n,B.value(L.prime()),h,part)))
