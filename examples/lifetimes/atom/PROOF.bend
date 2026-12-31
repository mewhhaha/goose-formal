import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LifetimeWords.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety

def step(+first: List<&2,Bool>, +second: List<&2,Bool>, +seed: List<&2,Bool>, +x: Nat, +y: Nat, +z: Nat) ->
  {A.seeded(first,second,seed,x,y,z) ==
   H.xor(64n,H.mix(64n,B.value(second),H.mix(64n,B.value(first),B.value(seed),x),y),z) : Nat}:
  +a = S.by_literal(64n,S.seeded(64n,seed,x),first)
  +b = S.by_literal(64n,B.exclusive(64n,a,y),second)
  %A.step(first,B.value(seed),x) :
    {A.seeded(first,second,seed,x,y,z) == H.xor(64n,H.mix(64n,B.value(second),_,y),z) : Nat}
  %H.seeded(64n,seed,x) :
    {A.seeded(first,second,seed,x,y,z) == H.xor(64n,H.mix(64n,B.value(second),S.by_literal(64n,_,first),y),z) : Nat}
  %A.step(second,a,y) : {A.seeded(first,second,seed,x,y,z) == H.xor(64n,_,z) : Nat}
  H.pointwise(64n,b,z)

def record(r: Nat, f: Nat, t: Nat, u: Nat, v: Nat, a: Bool, b: Bool, c: Bool) -> S.Value:
  S.put(0n,S.word(r),S.put(1n,S.word(f),S.put(2n,S.word(t),S.put(3n,S.word(u),
    S.put(5n,S.word(v),S.put(6n,S.bit(a),S.put(7n,S.bit(b),S.put(8n,S.bit(c),S.blank()))))))))

def run(+r: Nat, +f: Nat, +t: Nat, +u: Nat, +v: Nat, +a: Bool, +b: Bool, +c: Bool) ->
  {Model.callee1(S.Good{S.Flags{A.seed()}},record(r,f,t,u,v,a,b,c)) ==
    S.word(A.seeded(A.first_prime(),A.second_prime(),A.seed(),B.join(32n,r,f),B.join(32n,t,u),A.last(v,A.flags(a,b,c)))) : S.Value}:
  A.bits(a,b,c,+flag => A.work(S.Good{S.Flags{A.seed()}},B.join(32n,r,f),B.join(32n,t,u),v,flag))

def halve(+v: S.Value, +a: Nat, b: Nat, before: {v == S.word(B.high(1n,a)) : S.Value},
          ok: {a == b : Nat}) -> {v == S.word(B.half(b)) : S.Value}:
  %ok : {v == S.word(B.half(_)) : S.Value}
  before

def finish(+h: Nat) -> L.Finished(h,Model.callee0(S.word(h))):
  +part = B.high(29n,h)
  +next = H.mix(64n,B.value(A.prime()),h,part)
  (halve(Model.callee0(S.word(h)),H.shifted(64n,A.prime(),31n,h,part),
     H.finish(64n,31n,next),{==},H.mixed(64n,A.prime(),31n,h,part)),
   H.reduced(63n,31n,next))

def captured(+r: Nat, +f: Nat, +t: Nat, +u: Nat, +v: Nat, +a: Bool, +b: Bool, +c: Bool) ->
  {Model.run(r,f,t,u,v,a,b,c) == Model.callee0(Model.callee1(S.Good{S.Flags{A.seed()}},record(r,f,t,u,v,a,b,c))) : S.Value}:
  {==}

def transfer(+v: S.Value, +h: Nat, +x: Nat, +out: S.Value, ok: {v == S.word(h) : S.Value}, eq: {h == x : Nat},
             actual: {out == Model.callee0(v) : S.Value}) -> L.Finished(x,out):
  %Equal.sym(S.Value,out,Model.callee0(v),actual) : L.Finished(x,_)
  %eq : L.Finished(_,Model.callee0(v))
  %Equal.sym(S.Value,v,S.word(h),ok) : L.Finished(h,Model.callee0(_))
  finish(h)

def L.key(r,f,t,u,v,a,b,c):
  +r = r
  +f = f
  +t = t
  +u = u
  +v = v
  +a = a
  +b = b
  +c = c
  +x = B.join(32n,r,f)
  +y = B.join(32n,t,u)
  +z = A.last(v,A.flags(a,b,c))
  transfer(Model.callee1(S.Good{S.Flags{A.seed()}},record(r,f,t,u,v,a,b,c)),
    A.seeded(A.first_prime(),A.second_prime(),A.seed(),x,y,z),
    H.xor(64n,H.mix(64n,B.value(A.second_prime()),H.mix(64n,B.value(A.first_prime()),B.value(A.seed()),x),y),z),
    Model.run(r,f,t,u,v,a,b,c),run(r,f,t,u,v,a,b,c),step(A.first_prime(),A.second_prime(),A.seed(),x,y,z),
    captured(r,f,t,u,v,a,b,c))

def result(+v: S.Value, +x: Nat, +out: S.Value, one: {v == S.word(x) : S.Value},
           outer: {out == Model.callee0(v) : S.Value}) -> (&a:S.Atom -> {out == S.Good{a} : S.Value}):
  %Equal.sym(S.Value,out,Model.callee0(v),outer) : (&a:S.Atom -> {_ == S.Good{a} : S.Value})
  %Equal.sym(S.Value,v,S.word(x),one) : (&a:S.Atom -> {Model.callee0(_) == S.Good{a} : S.Value})
  (S.Word{B.high(1n,H.shifted(64n,A.prime(),31n,x,B.high(29n,x)))},{==})

def Safety.total(r,f,t,u,v,a,b,c):
  +r = r
  +f = f
  +t = t
  +u = u
  +v = v
  +a = a
  +b = b
  +c = c
  result(Model.callee1(S.Good{S.Flags{A.seed()}},record(r,f,t,u,v,a,b,c)),
    A.seeded(A.first_prime(),A.second_prime(),A.seed(),B.join(32n,r,f),B.join(32n,t,u),A.last(v,A.flags(a,b,c))),
    Model.run(r,f,t,u,v,a,b,c),run(r,f,t,u,v,a,b,c),captured(r,f,t,u,v,a,b,c))
