import Base
import ./Bits.bend as B
import ./Hash.bend as H
import ./Model.bend as Model
import ./Semantics.bend as S
import ./LifetimeWords.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety

def run(+r: Nat, +f: Nat, +t: Nat, +u: Nat, +v: Nat, +a: Bool, +b: Bool, +c: Bool, +h: Nat) ->
  {Model.run(r,f,t,u,v,a,b,c,h) ==
    S.word(A.raw(A.first_prime(),A.second_prime(),h,B.join(32n,r,f),B.join(32n,t,u),A.last(v,A.flags(a,b,c)))) : S.Value}:
  A.bits(a,b,c,+flag => A.work(S.word(h),B.join(32n,r,f),B.join(32n,t,u),v,flag))

def L.packed(r,f,t,u,v,a,b,c,h):
  +r = r
  +f = f
  +t = t
  +u = u
  +v = v
  +a = a
  +b = b
  +c = c
  +h = h
  %A.formula(A.first_prime(),A.second_prime(),h,B.join(32n,r,f),B.join(32n,t,u),A.last(v,A.flags(a,b,c))) :
    {Model.run(r,f,t,u,v,a,b,c,h) == S.word(_) : S.Value}
  run(r,f,t,u,v,a,b,c,h)

def has_value(+v: S.Value, +x: Nat, result: {v == S.word(x) : S.Value}) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (S.Word{x},result)

def Safety.total(r,f,t,u,v,a,b,c,h):
  +r = r
  +f = f
  +t = t
  +u = u
  +v = v
  +a = a
  +b = b
  +c = c
  +h = h
  has_value(Model.run(r,f,t,u,v,a,b,c,h),
    A.raw(A.first_prime(),A.second_prime(),h,B.join(32n,r,f),B.join(32n,t,u),A.last(v,A.flags(a,b,c))),
    run(r,f,t,u,v,a,b,c,h))
