import Base
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Hash.bend as H
import ./Mix.bend as M
import ./Semantics.bend as S

# Fold over the five type identity fields. TY_ARRAY is 5, and Goose
# substitutes -1 for the declaration in that case. State the calculation
# for a negative power of two and specialize z to zero at the call site.
def last(array: Bool, decl: Nat, z: Nat) -> Nat:
  Bool.pick(Nat,array,B.boundary(True{},z),decl)

def prefix(k: Nat, e: Nat, c: Nat, f: Nat) -> Nat:
  M.raw([e,c,f],64n,K.prime(),29n,M.start(64n,K.prime(),29n,K.seed(),k))

def finish(p: S.Policy, h: Nat, d: S.Value) -> S.Value:
  t = S.binary(S.BitXor{64n},S.Exact{},S.word(h),d)
  u = S.binary(S.Multiply{64n},S.Exact{},t,S.Good{S.Flags{K.prime()}})
  S.bind(u, +x =>
    S.bind(S.binary(S.BitXor{64n},S.Exact{},x,S.apply(~S.shr,x,S.word(29n))),+y =>
      S.checked_signed(p,63n,S.apply(~S.shr,y,S.word(1n)))))

def choice(p: S.Policy, h: Nat, d: Nat, array: Bool, z: Nat) -> S.Value:
  S.bind(S.choose(S.bit(array),S.boundary(True{},z),S.word(d)),v => finish(p,h,v))

def final(p: S.Policy, h: Nat, d: Nat) -> S.Value:
  S.checked_signed(p,63n,S.word(B.high(1n,H.shifted(64n,K.prime(),29n,h,d))))

def chosen(+p: S.Policy, +h: Nat, +d: Nat, array: Bool, +z: Nat) ->
  {choice(p,h,d,array,z) == final(p,h,last(array,d,z)) : S.Value}:
  match array:
    case True{}:
      %B.xor_boundary(h,z) :
        {choice(p,h,d,True{},z) == S.checked_signed(p,63n,S.word(B.high(1n,
          K.shift_xor(64n,29n,S.by_literal(64n,_,K.prime()))))) : S.Value}
      {==}
    case False{}:
      {==}

def first_four(+p: S.Policy,+k: Nat,+e: Nat,+c: Nat,+f: Nat,+d: Nat,+array: Bool,+z: Nat) ->
  {choice(p,prefix(k,e,c,f),d,array,z) ==
   S.checked_signed(p,63n,
     S.word(B.high(1n,M.raw([e,c,f,last(array,d,z)],64n,
       K.prime(),29n,M.start(64n,K.prime(),29n,K.seed(),k))))) : S.Value}:
  chosen(p,prefix(k,e,c,f),d,array,z)

def sound(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +z: Nat) ->
  {choice(S.Exact{},prefix(k,e,c,f),d,Nat.is_eq(k,5n),z) ==
   S.word(B.half(M.fold([k,e,c,f,last(Nat.is_eq(k,5n),d,z)],64n,
     B.value(K.prime()),29n,B.value(K.seed())))) : S.Value}:
  %M.from_seed(63n,K.prime(),29n,K.seed(),k,[e,c,f,last(Nat.is_eq(k,5n),d,z)]) :
    {choice(S.Exact{},prefix(k,e,c,f),d,Nat.is_eq(k,5n),z) == _ : S.Value}
  first_four(S.Exact{},k,e,c,f,d,Nat.is_eq(k,5n),z)

# The Wasm branch skips the assignment for every non-array kind.
def select(+p: S.Policy, +h: Nat, eq: Bool, +plain: Nat, +z: Nat) ->
  {S.choose(S.bit(Bool.not(eq)),final(p,h,plain),finish(p,h,S.boundary(True{},z))) ==
   choice(p,h,plain,eq,z) : S.Value}:
  match eq:
    case False{}:
      {==}
    case True{}:
      {==}
