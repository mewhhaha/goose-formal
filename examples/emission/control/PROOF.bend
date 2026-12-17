import Base
import ./Requires.bend as Requires
import ./Goose.bend as G
import ./Capture.bend as C
import ./LAWS.bend as L
import ./Memarg.bend as A
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Positive.bend as P
import ./SignedOrder.bend as O
import ./Model.bend as Model

# Signed.within relates the bit test to a strict bound by a power of two.
def admitted(+xs: List<&2,Nat>, +i: Nat, +wide: Bool,
             ok: {G.eval(Requires.entry(),C.inputs(xs,i,wide),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {S.bit(Bool.not(Z.high(L.bits(wide),S.bits64(i)))) == S.bit(True{}) : S.Value}:
  match wide:
    case True{}: ok
    case False{}: ok

def checked(+k: Nat, +n: Nat, fits: Z.Below(n,Z.weight(k))) ->
  {S.checked_signed(S.Exact{},k,S.word(n)) == S.word(n) : S.Value}:
  +h = Z.weight(k)
  %Equal.sym(Bool,Z.high(k,n),Nat.is_ge(n,h),Z.sign_threshold(k,n)) :
    {S.within(Bool.not(_),S.word(n)) == S.word(n) : S.Value}
  %Equal.sym(Cmp,Nat.cmp(n,h),LT{},O.less(n,h,fits)) :
    {S.within(Bool.not(Cmp.is_ge(_)),S.word(n)) == S.word(n) : S.Value}
  {==}

def permit(+extra: Nat, +k: Nat, +n: Nat, ok: {S.bit(Bool.not(Z.high(k,n))) == S.bit(True{}) : S.Value}) ->
  {S.checked_signed(S.Exact{},Nat.add(extra,k),S.word(n)) == S.word(n) : S.Value}:
  checked(Nat.add(extra,k),n,P.widen(extra,k,n,P.below(k,n,ok)))

def scaled(+xs: List<&2,Nat>, +tag: Nat, +align: Nat, +wide: Bool,
           +k: Nat, +n: Nat, +stride: Nat, fits: {S.checked_signed(S.Exact{},k,S.word(n)) == S.word(n) : S.Value}) ->
  {S.chain(Model.callee0(S.buffer(xs),S.word(tag),S.word(align),
    S.binary(S.Multiply{64n},S.Exact{},S.checked_signed(S.Exact{},k,S.word(n)),S.word(stride)),wide), +v => v)
   == S.chain(Model.callee0(S.buffer(xs),S.word(tag),S.word(align),S.word(S.multiply(64n,n,stride)),wide), +v => v) : S.Value}:
  +left = S.checked_signed(S.Exact{},k,S.word(n))
  +rhs = S.chain(Model.callee0(S.buffer(xs),S.word(tag),S.word(align),S.word(S.multiply(64n,n,stride)),wide), +v => v)
  %Equal.sym(S.Value,left,S.word(n),fits) :
    {S.chain(Model.callee0(S.buffer(xs),S.word(tag),S.word(align),
      S.binary(S.Multiply{64n},S.Exact{},_,S.word(stride)),wide), +v => v) == rhs : S.Value}
  {==}

def call(+xs: List<&2,Nat>, +x: Nat, +wide: Bool) ->
  {S.chain(Model.callee0(S.buffer(xs),S.word(L.tag(wide)),S.word(L.align(wide)),S.word(x),wide), +v => v) ==
    S.Good{S.Buffer{xs,A.bytes(L.operation(wide),x)}} : S.Value}:
  match wide:
    case True{}: A.correct(L.operation(True{}),xs,x)
    case False{}: A.correct(L.operation(False{}),xs,x)

def steps(+xs: List<&2,Nat>, +wide: Bool, +k: Nat, +n: Nat, +stride: Nat,
          fits: {S.checked_signed(S.Exact{},k,S.word(n)) == S.word(n) : S.Value}) ->
  {S.chain(Model.callee0(S.buffer(xs),S.word(L.tag(wide)),S.word(L.align(wide)),
    S.binary(S.Multiply{64n},S.Exact{},S.checked_signed(S.Exact{},k,S.word(n)),S.word(stride)),wide), +v => v)
   == S.Good{S.Buffer{xs,A.bytes(L.operation(wide),S.multiply(64n,n,stride))}} : S.Value}:
  +tag = L.tag(wide)
  +a = L.align(wide)
  +x = S.multiply(64n,n,stride)
  +v = S.binary(S.Multiply{64n},S.Exact{},S.checked_signed(S.Exact{},k,S.word(n)),S.word(stride))
  Equal.trans(S.Value,S.chain(Model.callee0(S.buffer(xs),S.word(tag),S.word(a),v,wide),+y => y),
    S.chain(Model.callee0(S.buffer(xs),S.word(tag),S.word(a),S.word(x),wide),+y => y),
    S.Good{S.Buffer{xs,A.bytes(L.operation(wide),x)}},scaled(xs,tag,a,wide,k,n,stride,fits),call(xs,x,wide))

def L.emit(xs,i,wide,ok):
  match wide:
    case True{}:
      +xs = xs
      +i = i
      +n = S.bits64(i)
      fits = admitted(xs,i,True{},ok)
      steps(xs,True{},60n,n,8n,permit(0n,60n,n,fits))
    case False{}:
      +xs = xs
      +i = i
      +n = S.bits64(i)
      fits = admitted(xs,i,False{},ok)
      steps(xs,False{},61n,n,4n,permit(31n,30n,n,fits))

def Safety.total(xs,i,wide,ok):
  +xs = xs
  +i = i
  +wide = wide
  (S.Buffer{xs,A.bytes(L.operation(wide),L.offset(wide,i))},L.emit(xs,i,wide,ok))

def Safety.satisfiable():
  (Nil{},(0n,(False{},{==})))
