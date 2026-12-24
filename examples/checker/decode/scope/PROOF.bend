import Base
import ./Bits.bend as B
import ./CheckedCast.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def far(+c: Nat, +base: Nat) -> S.Value:
  K.offset(base,K.less(K.less(S.word(0n),c),3n))

def admitted(none: Bool, own: Bool, up: Bool, +c: Nat, +scope: Nat, +base: Nat) -> S.Value:
  S.choose(S.bit(none),S.bit(True{}),S.choose(S.bit(own),K.fits(S.word(scope)),
    S.choose(S.bit(up),S.bit(True{}),K.fits(far(c,base)))))

def arms(none: Bool, own: Bool, up: Bool, +c: Nat, +scope: Nat, +base: Nat,
         ok: T.Active(admitted(none,own,up,c,scope,base))) ->
  {S.choose(S.bit(none),S.literal32([127n,127n,127n,127n,15n]),S.choose(S.bit(own),S.cast32(S.Exact{},S.word(scope)),
     S.choose(S.bit(up),S.word(c),S.cast32(S.Exact{},far(c,base))))) ==
   S.choose(S.bit(none),S.literal32([127n,127n,127n,127n,15n]),S.choose(S.bit(own),S.word(B.low(32n,scope)),
     S.choose(S.bit(up),S.word(c),S.word(K.total(base,L.fresh(c)))))) : S.Value}:
  match none own up:
    case True{} _ _: {==}
    case False{} True{} _: K.cast(scope,ok)
    case False{} False{} True{}: {==}
    case False{} False{} False{}: K.negated(base,c,3n,ok)

def L.decode(c,scope,base,allowed):
  +c = c
  +s = S.bits64(scope)
  +b = S.bits64(base)
  +none = L.none(c)
  +own = L.own(c)
  +up = Cmp.is_ge(Z.compare32(c,0n))
  arms(none,own,up,c,s,b,T.yes(admitted(none,own,up,c,s,b),allowed))

# Every branch of the result is a value.
def valued(none: Bool, own: Bool, up: Bool, +a: Nat, +b: Nat, +c: Nat) ->
  (&answer:S.Atom -> {S.choose(S.bit(none),S.literal32([127n,127n,127n,127n,15n]),
    S.choose(S.bit(own),S.word(a),S.choose(S.bit(up),S.word(b),S.word(c)))) == S.Good{answer} : S.Value}):
  match none own up:
    case True{} _ _: (S.Flags{B.expand([127n,127n,127n,127n,15n],32n)},{==})
    case False{} True{} _: (S.Word{a},{==})
    case False{} False{} True{}: (S.Word{b},{==})
    case False{} False{} False{}: (S.Word{c},{==})

def answered(+model: S.Value, -out: S.Value, same: {model == out : S.Value}, value: (&answer:S.Atom -> {out == S.Good{answer} : S.Value})) ->
  (&answer:S.Atom -> {model == S.Good{answer} : S.Value}):
  (answer,ok) = value
  (answer,Equal.trans(S.Value,model,out,S.Good{answer},same,ok))

def Safety.total(c,scope,base,allowed):
  +c = c
  +s = S.bits64(scope)
  +b = S.bits64(base)
  answered(Model.run(c,scope,base),L.decoded(c,s,b),L.decode(c,scope,base,allowed),
    valued(L.none(c),L.own(c),Cmp.is_ge(Z.compare32(c,0n)),B.low(32n,s),c,K.total(b,L.fresh(c))))

def Safety.satisfiable():
  (0n,(0n,(0n,{==})))
