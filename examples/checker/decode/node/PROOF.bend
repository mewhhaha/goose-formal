import Base
import ./Bits.bend as B
import ./CheckedCast.bend as K
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

def near(+c: Nat, +mod: Nat) -> S.Value:
  K.offset(mod,S.word(c))

def far(+c: Nat, +synth: Nat) -> S.Value:
  K.offset(synth,K.less(K.less(S.word(0n),c),2n))

def arms(none: Bool, up: Bool, +c: Nat, +mod: Nat, +synth: Nat,
         ok: T.Active(S.choose(S.bit(none),S.bit(True{}),S.choose(S.bit(up),K.fits(near(c,mod)),K.fits(far(c,synth)))))) ->
  {S.choose(S.bit(none),S.literal32([127n,127n,127n,127n,15n]),
     S.choose(S.bit(up),S.cast32(S.Exact{},near(c,mod)),S.cast32(S.Exact{},far(c,synth)))) ==
   S.choose(S.bit(none),S.literal32([127n,127n,127n,127n,15n]),
     S.choose(S.bit(up),S.word(K.total(mod,c)),S.word(K.total(synth,L.fresh(c))))) : S.Value}:
  match none up:
    case True{} _: {==}
    case False{} True{}: K.plain(mod,c,ok)
    case False{} False{}: K.negated(synth,c,2n,ok)

def L.decode(c,mod,synth,allowed):
  +c = c
  +m = S.bits64(mod)
  +s = S.bits64(synth)
  +none = L.none(c)
  +up = Cmp.is_ge(Z.compare32(c,0n))
  arms(none,up,c,m,s,T.yes(S.choose(S.bit(none),S.bit(True{}),S.choose(S.bit(up),K.fits(near(c,m)),K.fits(far(c,s)))),allowed))

# Every branch of the result is a value.
def valued(none: Bool, up: Bool, +a: Nat, +b: Nat) ->
  (&answer:S.Atom -> {S.choose(S.bit(none),S.literal32([127n,127n,127n,127n,15n]),S.choose(S.bit(up),S.word(a),S.word(b))) == S.Good{answer} : S.Value}):
  match none up:
    case True{} _: (S.Flags{B.expand([127n,127n,127n,127n,15n],32n)},{==})
    case False{} True{}: (S.Word{a},{==})
    case False{} False{}: (S.Word{b},{==})

def answered(+model: S.Value, -out: S.Value, same: {model == out : S.Value}, value: (&answer:S.Atom -> {out == S.Good{answer} : S.Value})) ->
  (&answer:S.Atom -> {model == S.Good{answer} : S.Value}):
  (answer,ok) = value
  (answer,Equal.trans(S.Value,model,out,S.Good{answer},same,ok))

def Safety.total(c,mod,synth,allowed):
  +c = c
  +m = S.bits64(mod)
  +s = S.bits64(synth)
  answered(Model.run(c,mod,synth),L.decoded(c,m,s),L.decode(c,mod,synth,allowed),
    valued(L.none(c),Cmp.is_ge(Z.compare32(c,0n)),K.total(m,c),K.total(s,L.fresh(c))))

def Safety.satisfiable():
  (0n,(0n,(0n,{==})))
