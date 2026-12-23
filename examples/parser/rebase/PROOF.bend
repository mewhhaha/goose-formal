import Base
import ./Bits.bend as B
import ./ByteWord.bend as Y
import ./Complement.bend as C
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Positive.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./SignMask.bend as K
import ./Signed.bend as Z
import ./Token.bend as T

def full() -> S.Value:
  S.literal32([127n,127n,127n,127n,15n])

# The body: index + (base & ~(index >> 31)).
def joined(+i: Nat, +b: Nat, +shifted: Nat) -> S.Value:
  +p : S.Policy = S.Exact{}
  S.calculate_at(31n,S.Plus{},False{},p,S.word(i),S.binary(S.BitAnd{32n},p,S.word(b),
    S.binary(S.BitXor{32n},p,S.word(shifted),full())))

def body(+i: Nat, +b: Nat) -> S.Value:
  joined(i,b,B.low(32n,S.signed_shift(B.extend(31n,32n,i),31n)))

def plus(+i: Nat, +v: Nat) -> S.Value:
  S.checked(S.safe(S.Plus{},31n,i,v),S.sum(32n,i,v))

def masked(+b: Nat, +mask: List<&2,Bool>) -> Nat:
  B.value(B.intersect(B.digits(32n,b),B.truncate(32n,mask)))

def reduced(+i: Nat, +b: Nat, +s: Bool, low: {B.low(32n,b) == b : Nat}) ->
  {joined(i,b,C.word(32n,s,0n)) == plus(i,Bool.pick(Nat,Bool.not(s),b,0n)) : S.Value}:
  +t = Bool.not(s)
  %low : {joined(i,b,C.word(32n,s,0n)) == plus(i,Bool.pick(Nat,t,_,0n)) : S.Value}
  %K.selected(32n,t,b) : {joined(i,b,C.word(32n,s,0n)) == plus(i,_) : S.Value}
  %K.flipped(32n,s) : {joined(i,b,C.word(32n,s,0n)) == plus(i,B.value(B.intersect(B.digits(32n,b),_))) : S.Value}
  {==}

def guard(+i: Nat, +b: Nat, +up: Bool) -> S.Value:
  +sum = plus(i,b)
  S.choose(S.bit(up),S.binary(S.Eq{},S.Exact{},sum,sum),S.bit(True{}))

def accept(ok: Bool, +n: Nat, allowed: T.Active(S.binary(S.Eq{},S.Exact{},S.checked(ok,n),S.checked(ok,n)))) ->
  {S.checked(ok,n) == S.word(n) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: match allowed:

def decide(+i: Nat, +b: Nat, s: Bool, fit: {B.low(32n,i) == i : Nat}, allowed: T.Active(guard(i,b,Bool.not(s)))) ->
  {plus(i,Bool.pick(Nat,Bool.not(s),b,0n)) == S.word(Bool.pick(Nat,Bool.not(s),S.sum(32n,i,b),i)) : S.Value}:
  match s:
    case False{}: accept(S.safe(S.Plus{},31n,i,b),S.sum(32n,i,b),allowed)
    case True{}:
      %Equal.sym(Nat,S.sum(32n,i,0n),i,K.unchanged(32n,i,fit)) : {S.word(_) == S.word(i) : S.Value}
      {==}

def condition(+i: Nat, +b: Nat) -> S.Value:
  guard(i,b,Cmp.is_ge(Z.compare32(i,0n)))

def Rebased(+i: Nat, +b: Nat) -> Type:
  {body(i,b) == S.word(L.moved(i,b)) : S.Value}

def at_least(s: Bool, +i: Nat) -> {Cmp.is_ge(Z.order(s,False{},i,0n)) == Bool.not(s) : Bool}:
  match s:
    case True{}: {==}
    case False{}: Y.least(i)

# Let the sign of the index be s.
def signed(+i: Nat, +b: Nat, +s: Bool, sign: {Z.high(31n,i) == s : Bool} & {Z.high(31n,i) == s : Bool},
           shifted: {B.low(32n,S.signed_shift(B.extend(31n,32n,i),31n)) == C.word(32n,s,0n) : Nat},
           small: {B.low(32n,i) == i : Nat}, low: {B.low(32n,b) == b : Nat}, allowed: T.Active(condition(i,b))) -> Rebased(i,b):
  (one,two) = sign
  %Equal.sym(Nat,B.low(32n,S.signed_shift(B.extend(31n,32n,i),31n)),C.word(32n,s,0n),shifted) :
    {joined(i,b,_) == S.word(L.moved(i,b)) : S.Value}
  %Equal.sym(S.Value,joined(i,b,C.word(32n,s,0n)),plus(i,Bool.pick(Nat,Bool.not(s),b,0n)),reduced(i,b,s,low)) :
    {_ == S.word(L.moved(i,b)) : S.Value}
  %Equal.sym(Bool,Z.high(31n,i),s,one) :
    {plus(i,Bool.pick(Nat,Bool.not(s),b,0n)) == S.word(Bool.pick(Nat,Cmp.is_ge(Z.order(_,False{},i,0n)),S.sum(32n,i,b),i)) : S.Value}
  %Equal.sym(Bool,Cmp.is_ge(Z.order(s,False{},i,0n)),Bool.not(s),at_least(s,i)) :
    {plus(i,Bool.pick(Nat,Bool.not(s),b,0n)) == S.word(Bool.pick(Nat,_,S.sum(32n,i,b),i)) : S.Value}
  decide(i,b,s,small,
    %at_least(s,i) : T.Active(guard(i,b,_))
    %two : T.Active(guard(i,b,Cmp.is_ge(Z.order(_,False{},i,0n))))
    allowed)

# Both words are 32-bit patterns, so taking 32 bits changes neither.
def split(a: Bool, +rest: S.Value, ok: T.Active(S.choose(S.bit(a),rest,S.bit(False{})))) ->
  {S.bit(a) == S.bit(True{}) : S.Value} & T.Active(rest):
  match a:
    case True{}: ({==},ok)
    case False{}: match ok:

def small(+x: Nat, ok: {S.bit(Bool.not(Z.high(32n,x))) == S.bit(True{}) : S.Value}) -> Z.Below(x,Z.weight(32n)):
  P.below(32n,x,ok)

def signs(+i: Nat, +s: Bool, one: {Z.high(31n,i) == s : Bool}) ->
  {Z.high(31n,i) == s : Bool} & {Z.high(31n,i) == s : Bool}:
  %one : {Z.high(31n,i) == _ : Bool} & {Z.high(31n,i) == _ : Bool}
  ({==},{==})

def bounded(+i: Nat, +b: Nat, first: Z.Below(i,Z.weight(32n)) & Z.Below(i,Z.weight(32n)), last: Z.Below(i,Z.weight(32n)),
            other: Z.Below(b,Z.weight(32n)), allowed: T.Active(condition(i,b))) -> Rebased(i,b):
  (one,two) = first
  +s = B.test(31n,i)
  signed(i,b,s,signs(i,s,K.sign(31n,i,one)),K.shifted(i,two),B.recover(32n,i,last),B.recover(32n,b,other),allowed)

def start(+i: Nat, +b: Nat, first: Z.Below(i,Z.weight(32n)) & Z.Below(i,Z.weight(32n)),
          rest: {S.bit(Bool.not(Z.high(32n,b))) == S.bit(True{}) : S.Value} & T.Active(condition(i,b))) -> Rebased(i,b):
  (one,two) = first
  (other,allowed) = rest
  bounded(i,b,K.copies(32n,i,one),two,small(b,other),allowed)

def admitted(+i: Nat, +b: Nat, ok: {S.bit(Bool.not(Z.high(32n,i))) == S.bit(True{}) : S.Value} &
             T.Active(S.choose(S.bit(Bool.not(Z.high(32n,b))),condition(i,b),S.bit(False{})))) -> Rebased(i,b):
  (first,rest) = ok
  start(i,b,K.copies(32n,i,small(i,first)),split(Bool.not(Z.high(32n,b)),condition(i,b),rest))

def entry(+i: Nat, +b: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(Z.high(32n,i))),S.choose(S.bit(Bool.not(Z.high(32n,b))),condition(i,b),S.bit(False{})),S.bit(False{}))

def L.rebase(i,b,allowed):
  +i = i
  +b = b
  admitted(i,b,split(Bool.not(Z.high(32n,i)),
    S.choose(S.bit(Bool.not(Z.high(32n,b))),condition(i,b),S.bit(False{})),T.yes(entry(i,b),allowed)))

def Safety.total(i,b,allowed):
  (S.Word{L.moved(i,b)},L.rebase(i,b,allowed))

def Safety.satisfiable():
  (0n,(0n,{==}))
