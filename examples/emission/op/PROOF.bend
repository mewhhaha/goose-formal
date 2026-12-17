import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Bounds.bend as A
import ./Positive.bend as P
import ./Residue.bend as R
import ./Signed.bend as Z
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Safety.bend as Safety

def send(+xs: List<&2,Nat>, v: S.Value, wide: Bool) -> S.Value:
  S.bind(v,+arg => S.chain(Model.callee0(S.buffer(xs),arg,wide),+out => out))

def byte(+xs: List<&2,Nat>, +x: Nat, +wide: Bool) ->
  {send(xs,S.word(x),wide) == S.Good{S.Buffer{xs,[B.low(8n,x)]}} : S.Value}:
  +v = S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,x,255n)})
  append : S.Value -> S.Value = b => S.bind(S.apply(~S.push,S.buffer(xs),b), +r => r)
  %Equal.sym(S.Value,v,S.word(B.low(8n,x)),M.masked_cast(8n,56n,x)) :
    {S.chain(append(_), +r => r) == S.Good{S.Buffer{xs,[B.low(8n,x)]}} : S.Value}
  {==}

# Only an opcode within the range reaches the signed addition.
def bounded(+extra: Nat, +k: Nat, +x: Nat, +hi: Nat, +by: Nat, room: Z.Below(Nat.add(by,hi),Z.weight(k)),
            limit: A.Truth(Nat.is_le(x,hi))) ->
  {S.checked(S.safe(S.Plus{},Nat.add(extra,k),x,by),S.sum(1n+Nat.add(extra,k),x,by)) == S.word(S.sum(1n+Nat.add(extra,k),x,by)) : S.Value}:
  small = R.below(x,1n+hi,
    %Equal.sym(Bool,Nat.is_lt(x,1n+hi),Nat.is_le(x,hi),Z.closed(x,hi)) : A.Truth(_)
    limit)
  fit = P.factor(by,x,hi,Z.weight(k),small,room)
  ok = P.safe(Nat.add(extra,k),x,by,P.widen(extra,k,Nat.add(x,by),
    %A.swap(by,x) : Z.Below(_,Z.weight(k))
    fit))
  %Equal.sym(Bool,S.safe(S.Plus{},Nat.add(extra,k),x,by),True{},ok) :
    {S.checked(_,S.sum(1n+Nat.add(extra,k),x,by)) == S.word(S.sum(1n+Nat.add(extra,k),x,by)) : S.Value}
  {==}

def select(a: Bool, b: Bool, value: S.Value, rest: S.Value) -> S.Value:
  S.choose(S.choose(S.bit(a),S.bit(b),S.bit(False{})),value,rest)

def choose(+a: Bool, +b: Bool, +v: S.Value, +rest: S.Value, +y: Nat, +z: Nat,
           update: A.Truth(b) -> {v == S.word(y) : S.Value},
           back: {rest == S.word(z) : S.Value}) ->
  {select(a,b,v,rest) == S.word(Bool.pick(Nat,Bool.and(a,b),y,z)) : S.Value}:
  match a b:
    case True{} True{}: update(Unit{})
    case True{} False{}: back
    case False{} _: back

def plus(+x: Nat, +by: Nat) -> S.Value:
  S.checked(S.safe(S.Plus{},63n,x,by),S.sum(64n,x,by))

def test(+neg: Bool, +x: Nat, lo: Nat, hi: Nat, +by: Nat, rest: S.Value) -> S.Value:
  select(Cmp.is_ge(Z.order(neg,False{},x,lo)),Cmp.is_le(Z.order(neg,False{},x,hi)),plus(x,by),rest)

def step(+neg: Bool, +x: Nat, +lo: Nat, +hi: Nat, +by: Nat, +rest: S.Value, +z: Nat,
         room: Z.Below(Nat.add(by,hi),Z.weight(8n)), back: {rest == S.word(z) : S.Value}) ->
  {test(neg,x,lo,hi,by,rest) ==
    S.word(Bool.pick(Nat,Bool.and(Cmp.is_ge(Z.order(neg,False{},x,lo)),Cmp.is_le(Z.order(neg,False{},x,hi))),
      S.sum(64n,x,by),z)) : S.Value}:
  match neg:
    case True{}: back
    case False{}:
      choose(Nat.is_ge(x,lo),Nat.is_le(x,hi),plus(x,by),rest,S.sum(64n,x,by),z,
        limit => bounded(55n,8n,x,hi,by,room,limit),back)

def calc(+x: Nat, wide: Bool) -> S.Value:
  +neg = Z.high(63n,x)
  S.choose(S.bit(wide),test(neg,x,69n,79n,11n,test(neg,x,103n,120n,18n,S.word(x))),S.word(x))

def result(+x: Nat, +wide: Bool) -> {calc(x,wide) == S.word(L.opcode(x,wide)) : S.Value}:
  match wide:
    case False{}: {==}
    case True{}:
      +neg = Z.high(63n,x)
      +z = Bool.pick(Nat,L.between(x,103n,120n),S.sum(64n,x,18n),x)
      step(neg,x,69n,79n,11n,test(neg,x,103n,120n,18n,S.word(x)),z,Unit{},
        step(neg,x,103n,120n,18n,S.word(x),x,Unit{},{==}))

def L.emit(xs,i,wide):
  +xs = xs
  +wide = wide
  +x = S.bits64(i)
  +op = L.opcode(x,wide)
  %Equal.sym(S.Value,calc(x,wide),S.word(op),result(x,wide)) :
    {send(xs,_,wide) == S.Good{S.Buffer{xs,[B.low(8n,op)]}} : S.Value}
  byte(xs,op,wide)

def Safety.total(xs,i,wide):
  +xs = xs
  +i = i
  +wide = wide
  (S.Buffer{xs,[B.low(8n,L.opcode(S.bits64(i),wide))]},L.emit(xs,i,wide))
