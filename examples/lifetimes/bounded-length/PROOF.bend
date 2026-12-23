import Base
import ./ByteWord.bend as W
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

# Everything the caller does with the completed unsigned read.
def after(+out: S.Value, +min: Nat, +max: Nat) -> S.Value:
  +p : S.Policy = S.Exact{}
  +at = S.second(out)
  +pair = S.first(out)
  +x = S.first(pair)
  +ok = S.second(pair)
  +n = S.widen_unsigned(x)
  S.seq(out,S.seq(at,S.seq(pair,S.seq(x,S.seq(ok,S.seq(n,S.apply(~S.pair,S.apply(~S.pair,n,
    S.binary(S.And{},p,S.binary(S.And{},p,ok,S.binary(S.SignedGe{},p,n,S.word(min))),
      S.binary(S.SignedLe{},p,n,S.word(max)))),at)))))))

def tested(+x: Nat, +at: Nat, +ok: Bool, +low: Bool, +high: Bool) ->
  {S.apply(~S.pair,S.apply(~S.pair,S.word(x),S.binary(S.And{},S.Exact{},S.binary(S.And{},S.Exact{},S.bit(ok),S.bit(low)),S.bit(high))),S.word(at)) ==
    S.Good{S.Pair{S.Pair{S.Word{x},S.Bit{Bool.and(ok,Bool.and(low,high))}},S.Word{at}}} : S.Value}:
  match ok low high:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: {==}
    case True{} False{} True{}: {==}
    case True{} False{} False{}: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def decide(+xs: List<&2, Nat>, +v: Nat, +min: Nat, +max: Nat, +ok: Bool) ->
  {after(W.answer(xs,v,ok),min,max) == S.Good{Laws.result(xs,v,min,max,ok)} : S.Value}:
  +n = Laws.value(xs,v,ok)
  tested(n,Bool.pick(Nat,ok,Nat.add(v,4n),v),ok,Cmp.is_ge(Z.compare(n,min)),Cmp.is_le(Z.compare(n,max)))

def read(+xs: List<&2, Nat>, +v: Nat, +min: Nat, +max: Nat, ok: W.Clear(v)) ->
  {after(W.source(xs,v),min,max) == S.Good{Laws.result(xs,v,min,max,W.fits(xs,v))} : S.Value}:
  %Equal.sym(S.Value,W.source(xs,v),W.answer(xs,v,W.fits(xs,v)),W.correct(xs,v,ok)) :
    {after(_,min,max) == S.Good{Laws.result(xs,v,min,max,W.fits(xs,v))} : S.Value}
  decide(xs,v,min,max,W.fits(xs,v))

def Laws.read_length(xs,pos,min,max,allowed):
  +v = S.bits64(pos)
  read(xs,v,S.bits64(min),S.bits64(max),W.entry(v,allowed))

def Safety.total(xs,pos,min,max,allowed):
  (Laws.expected(xs,pos,min,max),Laws.read_length(xs,pos,min,max,allowed))

def Safety.satisfiable():
  (Nil{},(0n,(0n,(0n,{==}))))

# The read is called with the caller's own position and condition.
def Safety.calls(xs,pos,min,max,allowed):
  +xs = xs
  +v = S.bits64(pos)
  +low = S.bits64(min)
  +high = S.bits64(max)
  %Equal.sym(S.Value,W.ready(v),S.bit(True{}),allowed) :
    {after(S.choose(_,W.source(xs,v),S.Fault{}),low,high) == after(W.source(xs,v),low,high) : S.Value}
  {==}
