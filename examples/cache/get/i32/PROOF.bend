import Base
import ./ByteWord.bend as W
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S

# Everything the caller does with the completed unsigned read.
def after(+out: S.Value) -> S.Value:
  +at = S.second(out)
  +pair = S.first(out)
  +x = S.first(pair)
  +ok = S.second(pair)
  S.seq(out,S.seq(at,S.seq(pair,S.seq(x,S.seq(ok,S.choose(S.invert(ok),
    S.apply(~S.pair,S.apply(~S.pair,S.word(0n),S.bit(False{})),at),
    S.apply(~S.pair,S.apply(~S.pair,S.widen32(x),S.bit(True{})),at)))))))

def decide(+xs: List<&2, Nat>, +v: Nat, +ok: Bool) ->
  {after(W.answer(xs,v,ok)) == S.Good{Laws.result(xs,v,ok)} : S.Value}:
  match ok:
    case True{}:
      {==}
    case False{}:
      {==}

def read(+xs: List<&2, Nat>, +v: Nat, ok: W.Clear(v)) ->
  {after(W.source(xs,v)) == S.Good{Laws.result(xs,v,W.fits(xs,v))} : S.Value}:
  %Equal.sym(S.Value,W.source(xs,v),W.answer(xs,v,W.fits(xs,v)),W.correct(xs,v,ok)) :
    {after(_) == S.Good{Laws.result(xs,v,W.fits(xs,v))} : S.Value}
  decide(xs,v,W.fits(xs,v))

def Laws.read_and_advance(xs,pos,allowed):
  +v = S.bits64(pos)
  read(xs,v,W.entry(v,allowed))

def Safety.total(xs,pos,allowed):
  (Laws.expected(xs,pos),Laws.read_and_advance(xs,pos,allowed))

def Safety.satisfiable():
  (Nil{},(0n,{==}))

# The read is called with the caller's own position and condition.
def Safety.calls(xs,pos,allowed):
  +xs = xs
  +v = S.bits64(pos)
  %Equal.sym(S.Value,W.ready(v),S.bit(True{}),allowed) :
    {after(S.choose(_,W.source(xs,v),S.Fault{})) == after(W.source(xs,v)) : S.Value}
  {==}
