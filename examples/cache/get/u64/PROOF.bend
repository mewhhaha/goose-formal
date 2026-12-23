import Base
import ./ByteCursor.bend as B
import ./ByteWord.bend as W
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S

# The caller after its second read. The first word waits in low.
def last(+p: S.Policy, +low: S.Value, +out: S.Value) -> S.Value:
  +at = S.second(out)
  +pair = S.first(out)
  +x = S.first(pair)
  +ok = S.second(pair)
  S.seq(out,S.seq(at,S.seq(pair,S.seq(x,S.seq(ok,S.choose(S.invert(ok),
    S.apply(~S.pair,S.apply(~S.pair,S.word(0n),S.bit(False{})),at),
    S.apply(~S.pair,S.apply(~S.pair,S.binary(S.Join{32n,True{}},p,S.widen_unsigned(low),S.widen_unsigned(x)),
      S.bit(True{})),at)))))))

def after(+p: S.Policy, +xs: List<&2, Nat>, +out: S.Value) -> S.Value:
  +at = S.second(out)
  +pair = S.first(out)
  +x = S.first(pair)
  +ok = S.second(pair)
  S.seq(out,S.seq(at,S.seq(pair,S.seq(x,S.seq(ok,S.choose(S.invert(ok),
    S.apply(~S.pair,S.apply(~S.pair,S.word(0n),S.bit(False{})),at),last(p,x,W.call(p,xs,at))))))))

def split(+xs: List<&2, Nat>, +v: Nat, +two: Bool) ->
  {last(S.Exact{},S.word(B.word(xs,v)),W.answer(xs,Nat.add(v,4n),two)) == S.Good{Laws.result(xs,v,True{},two)} : S.Value}:
  match two:
    case True{}:
      {==}
    case False{}:
      {==}

def second(+xs: List<&2, Nat>, +v: Nat, +one: Bool, next: W.Clear(Nat.add(v,4n))) ->
  {after(S.Exact{},xs,W.answer(xs,v,one)) == S.Good{Laws.result(xs,v,one,W.fits(xs,Nat.add(v,4n)))} : S.Value}:
  match one:
    case False{}:
      {==}
    case True{}:
      +w = Nat.add(v,4n)
      %Equal.sym(S.Value,W.source(xs,w),W.answer(xs,w,W.fits(xs,w)),W.correct(xs,w,next)) :
        {last(S.Exact{},S.word(B.word(xs,v)),_) == S.Good{Laws.result(xs,v,True{},W.fits(xs,w))} : S.Value}
      split(xs,v,W.fits(xs,w))

def read(+xs: List<&2, Nat>, +v: Nat, ok: W.Clear(v) & W.Clear(Nat.add(v,4n))) ->
  {after(S.Exact{},xs,W.source(xs,v)) == S.Good{Laws.result(xs,v,W.fits(xs,v),W.fits(xs,Nat.add(v,4n)))} : S.Value}:
  (first,next) = ok
  %Equal.sym(S.Value,W.source(xs,v),W.answer(xs,v,W.fits(xs,v)),W.correct(xs,v,first)) :
    {after(S.Exact{},xs,_) == S.Good{Laws.result(xs,v,W.fits(xs,v),W.fits(xs,Nat.add(v,4n)))} : S.Value}
  second(xs,v,W.fits(xs,v),next)

def Laws.read_and_advance(xs,pos,allowed):
  +v = S.bits64(pos)
  read(xs,v,W.wide(v,allowed))

def Safety.total(xs,pos,allowed):
  (Laws.expected(xs,pos),Laws.read_and_advance(xs,pos,allowed))

def Safety.satisfiable():
  (Nil{},(0n,{==}))
