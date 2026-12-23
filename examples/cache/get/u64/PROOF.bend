import Base
import ./ByteCursor.bend as B
import ./ByteWord.bend as W
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Refine.bend as Refine
import ./Requires.bend as Requires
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

# The condition of the second read, on the position left by the first.
def ready(+at: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},at,S.word(0n)),S.calculate(S.Plus{},True{},S.Exact{},at,S.word(4n)))

def checked(+xs: List<&2, Nat>, +out: S.Value) -> S.Value:
  +p : S.Policy = S.Exact{}
  +at = S.second(out)
  +pair = S.first(out)
  +x = S.first(pair)
  +ok = S.second(pair)
  S.seq(out,S.seq(at,S.seq(pair,S.seq(x,S.seq(ok,S.choose(S.invert(ok),
    S.apply(~S.pair,S.apply(~S.pair,S.word(0n),S.bit(False{})),at),
    last(p,x,S.seq(at,S.choose(ready(at),
      W.body(p,xs,at,W.move(p,at,1n),W.move(p,at,2n),W.move(p,at,3n),W.move(p,at,4n)),S.Fault{})))))))))

def called(+xs: List<&2, Nat>, +v: Nat, +one: Bool, first: W.Clear(Nat.add(v,4n)), second: W.Clear(Nat.add(v,4n))) ->
  {checked(xs,W.answer(xs,v,one)) == after(S.Exact{},xs,W.answer(xs,v,one)) : S.Value}:
  match one:
    case False{}:
      {==}
    case True{}:
      +w = Nat.add(v,4n)
      +x = S.word(B.word(xs,v))
      %Equal.sym(S.Value,W.ready(w),S.bit(True{}),W.admitted(w,first,second)) :
        {last(S.Exact{},x,S.choose(_,W.source(xs,w),S.Fault{})) == last(S.Exact{},x,W.source(xs,w)) : S.Value}
      {==}

def both(+xs: List<&2, Nat>, +v: Nat, one: W.Clear(v) & W.Clear(v), three: W.Clear(v),
         two: W.Clear(Nat.add(v,4n)) & W.Clear(Nat.add(v,4n))) ->
  {checked(xs,S.choose(W.ready(v),W.source(xs,v),S.Fault{})) == after(S.Exact{},xs,W.source(xs,v)) : S.Value}:
  (a,b) = one
  (c,d) = two
  %Equal.sym(S.Value,W.ready(v),S.bit(True{}),W.admitted(v,a,b)) :
    {checked(xs,S.choose(_,W.source(xs,v),S.Fault{})) == after(S.Exact{},xs,W.source(xs,v)) : S.Value}
  %Equal.sym(S.Value,W.source(xs,v),W.answer(xs,v,W.fits(xs,v)),W.correct(xs,v,three)) :
    {checked(xs,_) == after(S.Exact{},xs,_) : S.Value}
  called(xs,v,W.fits(xs,v),c,d)

def halves(+xs: List<&2, Nat>, +v: Nat, one: W.Clear(v) & W.Clear(Nat.add(v,4n)), two: W.Clear(v) & W.Clear(Nat.add(v,4n))) ->
  {checked(xs,S.choose(W.ready(v),W.source(xs,v),S.Fault{})) == after(S.Exact{},xs,W.source(xs,v)) : S.Value}:
  (a,b) = one
  (c,d) = two
  both(xs,v,W.copy(v,a),c,W.copy(Nat.add(v,4n),b))

def scope(+xs: List<&2, Nat>, +at: S.Value) -> G.Env:
  G.Bind{1n,at,G.Bind{0n,S.view(xs),G.EmptyEnv{}}}

def enforced(+xs: List<&2, Nat>, +v: Nat) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),scope(xs,S.word(v)),S.Exact{}) ==
    checked(xs,S.choose(W.ready(v),W.source(xs,v),S.Fault{})) : S.Value}:
  {==}

def plain(+xs: List<&2, Nat>, +v: Nat) ->
  {G.eval(C.tree(),scope(xs,S.word(v)),S.Exact{}) == after(S.Exact{},xs,W.source(xs,v)) : S.Value}:
  {==}

def agreed(+xs: List<&2, Nat>, +v: Nat, ok: W.Admitted(v,8n) & W.Admitted(v,8n)) ->
  {G.eval(K.enforce(C.tree(),Requires.rules()),scope(xs,S.word(v)),S.Exact{}) ==
    G.eval(C.tree(),scope(xs,S.word(v)),S.Exact{}) : S.Value}:
  (a,b) = ok
  +given = checked(xs,S.choose(W.ready(v),W.source(xs,v),S.Fault{}))
  +left = G.eval(K.enforce(C.tree(),Requires.rules()),scope(xs,S.word(v)),S.Exact{})
  %Equal.sym(S.Value,G.eval(C.tree(),scope(xs,S.word(v)),S.Exact{}),after(S.Exact{},xs,W.source(xs,v)),plain(xs,v)) :
    {left == _ : S.Value}
  Equal.trans(S.Value,left,given,after(S.Exact{},xs,W.source(xs,v)),enforced(xs,v),halves(xs,v,W.wide(v,a),W.wide(v,b)))

def Safety.calls(xs,pos,allowed):
  agreed(xs,S.bits64(pos),Refine.duplicate(S.Value,G.eval(Requires.entry(),C.inputs(xs,pos),S.Exact{}),S.bit(True{}),allowed))
