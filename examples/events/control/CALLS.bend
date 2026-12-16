import Base
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Event.bend as E
import ./Token.bend as T
import ./Model.bend as Model

def event(+pre: S.Value, +log: S.Value, +out: S.Value, ok: {pre == S.bit(True{}) : S.Value}) ->
  {S.apply(~S.pair,S.choose(pre,log,S.Fault{}),out) == S.apply(~S.pair,log,out) : S.Value}:
  %Equal.sym(S.Value,pre,S.bit(True{}),ok) :
    {S.apply(~S.pair,S.choose(_,log,S.Fault{}),out) == S.apply(~S.pair,log,out) : S.Value}
  {==}

def Safety.calls(events,enabled,code,op,ok):
  +events = events
  +enabled = enabled
  +code = code
  +op = op
  +f = S.put(0n,S.table(events),S.put(1n,S.bit(enabled),S.put(2n,S.buffer(code),S.blank())))
  event(E.both(E.fits(S.count(code)),Nat.is_lt(op,256n)),
    Model.callee0(f,S.word(op),S.word(0n)),Model.callee1(S.buffer(code),S.word(op)),ok)
