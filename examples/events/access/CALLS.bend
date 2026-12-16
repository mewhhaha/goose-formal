import Base
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Event.bend as E
import ./Token.bend as T
import ./Model.bend as Model
import ./LAWS.bend as L
import ./EventInstruction.bend as I

def event(+a: Bool, +b: Bool, +active: Bool, +old: S.Value, +log: S.Value, +out: S.Value, ok: T.Active(E.both(a,b))) ->
  {S.apply(~S.pair,S.choose(S.bit(active),S.choose(S.choose(S.bit(a),E.both(b,True{}),S.bit(False{})),log,S.Fault{}),old),out) ==
   S.apply(~S.pair,S.choose(S.bit(active),log,old),out) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

def Safety.calls(events,enabled,code,params,slot,ok):
  +events = events
  +enabled = enabled
  +code = code
  +params = params
  +slot = slot
  +f = S.put(0n,S.table(events),S.put(1n,S.bit(enabled),S.put(2n,S.buffer(code),S.blank())))
  +a = E.fits(S.count(code))
  +b = E.fits(slot)
  event(a,b,I.access(params,slot),S.table(events),Model.callee0(f,S.word(L.opcode()),S.word(slot)),
    Model.callee1(S.buffer(code),S.word(L.opcode()),S.word(slot)),T.yes(E.both(a,b),ok))
