import Base
import ./Semantics.bend as S
import ./Event.bend as E
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T

def L.record_event(events,enabled,code,op,arg,ok):
  match enabled:
    case False{}: {==}
    case True{}:
      +events = events
      +code = code
      +op = op
      +arg = arg
      +n = S.count(code)
      +a = E.fits(n)
      +b = E.fits(arg)
      +c = Nat.is_lt(op,256n)
      E.checked(events,code,op,arg,E.fields(a,b,c,T.yes(S.choose(S.bit(a),E.both(b,c),S.bit(False{})),ok)))

def Safety.total(events,enabled,code,op,arg,ok):
  +events = events
  +enabled = enabled
  +code = code
  +op = op
  +arg = arg
  (E.recorded(events,enabled,code,op,arg),L.record_event(events,enabled,code,op,arg,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(32n,(2n,{==})))))
