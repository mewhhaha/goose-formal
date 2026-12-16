import Base
import ./Bits.bend as B
import ./Mask.bend as M
import ./Semantics.bend as S
import ./Event.bend as E
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T

def byte(xs: List<&2,Nat>, byte: S.Value) -> S.Value:
  +out = S.apply(~S.push,S.buffer(xs),byte)
  S.seq(out,out)

def appended(+xs: List<&2,Nat>, +op: Nat) ->
  {byte(xs,S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,op,255n)})) == S.Good{S.Buffer{xs,[B.low(8n,op)]}} : S.Value}:
  +v = S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,op,255n)})
  %Equal.sym(S.Value,v,S.word(B.low(8n,op)),M.masked_cast(8n,56n,op)) :
    {byte(xs,_) == S.Good{S.Buffer{xs,[B.low(8n,op)]}} : S.Value}
  {==}

def add_zero(+a: Bool, +b: Bool,
             valid: {S.bit(a) == S.bit(True{}) : S.Value} & {S.bit(b) == S.bit(True{}) : S.Value}) ->
  {S.bit(a) == S.bit(True{}) : S.Value} &
    ({S.bit(E.fits(0n)) == S.bit(True{}) : S.Value} & {S.bit(b) == S.bit(True{}) : S.Value}):
  (pa,pb) = valid
  (pa,({==},pb))

def L.emit_control(events,enabled,code,op,ok):
  match enabled:
    case False{}:
      +events = events
      +code = code
      +op = op
      +before = byte(code,S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,op,255n)}))
      %appended(code,op) : {S.apply(~S.pair,S.table(events),before) == S.apply(~S.pair,S.table(events),_) : S.Value}
      {==}
    case True{}:
      +events = events
      +code = code
      +op = op
      +end : S.Value = S.Good{S.Buffer{code,[B.low(8n,op)]}}
      +before = byte(code,S.checked_narrow(S.Word{8n},S.Word{B.masked(64n,op,255n)}))
      +n = S.count(code)
      +a = E.fits(n)
      +b = Nat.is_lt(op,256n)
      valid = add_zero(a,b,E.split(a,b,T.yes(E.both(a,b),ok)))
      +v = E.build(events,S.cast32(S.Exact{},S.word(n)),S.word(0n),E.cast8(op))
      +to : S.Value = S.Good{E.recorded(events,True{},code,op,0n)}
      %Equal.sym(S.Value,v,to,E.checked(events,code,op,0n,valid)) :
        {S.apply(~S.pair,_,before) == S.apply(~S.pair,to,end) : S.Value}
      %appended(code,op) : {S.apply(~S.pair,to,before) == S.apply(~S.pair,to,_) : S.Value}
      {==}

def Safety.total(events,enabled,code,op,ok):
  +events = events
  +enabled = enabled
  +code = code
  +op = op
  (L.effect(events,enabled,code,op),L.emit_control(events,enabled,code,op,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(32n,{==}))))
