import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Steps.bend as Steps

def translated(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {Model.run(events,on,code,params,cursor,amount,wide) == G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) : S.Value}:
  {==}

def L.advance(events,on,code,params,cursor,amount,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +cursor = cursor
  +amount = amount
  +wide = wide
  +want : S.Value = S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)}
  Equal.trans(S.Value,Model.run(events,on,code,params,cursor,amount,wide),G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}),want,
    translated(events,on,code,params,cursor,amount,wide),Steps.result(False{},events,on,code,params,cursor,amount,wide,ok))

def Safety.total(events,on,code,params,cursor,amount,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +cursor = cursor
  +amount = amount
  +wide = wide
  (L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide),L.advance(events,on,code,params,cursor,amount,wide,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(1n,(128n,(64n,(False{},{==})))))))

def Safety.calls(events,on,code,params,cursor,amount,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +cursor = cursor
  +amount = amount
  +wide = wide
  +ok = ok
  +want : S.Value = S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)}
  +plain = G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{})
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}),want,plain,
    Steps.result(True{},events,on,code,params,cursor,amount,wide,ok),Equal.sym(S.Value,plain,want,Steps.result(False{},events,on,code,params,cursor,amount,wide,ok)))
