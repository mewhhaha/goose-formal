import Base
import ./EventInstruction.bend as I
import ./LAWS.bend as L
import ./Safety.bend as Safety

def L.emit_access(events,enabled,code,params,slot,ok):
  I.read(events,enabled,code,params,slot,L.opcode(),ok,{==})

def Safety.total(events,enabled,code,params,slot,ok):
  +events = events
  +enabled = enabled
  +code = code
  +params = params
  +slot = slot
  (I.effect(events,I.access(params,slot),enabled,code,L.opcode(),slot),L.emit_access(events,enabled,code,params,slot,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(1n,(128n,{==})))))
