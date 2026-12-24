import Base
import ./Allocation.bend as A
import ./EventAllocation.bend as M
import ./Semantics.bend as S
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T

def L.emit_allocate(events,enabled,code,locals,params,ty,ok):
  +locals = locals
  +params = params
  +code = code
  +safe = S.safe(S.Plus{},63n,params,S.rows(locals))
  +i = A.slot(params,locals)
  M.prove(safe,events,enabled,code,locals,ty,L.opcode(),i,T.yes(A.valid(safe,S.count(code),i),ok),{==})

def Safety.total(events,enabled,code,locals,params,ty,ok):
  +events = events
  +enabled = enabled
  +code = code
  +locals = locals
  +params = params
  +ty = ty
  (A.effect(events,enabled,code,locals,ty,L.opcode(),A.slot(params,locals)),L.emit_allocate(events,enabled,code,locals,params,ty,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(Nil{},(0n,(127n,{==}))))))
