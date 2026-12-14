import Base
import ./Immediate.bend as I
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,opcode,argument):
  I.instruction(xs,opcode,argument)

def Safety.total(xs,opcode,argument):
  +xs = xs
  +opcode = opcode
  +argument = argument
  (S.Buffer{xs,L.bytes(opcode,argument)},L.emit(xs,opcode,argument))
