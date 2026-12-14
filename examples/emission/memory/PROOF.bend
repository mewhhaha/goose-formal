import Base
import ./Immediate.bend as I
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.emit(xs,opcode,alignment,offset):
  I.memory(xs,opcode,alignment,offset)

def Safety.total(xs,opcode,alignment,offset):
  +xs = xs
  +opcode = opcode
  +alignment = alignment
  +offset = offset
  (S.Buffer{xs,L.bytes(opcode,alignment,offset)},L.emit(xs,opcode,alignment,offset))
