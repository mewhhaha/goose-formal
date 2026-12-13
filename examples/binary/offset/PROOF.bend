import Base
import ./Endian.bend as E
import ./Field.bend as Field
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.read_bits(xs, pos):
  Field.read(xs, pos)

def Safety.total(xs, pos):
  (E.field(Laws.little(), Laws.width(), Laws.format(), xs, pos), Laws.read_bits(xs, pos))
