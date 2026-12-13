import Base
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Scan.bend as N

def Laws.name(data, at, width):
  N.read(data, at, width)

def Safety.total(data, at, width):
  (N.expected(data, at, width), Laws.name(data, at, width))
