import Base
import ./Safety.bend as Safety
import ./LAWS.bend as Laws

def Laws.read_byte(xs, i):
  match xs i:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+j:
      {==}
    case h <> Nil{} 0n:
      {==}
    case h <> v <> t 0n:
      {==}
    case h <> t 1n+j:
      Laws.read_byte(t, j)

def Laws.negative_byte(xs, weight, low, valid):
  match xs weight:
    case Nil{} 0n:
      match valid:
    case h <> t 0n:
      match valid:
    case Nil{} 1n+w:
      {==}
    case h <> t 1n+w:
      Laws.negative_byte(t, w, low, valid)

def Safety.total(xs, i):
  (Laws.read(xs, i), Laws.read_byte(xs, i))
