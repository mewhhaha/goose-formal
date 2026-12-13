import Base
import ./Endian.bend as E
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.little_endian(xs, pos):
  match xs pos:
    case Nil{} 0n:
      {==}
    case Nil{} 1n+i:
      {==}
    case a <> Nil{} 0n:
      {==}
    case a <> b <> Nil{} 0n:
      {==}
    case a <> b <> c <> t 0n:
      {==}
    case a <> t 1n+i:
      Laws.little_endian(t, i)

def Safety.total(xs, pos):
  (E.narrow(16n, E.read(True{}, 2n, xs, pos)), Laws.little_endian(xs, pos))
