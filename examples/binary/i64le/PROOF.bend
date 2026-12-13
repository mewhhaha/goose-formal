import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Endian.bend as E
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

def Laws.little_endian(xs, pos):
  match xs pos:
    case Nil{} 1n+i:
      {==}
    case Nil{} 0n:
      {==}
    case a <> Nil{} 0n:
      {==}
    case a <> b <> Nil{} 0n:
      {==}
    case a <> b <> c <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> Nil{} 0n:
      {==}
    case a <> b <> c <> d <> e <> f <> g <> h <> Nil{} 0n:
      %E.eight_bytes(a, b, c, d, e, f, g, h) :
        {S.Good{E.answer(True{}, B.join(32n, E.quad(a, b, c, d), E.quad(e, f, g, h)))} == S.Good{E.answer(True{}, _)} : S.Value}
      {==}
    case a <> b <> c <> d <> e <> f <> g <> h <> i <> t 0n:
      %E.eight_bytes(a, b, c, d, e, f, g, h) :
        {S.Good{E.answer(True{}, B.join(32n, E.quad(a, b, c, d), E.quad(e, f, g, h)))} == S.Good{E.answer(True{}, _)} : S.Value}
      {==}
    case a <> t 1n+i:
      Laws.little_endian(t, i)

def Safety.total(xs, pos):
  (E.read(True{}, 8n, xs, pos), Laws.little_endian(xs, pos))
