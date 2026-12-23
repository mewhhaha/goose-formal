import Base
import ./ByteWord.bend as W
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Semantics.bend as S

def Laws.read_and_advance(xs,pos,allowed):
  +v = S.bits64(pos)
  W.correct(xs,v,W.entry(v,allowed))

def Safety.total(xs,pos,allowed):
  (Laws.expected(xs,pos),Laws.read_and_advance(xs,pos,allowed))

def Safety.satisfiable():
  (Nil{},(0n,{==}))
