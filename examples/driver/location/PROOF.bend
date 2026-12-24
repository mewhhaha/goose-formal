import Base
import ./Semantics.bend as S
import ./LocationCases.bend as X
import ./LocationEntry.bend as E
import ./LocationText.bend as T
import ./LAWS.bend as Laws
import ./Safety.bend as Safety

# The addresses play no part in the source.
def program(+p0: List<&2,Nat>,+p1: List<&2,List<&2,Nat>>,+p2: List<&2,List<&2,Nat>>) -> X.Program:
  X.Holding{p0,p1,p2,0n,0n,0n,0n,0n,0n,0n}

def Laws.described(p0,p1,p2,p3,p4,allowed):
  E.exact(program(p0,p1,p2),S.bits64(p3),p4,allowed)

def Safety.total(p0,p1,p2,p3,p4,allowed):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  (S.Buffer{p4,T.described(p0,p1,p2,S.bits64(p3))},Laws.described(p0,p1,p2,p3,p4,allowed))

# Without tokens every token is unknown.
def Safety.satisfiable():
  ([],([],([],(0n,([],{==})))))
