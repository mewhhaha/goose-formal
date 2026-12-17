import Base
import ./LAWS.bend as L
import ./ScanPatch.bend as P
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.patch(xs,cap,at,b,tag,index,allowed):
  P.correct(xs,cap,at,b,S.EmptyRecord{},S.bits64(tag),S.bits64(index),allowed)

def Safety.total(xs,cap,at,b,tag,index,allowed):
  (P.result(xs,cap,at,b,S.EmptyRecord{},S.bits64(tag),S.bits64(index)),
    L.patch(xs,cap,at,b,tag,index,allowed))

def Safety.satisfiable():
  ([[0n]],1n,0n,False{},2n,0n,{==})
