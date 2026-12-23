import Base
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Target.bend as Target

def Target.execution(xs,ys,ks,last,k,i,x,y,record,words,groups,keys,m):
  +i = i
  +ks = ks
  P.release_machine(ks,k,xs,ys,i,P.group(i),x,y,S.Field{2n,S.Table{ks},S.Field{3n,S.Word{i},S.EmptyRecord{}}})
