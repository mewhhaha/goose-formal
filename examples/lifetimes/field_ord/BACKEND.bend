import Base
import ./FieldJoin.bend as Join
import ./Target.bend as Target

# FieldWords to FieldCode run the compiled function; FieldJoin gives its answer.
def Target.execution(nodes,tokens,text,canon,a,b,c,d,k,n,owner,marks,data,more,rest,last,m):
  Join.executed(nodes,tokens,text,canon,a,b,c,d,k,n,owner,marks,data,more,rest,last,m,Target.code(),{==})
