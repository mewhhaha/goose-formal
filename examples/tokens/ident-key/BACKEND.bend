import Base
import ./Target.bend as Target
import ./KeyMachine.bend as Machine

def Target.execution(data,rows,id,r,p,h,t,b,m):
  Machine.execute(data,rows,id,r,p,h,t,b,m)
