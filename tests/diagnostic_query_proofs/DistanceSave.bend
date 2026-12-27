import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./DistanceRotate.bend as D
import ./DistanceCandidate.bend as P

# Unchanged locals v0, v2..5 and v10 can have arbitrary values. Every
# use of the other locals in the cell loop is checked below.
def invoke(fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,i: Nat,ca: Nat,prior: Nat,
           a: List<&2,List<&2,Nat>>,b: List<&2,List<&2,Nat>>,c: S.Value,j: S.Value,minimum: S.Value) -> S.Value:
  M.loop0_1(fuel,D.at(0n,env),S.view(ys),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),
            S.table(a),S.table(b),c,S.word(1n+i),D.at(5n,env),minimum,S.word(ca),S.word(prior),j,S.word(1n+S.count(ys)))

def turn(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
         +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: S.Value,+j: S.Value,+minimum: S.Value) -> S.Value:
  S.bind(c,+row => S.bind(minimum,+best => invoke(fuel,env,ys,i,ca,prior,a,b,row,j,best)))

def after(+fuel: Nat,+env: List<&2,S.Value>,+ys: List<&2,Nat>,+i: Nat,+ca: Nat,+prior: Nat,
          +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,+c: List<&2,List<&2,Nat>>,+j: S.Value,+minimum: Nat,
          +x: S.Value) -> S.Value:
  turn(fuel,env,ys,i,ca,prior,a,b,S.apply(~S.revise,S.table(c),S.apply(~S.pair,j,S.apply(~S.pair,S.word(0n),x))),P.plus(j,S.word(1n)),P.take(S.word(minimum),x))

# Both exits of the transposition test share the same continuation.
# Store its immutable arguments, so no higher-order value needs copying.
type DistancePending is Data:
  DistanceHeld{fuel:Nat,env:List<&2,S.Value>,ys:List<&2,Nat>,i:Nat,ca:Nat,prior:Nat,
               a:List<&2,List<&2,Nat>>,b:List<&2,List<&2,Nat>>,c:List<&2,List<&2,Nat>>,j:S.Value,minimum:Nat}

def Pending() -> Data:
  DistancePending

def pending(fuel:Nat,env:List<&2,S.Value>,ys:List<&2,Nat>,i:Nat,ca:Nat,prior:Nat,
            a:List<&2,List<&2,Nat>>,b:List<&2,List<&2,Nat>>,c:List<&2,List<&2,Nat>>,j:S.Value,minimum:Nat) -> Pending():
  DistanceHeld{fuel,env,ys,i,ca,prior,a,b,c,j,minimum}

def saved(next:Pending(),x:S.Value) -> S.Value:
  match next:
    case DistanceHeld{fuel,env,ys,i,ca,prior,a,b,c,j,minimum}:
      after(fuel,env,ys,i,ca,prior,a,b,c,j,minimum,x)
