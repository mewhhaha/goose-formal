import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./Bounds.bend as A
import ./Residue.bend as R
import ./DistanceCells.bend as C
import ./DistanceIndex.bend as I
import ./DistanceRotate.bend as D

# Both previous rows start with the same 65 zeroes. They remain equal:
# exactly one copy of i is installed in each row at position i.
def invoke(fuel: Nat,+env: List<&2,S.Value>,a: S.Value,b: S.Value,i: S.Value,end: Nat) -> S.Value:
  M.loop0_3(fuel,D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),
            a,b,S.table(C.zero()),i,S.word(end))

def run(fuel: Nat,env: List<&2,S.Value>,+xs: List<&2,List<&2,Nat>>,i: Nat,end: Nat) -> S.Value:
  invoke(fuel,env,S.table(xs),S.table(xs),S.word(i),end)

def outer(+env: List<&2,S.Value>,+xs: List<&2,List<&2,Nat>>) -> S.Value:
  M.loop0_0(S.visits(D.at(0n,env)),D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),
            S.table(xs),S.table(xs),S.table(C.zero()),S.word(1n),
            S.calculate(S.Plus{},False{},S.Exact{},D.at(3n,env),S.word(1n)))

def turn(+fuel: Nat,+env: List<&2,S.Value>,+end: Nat,+value: S.Value,+i: S.Value) -> S.Value:
  S.bind(value,+b => S.bind(value,+a => invoke(fuel,env,a,b,i,end)))

def stop(+fuel: Nat,+env: List<&2,S.Value>,+xs: List<&2,List<&2,Nat>>,+end: Nat,
         ok: {Nat.is_lt(end,66n) == True{} : Bool}) ->
  {run(1n+fuel,env,xs,end,end) == outer(env,xs) : S.Value}:
  +test = S.binary(S.SignedLt{},S.Exact{},S.word(end),S.word(end))
  +inc = S.calculate(S.Plus{},False{},S.Exact{},S.word(end),S.word(1n))
  +next = turn(fuel,env,end,D.write(end,xs,S.word(end)),inc)
  %Equal.sym(S.Value,test,S.bit(False{}),I.exits(end,I.widen(end,66n,131n,ok,{==}))) :
    {S.choose(_,next,outer(env,xs)) == outer(env,xs) : S.Value}
  {==}

def step(+fuel: Nat,+env: List<&2,S.Value>,+xs: List<&2,List<&2,Nat>>,
         +i: Nat,+end: Nat,+ok: {Nat.is_lt(end,66n) == True{} : Bool},
         +more: {Nat.is_lt(i,end) == True{} : Bool},width: {S.rows(xs) == 65n : Nat}) ->
  {run(1n+fuel,env,xs,i,end) == run(fuel,env,C.put(xs,i,i),1n+i,end) : S.Value}:
  +next = run(fuel,env,C.put(xs,i,i),1n+i,end)
  +fit = I.widen(i,end,65n,more,ok)
  +inside : {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(xs),65n,width) : {Nat.is_lt(i,_) == True{} : Bool} fit
  +test = S.binary(S.SignedLt{},S.Exact{},S.word(i),S.word(end))
  +inc = S.calculate(S.Plus{},False{},S.Exact{},S.word(i),S.word(1n))
  +x = D.write(i,xs,S.word(i))
  %Equal.sym(S.Value,test,S.bit(True{}),I.continues(i,end,more,I.widen(end,66n,131n,ok,{==}))) :
    {S.choose(_,turn(fuel,env,end,x,inc),outer(env,xs)) == next : S.Value}
  %Equal.sym(S.Value,x,S.table(C.put(xs,i,i)),C.replace(xs,i,i,inside)) :
    {turn(fuel,env,end,_,inc) == next : S.Value}
  %Equal.sym(S.Value,inc,S.word(1n+i),I.first(i,fit)) :
    {turn(fuel,env,end,S.table(C.put(xs,i,i)),_) == next : S.Value}
  {==}

def Ready(+env: List<&2,S.Value>,+answer: S.Value) -> Type:
  (&xs:List<&2,List<&2,Nat>> -> {answer == outer(env,xs) : S.Value} &
    {S.rows(xs) == 65n : Nat} & {C.valid(64n,xs) == True{} : Bool})

def seed(n: Nat,+extra: Nat,+env: List<&2,S.Value>,+xs: List<&2,List<&2,Nat>>,
         +i: Nat,+end: Nat,+ok: {Nat.is_lt(end,66n) == True{} : Bool},
         +ends: {Nat.add(i,n) == end : Nat},+width: {S.rows(xs) == 65n : Nat},
         +valid: {C.valid(64n,xs) == True{} : Bool}) ->
  Ready(env,run(1n+Nat.add(n,extra),env,xs,i,end)):
  match n:
    case 0n:
      +same = Equal.trans(Nat,i,Nat.add(i,0n),end,Equal.sym(Nat,Nat.add(i,0n),i,A.right_zero(i)),ends)
      %Equal.sym(Nat,i,end,same) : Ready(env,run(1n+extra,env,xs,_,end))
      (xs,(stop(extra,env,xs,end,ok),(width,valid)))
    case 1n++j:
      +more : {Nat.is_lt(i,end) == True{} : Bool} =
        %ends : {Nat.is_lt(i,_) == True{} : Bool} R.more(i,j)
      +fit = I.widen(i,end,65n,more,ok)
      +fuel : Nat = 1n+Nat.add(j,extra)
      +next = C.put(xs,i,i)
      %Equal.sym(S.Value,run(1n+fuel,env,xs,i,end),run(fuel,env,next,1n+i,end),
        step(fuel,env,xs,i,end,ok,more,width)) : Ready(env,_)
      seed(j,extra,env,next,1n+i,end,ok,
        Equal.trans(Nat,1n+Nat.add(i,j),Nat.add(i,1n+j),end,
          Equal.sym(Nat,Nat.add(i,1n+j),1n+Nat.add(i,j),A.right_succ(i,j)),ends),
        D.retains(i,i,xs,width),C.changed(64n,xs,i,i,valid,fit))

def fuel(+x: Nat) -> {S.allowed(64n,S.word(x)) == 66n : Nat}:
  match x:
    case 0n: {==}
    case 1n+n: {==}

def complete(+env: List<&2,S.Value>,+end: Nat,+ok: {Nat.is_lt(end,66n) == True{} : Bool}) ->
  Ready(env,run(66n,env,C.zero(),0n,end)):
  %I.room(end,65n,ok) : Ready(env,run(1n+_,env,C.zero(),0n,end))
  seed(end,Nat.sub(65n,end),env,C.zero(),0n,end,ok,{==},C.count(),C.ready(64n))
