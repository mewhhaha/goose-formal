import Base
import ./CloneArray.bend as A
import ./CloneEnter.bend as N
import ./CloneSelect.bend as V
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CloneCode.bend as C
import ./CloneRule.bend as Z
import ./CloneLoop.bend as U
import ./ImageTypeRule.bend as X
import ./SizeClass.bend as H
import ./SizeReturn.bend as R

def body(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.aggregate(U.code(Z.sub(s),1n,a,xs),U.code(s,0n,a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs))

def result(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,+d: Nat,+m: Nat) -> X.Reply:
  +p : S.Policy = S.Modulo{m}
  Z.choose(p,xs,ys,i,d,+zs => +j => +e => Z.run(Z.sub(s),p,1n,xs,zs,H.At{j},e),
    +mode => +zs => +at => Z.run(s,p,mode,xs,zs,at,d))

law execute:
  for +fields: S.Schedule
  for +a: R.ABI
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +d: Nat
  for +m: Nat
  for +ls: W.Locals
  for ih: U.Children(fields,a,xs,m)
  for +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}
  for +key: {W.get(ls,1n) == W.Long{i} : W.Slot}
  for +depth: {W.get(ls,2n) == W.Long{d} : W.Slot}
  for +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}
  for +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}
  for +outside: {X.outside(i,ys) == False{} : Bool}
  {U.look(W.exec(body(fields,a,xs),R.start(ls,ys),m)) ==
    U.goal(R.owner(a,xs),i,d,result(fields,xs,ys,i,d,m)) : U.View}

def execute(fields,a,xs,ys,i,d,m,ls,ih,owner,key,depth,inside,length,outside):
  (child,loops) = ih
  +s = Z.sub(fields)
  +p = R.owner(a,xs)
  +v = N.ready(p,i,ls)
  +c = V.cases(fields,a,xs)
  +ok : {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),length) : {Nat.is_lt(i,_) == True{} : Bool} inside
  U.use(W.exec(body(fields,a,xs),R.start(ls,ys),m),N.run(c,v,ys,m),U.goal(p,i,d,result(fields,xs,ys,i,d,m)),
    N.prepare(a,xs,ys,ls,m,c,i,owner,key,inside),
    V.select(fields,a,xs,ys,i,d,m,ls,
      branch => A.surround(s,a,xs,ys,i,d,m,v,child,owner,key,depth,{==},inside,length,branch,outside,V.other(fields,a,xs)),
      loops,owner,key,depth,ok,length))
