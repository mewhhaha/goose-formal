import Base
import ./GuardRule.bend as G
import ./GuardPath.bend as P
import ./GuardSelect.bend as Q
import ./GuardFinish.bend as F
import ./GuardTurn.bend as T
import ./GuardScanCode.bend as C
import ./ImageRule.bend as I
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./Wasm.bend as W

def Goal(+n: Nat,+limit: Nat,+m: Nat,+p: W.Slot,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Type:
  @+j: Nat -> @+a: Bool -> @+b: Bool -> @+ls: W.Locals ->
  @owner: {W.get(ls,0n) == p : W.Slot} -> @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @cur: {W.get(ls,4n) == W.Full32{j} : W.Slot} ->
  @self: {W.get(ls,5n) == W.Flag{a} : W.Slot} -> @text: {W.get(ls,6n) == W.Flag{b} : W.Slot} ->
  @ok: {W.get(ls,7n) == W.Flag{True{}} : W.Slot} -> @alias: {W.get(ls,8n) == W.Flag{False{}} : W.Slot} ->
  {F.rest(n,limit,m,W.Jump{0n,ls,R.state(ys)}) ==
    F.result(p,i,ys,G.walk(n,xs,ys,i,S.link(True{},j),a,b)) : L.View}

def exit(+n: Nat,+limit: Nat,+m: Nat,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+a: Bool,+b: Bool,+ok: Bool,
         +out: L.View, held: F.Evidence(P.exit(p,i,a,b,ok,ys),n,limit,m,out)) ->
  {out == F.result(p,i,ys,Some{Bool.and(ok,Bool.and(a,b))}) : L.View}:
  (+ls,live,owner,key,self,text,done) = held
  Equal.trans(L.View,out,F.finish(limit,m,W.Jump{0n,ls,R.state(ys)}),
    F.result(p,i,ys,Some{Bool.and(ok,Bool.and(a,b))}),live,
    F.complete(p,i,ys,ls,a,b,ok,limit,m,owner,key,self,text,done))

def again(+n: Nat,+limit: Nat,+m: Nat,+p: W.Slot,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+j: Nat,+a: Bool,+b: Bool,+out: L.View,x: G.Action,
          held: F.Evidence(Q.signal(p,i,ys,j,a,b,x),n,limit,m,out),ih: Goal(n,limit,m,p,xs,ys,i)) ->
  {out == F.result(p,i,ys,G.resume(x,S.link(True{},j),+k => +u => +v => G.walk(n,xs,ys,i,k,u,v))) : L.View}:
  match x:
    case G.Faulted{}: held
    case G.Break{}: exit(n,limit,m,p,i,ys,a,b,False{},out,held)
    case G.Advance{+u,+v}:
      (+ls,live,owner,key,cur,self,text,ok,alias) = held
      Equal.trans(L.View,out,F.rest(n,limit,m,W.Jump{0n,ls,R.state(ys)}),
        F.result(p,i,ys,G.walk(n,xs,ys,i,S.link(True{},j),u,v)),live,ih(j,u,v,ls,owner,key,cur,self,text,ok,alias))

def advance(+n: Nat,+limit: Nat,+m: Nat,+p: W.Slot,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+j: Nat,+a: Bool,+b: Bool,+out: L.View,+go: Bool,+inside: Bool,
            held: F.Evidence(Bool.pick(P.View,go,Bool.pick(P.View,inside,
              Q.signal(p,i,ys,S.cell(S.row_at(xs,j),6n),a,b,G.visit(ys,S.row_at(xs,j),i,a,b)),P.ScanFault{}),
              P.exit(p,i,a,b,True{},ys)),n,limit,m,out),ih: Goal(n,limit,m,p,xs,ys,i)) ->
  {out == F.result(p,i,ys,I.pick(go,I.pick(inside,
    G.resume(G.visit(ys,S.row_at(xs,j),i,a,b),D.wide(S.row_at(xs,j),6n),
      +k => +u => +v => G.walk(n,xs,ys,i,k,u,v)),None{}),Some{Bool.and(a,b)})) : L.View}:
  match go inside:
    case False{} _: exit(n,limit,m,p,i,ys,a,b,True{},out,held)
    case True{} False{}: held
    case True{} True{}:
      +row = S.row_at(xs,j)
      again(n,limit,m,p,xs,ys,i,S.cell(row,6n),a,b,out,G.visit(ys,row,i,a,b),held,ih)

def scheduled(n: Nat,+ops: W.Code,+ls: W.Locals,+state: W.State,+m: Nat,+v: P.View,
              ok: {P.observe(W.iteration(ops,ls,state,m)) == v : P.View}) ->
  {P.observe(W.scheduled(n,ops,ls,state,m)) == v : P.View}:
  match n:
    case 0n: ok
    case 1n+k: ok

def turn(+n: Nat,+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+a: Bool,+b: Bool,
         +ls: W.Locals,+m: Nat,
         same: {W.resume_locals(C.ops(),ls) == P.registers(R.owner(h,xs),i,j,a,b,ls) : W.Locals},
         len: {S.rows(ys) == S.rows(R.initial(h)) : Nat}) ->
  {P.observe(W.scheduled(n,C.ops(),W.resume_locals(C.ops(),ls),R.state(ys),m)) ==
   T.expected(R.owner(h,xs),xs,ys,i,S.link(True{},j),a,b) : P.View}:
  +rhs = T.expected(R.owner(h,xs),xs,ys,i,S.link(True{},j),a,b)
  +v = P.step(h,xs,ys,i,j,a,b)
  +regs = P.registers(R.owner(h,xs),i,j,a,b,ls)
  %Equal.sym(W.Locals,W.resume_locals(C.ops(),ls),regs,same) :
    {P.observe(W.scheduled(n,C.ops(),_,R.state(ys),m)) == rhs : P.View}
  %T.step(h,xs,ys,i,j,a,b,len) : {P.observe(W.scheduled(n,C.ops(),regs,R.state(ys),m)) == _ : P.View}
  scheduled(n,C.ops(),regs,R.state(ys),m,v,P.actual(h,xs,ys,i,j,a,b,ls,m))

def induction(n: Nat,+limit: Nat,+m: Nat,+h: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+len: {S.rows(ys) == S.rows(R.initial(h)) : Nat}) ->
  Goal(n,limit,m,R.owner(h,xs),xs,ys,i):
  match n:
    case 0n:
      +j => +a => +b => +ls => owner => key => cur => self => text => ok => alias => {==}
    case 1n+ +n:
      +j => +a => +b => +ls => owner => key => cur => self => text => ok => alias =>
        +p = R.owner(h,xs)
        +k = S.link(True{},j)
        +f = W.scheduled(n,C.ops(),W.resume_locals(C.ops(),ls),R.state(ys),m)
        done = turn(n,h,xs,ys,i,j,a,b,ls,m,T.registers(p,i,j,a,b,ls,owner,key,cur,self,text,ok,alias),len)
        advance(n,limit,m,p,xs,ys,i,k,a,b,F.rest(n,limit,m,f),D.nonnegative(k),Nat.is_lt(k,S.rows(xs)),
          F.evidence(n,limit,m,f,T.expected(p,xs,ys,i,k,a,b),done),induction(n,limit,m,h,xs,ys,i,len))
