import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeJoin.bend as Join
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as A
import ./TripAccess.bend as E
import ./TripLoad.bend as L
import ./TripJoin.bend as J
import ./TripHead.bend as H
import ./TripInnerRelation.bend as R
import ./TripLocals.bend as V
import ./TripPrepare.bend as P
import ./TripText.bend as T
import ./TripCharacters.bend as U
import ./TripOuterStage.bend as X
import ./TripScanned.bend as G

# From the first write of curr[0] up to the cutoff test, identify
# both executions with a single scan of the row.
def code(k:Nat) -> W.Code:
  Q.select(H.row(k),0n,47n)

def split(+k:Nat) ->
  {code(k) == Join.emit(Join.prefix(P.code()),R.lowered(k)) : W.Code}:
  {==}

def run(k:Nat,i:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(code(k),P.start(i,ls,g),m)

def source(m:Nat,t:Nat,env:List<&2,S.Value>,+g:D.Grid,i:Nat) -> S.Value:
  X.one(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)),i)

# The first write and both character reads only depend on the first
# slice. Leave the other inputs abstract until the column proof starts.
def entered(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+xs:List<&2,Nat>,
            +i:Nat,+ls:W.Locals,+g:D.Grid,first:{E.at(0n,env) == S.view(xs) : S.Value}) ->
  {source(m,t,env,g,i) == G.take(m,t,env,H.initial(i,g),i,P.letters(i,xs,ls)) : S.Value}:
  match g:
    case D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +curr = D.curr(H.initial(i,here))
      +v = P.letters(i,xs,ls)
      %Equal.sym(S.Value,X.write(A.table(c),i),A.table(curr),H.source(i,here)) :
        {X.open_row(m,t,env,A.table(a),A.table(b),_,i,X.read(m,env,i,1n),X.old(m,env,i)) ==
         G.take(m,t,env,H.initial(i,here),i,v) : S.Value}
      T.complete(m,t,env,A.table(a),A.table(b),S.Table{A.row(65n,0n,curr)},i,xs,H.registers(i,ls),first)

def opened(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {run(1n+S.count(ys),i,V.caller(p,xs,q,ys,limit,i,ls),g,m) ==
   G.run(ys,P.letters(i,xs,V.caller(p,xs,q,ys,limit,i,ls)),H.initial(i,g),m) : W.Flow}:
  +base = V.caller(p,xs,q,ys,limit,i,ls)
  +k : Nat = 1n+S.count(ys)
  +a = P.start(i,base,g)
  +b = P.ready(ys,P.letters(i,xs,base),H.initial(i,g))
  +tail = R.lowered(k)
  %Equal.sym(W.Code,code(k),Join.emit(Join.prefix(P.code()),tail),split(k)) :
    {L.run(_,a,m) == L.run(tail,b,m) : W.Flow}
  J.step(P.code(),tail,a,m,b,
    P.complete(p,xs,q,ys,limit,i,ls,g,m,U.aligned(p,xs,q,ys,limit,i,ls)))

def project(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
            +limit:Nat,+i:Nat,+rows:D.Grid,+model:S.Value,+next:S.Value,+machine:W.Flow,+flow:W.Flow,
            a:{model == next : S.Value},b:{machine == flow : W.Flow},
            pair:G.Together(m,t,env,p,xs,q,ys,limit,i,rows,next,flow)) ->
  G.Together(m,t,env,p,xs,q,ys,limit,i,rows,model,machine):
  (+out,(value,actual)) = pair
  (out,(
    Equal.trans(S.Value,model,next,G.result(m,t,env,rows,i,out),a,value),
    Equal.trans(W.Flow,machine,flow,G.finish(p,xs,q,ys,limit,i,rows,out),b,actual)))

def complete(+m:Nat,+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
             +i:Nat,+ls:W.Locals,+g:D.Grid) ->
  G.Together(m,t,X.caller(xs,ys,limit,d),p,xs,q,ys,limit,i,H.initial(i,g),source(m,t,X.caller(xs,ys,limit,d),g,i),
    run(1n+S.count(ys),i,V.caller(p,xs,q,ys,limit,i,ls),g,m)):
  +env = X.caller(xs,ys,limit,d)
  +base = V.caller(p,xs,q,ys,limit,i,ls)
  +v = P.letters(i,xs,base)
  +rows = H.initial(i,g)
  project(m,t,env,p,xs,q,ys,limit,i,rows,source(m,t,env,g,i),G.take(m,t,env,rows,i,v),
    run(1n+S.count(ys),i,base,g,m),G.run(ys,v,rows,m),
    entered(m,t,env,xs,i,base,g,{==}),opened(p,xs,q,ys,limit,i,ls,g,m),
    G.complete(m,t,p,xs,q,ys,limit,d,i,rows,v,U.aligned(p,xs,q,ys,limit,i,ls)))
