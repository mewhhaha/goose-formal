import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./DiagnosticSource.bend as A
import ./TripAccess.bend as C
import ./TripLocals.bend as V
import ./TripInnerHead.bend as I
import ./TripHead.bend as H
import ./TripInitial.bend as Init
import ./TripStanding.bend as N
import ./TripMeasured.bend as G
import ./TripOuterMachine.bend as M
import ./TripOuterStage.bend as X
import ./TripRow.bend as J
import ./TripSeedEntry.bend as E
import ./TripAnswer.bend as Y

def expected(m:Nat,t:Nat,env:List<&2,S.Value>,i:Nat,+g:D.Grid) -> S.Value:
  X.invoke(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)),S.word(i))

def Rule(+t:Nat,+m:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value) -> Type:
  @+i:Nat -> @+ls:W.Locals -> @+g:D.Grid ->
  {M.run(t,1n+S.count(ys),V.caller(p,xs,q,ys,limit,i,ls),g,m) ==
   expected(m,t,X.caller(xs,ys,limit,d),i,g) : S.Value}

def continued(+t:Nat,+m:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
              +i:Nat,+out:N.RowEnd,step:Rule(t,m,p,xs,q,ys,limit,d)) ->
  {M.move(t,1n+S.count(ys),Init.go(H.tail(),W.leave(N.actual(p,xs,q,ys,limit,i,out)),m),m) ==
   N.model(m,t,X.caller(xs,ys,limit,d),limit,i,out) : S.Value}:
  match out:
    case N.RowFault{}: {==}
    case N.Cut{j,low,ca,prior,ls,g}:
      Y.restored(N.sum(limit),I.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m,{==},{==})
    case N.Copied{+key,+j,+ls,+g}:
      +cols : Nat = 1n+S.count(ys)
      +next = M.written(i,N.loaded(p,xs,q,ys,limit,i,key,j,ls))
      +target = N.step(m,t,X.caller(xs,ys,limit,d),i,g)
      +raw = N.actual(p,xs,q,ys,limit,i,N.Copied{key,j,ls,g})
      +jump : W.Flow = W.Jump{0n,next,D.state(g)}
      %Equal.sym(W.Flow,Init.go(H.tail(),W.leave(raw),m),jump,M.copied(p,xs,q,ys,limit,i,key,j,ls,g,m)) :
        {M.move(t,cols,_,m) == target : S.Value}
      %Equal.sym(S.Value,M.move(t,cols,jump,m),M.run(t,cols,W.new_round(32n,next),g,m),M.jump(t,cols,next,g,m)) :
        {_ == target : S.Value}
      %Equal.sym(W.Locals,W.new_round(32n,next),V.caller(p,xs,q,ys,limit,N.sum(i),next),
        M.ready(p,xs,q,ys,limit,i,key,j,ls)) :
        {M.run(t,cols,_,g,m) == target : S.Value}
      step(N.sum(i),next,g)

def active(+t:Nat,+m:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
           +i:Nat,+ls:W.Locals,+g:D.Grid,step:Rule(t,m,p,xs,q,ys,limit,d),
           pair:N.Shared(m,t,X.caller(xs,ys,limit,d),p,xs,q,ys,limit,i,G.source(m,t,X.caller(xs,ys,limit,d),g,i),
             J.run(1n+S.count(ys),i,V.caller(p,xs,q,ys,limit,i,ls),g,m))) ->
  {M.move(t,1n+S.count(ys),H.progress(1n+S.count(ys),i,V.caller(p,xs,q,ys,limit,i,ls),g,m),m) ==
   G.source(m,t,X.caller(xs,ys,limit,d),g,i) : S.Value}:
  (+out,(value,actual)) = pair
  +cols : Nat = 1n+S.count(ys)
  +base = V.caller(p,xs,q,ys,limit,i,ls)
  +env = X.caller(xs,ys,limit,d)
  +flow = N.actual(p,xs,q,ys,limit,i,out)
  +source = N.model(m,t,env,limit,i,out)
  +next = H.progress(cols,i,base,g,m)
  %Equal.sym(S.Value,G.source(m,t,env,g,i),source,value) :
    {M.move(t,cols,next,m) == _ : S.Value}
  %Equal.sym(W.Flow,next,Init.go(H.tail(),W.leave(flow),m),M.progress(cols,i,base,g,m,flow,actual)) :
    {M.move(t,cols,_,m) == source : S.Value}
  continued(t,m,p,xs,q,ys,limit,d,i,out,step)

def guarded(+t:Nat,+cols:Nat,+m:Nat,+cmp:Cmp,+stop:W.Flow,+go:W.Flow,+end:S.Value,+next:S.Value,
            no:{M.move(t,cols,stop,m) == end : S.Value},yes:{M.move(t,cols,go,m) == next : S.Value}) ->
  {M.move(t,cols,Bool.pick(W.Flow,Cmp.is_ge(cmp),stop,go),m) ==
   S.choose(S.bit(Cmp.is_lt(cmp)),next,end) : S.Value}:
  match cmp:
    case LT{}: yes
    case EQ{}: no
    case GT{}: no

# Open only the outer guard. Its two outcomes use the precomputed row
# bound and the index of the last column of the preceding row.
def tested(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+g:D.Grid,+i:Nat,+rows:Nat,+cols:Nat,
           bound:{C.at(6n,env) == S.word(rows) : S.Value},
           index:{C.at(4n,env) == S.word(cols) : S.Value}) ->
  {expected(m,1n+t,env,i,g) ==
   S.choose(S.bit(Cmp.is_lt(Z.compare(i,rows))),G.source(m,t,env,g,i),A.get(cols,D.prev(g))) : S.Value}:
  +value = expected(m,1n+t,env,i,g)
  +next = G.source(m,t,env,g,i)
  +gate = S.binary(S.SignedLt{},S.Modulo{m},S.word(i),C.at(6n,env))
  %bound : {value == S.choose(S.binary(S.SignedLt{},S.Modulo{m},S.word(i),_),next,A.get(cols,D.prev(g))) : S.Value}
  %index : {value == S.choose(gate,next,S.apply(~S.column,A.table(D.prev(g)),S.apply(~S.pair,_,S.word(0n)))) : S.Value}
  X.opened(m,t,env,A.table(D.prev2(g)),A.table(D.prev(g)),A.table(D.curr(g)),i)

def joined(+machine:S.Value,+model:S.Value,+first:S.Value,+second:S.Value,
           enter:{machine == first : S.Value},unfold:{model == second : S.Value},
           agree:{first == second : S.Value}) ->
  {machine == model : S.Value}:
  Equal.trans(S.Value,machine,first,model,enter,
    Equal.trans(S.Value,first,second,model,agree,Equal.sym(S.Value,model,second,unfold)))

def advance(+t:Nat,+m:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value,
            +i:Nat,+ls:W.Locals,+g:D.Grid,step:Rule(t,m,p,xs,q,ys,limit,d)) ->
  {M.run(1n+t,1n+S.count(ys),V.caller(p,xs,q,ys,limit,i,ls),g,m) ==
   expected(m,1n+t,X.caller(xs,ys,limit,d),i,g) : S.Value}:
  +cols : Nat = 1n+S.count(ys)
  +base = V.caller(p,xs,q,ys,limit,i,ls)
  +env = X.caller(xs,ys,limit,d)
  +cmp = Z.compare(i,E.bound(xs))
  +go = H.progress(cols,i,base,g,m)
  +stop : W.Flow = W.Jump{1n,base,D.state(g)}
  +gate = Bool.pick(W.Flow,Cmp.is_ge(cmp),stop,go)
  +next = G.source(m,t,env,g,i)
  +end = A.get(S.count(ys),D.prev(g))
  joined(M.run(1n+t,cols,base,g,m),expected(m,1n+t,env,i,g),M.move(t,cols,gate,m),
    S.choose(S.bit(Cmp.is_lt(cmp)),next,end),
    M.advance(t,cols,base,g,m,gate,H.header(cols,p,xs,q,ys,limit,i,ls,g,m)),
    tested(m,t,env,g,i,E.bound(xs),S.count(ys),{==},{==}),
    guarded(t,cols,m,cmp,stop,go,end,next,Y.complete(S.count(ys),base,g,m,{==},{==},{==},{==}),
      active(t,m,p,xs,q,ys,limit,d,i,ls,g,step,J.complete(m,t,p,xs,q,ys,limit,d,i,ls,g))))

def repeat(k:Nat,+m:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:S.Value) ->
  Rule(k,m,p,xs,q,ys,limit,d):
  match k:
    case 0n: +i => +ls => +g => {==}
    case 1n++t:
      +i => +ls => +g => advance(t,m,p,xs,q,ys,limit,d,i,ls,g,repeat(t,m,p,xs,q,ys,limit,d))
