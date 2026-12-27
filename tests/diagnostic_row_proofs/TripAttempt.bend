import Base
import ./DiagnosticLoad.bend as Rows
import ./DiagnosticCandidate.bend as Cells
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticCode.bend as Q
import ./DiagnosticWord.bend as U
import ./DiagnosticGrid.bend as D
import ./TripLoad.bend as L
import ./TripCross.bend as X
import ./TripGate.bend as G
import ./TripOlder.bend as O
import ./TripJoin.bend as J
import ./TripMinimum.bend as M
import ./TripRetain.bend as R
import ./TripCopy.bend as P
import ./TripPredecessors.bend as H
import ./TripBank.bend as B

def cost(k:Nat,g:D.Grid) -> Nat:
  Cells.candidate(Rows.Prev2{},k,g,1n)

def changed(+k:Nat,g:D.Grid,best:Nat,ls:W.Locals) -> W.Locals:
  M.updated(Rows.Prev2{},k,cost(k,g),best,ls)

def apply(yes:Bool,k:Nat,+g:D.Grid,best:Nat,+ls:W.Locals) -> W.Flow:
  +rows = P.rows(g)
  Bool.pick(W.Flow,yes,U.stored(changed(k,g,best,ls),rows),G.stop(ls,rows))

def update(+yes:Bool,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+k:Nat,+low:Nat,
           +ca:Nat,+prior:Nat,+cb:Nat,+price:Nat,+ls:W.Locals,+g:D.Grid,+best:Nat,+m:Nat,
           +ref:{R.short(ls) == R.short(H.reference(p,xs,q,ys,limit,i,1n+k,low,ca,prior,cb,price)) : W.Locals},
           term:{W.get(ls,15n) == W.Long{best} : W.Slot},fit:{Nat.is_lt(k,65n) == True{} : Bool}) ->
  {L.run(Q.swapped(),G.gate(yes,ls,P.rows(g)),m) == apply(yes,k,g,best,ls) : W.Flow}:
  match yes:
    case False{}: {==}
    case True{}:
      +bank = R.short(H.reference(p,xs,q,ys,limit,i,1n+k,low,ca,prior,cb,price))
      M.complete(Rows.Prev2{},k,g,best,1n,p,xs,ls,m,R.required(ls,bank,0n,ref),R.required(ls,bank,23n,ref),
        R.required(ls,bank,13n,ref),{==},term,fit)

def attempt() -> W.Code:
  Q.select(Q.transpose(),8n,27n)

def passed(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+k:Nat,+low:Nat,
           +ca:Nat,+prior:Nat,+cb:Nat,+price:Nat,+ls:W.Locals,+g:D.Grid,+best:Nat,+m:Nat,
           +ref:{R.before(ls) == H.reference(p,xs,q,ys,limit,i,1n+k,low,ca,prior,cb,price) : W.Locals},
           term:{W.get(ls,15n) == W.Long{best} : W.Slot},
           enabled:{X.dimensions(i,2n+k) == True{} : Bool},
           valid:{Nat.is_lt(k,S.count(ys)) == True{} : Bool},fit:{Nat.is_lt(k,65n) == True{} : Bool}) ->
  {L.run(attempt(),U.stored(ls,P.rows(g)),m) ==
   apply(O.matches(ca,prior,cb,ys,k),k,g,best,O.saved(ys,k,ls)) : W.Flow}:
  +bank = H.reference(p,xs,q,ys,limit,i,1n+k,low,ca,prior,cb,price)
  +rows = P.rows(g)
  +a = U.stored(ls,rows)
  +same = O.matches(ca,prior,cb,ys,k)
  +received = O.saved(ys,k,ls)
  +b = G.gate(same,received,rows)
  +previous = Equal.trans(W.Slot,W.get(ls,29n),B.prior(i,prior),W.Small{prior},
    R.read(ls,bank,29n,ref),G.valid(i,2n+k,prior,enabled))
  Equal.trans(W.Flow,L.run(attempt(),a,m),L.run(Q.swapped(),b,m),apply(same,k,g,best,received),
    J.step(O.body(),Q.swapped(),a,m,b,
      O.complete(ca,prior,cb,q,ys,k,ls,rows,m,R.read(ls,bank,28n,ref),previous,R.read(ls,bank,30n,ref),
        R.read(ls,bank,13n,ref),R.read(ls,bank,8n,ref),R.read(ls,bank,27n,ref),valid)),
    update(same,p,xs,q,ys,limit,i,k,low,ca,prior,cb,price,received,g,best,m,R.forget(ls,bank,ref),term,fit))

def outcome(+height:Bool,same:Bool,+ys:List<&2,Nat>,+k:Nat,+g:D.Grid,best:Nat,+ls:W.Locals) -> W.Flow:
  Bool.pick(W.Flow,height,apply(same,k,g,best,O.saved(ys,k,ls)),G.stop(ls,P.rows(g)))

def checked(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+k:Nat,+low:Nat,
            +ca:Nat,+prior:Nat,+cb:Nat,+price:Nat,+ls:W.Locals,+g:D.Grid,+best:Nat,+m:Nat,+height:Bool,
            ref:{R.before(ls) == H.reference(p,xs,q,ys,limit,i,1n+k,low,ca,prior,cb,price) : W.Locals},
            term:{W.get(ls,15n) == W.Long{best} : W.Slot},
            enabled:{X.dimensions(i,2n+k) == height : Bool},
            valid:{Nat.is_lt(k,S.count(ys)) == True{} : Bool},fit:{Nat.is_lt(k,65n) == True{} : Bool}) ->
  {L.run(attempt(),G.gate(height,ls,P.rows(g)),m) ==
   outcome(height,O.matches(ca,prior,cb,ys,k),ys,k,g,best,ls) : W.Flow}:
  match height:
    case False{}: {==}
    case True{}: passed(p,xs,q,ys,limit,i,k,low,ca,prior,cb,price,ls,g,best,m,ref,term,enabled,valid,fit)

def initial(+i:Nat,+j:Nat,+ls:W.Locals,+rows:W.WordSpans,+m:Nat,
            first:{W.get(ls,9n) == W.Long{i} : W.Slot},
            col:{W.get(ls,13n) == W.Long{j} : W.Slot}) ->
  {L.run(Q.transpose(),U.stored(ls,rows),m) == L.run(attempt(),G.gate(X.dimensions(i,j),ls,rows),m) : W.Flow}:
  J.step(G.bounds(),attempt(),U.stored(ls,rows),m,G.gate(X.dimensions(i,j),ls,rows),G.dimensions(i,j,ls,rows,m,first,col))

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+k:Nat,+low:Nat,
             +ca:Nat,+prior:Nat,+cb:Nat,+price:Nat,+ls:W.Locals,+g:D.Grid,+best:Nat,+m:Nat,
             +ref:{R.before(ls) == H.reference(p,xs,q,ys,limit,i,1n+k,low,ca,prior,cb,price) : W.Locals},
             term:{W.get(ls,15n) == W.Long{best} : W.Slot},
             valid:{Nat.is_lt(k,S.count(ys)) == True{} : Bool},fit:{Nat.is_lt(k,65n) == True{} : Bool}) ->
  {L.run(Q.transpose(),U.stored(ls,P.rows(g)),m) ==
   outcome(X.dimensions(i,2n+k),O.matches(ca,prior,cb,ys,k),ys,k,g,best,ls) : W.Flow}:
  +bank = H.reference(p,xs,q,ys,limit,i,1n+k,low,ca,prior,cb,price)
  +rows = P.rows(g)
  +height = X.dimensions(i,2n+k)
  +same = O.matches(ca,prior,cb,ys,k)
  Equal.trans(W.Flow,L.run(Q.transpose(),U.stored(ls,rows),m),L.run(attempt(),G.gate(height,ls,rows),m),
    outcome(height,same,ys,k,g,best,ls),
    initial(i,2n+k,ls,rows,m,R.read(ls,bank,9n,ref),R.read(ls,bank,13n,ref)),
    checked(p,xs,q,ys,limit,i,k,low,ca,prior,cb,price,ls,g,best,m,height,ref,term,{==},valid,fit))
