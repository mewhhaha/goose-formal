import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D
import ./TripBank.bend as B
import ./TripInnerState.bend as K
import ./TripInnerModel.bend as I
import ./TripCellSource.bend as C
import ./TripCell.bend as T
import ./TripPending.bend as P
import ./TripRetain.bend as R

# Split on both bounds and the signed header. Fuel zero is a model
# failure even if an additional comparison would have stopped the loop.
# Hold the computed candidate, the clock and the next grid abstract
# while passing through the captured continuation. Reconcile them
# before applying the source loop to the updated arguments.
def commit(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
           +g:D.Grid,+j:Nat,+low:Nat,+x:S.Value,+v:Nat,+after:D.Grid,+key:Nat,+small:Nat,
           price:{x == P.saved(P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(j),low},S.word(v)) : S.Value},
           fit:{Nat.is_lt(j,65n) == True{} : Bool},row:{P.updated(g,j,v) == after : D.Grid},
           index:{1n+j == key : Nat},cost:{R.least(low,v) == small : Nat}) ->
  {x == P.run(m,t,env,ys,i,ca,prior,after,S.word(key),small) : S.Value}:
  +tail : P.Pending = P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(j),low}
  %row : {x == P.run(m,t,env,ys,i,ca,prior,_,S.word(key),small) : S.Value}
  %index : {x == P.run(m,t,env,ys,i,ca,prior,P.updated(g,j,v),S.word(_),small) : S.Value}
  %cost : {x == P.run(m,t,env,ys,i,ca,prior,P.updated(g,j,v),S.word(1n+j),_) : S.Value}
  Equal.trans(S.Value,x,P.saved(tail,S.word(v)),
    P.run(m,t,env,ys,i,ca,prior,P.updated(g,j,v),S.word(1n+j),R.least(low,v)),
    price,P.complete(m,t,env,ys,i,ca,prior,g,j,low,v,fit))

def advance(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
            +g:D.Grid,+j:Nat,+low:Nat,
            valid:{Nat.is_lt(j,S.count(ys)) == True{} : Bool},+inside:{Nat.is_lt(1n+j,65n) == True{} : Bool}) ->
  {I.work(m,ys,i,ca,prior,g,S.word(1n+j),P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(1n+j),low}) ==
   P.run(m,t,env,ys,i,ca,prior,T.updated(i,j,ca,prior,ys,g),S.word(1n+(1n+j)),K.minimum(i,j,low,ca,prior,ys,g)) : S.Value}:
  commit(m,t,env,ys,i,ca,prior,g,1n+j,low,
    I.work(m,ys,i,ca,prior,g,S.word(1n+j),P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(1n+j),low}),
    C.cost(i,j,ca,prior,ys,g),T.updated(i,j,ca,prior,ys,g),1n+(1n+j),K.minimum(i,j,low,ca,prior,ys,g),
    C.complete(m,i,j,ca,prior,ys,g,P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(1n+j),low},valid,inside),
    inside,{==},{==},{==})

def select(+j:Nat,+ys:List<&2,Nat>,+after:K.CellEnd,+valid:Bool,+inside:Bool,+x:S.Value,+y:S.Value,
           read:{Nat.is_lt(j,S.count(ys)) == valid : Bool},fit:{Nat.is_lt(1n+j,65n) == inside : Bool},
           ih:{y == K.result(after) : S.Value},
           missing:@bad:{Nat.is_lt(j,S.count(ys)) == False{} : Bool} -> {x == S.Fault{} : S.Value},
           outside:@ok:{Nat.is_lt(j,S.count(ys)) == True{} : Bool} ->
                   @bad:{Nat.is_lt(1n+j,65n) == False{} : Bool} -> {x == S.Fault{} : S.Value},
           step:@ok:{Nat.is_lt(j,S.count(ys)) == True{} : Bool} ->
                @safe:{Nat.is_lt(1n+j,65n) == True{} : Bool} -> {x == y : S.Value}) ->
  {x == K.result(Bool.pick(K.CellEnd,valid,Bool.pick(K.CellEnd,inside,after,K.CellFault{}),K.CellFault{})) : S.Value}:
  match valid inside:
    case False{} _: missing(read)
    case True{} False{}: outside(read,fit)
    case True{} True{}: Equal.trans(S.Value,x,y,K.result(after),step(read,fit),ih)

def permitted(+m:Nat,+t:Nat,+env:List<&2,S.Value>,+ys:List<&2,Nat>,+i:Nat,+ca:Nat,+prior:Nat,
              +g:D.Grid,+j:Nat,+low:Nat,+after:K.CellEnd,+valid:Bool,+inside:Bool,
              read:{Nat.is_lt(j,S.count(ys)) == valid : Bool},fit:{Nat.is_lt(1n+j,65n) == inside : Bool},
              ih:{P.run(m,t,env,ys,i,ca,prior,T.updated(i,j,ca,prior,ys,g),S.word(1n+(1n+j)),K.minimum(i,j,low,ca,prior,ys,g)) == K.result(after) : S.Value}) ->
  {I.work(m,ys,i,ca,prior,g,S.word(1n+j),P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(1n+j),low}) ==
   K.result(Bool.pick(K.CellEnd,valid,Bool.pick(K.CellEnd,inside,after,K.CellFault{}),K.CellFault{})) : S.Value}:
  select(j,ys,after,valid,inside,
    I.work(m,ys,i,ca,prior,g,S.word(1n+j),P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(1n+j),low}),
    P.run(m,t,env,ys,i,ca,prior,T.updated(i,j,ca,prior,ys,g),S.word(1n+(1n+j)),K.minimum(i,j,low,ca,prior,ys,g)),
    read,fit,ih,
    (failed => C.missing(m,i,j,ca,prior,ys,g,P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(1n+j),low},failed)),
    (found => full => C.outside(m,i,j,ca,prior,ys,g,P.CellRest{m,t,env,ys,i,ca,prior,g,S.word(1n+j),low},found,full)),
    (found => safe => advance(m,t,env,ys,i,ca,prior,g,j,low,found,safe)))

def guarded(+cmp:Cmp,+yes:S.Value,+no:S.Value,+stop:K.CellEnd,+go:K.CellEnd,
            more:{yes == K.result(go) : S.Value},end:{no == K.result(stop) : S.Value}) ->
  {S.choose(S.bit(Cmp.is_lt(cmp)),yes,no) ==
   K.result(Bool.pick(K.CellEnd,Cmp.is_ge(cmp),stop,go)) : S.Value}:
  match cmp:
    case LT{}: more
    case EQ{}: end
    case GT{}: end

# Prove the clock projection separately. Its exit comparison and
# the bound checks are independent of the recursive answer.
def joined(+start:S.Value,+test:S.Value,+yes:S.Value,+no:S.Value,+cmp:Cmp,+stop:K.CellEnd,+go:K.CellEnd,
           +out:K.CellEnd,opening:{start == S.choose(test,yes,no) : S.Value},
           check:{test == S.bit(Cmp.is_lt(cmp)) : S.Value},
           chosen:{out == Bool.pick(K.CellEnd,Cmp.is_ge(cmp),stop,go) : K.CellEnd},
           more:{yes == K.result(go) : S.Value},end:{no == K.result(stop) : S.Value}) ->
  {start == K.result(out) : S.Value}:
  %Equal.sym(S.Value,start,S.choose(test,yes,no),opening) :
    {_ == K.result(out) : S.Value}
  %Equal.sym(S.Value,test,S.bit(Cmp.is_lt(cmp)),check) :
    {S.choose(_,yes,no) == K.result(out) : S.Value}
  %Equal.sym(K.CellEnd,out,Bool.pick(K.CellEnd,Cmp.is_ge(cmp),stop,go),chosen) :
    {S.choose(S.bit(Cmp.is_lt(cmp)),yes,no) == K.result(_) : S.Value}
  guarded(cmp,yes,no,stop,go,more,end)

def repeat(k:Nat,+m:Nat,+env:List<&2,S.Value>,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,
           +limit:Nat,+i:Nat,+j:Nat,+low:Nat,+ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid) ->
  {P.run(m,k,env,ys,i,ca,prior,g,S.word(1n+j),low) ==
   K.result(K.clock(k,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)) : S.Value}:
  match k:
    case 0n: {==}
    case 1n++t:
      +idx = S.word(1n+j)
      +yes = I.work(m,ys,i,ca,prior,g,idx,P.CellRest{m,t,env,ys,i,ca,prior,g,idx,low})
      +no = I.result(g,low)
      +valid = Nat.is_lt(j,S.count(ys))
      +inside = Nat.is_lt(1n+j,65n)
      +saved = K.saved(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)
      +rows = T.updated(i,j,ca,prior,ys,g)
      +small = K.minimum(i,j,low,ca,prior,ys,g)
      +after = K.clock(t,p,xs,q,ys,limit,i,1n+j,small,ca,prior,saved,rows)
      +go = Bool.pick(K.CellEnd,valid,Bool.pick(K.CellEnd,inside,after,K.CellFault{}),K.CellFault{})
      +out = K.clock(1n+t,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)
      joined(P.run(m,1n+t,env,ys,i,ca,prior,g,idx,low),I.condition(m,idx,ys),yes,no,
        Z.compare(1n+j,B.cols(ys)),K.ended(j,low,ls,g),go,out,
        I.opened(m,t,env,ys,i,ca,prior,g,idx,low),{==},{==},
        permitted(m,t,env,ys,i,ca,prior,g,j,low,after,valid,inside,{==},{==},
          repeat(t,m,env,p,xs,q,ys,limit,i,1n+j,small,ca,prior,saved,rows)),K.observed(j,low,ls,g))
