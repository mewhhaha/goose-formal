import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as F
import ./DiagnosticCode.bend as Q
import ./DiagnosticGrid.bend as D
import ./DiagnosticWord.bend as U
import ./TripLoad.bend as L
import ./TripFlow.bend as Flow
import ./TripCopy.bend as P
import ./TripBank.bend as B
import ./TripThree.bend as T
import ./TripCell.bend as C
import ./TripInnerHead.bend as H
import ./TripInnerState.bend as K

def code(k:Nat) -> W.Code:
  W.rounds_left(k,32n,Q.inner_loop())

def after(k:Nat) -> W.Code:
  W.round_mark(32n,code(k))

def run(k:Nat,ls:W.Locals,g:D.Grid,m:Nat) -> W.Flow:
  L.run(code(k),U.stored(ls,P.rows(g)),m)

def move(k:Nat,f:W.Flow,m:Nat) -> W.Flow:
  L.run(after(k),W.leave(f),m)

def advance(+t:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+out:W.Flow,ok:{H.run(ls,g,m) == out : W.Flow}) ->
  {run(1n+t,ls,g,m) == move(t,out,m) : W.Flow}:
  +raw = W.looped_within(Q.inner_loop(),U.stored(ls,P.rows(g)),m,3120n)
  +end = W.leave(out)
  +a = L.run(after(t),W.leave(raw),m)
  +b = L.run(after(t),F.path(end),m)
  +c = L.run(after(t),end,m)
  Equal.trans(W.Flow,a,b,c,
    Flow.exec(~W.round_start,10n,3120n,after(t),W.leave(raw),m,F.path(end),F.leave(raw,out,ok)),
    Equal.sym(W.Flow,c,b,Flow.through(~W.round_start,10n,3120n,after(t),end,m)))

def next(+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
         +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) -> W.Flow:
  +small = K.minimum(i,j,low,ca,prior,ys,g)
  +locals = H.ready(p,xs,q,ys,limit,i,1n+j,small,ca,prior,H.saved(i,j,low,ca,prior,ys,g,ls))
  run(t,locals,C.updated(i,j,ca,prior,ys,g),m)

def jump(+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
         +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,
         state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals}) ->
  {move(t,H.jump(i,j,low,ca,prior,ys,g,ls),m) == next(t,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m) : W.Flow}:
  +rows = C.updated(i,j,ca,prior,ys,g)
  +saved = H.saved(i,j,low,ca,prior,ys,g,ls)
  %H.refresh(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,state) :
    {run(t,W.new_round(32n,saved),rows,m) == run(t,_,rows,m) : W.Flow}
  {==}

def trapped(+t:Nat,+j:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,bad:{T.run(j,ls,g,m) == W.Trap{} : W.Flow}) ->
  {move(t,H.work(j,ls,g,m),m) == W.Trap{} : W.Flow}:
  %Equal.sym(W.Flow,H.work(j,ls,g,m),W.Trap{},H.failed(j,ls,g,m,bad)) :
    {move(t,_,m) == W.Trap{} : W.Flow}
  {==}

def permitted(+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
              +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+out:K.CellEnd,+valid:Bool,+inside:Bool,
              +state:{B.live(ls) == B.live(B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)) : W.Locals},
              read:{Nat.is_lt(j,S.count(ys)) == valid : Bool},fit:{Nat.is_lt(1n+j,65n) == inside : Bool},
              ih:{next(t,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m) ==
                  K.decode(p,xs,q,ys,limit,i,ca,prior,C.updated(i,j,ca,prior,ys,g),out) : W.Flow}) ->
  {move(t,H.work(j,ls,g,m),m) ==
   K.decode(p,xs,q,ys,limit,i,ca,prior,g,
     Bool.pick(K.CellEnd,valid,Bool.pick(K.CellEnd,inside,out,K.CellFault{}),K.CellFault{})) : W.Flow}:
  match valid inside:
    case False{} _:
      trapped(t,j,ls,g,m,T.missing(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state,read))
    case True{} False{}:
      trapped(t,j,ls,g,m,T.outside(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state,read,fit))
    case True{} True{}:
      +target = K.decode(p,xs,q,ys,limit,i,ca,prior,g,out)
      +fresh = K.decode(p,xs,q,ys,limit,i,ca,prior,C.updated(i,j,ca,prior,ys,g),out)
      +more = H.jump(i,j,low,ca,prior,ys,g,ls)
      %Equal.sym(W.Flow,H.work(j,ls,g,m),more,H.finish(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state,read,fit)) :
        {move(t,_,m) == target : W.Flow}
      Equal.trans(W.Flow,move(t,more,m),fresh,target,
        Equal.trans(W.Flow,move(t,more,m),next(t,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m),fresh,
          jump(t,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,state),ih),
        K.stable(p,xs,q,ys,limit,i,j,ca,prior,g,out))

def guarded(+t:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
            +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat,+stop:Bool,+work:W.Flow,+go:K.CellEnd,
            more:{move(t,work,m) == K.decode(p,xs,q,ys,limit,i,ca,prior,g,go) : W.Flow}) ->
  {move(t,Bool.pick(W.Flow,stop,H.exit(H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g),work),m) ==
   K.decode(p,xs,q,ys,limit,i,ca,prior,g,Bool.pick(K.CellEnd,stop,K.ended(j,low,ls,g),go)) : W.Flow}:
  match stop:
    case True{}: K.stop(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)
    case False{}: more

def repeat(k:Nat,+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+i:Nat,+j:Nat,+low:Nat,
           +ca:Nat,+prior:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {run(k,H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls),g,m) ==
   K.decode(p,xs,q,ys,limit,i,ca,prior,g,K.clock(k,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)) : W.Flow}:
  match k:
    case 0n: {==}
    case 1n++t:
      +bank = B.cell(p,xs,q,ys,limit,i,1n+j,low,ca,prior)
      +locals = H.ready(p,xs,q,ys,limit,i,j,low,ca,prior,ls)
      +work = H.work(j,locals,g,m)
      +stop = H.stop(j,ys)
      +branch = Bool.pick(W.Flow,stop,H.exit(locals,g),work)
      +valid = Nat.is_lt(j,S.count(ys))
      +inside = Nat.is_lt(1n+j,65n)
      +saved = K.saved(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)
      +rows = C.updated(i,j,ca,prior,ys,g)
      +small = K.minimum(i,j,low,ca,prior,ys,g)
      +after = K.clock(t,p,xs,q,ys,limit,i,1n+j,small,ca,prior,saved,rows)
      +go = Bool.pick(K.CellEnd,valid,Bool.pick(K.CellEnd,inside,after,K.CellFault{}),K.CellFault{})
      +out = K.clock(1n+t,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g)
      %Equal.sym(W.Flow,run(1n+t,locals,g,m),move(t,branch,m),
        advance(t,locals,g,m,branch,H.header(p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m))) :
        {_ == K.decode(p,xs,q,ys,limit,i,ca,prior,g,out) : W.Flow}
      guarded(t,p,xs,q,ys,limit,i,j,low,ca,prior,ls,g,m,stop,work,go,
        permitted(t,p,xs,q,ys,limit,i,j,low,ca,prior,locals,g,m,after,valid,inside,
          B.begin(ls,bank),{==},{==},repeat(t,p,xs,q,ys,limit,i,1n+j,small,ca,prior,saved,rows,m)))
