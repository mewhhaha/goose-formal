import Base
import ./Wasm.bend as W
import ./Signed.bend as Z
import ./SelectedFlow.bend as F
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripLoop.bend as T
import ./TripSweep.bend as P
import ./TripClock.bend as K

# The seed loop takes registers 6 through 9 and 26 as temporaries.
# The copy loop instead uses 9 through 12 and 28, so it must carry
# the current outer index, input lengths and both pointers.
type Extra is Data:
  Outside{}
  During{i:W.Slot,rows:W.Slot,cols:W.Slot,left:W.Slot,right:W.Slot}

type Saved is Data:
  Keep{input:W.Slot,limit:W.Slot,answer:W.Slot,rows:W.Slot,cols:W.Slot,
       frame:W.Slot,top:W.Slot,extra:Extra}

def other(s:T.Stage,+ls:W.Locals) -> Extra:
  match s:
    case T.Seed{}: Outside{}
    case T.Rotate{}: During{W.get(ls,6n),W.get(ls,7n),W.get(ls,8n),W.get(ls,26n),W.get(ls,27n)}

def saved(s:T.Stage,+ls:W.Locals) -> Saved:
  Keep{W.get(ls,1n),W.get(ls,2n),W.get(ls,3n),W.get(ls,4n),W.get(ls,5n),
       W.get(ls,21n),W.get(ls,22n),other(s,ls)}

def recover(extra:Extra,ls:W.Locals) -> W.Locals:
  match extra:
    case Outside{}: ls
    case During{i,rows,cols,left,right}:
      W.SetAt{6n,i,W.SetAt{7n,rows,W.SetAt{8n,cols,W.SetAt{26n,left,W.SetAt{27n,right,ls}}}}}

def restore(slots:Saved,ls:W.Locals) -> W.Locals:
  match slots:
    case Keep{q,limit,answer,rows,cols,frame,top,extra}:
      W.SetAt{1n,q,W.SetAt{2n,limit,W.SetAt{3n,answer,W.SetAt{4n,rows,W.SetAt{5n,cols,
        W.SetAt{21n,frame,W.SetAt{22n,top,recover(extra,ls)}}}}}}}

def retained(+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid) ->
  {saved(s,T.writes(s,i,g,T.args(s,i,n,p,xs,ls))) == saved(s,ls) : Saved}:
  match s:
    case T.Seed{}: {==}
    case T.Rotate{}: {==}

def same(+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals) ->
  {A.ready(T.args(s,i,n,p,xs,ls)) ==
   A.ready(T.args(s,i,n,p,xs,restore(saved(s,ls),ls))) : W.Locals}:
  match s:
    case T.Seed{}: {==}
    case T.Rotate{}: {==}

type Finish is Data:
  SweepFault{}
  SweepDone{i:Nat,locals:W.Locals,grid:D.Grid}

def finish(k:Nat,+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid) -> Finish:
  match k:
    case 0n: SweepFault{}
    case 1n+t:
      +args = T.args(s,i,n,p,xs,ls)
      +next = finish(t,s,1n+i,n,p,xs,T.writes(s,i,g,args),T.updated(s,i,g))
      Bool.pick(Finish,Cmp.is_ge(Z.compare(i,n)),SweepDone{i,ls,g},Bool.pick(Finish,Nat.is_lt(i,65n),next,SweepFault{}))

def decode(s:T.Stage,n:Nat,p:Nat,xs:List<&2,Nat>,slots:Saved,done:Finish) -> W.Flow:
  match done:
    case SweepFault{}: W.Trap{}
    case SweepDone{i,ls,g}: P.finish(T.args(s,i,n,p,xs,restore(slots,ls)),g)

def choice(+s:T.Stage,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+slots:Saved,+a:W.Flow,+b:W.Flow,
           +x:Finish,+y:Finish,yes:Bool,
           left:{a == decode(s,n,p,xs,slots,x) : W.Flow},right:{b == decode(s,n,p,xs,slots,y) : W.Flow}) ->
  {Bool.pick(W.Flow,yes,a,b) == decode(s,n,p,xs,slots,Bool.pick(Finish,yes,x,y)) : W.Flow}:
  match yes:
    case True{}: left
    case False{}: right

def closed(+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid) ->
  {P.finish(T.args(s,i,n,p,xs,ls),g) == decode(s,n,p,xs,saved(s,ls),SweepDone{i,ls,g}) : W.Flow}:
  %same(s,i,n,p,xs,ls) :
    {P.finish(T.args(s,i,n,p,xs,ls),g) == W.Jump{0n,_,D.state(g)} : W.Flow}
  {==}

def aligned(k:Nat,+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid) ->
  {K.clock(k,s,i,n,p,xs,ls,g) == decode(s,n,p,xs,saved(s,ls),finish(k,s,i,n,p,xs,ls,g)) : W.Flow}:
  match k:
    case 0n: {==}
    case 1n++t:
      +slots = saved(s,ls)
      +args = T.args(s,i,n,p,xs,ls)
      +writes = T.writes(s,i,g,args)
      +rows = T.updated(s,i,g)
      +stop = P.finish(args,g)
      +next = K.clock(t,s,1n+i,n,p,xs,writes,rows)
      +out : Finish = SweepDone{i,ls,g}
      +rest = finish(t,s,1n+i,n,p,xs,writes,rows)
      +fit = Nat.is_lt(i,65n)
      choice(s,n,p,xs,slots,stop,Bool.pick(W.Flow,fit,next,W.Trap{}),
        out,Bool.pick(Finish,fit,rest,SweepFault{}),Cmp.is_ge(Z.compare(i,n)),closed(s,i,n,p,xs,ls,g),
        choice(s,n,p,xs,slots,next,W.Trap{},rest,SweepFault{},fit,
          %retained(s,i,n,p,xs,ls,g) : {next == decode(s,n,p,xs,_,rest) : W.Flow}
          aligned(t,s,1n+i,n,p,xs,writes,rows),{==}))

def execution(s:T.Stage,n:Nat,p:Nat,xs:List<&2,Nat>,slots:Saved,out:Finish) -> W.Flow:
  F.path(W.leave(decode(s,n,p,xs,slots,out)))

def complete(+s:T.Stage,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {F.path(A.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m)) ==
   execution(s,n,p,xs,saved(s,ls),finish(66n,s,0n,n,p,xs,ls,g)) : W.Flow}:
  %aligned(66n,s,0n,n,p,xs,ls,g) :
    {F.path(A.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m)) == F.path(W.leave(_)) : W.Flow}
  K.complete(s,n,p,xs,ls,g,m)
