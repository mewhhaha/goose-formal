import Base
import ./Wasm.bend as W
import ./Signed.bend as Z
import ./SelectedFlow.bend as F
import ./DiagnosticGrid.bend as D
import ./TripGrid.bend as A
import ./TripFlow.bend as L
import ./TripCopy.bend as C
import ./TripSeed.bend as E
import ./TripLoop.bend as T
import ./TripSweep.bend as P
import ./TripNumbers.bend as N

def invalid(+s:T.Stage,+i:Nat,+g:D.Grid,+ls:W.Locals,+m:Nat,
            bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {F.path(T.enter(s,i,g,ls,m)) == W.Trap{} : W.Flow}:
  match s g:
    case T.Seed{} D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +stack : W.Stack = W.Push{W.Scaled{i,8n},W.Push{W.Frame{520n},W.EmptyStack{}}}
      +next = E.at(14n,W.step_with(W.Add32{},stack,E.checked(i,ls),D.state(here),m,0n),m)
      %Equal.sym(Bool,Nat.is_ge(i,65n),True{},N.closed(i,bad)) :
        {Bool.pick(W.Flow,_,W.Trap{},next) == W.Trap{} : W.Flow}
      {==}
    case T.Rotate{} D.Rows{+a,+b,+c,+x,+y,+z}:
      +here : D.Grid = D.Rows{a,b,c,x,y,z}
      +stack : W.Stack = W.Push{W.Scaled{i,8n},W.Push{W.Frame{0n},W.EmptyStack{}}}
      +next = C.at(14n,W.step_with(W.Add32{},stack,C.checked(i,ls),D.state(here),m,0n),m)
      %Equal.sym(Bool,Nat.is_ge(i,65n),True{},N.closed(i,bad)) :
        {Bool.pick(W.Flow,_,W.Trap{},next) == W.Trap{} : W.Flow}
      {==}

def blocked(s:T.Stage,m:Nat) ->
  {F.path(W.looped_within(T.tail(s),W.Trap{},m,3120n)) == W.Trap{} : W.Flow}:
  match s:
    case T.Seed{}: {==}
    case T.Rotate{}: {==}

def failure(+s:T.Stage,+i:Nat,+g:D.Grid,+ls:W.Locals,+m:Nat,
            bad:{Nat.is_lt(i,65n) == False{} : Bool}) ->
  {T.continuation(s,i,g,ls,m) == W.Trap{} : W.Flow}:
  +body = T.enter(s,i,g,ls,m)
  Equal.trans(W.Flow,T.continuation(s,i,g,ls,m),F.path(W.looped_within(T.tail(s),W.Trap{},m,3120n)),W.Trap{},
    L.exec(~W.round_start,10n,3120n,T.tail(s),W.leave(body),m,W.Trap{},
      F.leave(body,W.Trap{},invalid(s,i,g,ls,m,bad))),blocked(s,m))

def writing(+s:T.Stage,+k:Nat,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat) -> W.Flow:
  P.run(s,k,1n+i,n,p,xs,T.writes(s,i,g,T.args(s,i,n,p,xs,ls)),T.updated(s,i,g),m)

def allowed(+s:T.Stage,+k:Nat,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat,
            +fit:Bool,+eq:{Nat.is_lt(i,65n) == fit : Bool}) ->
  {P.move(s,k,T.continuation(s,i,g,T.args(s,i,n,p,xs,ls),m),m) ==
   Bool.pick(W.Flow,fit,writing(s,k,i,n,p,xs,ls,g,m),W.Trap{}) : W.Flow}:
  match fit:
    case False{}:
      +locals = T.args(s,i,n,p,xs,ls)
      %Equal.sym(W.Flow,T.continuation(s,i,g,locals,m),W.Trap{},failure(s,i,g,locals,m,eq)) :
        {P.move(s,k,_,m) == W.Trap{} : W.Flow}
      {==}
    case True{}:
      +locals = T.args(s,i,n,p,xs,ls)
      %Equal.sym(W.Flow,T.continuation(s,i,g,locals,m),T.jump(s,i,g,locals),T.next(s,i,n,p,xs,ls,g,m,eq)) :
        {P.move(s,k,_,m) == writing(s,k,i,n,p,xs,ls,g,m) : W.Flow}
      P.jump(s,k,i,n,p,xs,ls,g,m,eq)

def choice(+s:T.Stage,+k:Nat,+m:Nat,+locals:W.Locals,+g:D.Grid,+no:W.Flow,+target:W.Flow,exit:Bool,
           ok:{P.move(s,k,no,m) == target : W.Flow}) ->
  {P.move(s,k,Bool.pick(W.Flow,exit,T.exit(locals,g),no),m) ==
   Bool.pick(W.Flow,exit,P.finish(locals,g),target) : W.Flow}:
  match exit:
    case True{}: {==}
    case False{}: ok

def clock(k:Nat,+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid) -> W.Flow:
  match k:
    case 0n: W.Trap{}
    case 1n+t:
      +args = T.args(s,i,n,p,xs,ls)
      +next = clock(t,s,1n+i,n,p,xs,T.writes(s,i,g,args),T.updated(s,i,g))
      Bool.pick(W.Flow,Cmp.is_ge(Z.compare(i,n)),P.finish(args,g),Bool.pick(W.Flow,Nat.is_lt(i,65n),next,W.Trap{}))

def run(k:Nat,+s:T.Stage,+i:Nat,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {P.run(s,k,i,n,p,xs,ls,g,m) == clock(k,s,i,n,p,xs,ls,g) : W.Flow}:
  match k:
    case 0n: {==}
    case 1n++t:
      +args = T.args(s,i,n,p,xs,ls)
      +writes = T.writes(s,i,g,args)
      +rows = T.updated(s,i,g)
      +stop = Cmp.is_ge(Z.compare(i,n))
      +valid = Nat.is_lt(i,65n)
      +no = T.continuation(s,i,g,args,m)
      +branch = Bool.pick(W.Flow,stop,T.exit(args,g),no)
      +after = writing(s,t,i,n,p,xs,ls,g,m)
      %Equal.sym(W.Flow,P.run(s,1n+t,i,n,p,xs,ls,g,m),P.move(s,t,branch,m),
        P.advance(s,t,args,g,m,branch,T.header(s,i,n,p,xs,ls,g,m))) :
        {_ == clock(1n+t,s,i,n,p,xs,ls,g) : W.Flow}
      %run(t,s,1n+i,n,p,xs,writes,rows,m) :
        {P.move(s,t,branch,m) == Bool.pick(W.Flow,stop,P.finish(args,g),Bool.pick(W.Flow,valid,_,W.Trap{})) : W.Flow}
      choice(s,t,m,args,g,no,Bool.pick(W.Flow,valid,after,W.Trap{}),stop,allowed(s,t,i,n,p,xs,ls,g,m,valid,{==}))

def complete(+s:T.Stage,+n:Nat,+p:Nat,+xs:List<&2,Nat>,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {F.path(A.run(P.lowered(s),D.bases(T.args(s,0n,n,p,xs,ls)),g,m)) ==
   F.path(W.leave(clock(66n,s,0n,n,p,xs,ls,g))) : W.Flow}:
  +args = D.bases(T.args(s,0n,n,p,xs,ls))
  +out = clock(66n,s,0n,n,p,xs,ls,g)
  %Equal.sym(W.Code,P.lowered(s),W.Block{P.after(s,66n),W.End{}},P.split(s)) :
    {F.path(A.run(_,args,g,m)) == F.path(W.leave(out)) : W.Flow}
  P.leave(P.after(s,66n),args,g,m,out,run(66n,s,0n,n,p,xs,ls,g,m))
