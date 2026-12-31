import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Modular.bend as M
import ./DiagnosticGrid.bend as D
import ./DiagnosticGuards.bend as G
import ./TripCaller.bend as C
import ./TripStart.bend as B
import ./TripLocals.bend as V
import ./TripOuterMachine.bend as A
import ./TripOuter.bend as O
import ./TripSeedEntry.bend as H

# The outer clock is fixed by the first slice length. The inner clock
# is renewed with the second length every time the body is reached.
def entered(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+d:Nat,+prior:W.Locals,
            +i:Nat,+ls:W.Locals,+g:D.Grid,+m:Nat) ->
  {C.returns(B.run(p,xs,q,ys,B.begun(xs,B.after(p,xs,q,ys,limit,prior,i,ls)),g,m),m) ==
   B.model(xs,ys,limit,d,g,m) : S.Value}:
  +base = V.fresh(p,xs,q,ys,limit,prior,i,ls)
  +dest = V.caller(p,xs,q,ys,limit,1n,base)
  +k : Nat = 1n+S.count(xs)
  %Equal.sym(W.Locals,W.new_round(32n,base),dest,V.enter(p,xs,q,ys,limit,prior,i,ls)) :
    {A.run(k,1n+S.count(ys),_,g,m) == B.model(xs,ys,limit,d,g,m) : S.Value}
  O.repeat(k,m,p,xs,q,ys,limit,S.word(d))(1n,base,g)

def active(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat) ->
  C.Active(C.phase(xs,ys),p,xs,q,ys,limit,m):
  +ls => +d => ok =>
    H.complete(p,xs,q,ys,limit,ls,d,65n,m,ok,
      (+i => +base => +g =>
        B.close(p,xs,q,ys,limit,d,ls,i,base,g,m,entered(p,xs,q,ys,limit,d,ls,i,base,g,m))))

def complete(+p:Nat,+xs:List<&2,Nat>,+q:Nat,+ys:List<&2,Nat>,+limit:Nat,+m:Nat) ->
  {W.looped(T.code(),G.args(p,xs,q,ys,S.bits64(limit)),m,32n,C.trips(xs,ys),W.NoCallee{}) ==
   M.run(m,xs,ys,limit) : S.Value}:
  C.reduce(p,xs,q,ys,limit,m,active(p,xs,q,ys,S.bits64(limit),m),active(p,xs,q,ys,S.bits64(limit),m))
