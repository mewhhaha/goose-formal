import Base
import ./BitMachine.bend as M
import ./BitOuter.bend as O
import ./BitRounds.bend as R
import ./BitSource.bend as P
import ./Capture.bend as C
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

def execute(+n: Nat,+a: Nat,+b: Nat,+m: Nat,+limit: {n == 65n : Nat}) ->
  {W.looped(T.code(),T.inputs(a,b),m,11n,W.Trip{n,W.Trip{n,W.NoTrips{},W.NoTrips{}},W.NoTrips{}},W.NoCallee{}) ==
   G.eval(C.tree(),C.inputs(a,b),S.Modulo{m}) : S.Value}:
  +x = S.bits64(a)
  +y = S.bits64(b)
  +u : W.Slot = W.Unknown{}
  +lhs = W.looped(T.code(),T.inputs(a,b),m,11n,W.Trip{n,W.Trip{n,W.NoTrips{},W.NoTrips{}},W.NoTrips{}},W.NoCallee{})
  +entry = O.run(n,n,x,y,W.Long{x},y,0n,u,u,u,u,m)
  +v = R.run(n,x,y,0n)
  +rhs = G.eval(C.tree(),C.inputs(a,b),S.Modulo{m})
  Equal.trans(S.Value,lhs,entry,rhs,M.entered(n,n,a,b,m),
    Equal.trans(S.Value,entry,v,rhs,O.first(n,n,a,b,m,limit),
      Equal.sym(S.Value,rhs,v,
        %Equal.sym(Nat,n,65n,limit) : {rhs == R.run(_,x,y,0n) : S.Value}
        P.start(a,b,S.Modulo{m}))))

def T.execution(a,b,m):
  execute(Nat.add(64n,1n),a,b,m,{==})
