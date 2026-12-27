import Base
import ./Verify.bend as Verify
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Shortfall.bend as D
import ./Target.bend as T
import ./BACKEND.bend as B
import ./LAWS.bend as L

# A shortage of any positive number of elements prevents success.
# This is a property of the execution budget, not the host abort ABI.
def short(+room: Nat, +extra: Nat, +xs: List<&2,List<&2,Nat>>, +n: Nat, +t: Nat, +h: Nat, +r: Nat, +m: Nat,
          +same: {1n+Nat.add(room,extra) == S.shortfall(n,S.through(t)) : Nat}) ->
  {W.record_steps(room,B.plan(r,m),T.growth_stride(),T.growth_images(),xs,n,t,h,m) == S.Fault{} : S.Value}:
  match room:
    case 0n:
      %B.visit(1n+extra,n,t,h,r,m,same) : {W.record_end(_,xs) == S.Fault{} : S.Value}
      {==}
    case 1n+j:
      +k : Nat = 1n+1n+Nat.add(j,extra)
      +later = W.record_steps(j,B.plan(r,m),T.growth_stride(),T.growth_images(),xs,1n+n,t,h,m)
      %B.visit(k,n,t,h,r,m,same) : {W.record_next(_,xs,later) == S.Fault{} : S.Value}
      %Equal.sym(S.Value,later,S.Fault{},short(j,extra,xs,1n+n,t,h,r,m,D.next(k,n,S.through(t),same))) :
        {W.record_next(W.Appended{L.row()},xs,_) == S.Fault{} : S.Value}
      {==}
