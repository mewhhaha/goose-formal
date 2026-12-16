import Base
import ./Verify.bend as Verify
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Shortfall.bend as D
import ./Target.bend as T
import ./BACKEND.bend as B

# A shortage of any positive number of elements prevents success.
# This is a property of the execution budget, not the host abort ABI.
def short(+room: Nat, +extra: Nat, +xs: List<&2,Nat>, +n: Nat, +t: Nat, +h: Nat, +m: Nat,
          +same: {1n+Nat.add(room,extra) == S.shortfall(n,S.requested(t)) : Nat}) ->
  {W.growth_steps(T.growth_stride(),room,B.loop_body(T.code()),xs,n,t,h,m) == S.Fault{} : S.Value}:
  match room:
    case 0n:
      %B.visit(1n+extra,n,t,h,m,same) : {W.growth_end(_,xs) == S.Fault{} : S.Value}
      {==}
    case 1n+j:
      +k : Nat = 1n+1n+Nat.add(j,extra)
      +later = W.growth_steps(T.growth_stride(),j,B.loop_body(T.code()),xs,1n+n,t,h,m)
      %B.visit(k,n,t,h,m,same) : {W.growth_next(_,xs,later) == S.Fault{} : S.Value}
      %Equal.sym(S.Value,later,S.Fault{},short(j,extra,xs,1n+n,t,h,m,D.next(k,n,S.requested(t),same))) :
        {W.growth_next(W.Grew{0n},xs,_) == S.Fault{} : S.Value}
      {==}
