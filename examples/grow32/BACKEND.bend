import Base
import ./Semantics.bend as S
import ./Shortfall.bend as D
import ./Target.bend as T
import ./Wasm.bend as W

def loop_body(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Block{W.Loop{body,W.End{}},W.Step{W.Br{0n},W.End{}}},W.End{}}: body
    case _: W.End{}

def one(+n: Nat, +t: Nat, h: Nat, m: Nat) ->
  {W.growth_turn(T.growth_stride(),loop_body(T.code()),n,t,h,m) ==
   Bool.pick(W.GrowthStep,Bool.not(Nat.is_lt(n,S.requested(t))),W.StopGrowth{},W.Grew{0n}) : W.GrowthStep}:
  {==}

def visit(+k: Nat, +n: Nat, +t: Nat, +h: Nat, +m: Nat,
          same: {k == S.shortfall(n,S.requested(t)) : Nat}) ->
  {Bool.pick(W.GrowthStep,D.zero(k),W.StopGrowth{},W.Grew{0n}) ==
   W.growth_turn(T.growth_stride(),loop_body(T.code()),n,t,h,m) : W.GrowthStep}:
  +out = W.growth_turn(T.growth_stride(),loop_body(T.code()),n,t,h,m)
  %Equal.sym(Nat,k,S.shortfall(n,S.requested(t)),same) :
    {Bool.pick(W.GrowthStep,D.zero(_),W.StopGrowth{},W.Grew{0n}) == out : W.GrowthStep}
  %one(n,t,h,m) :
    {Bool.pick(W.GrowthStep,D.zero(S.shortfall(n,S.requested(t))),W.StopGrowth{},W.Grew{0n}) == _ : W.GrowthStep}
  %D.test(n,S.requested(t)) :
    {Bool.pick(W.GrowthStep,D.zero(S.shortfall(n,S.requested(t))),W.StopGrowth{},W.Grew{0n}) ==
     Bool.pick(W.GrowthStep,_,W.StopGrowth{},W.Grew{0n}) : W.GrowthStep}
  {==}

def all(+k: Nat, +xs: List<&2,Nat>, +n: Nat, +t: Nat, +h: Nat, +m: Nat,
        +same: {k == S.shortfall(n,S.requested(t)) : Nat}) ->
  {W.growth_steps(T.growth_stride(),k,loop_body(T.code()),xs,n,t,h,m) == S.Good{S.Buffer{xs,S.zero_rows(k)}} : S.Value}:
  match k:
    case 0n:
      %visit(0n,n,t,h,m,same) : {W.growth_end(_,xs) == S.buffer(xs) : S.Value}
      {==}
    case 1n+j:
      +later = W.growth_steps(T.growth_stride(),j,loop_body(T.code()),xs,1n+n,t,h,m)
      +out : S.Value = S.Good{S.Buffer{xs,0n <> S.zero_rows(j)}}
      %visit(1n+j,n,t,h,m,same) : {W.growth_next(_,xs,later) == out : S.Value}
      %Equal.sym(S.Value,later,S.Good{S.Buffer{xs,S.zero_rows(j)}},
                 all(j,xs,1n+n,t,h,m,D.next(1n+j,n,S.requested(t),same))) :
        {W.growth_next(W.Grew{0n},xs,_) == out : S.Value}
      {==}

def T.execution(xs,t,h,m):
  +xs = xs
  +n = S.count(xs)
  +value = S.bits64(t)
  all(S.shortfall(n,S.requested(value)),xs,n,value,h,m,{==})
