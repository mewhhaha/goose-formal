import Base
import ./Semantics.bend as S
import ./Shortfall.bend as D
import ./Target.bend as T
import ./Wasm.bend as W
import ./LAWS.bend as L

def plan(r: Nat, m: Nat) -> W.RecordPlan:
  W.record_field(W.record_plan(W.record_loop(T.code()),m),r,T.growth_offset())

def one(+n: Nat, +t: Nat, h: Nat, +r: Nat, +m: Nat) ->
  {W.record_turn(plan(r,m),T.growth_stride(),T.growth_images(),n,t,h,m) ==
   Bool.pick(W.RecordStep,Bool.not(Nat.is_lt(n,S.through(t))),W.StopRecord{},W.Appended{L.row()}) : W.RecordStep}:
  {==}

def visit(+k: Nat, +n: Nat, +t: Nat, +h: Nat, +r: Nat, +m: Nat,
          same: {k == S.shortfall(n,S.through(t)) : Nat}) ->
  {Bool.pick(W.RecordStep,D.zero(k),W.StopRecord{},W.Appended{L.row()}) ==
   W.record_turn(plan(r,m),T.growth_stride(),T.growth_images(),n,t,h,m) : W.RecordStep}:
  +out = W.record_turn(plan(r,m),T.growth_stride(),T.growth_images(),n,t,h,m)
  %Equal.sym(Nat,k,S.shortfall(n,S.through(t)),same) :
    {Bool.pick(W.RecordStep,D.zero(_),W.StopRecord{},W.Appended{L.row()}) == out : W.RecordStep}
  %one(n,t,h,r,m) :
    {Bool.pick(W.RecordStep,D.zero(S.shortfall(n,S.through(t))),W.StopRecord{},W.Appended{L.row()}) == _ : W.RecordStep}
  %D.test(n,S.through(t)) :
    {Bool.pick(W.RecordStep,D.zero(S.shortfall(n,S.through(t))),W.StopRecord{},W.Appended{L.row()}) ==
     Bool.pick(W.RecordStep,_,W.StopRecord{},W.Appended{L.row()}) : W.RecordStep}
  {==}

def all(+k: Nat, +xs: List<&2,List<&2,Nat>>, +n: Nat, +t: Nat, +h: Nat, +r: Nat, +m: Nat,
        +same: {k == S.shortfall(n,S.through(t)) : Nat}) ->
  {W.record_steps(k,plan(r,m),T.growth_stride(),T.growth_images(),xs,n,t,h,m) == S.Good{S.Pair{S.Table{xs},S.Table{S.repeated_rows(k,L.row())}}} : S.Value}:
  match k:
    case 0n:
      %visit(0n,n,t,h,r,m,same) : {W.record_end(_,xs) == S.Good{S.Pair{S.Table{xs},S.Table{Nil{}}}} : S.Value}
      {==}
    case 1n+j:
      +later = W.record_steps(j,plan(r,m),T.growth_stride(),T.growth_images(),xs,1n+n,t,h,m)
      +out : S.Value = S.Good{S.Pair{S.Table{xs},S.Table{L.row() <> S.repeated_rows(j,L.row())}}}
      %visit(1n+j,n,t,h,r,m,same) : {W.record_next(_,xs,later) == out : S.Value}
      %Equal.sym(S.Value,later,S.Good{S.Pair{S.Table{xs},S.Table{S.repeated_rows(j,L.row())}}},
                 all(j,xs,1n+n,t,h,r,m,D.next(1n+j,n,S.through(t),same))) :
        {W.record_next(W.Appended{L.row()},xs,_) == out : S.Value}
      {==}

def T.execution(xs,t,h,r,m):
  +xs = xs
  +n = S.rows(xs)
  +value = S.bits64(t)
  all(S.shortfall(n,S.through(value)),xs,n,value,h,r,m,{==})
