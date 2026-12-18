import Base
import ./LAWS.bend as Laws
import ./PROOF.bend as U
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def guarded(+live: Bool,+test: S.Value,+v: S.Value,+x: S.Value,
            ok: {S.choose(S.bit(live),test,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {S.seq(v,S.choose(test,x,S.Fault{})) == S.seq(v,x) : S.Value}:
  match live:
    case True{}:
      %Equal.sym(S.Value,test,S.bit(True{}),ok) :
        {S.seq(v,S.choose(_,x,S.Fault{})) == S.seq(v,x) : S.Value}
      {==}
    case False{}:
      Empty.absurd({S.seq(v,S.choose(test,x,S.Fault{})) == S.seq(v,x) : S.Value},T.yes(S.bit(False{}),ok))

def Safety.calls(fs,epoch,xs,frame,leaf,ok):
  +fs = fs
  +frame = frame
  +xs = xs
  +epoch = epoch
  +i = S.bits64(leaf)
  +live = Nat.is_lt(frame,S.rows(fs))
  +inside = Nat.is_lt(i,S.rows(xs))
  +v = S.within(live,S.word(Laws.activation(fs,frame)))
  guarded(live,U.condition(inside,v,epoch),v,U.result(inside,S.cell(S.row_at(xs,i),0n),v,epoch),ok)
