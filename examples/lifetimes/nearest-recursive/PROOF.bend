import Base
import ./LoopAgreement.bend as Agreement
import ./Capture.bend as C
import ./Goose.bend as G
import ./Nearest.bend as N
import ./LAWS.bend as L
import ./Model.bend as M
import ./Semantics.bend as S
import ./Safety.bend as Safety

# Rejoin the walks. The search and fill both start with the row count
# of the original table and have one last test beyond those rows.
def joined(+xs: N.Rows(), +e: Nat, +frame: Nat, value: S.Value) -> S.Value:
  S.chain(value,+v => S.bind(S.first(v),+stop => S.bind(S.second(v),+a =>
    M.loop0_1(1n+S.rows(xs),N.record(xs,e),S.word(frame),N.record(xs,e),stop,a,v,S.word(frame)))))

def Answer(+xs: N.Rows(), +e: Nat, +v: S.Value) -> Type:
  (&a:Nat -> (&ys:N.Rows() -> ({v == S.Good{L.result(ys,e,a)} : S.Value} & L.Preserved(xs,ys))))

def finished(+xs: N.Rows(), +e: Nat, +a: Nat, +v: S.Value, complete: N.Complete(v,e,a,xs)) ->
  Answer(xs,e,v):
  (ys,done) = complete
  (last,proved) = done
  (a,(ys,proved))

def continue_from(+xs: N.Rows(), +e: Nat, +frame: Nat, +v: S.Value, found: N.Found(1n+S.rows(xs),xs,frame,v)) ->
  Answer(xs,e,joined(xs,e,frame,v)):
  (+stop,rest) = found
  (+a,evidence) = rest
  (same,way) = evidence
  %Equal.sym(S.Value,v,N.pair(stop,a),same) : Answer(xs,e,joined(xs,e,frame,_))
  finished(xs,e,a,N.fill(1n+S.rows(xs),xs,e,frame,xs,stop,a,frame),
           N.populate(1n+S.rows(xs),xs,e,frame,xs,stop,a,frame,way))

def L.preserves(xs,epoch,frame,ok):
  +xs = xs
  +epoch = epoch
  +frame = frame
  +i = S.bits64(frame)
  +fuel : Nat = 1n+S.rows(xs)
  continue_from(xs,epoch,i,N.search(fuel,xs,epoch,i,i),
    N.discover(fuel,xs,epoch,i,i,C.inputs(xs,epoch,frame),ok))

def result(+xs: N.Rows(), +e: Nat, +v: S.Value, answer: Answer(xs,e,v)) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (a,finished) = answer
  (ys,evidence) = finished
  (same,stable) = evidence
  (L.result(ys,e,a),same)

def Safety.total(xs,epoch,frame,ok):
  +xs = xs
  +epoch = epoch
  +frame = frame
  result(xs,epoch,M.run(xs,epoch,frame),L.preserves(xs,epoch,frame,ok))

def Safety.satisfiable():
  ([[0n],[0n,0n]],(1n,(1n,{==})))

def translation(+xs: N.Rows(), +e: Nat, +frame: Nat) ->
  {M.run(xs,e,frame) == G.eval(C.tree(),C.inputs(xs,e,frame),S.Exact{}) : S.Value}:
  Agreement.translation(xs,e,frame)
