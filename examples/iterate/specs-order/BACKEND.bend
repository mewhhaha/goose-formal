import Base
import ./Semantics.bend as S
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as T
import ./LAWS.bend as L
import ./Sequence.bend as Q
import ./SpanInput.bend as F
import ./SpanRun.bend as Run

def enter(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, +m: Nat) ->
  {W.span(T.code(),T.inputs(a,b,p,q),m,0n) == F.same(a,b,S.Modulo{m}) : S.Value}:
  +eq = Nat.is_eq(S.rows(a),S.rows(b))
  +task : F.Task = F.Specs{a,b}
  %Equal.sym(S.Value,F.same(a,b,S.Modulo{m}),S.choose(S.bit(eq),Run.result(task,m),S.bit(False{})),
    Q.reverse(eq,Run.result(task,m),S.bit(False{}))) :
    {W.span(T.code(),T.inputs(a,b,p,q),m,0n) == _ : S.Value}
  %Run.entry(L.Slices{a,b},0n,p,q,0n,m) :
    {W.span(T.code(),T.inputs(a,b,p,q),m,0n) == S.choose(S.bit(eq),_,S.bit(False{})) : S.Value}
  {==}

def execute(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +p: Nat, +q: Nat, +m: Nat) ->
  {W.span(T.code(),T.inputs(a,b,p,q),m,0n) == G.eval(C.tree(),C.inputs(a,b),S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(a,b),S.Modulo{m}),F.same(a,b,S.Modulo{m}),
    User.raw(a,b,S.Modulo{m})) : {W.span(T.code(),T.inputs(a,b,p,q),m,0n) == _ : S.Value}
  enter(a,b,p,q,m)

def T.execution(a,b,p,q,m):
  execute(a,b,p,q,m)
