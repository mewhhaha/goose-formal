import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./LAWS.bend as L
import ./FixedWriter.bend as F
import ./WriterTrace.bend as T
import ./Safety.bend as Safety
import ./Contracts.bend as K
import ./Requires.bend as R
import ./CompactGroups.bend as Compact

def L.emit(xs):
  {==}

def capture(+xs: List<&2,Nat>) ->
  {G.eval(C.tree(),C.inputs(xs),S.Exact{}) == S.Good{S.Buffer{xs,F.flatten(L.narrow())}} : S.Value}:
  T.narrow(xs)

def translation(+xs: List<&2,Nat>) ->
  {M.run(xs) == G.eval(C.tree(),C.inputs(xs),S.Exact{}) : S.Value}:
  +v: S.Value = S.Good{S.Buffer{xs,F.flatten(L.narrow())}}
  Equal.trans(S.Value,M.run(xs),v,G.eval(C.tree(),C.inputs(xs),S.Exact{}),
    L.emit(xs),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),S.Exact{}),v,capture(xs)))

def Safety.total(xs):
  +xs = xs
  (S.Buffer{xs,F.flatten(L.narrow())},L.emit(xs))

def checked(+xs: List<&2,Nat>) ->
  {G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs),S.Exact{}) ==
   S.Good{S.Buffer{xs,F.flatten(L.narrow())}} : S.Value}:
  T.checked_narrow(xs)

def Safety.calls(xs):
  +xs = xs
  +v: S.Value = S.Good{S.Buffer{xs,F.flatten(L.narrow())}}
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs),S.Exact{}),v,
    G.eval(C.tree(),C.inputs(xs),S.Exact{}),checked(xs),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs),S.Exact{}),v,capture(xs)))
