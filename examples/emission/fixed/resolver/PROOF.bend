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

def L.emit(xs,wide):
  match wide:
    case False{}: {==}
    case True{}: {==}

def capture(+xs: List<&2,Nat>,+wide: Bool) ->
  {G.eval(C.tree(),C.inputs(xs,wide),S.Exact{}) == S.Good{S.Buffer{xs,L.bytes(wide)}} : S.Value}:
  match wide:
    case False{}: T.narrow(xs)
    case True{}: T.wide(xs)

def translation(+xs: List<&2,Nat>,+wide: Bool) ->
  {M.run(xs,wide) == G.eval(C.tree(),C.inputs(xs,wide),S.Exact{}) : S.Value}:
  +v: S.Value = S.Good{S.Buffer{xs,L.bytes(wide)}}
  Equal.trans(S.Value,M.run(xs,wide),v,G.eval(C.tree(),C.inputs(xs,wide),S.Exact{}),
    L.emit(xs,wide),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,wide),S.Exact{}),v,capture(xs,wide)))

def Safety.total(xs,wide):
  +xs = xs
  +wide = wide
  (S.Buffer{xs,L.bytes(wide)},L.emit(xs,wide))

def checked(+xs: List<&2,Nat>,+wide: Bool) ->
  {G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,wide),S.Exact{}) ==
   S.Good{S.Buffer{xs,L.bytes(wide)}} : S.Value}:
  match wide:
    case False{}: T.checked_narrow(xs)
    case True{}: T.checked_wide(xs)

def Safety.calls(xs,wide):
  +xs = xs
  +wide = wide
  +v: S.Value = S.Good{S.Buffer{xs,L.bytes(wide)}}
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,wide),S.Exact{}),v,
    G.eval(C.tree(),C.inputs(xs,wide),S.Exact{}),checked(xs,wide),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,wide),S.Exact{}),v,capture(xs,wide)))
