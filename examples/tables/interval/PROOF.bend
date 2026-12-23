import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Cursor32.bend as D
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./LAWS.bend as Laws
import ./IntervalSpec.bend as L
import ./IntervalTotal.bend as T
import ./IntervalGuard.bend as E
import ./IntervalAnswer.bend as N

def Laws.find(sets,xs,i,x):
  N.exact(sets,xs,i,x)

def translation(+sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {M.run(sets,xs,i,x) == G.eval(C.tree(),C.inputs(sets,xs,i,x),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,M.run(sets,xs,i,x),L.value(L.result(S.Exact{},sets,xs,i,x)),G.eval(C.tree(),C.inputs(sets,xs,i,x),S.Exact{}),
    N.exact(sets,xs,i,x),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(sets,xs,i,x),S.Exact{}),L.value(L.result(S.Exact{},sets,xs,i,x)),N.source(sets,xs,i,x,S.Exact{})))

def admitted(+sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat) ->
  {G.eval(Requires.entry(),C.inputs(sets,xs,i,x),S.Exact{}) == S.bit(T.entry(sets,xs,S.bits64(i))) : S.Value}:
  E.joined(Nat.is_lt(S.bits64(i),S.rows(sets)),S.cell(S.row_at(sets,S.bits64(i)),0n),S.cell(S.row_at(sets,S.bits64(i)),1n),S.rows(xs))

def Safety.total(sets,xs,i,x,allowed):
  +sets = sets
  +xs = xs
  +i = i
  +x = x
  %Equal.sym(S.Value,M.run(sets,xs,i,x),L.value(L.result(S.Exact{},sets,xs,i,x)),N.exact(sets,xs,i,x)) : (&v:S.Atom -> {_ == S.Good{v} : S.Value})
  T.total(S.Exact{},sets,xs,i,x,T.truth(T.entry(sets,xs,S.bits64(i)),
    (%admitted(sets,xs,i,x) : {_ == S.bit(True{}) : S.Value} allowed)))

def Safety.satisfiable():
  ([Nil{}],([],(0n,(0n,{==}))))
