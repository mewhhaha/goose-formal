import Base
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Goose.bend as G
import ./MarkRow.bend as K
import ./Requires.bend as E
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

def guarded(+here: Bool, +u: S.Value, +b: Bool, ok: T.Active(S.bit(here))) ->
  {S.chain(S.choose(S.bit(here),u,S.Fault{}),+v => S.apply(~S.pair,S.bit(b),v)) == S.chain(u,+v => S.apply(~S.pair,S.bit(b),v)) : S.Value}:
  match here:
    case True{}: {==}
    case False{}: match ok:

def calls(+ys: List<&2,List<&2,Nat>>, +i: Nat, b: Bool, ok: T.Active(S.bit(Nat.is_lt(i,S.rows(ys))))) ->
  {G.eval(Q.enforce(C.tree(),E.rules()),C.inputs(ys,i,b),S.Exact{}) == G.eval(C.tree(),C.inputs(ys,i,b),S.Exact{}) : S.Value}:
  match b:
    case True{}: guarded(Nat.is_lt(i,S.rows(ys)),K.store(ys,i,2n),True{},ok)
    case False{}: guarded(Nat.is_lt(i,S.rows(ys)),K.store(ys,i,1n),False{},ok)

def Safety.calls(ys,i,b,ok):
  +ys = ys
  +i = i
  calls(ys,i,b,T.yes(S.bit(Nat.is_lt(i,S.rows(ys))),ok))
