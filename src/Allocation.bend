import Base
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./Semantics.bend as S

def slot(params: Nat, locals: List<&2,List<&2,Nat>>) -> Nat:
  S.sum(64n,params,S.rows(locals))

def added(locals: List<&2,List<&2,Nat>>, ty: Nat, index: Nat) -> S.Atom:
  S.Pair{S.Word{index},S.Table{S.extend_cells(locals,[S.Scalar{S.bits64(ty)}])}}

def effect(+events: List<&2,List<&2,Nat>>, enabled: Bool, +code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>,
           ty: Nat, tag: Nat, +index: Nat) -> S.Atom:
  S.Pair{added(locals,ty,index),I.effect(events,True{},enabled,code,tag,index)}

def valid(+safe: Bool, n: Nat, index: Nat) -> S.Value:
  +i = S.checked(safe,index)
  exact = S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),i)),i)
  S.choose(S.bit(safe),S.choose(S.bit(E.fits(n)),exact,S.bit(False{})),S.bit(False{}))
