import Base
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Token.bend as T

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

# Keep the saved index inside its actual call arguments until the
# checked addition has been shown to succeed.
def source(events: List<&2,List<&2,Nat>>, enabled: Bool, +code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>,
           ty: Nat, +tag: Nat, +idx: S.Value) -> S.Value:
  +body = S.put(0n,S.table(events),S.put(1n,S.bit(enabled),S.put(2n,S.buffer(code),S.blank())))
  rows = S.table(S.extend_cells(locals,[S.Scalar{S.bits64(ty)}]))
  first = S.seq(idx,S.apply(~S.pair,idx,rows))
  S.bind(first,+local => S.bind(S.first(local),+i =>
    S.apply(~S.pair,local,S.apply(~S.pair,Model.callee1(body,S.word(tag),i),Model.callee2(S.buffer(code),S.word(tag),i)))))

def prove(+safe: Bool, +events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>,
          +ty: Nat, +tag: Nat, +index: Nat, ok: T.Active(valid(safe,S.count(code),index)),
          byte: {S.bit(Nat.is_lt(tag,256n)) == S.bit(True{}) : S.Value}) ->
  {source(events,enabled,code,locals,ty,tag,S.checked(safe,index)) ==
   S.Good{effect(events,enabled,code,locals,ty,tag,index)} : S.Value}:
  match safe:
    case False{}: match ok:
    case True{}:
      fits = E.split(E.fits(S.count(code)),E.fits(index),ok)
      +start = I.source(events,True{},enabled,code,tag,index)
      +end : S.Value = S.Good{I.effect(events,True{},enabled,code,tag,index)}
      +local : S.Value = S.Good{added(locals,ty,index)}
      %Equal.sym(S.Value,start,end,I.verified(events,True{},enabled,code,tag,index,fits,byte)) :
        {S.apply(~S.pair,local,_) == S.apply(~S.pair,local,end) : S.Value}
      {==}
