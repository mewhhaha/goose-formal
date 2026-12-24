import Base
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Event.bend as E
import ./Token.bend as T
import ./Model.bend as Model
import ./LAWS.bend as L
import ./Allocation.bend as A
import ./EventAllocation.bend as M

# The record call sees the index returned by cg_local. The argument
# lets execute before either the precondition or the recording flag.
def record(+events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>, +tag: Nat, +i: S.Value) -> S.Value:
  +fits = S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),i)),i)
  args = S.binary(S.And{},S.Exact{},fits,S.bit(Nat.is_lt(tag,256n)))
  pre = S.choose(S.bit(E.fits(S.count(code))),args,S.bit(False{}))
  row = E.build(events,S.cast32(S.Exact{},S.word(S.count(code))),S.cast32(S.Exact{},i),E.cast8(tag))
  S.seq(i,S.choose(pre,S.choose(S.bit(enabled),row,S.table(events)),S.Fault{}))

def guarded(+safe: Bool, +events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>,
            +locals: List<&2,List<&2,Nat>>, +ty: Nat, +tag: Nat, +index: Nat) -> S.Value:
  +idx = S.checked(safe,index)
  rows = S.table(S.extend_cells(locals,[S.Scalar{S.bits64(ty)}]))
  first = S.choose(S.bit(safe),S.seq(idx,S.apply(~S.pair,idx,rows)),S.Fault{})
  S.bind(first,+local => S.bind(S.first(local),+i =>
    S.apply(~S.pair,local,S.apply(~S.pair,record(events,enabled,code,tag,i),Model.callee2(S.buffer(code),S.word(tag),i)))))

def inserted(+a: Bool, +b: Bool, +c: Bool, +local: S.Value, +log: S.Value, +out: S.Value,
             ok: T.Active(E.both(a,b)), byte: T.Active(S.bit(c))) ->
  {S.apply(~S.pair,local,S.apply(~S.pair,S.choose(S.choose(S.bit(a),E.both(b,c),S.bit(False{})),log,S.Fault{}),out)) ==
   S.apply(~S.pair,local,S.apply(~S.pair,log,out)) : S.Value}:
  match a b c:
    case True{} True{} True{}: {==}
    case True{} True{} False{}: match byte:
    case True{} False{} _: match ok:
    case False{} _ _: match ok:

def checked(+safe: Bool, +events: List<&2,List<&2,Nat>>, +enabled: Bool, +code: List<&2,Nat>,
            +locals: List<&2,List<&2,Nat>>, +ty: Nat, +tag: Nat, +index: Nat,
            ok: T.Active(A.valid(safe,S.count(code),index)), byte: T.Active(S.bit(Nat.is_lt(tag,256n)))) ->
  {guarded(safe,events,enabled,code,locals,ty,tag,index) ==
   M.source(events,enabled,code,locals,ty,tag,S.checked(safe,index)) : S.Value}:
  match safe:
    case False{}: match ok:
    case True{}:
      +body = S.put(0n,S.table(events),S.put(1n,S.bit(enabled),S.put(2n,S.buffer(code),S.blank())))
      inserted(E.fits(S.count(code)),E.fits(index),Nat.is_lt(tag,256n),S.Good{A.added(locals,ty,index)},
        Model.callee1(body,S.word(tag),S.word(index)),Model.callee2(S.buffer(code),S.word(tag),S.word(index)),ok,byte)

def Safety.calls(events,enabled,code,locals,params,ty,ok):
  +events = events
  +enabled = enabled
  +code = code
  +locals = locals
  +params = params
  +ty = ty
  +safe = S.safe(S.Plus{},63n,params,S.rows(locals))
  +i = A.slot(params,locals)
  checked(safe,events,enabled,code,locals,ty,L.opcode(),i,T.yes(A.valid(safe,S.count(code),i),ok),Unit{})
