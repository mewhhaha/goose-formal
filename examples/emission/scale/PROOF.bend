import Base
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Model.bend as M
import ./Scale.bend as F
import ./SignedAddress.bend as A

def action(+xs: List<&2,Nat>,+wide: Bool,+h: Nat,+m: Nat,+v: Nat,+shift: Bool) -> S.Value:
  S.bind(M.callee0(S.buffer(xs),S.word(v),wide),
    +prefix => M.callee1(prefix,S.word(Bool.pick(Nat,shift,116n,108n)),wide))

def original(+xs: List<&2,Nat>,+wide: Bool,+x: Nat) ->
  {M.run(xs,x,wide) == F.run(~action,False{},xs,wide,0n,0n,S.bits64(x)) : S.Value}:
  {==}

def literal(+xs: List<&2,Nat>,+v: Nat,+wide: Bool) ->
  {M.callee0(S.buffer(xs),S.word(v),wide) == A.source(xs,v,wide) : S.Value}:
  {==}

def last(+xs: List<&2,Nat>,+ds: List<&2,Nat>,+wide: Bool,+shift: Bool) ->
  {S.bind(F.result(xs,ds),+p => M.callee1(p,S.word(Bool.pick(Nat,shift,116n,108n)),wide)) ==
   F.result(xs,S.append(ds,F.opcode(shift,wide))) : S.Value}:
  match wide shift:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def correct(+xs: List<&2,Nat>,+wide: Bool,+h: Nat,+m: Nat,+v: Nat,+shift: Bool) ->
  {action(xs,wide,h,m,v,shift) == F.result(xs,F.pair(v,shift,wide)) : S.Value}:
  +a = M.callee0(S.buffer(xs),S.word(v),wide)
  +ds = A.bytes(v,wide)
  %Equal.sym(S.Value,a,F.result(xs,ds),
    Equal.trans(S.Value,a,A.source(xs,v,wide),F.result(xs,ds),literal(xs,v,wide),A.emitted(xs,v,wide))) :
    {S.bind(_,+p => M.callee1(p,S.word(Bool.pick(Nat,shift,116n,108n)),wide)) ==
     F.result(xs,F.pair(v,shift,wide)) : S.Value}
  last(xs,ds,wide,shift)

def verified(+xs: List<&2,Nat>,+x: Nat,+wide: Bool) ->
  {M.run(xs,x,wide) == F.result(xs,F.bytes(S.bits64(x),wide)) : S.Value}:
  +v = S.bits64(x)
  Equal.trans(S.Value,M.run(xs,x,wide),F.run(~action,False{},xs,wide,0n,0n,v),
    F.result(xs,F.bytes(v,wide)),original(xs,wide,x),F.emitted(~action,~correct,False{},xs,wide,0n,0n,v))

def L.emit(xs,x,wide):
  verified(xs,x,wide)

def Safety.total(xs,x,wide):
  +xs = xs
  +x = x
  +wide = wide
  (S.Buffer{xs,F.bytes(S.bits64(x),wide)},L.emit(xs,x,wide))
