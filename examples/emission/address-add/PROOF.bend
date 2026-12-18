import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./SignedAddress.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Immediate.bend as I

def same(+xs: List<&2,Nat>,+v: Nat,+wide: Bool) ->
  {M.callee0(S.buffer(xs),S.word(v),wide) == A.source(xs,v,wide) : S.Value}:
  {==}

def literal(+xs: List<&2,Nat>,+v: Nat,+wide: Bool) ->
  {M.callee0(S.buffer(xs),S.word(v),wide) == S.Good{S.Buffer{xs,A.bytes(v,wide)}} : S.Value}:
  Equal.trans(S.Value,M.callee0(S.buffer(xs),S.word(v),wide),A.source(xs,v,wide),
    S.Good{S.Buffer{xs,A.bytes(v,wide)}},same(xs,v,wide),A.emitted(xs,v,wide))

def next(value: S.Value,+wide: Bool) -> S.Value:
  S.chain(value,+v => I.done(M.callee1(v,S.word(106n),wide)))

def last(+xs: List<&2,Nat>,+ds: List<&2,Nat>,+wide: Bool) ->
  {next(S.Good{S.Buffer{xs,ds}},wide) ==
   S.Good{S.Buffer{xs,S.append(ds,A.opcode(wide))}} : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def written(+xs: List<&2,Nat>,+v: Nat,+wide: Bool) ->
  {next(M.callee0(S.buffer(xs),S.word(v),wide),wide) ==
   S.Good{S.Buffer{xs,S.append(A.bytes(v,wide),A.opcode(wide))}} : S.Value}:
  +ds = A.bytes(v,wide)
  %Equal.sym(S.Value,M.callee0(S.buffer(xs),S.word(v),wide),S.Good{S.Buffer{xs,ds}},
     literal(xs,v,wide)) :
    {next(_,wide) == S.Good{S.Buffer{xs,S.append(ds,A.opcode(wide))}} : S.Value}
  last(xs,ds,wide)

def L.emit(xs,x,wide):
  +x = x
  +xs = xs
  +wide = wide
  +v = S.bits64(x)
  +op = A.opcode(wide)
  +ds = S.append(A.bytes(v,wide),op)
  +call = M.callee0(S.buffer(xs),S.word(v),wide)
  %Equal.sym(S.Value,next(call,wide),S.Good{S.Buffer{xs,ds}},written(xs,v,wide)) :
    {S.choose(S.bit(Nat.is_ne(v,0n)),_,S.buffer(xs)) ==
     S.Good{S.Buffer{xs,A.addition(v,wide)}} : S.Value}
  A.optional(xs,Nat.is_ne(v,0n),ds)

def Safety.total(xs,x,wide):
  +xs = xs
  +x = x
  +wide = wide
  (S.Buffer{xs,A.addition(S.bits64(x),wide)},L.emit(xs,x,wide))
