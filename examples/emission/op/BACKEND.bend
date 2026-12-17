import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def written(xs: List<&2,Nat>, x: Nat) -> S.Value:
  S.Good{S.Buffer{xs,[B.low(8n,x)]}}

def branch(lo: Cmp, hi: Cmp, value: S.Value, +other: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(lo)),other,S.choose(S.bit(Cmp.is_gt(hi)),other,value))

def stage(+xs: List<&2,Nat>, +x: Nat) -> S.Value:
  branch(Z.compare(x,103n),Z.compare(x,120n),written(xs,S.sum(64n,x,18n)),written(xs,x))

def paths(+xs: List<&2,Nat>, +x: Nat, wide: Bool) -> S.Value:
  S.choose(S.bit(Bool.not(wide)),written(xs,x),
    branch(Z.compare(x,69n),Z.compare(x,79n),written(xs,S.sum(64n,x,11n)),stage(xs,x)))

def program(+xs: List<&2,Nat>, +i: Nat, +wide: Bool, +ptr: Nat, +m: Nat) ->
  {W.run(Target.code(),Target.inputs(xs,i,wide,ptr),m) == paths(xs,S.bits64(i),wide) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

# Wasm branches away on a strict comparison at either endpoint.
def pair(+xs: List<&2,Nat>, +lo: Cmp, +hi: Cmp, +n: Nat, +other: S.Value, +fallback: Nat,
         ok: {other == written(xs,fallback) : S.Value}) ->
  {branch(lo,hi,written(xs,n),other) ==
   written(xs,Bool.pick(Nat,Bool.and(Cmp.is_ge(lo),Cmp.is_le(hi)),n,fallback)) : S.Value}:
  match lo hi:
    case LT{} _: ok
    case EQ{} LT{}: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: ok
    case GT{} LT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: ok

def machine(+xs: List<&2,Nat>, +x: Nat, +wide: Bool) ->
  {paths(xs,x,wide) == written(xs,L.opcode(x,wide)) : S.Value}:
  match wide:
    case False{}: {==}
    case True{}:
      +z = Bool.pick(Nat,L.between(x,103n,120n),S.sum(64n,x,18n),x)
      pair(xs,Z.compare(x,69n),Z.compare(x,79n),S.sum(64n,x,11n),stage(xs,x),z,
        pair(xs,Z.compare(x,103n),Z.compare(x,120n),S.sum(64n,x,18n),written(xs,x),x,{==}))

def Target.execution(xs,i,wide,ptr,m):
  +xs = xs
  +i = i
  +wide = wide
  +ptr = ptr
  +m = m
  +x = S.bits64(i)
  +env = C.inputs(xs,i,wide)
  +actual = W.run(Target.code(),Target.inputs(xs,i,wide,ptr),m)
  +want : S.Atom = S.Buffer{xs,[B.low(8n,L.opcode(x,wide))]}
  +src = G.eval(C.tree(),env,S.Modulo{m})
  Equal.trans(S.Value,actual,S.Good{want},src,
    Equal.trans(S.Value,actual,paths(xs,x,wide),S.Good{want},program(xs,i,wide,ptr,m),machine(xs,x,wide)),
    Equal.sym(S.Value,src,S.Good{want},R.returned(C.tree(),env,m,want,L.emit(xs,i,wide))))
