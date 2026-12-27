import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DecimalNumber.bend as Call
import ./DecimalWrite.bend as D
import ./DecimalCall.bend as Loop
import ./Grid.bend as Grid
import ./Goose.bend as G
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The caller may reserve exactly the number of bytes this input needs.
# The same proof covers every larger output region.
def sized(+cap: Nat,+xs: List<&2,Nat>,+x: Nat,+ptr: Nat,+m: Nat,
             space: Grid.Le(S.count(S.signed_digits(B.low(64n,x))),cap)) ->
  {W.run(Target.code(),W.SetAt{1n,W.Wide{S.bits64(x)},W.SetAt{0n,W.Output{ptr,xs,cap,W.Unknown{}},W.BaseLocals{}}},m) ==
   G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m}) : S.Value}:
  +initial : W.Locals = W.SetAt{1n,W.Wide{S.bits64(x)},W.SetAt{0n,W.Output{ptr,xs,cap,W.Unknown{}},W.BaseLocals{}}}
  +answer : S.Atom = S.Buffer{xs,S.signed_digits(B.low(64n,x))}
  +source = G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m})
  +target = W.run(Target.code(),initial,m)
  Equal.trans(S.Value,target,S.Good{answer},source,
    Loop.started(Target.code(),Target.writer0(),initial,Loop.params(cap,xs,x,ptr),m,S.Good{answer},
      {==},{==},Call.sized(cap,xs,x,ptr,m,space)),
    Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,x),m,answer,L.emit(xs,x))))

# State the actual reservation without a helper in the statement. The
# receipt checker rebuilds this type directly from the parameter types.
def capacity(+xs: List<&2,Nat>,+x: Nat,+ptr: Nat,+m: Nat,+extra: Nat) ->
  {W.run(Target.code(),
     W.SetAt{1n,W.Wide{S.bits64(x)},W.SetAt{0n,
       W.Output{ptr,xs,Nat.add(extra,S.count(S.signed_digits(S.bits64(x)))),W.Unknown{}},
       W.BaseLocals{}}},m) ==
   G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m}) : S.Value}:
  +n = S.count(S.signed_digits(S.bits64(x)))
  sized(Nat.add(extra,n),xs,x,ptr,m,D.after_prefix(extra,n))

# Both the source and the emitted body append the same signed text.
def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  +ptr = ptr
  +m = m
  +answer : S.Atom = S.Buffer{xs,S.signed_digits(B.low(64n,x))}
  +source = G.eval(C.tree(),C.inputs(xs,x),S.Modulo{m})
  +target = W.run(Target.code(),Target.inputs(xs,x,ptr),m)
  Equal.trans(S.Value,target,S.Good{answer},source,
    Loop.started(Target.code(),Target.writer0(),Target.inputs(xs,x,ptr),Loop.params(Target.writer_room0(),xs,x,ptr),m,S.Good{answer},
      {==},{==},Call.correct(xs,x,ptr,m)),
    Equal.sym(S.Value,source,S.Good{answer},R.returned(C.tree(),C.inputs(xs,x),m,answer,L.emit(xs,x))))
