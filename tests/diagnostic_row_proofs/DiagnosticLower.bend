import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Capture.bend as C
import ./Helper.bend as H
import ./Target.bend as T
import ./DiagnosticCode.bend as Q

# Helper.execution is the ordinary generated theorem for diag_lower_byte.
# Bind it to the standalone encoded bytes and to all four optimized copies.
def standalone() -> {T.callee594() == H.code() : W.Code}: {==}

def caller(+x: Nat) -> {H.inputs(x) == W.SetAt{0n,W.Small{x},W.BaseLocals{}} : W.Locals}: {==}
def source(+x: Nat) -> {C.inputs(x) == G.Bind{0n,S.word(x),G.EmptyEnv{}} : G.Env}: {==}

def folded(x: Nat,m: Nat) -> S.Value:
  G.eval(C.tree(),C.inputs(x),S.Modulo{m})

def lower(+x: Nat,+m: Nat) ->
  {W.run(T.callee594(),H.inputs(x),m) == folded(x,m) : S.Value}:
  %Equal.sym(W.Code,T.callee594(),H.code(),standalone()) :
    {W.run(_,H.inputs(x),m) == folded(x,m) : S.Value}
  H.execution(x,m)

def output(+slot: Nat,f: W.Flow) -> S.Value:
  match f:
    case W.Run{ls,W.EmptyStack{},W.Copying{W.Saved{},top,W.ScratchWords{rows}}}:
      Bool.pick(S.Value,Nat.is_eq(top,3120n),W.result(W.Push{W.get(ls,slot),W.EmptyStack{}}),S.Fault{})
    case W.Fork{guard,left,right}: S.choose(S.bit(guard),output(slot,left),output(slot,right))
    case _: S.Fault{}

def inline_code(code: W.Code,src: Nat,dst: Nat,x: Nat,m: Nat,ls: W.Locals,rows: W.WordSpans) -> S.Value:
  +st : W.State = W.Copying{W.Saved{},3120n,W.ScratchWords{rows}}
  +initial : W.Flow = W.Run{W.SetAt{src,W.Small{x},ls},W.EmptyStack{},st}
  output(dst,W.limited_in(code,initial,m,10n,3120n))

def first(+x: Nat,+m: Nat,+ls: W.Locals,+rows: W.WordSpans) ->
  {inline_code(Q.first_byte(),28n,17n,x,m,ls,rows) == folded(x,m) : S.Value}:
  %lower(x,m) : {inline_code(Q.first_byte(),28n,17n,x,m,ls,rows) == _ : S.Value}
  {==}

def prior(+x: Nat,+m: Nat,+ls: W.Locals,+rows: W.WordSpans) ->
  {inline_code(Q.prior_byte(),30n,18n,x,m,ls,rows) == folded(x,m) : S.Value}:
  %lower(x,m) : {inline_code(Q.prior_byte(),30n,18n,x,m,ls,rows) == _ : S.Value}
  {==}

def next(+x: Nat,+m: Nat,+ls: W.Locals,+rows: W.WordSpans) ->
  {inline_code(Q.next_byte(),30n,19n,x,m,ls,rows) == folded(x,m) : S.Value}:
  %lower(x,m) : {inline_code(Q.next_byte(),30n,19n,x,m,ls,rows) == _ : S.Value}
  {==}

def older(+x: Nat,+m: Nat,+ls: W.Locals,+rows: W.WordSpans) ->
  {inline_code(Q.older_byte(),31n,20n,x,m,ls,rows) == folded(x,m) : S.Value}:
  %lower(x,m) : {inline_code(Q.older_byte(),31n,20n,x,m,ls,rows) == _ : S.Value}
  {==}

# The fourth block runs with an outstanding operand, the already folded
# current byte of the first string. It is restored for the comparison.
def keeps(+x: Nat,+current: Nat,+m: Nat,+ls: W.Locals,+rows: W.WordSpans) ->
  {W.limited_in(Q.older_byte(),W.Run{W.SetAt{31n,W.Small{x},ls},W.Push{W.Small{current},W.EmptyStack{}},
     W.Copying{W.Saved{},3120n,W.ScratchWords{rows}}},m,10n,3120n) ==
   W.restore(W.Push{W.Small{current},W.EmptyStack{}},
    W.limited_in(Q.older_byte(),W.Run{W.SetAt{31n,W.Small{x},ls},W.EmptyStack{},
     W.Copying{W.Saved{},3120n,W.ScratchWords{rows}}},m,10n,3120n)) : W.Flow}: {==}
