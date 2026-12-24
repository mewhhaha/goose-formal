import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./IdleGrowth.bend as I
import ./PairWrites.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# The linked code with another literal in the guard of the second loop.
def within(k: Nat, c: W.Code) -> W.Code:
  match c:
    case W.Block{a,W.Block{W.Loop{W.Step{W.Const64{_},s},t},rest}}: W.Block{a,W.Block{W.Loop{W.Step{W.Const64{k},s},t},rest}}
    case _: W.End{}

def body(k: Nat, c: W.Code) -> W.Code:
  match c:
    case W.Block{b,_}: W.Block{within(k,b),W.End{}}
    case _: W.End{}

def code(k: Nat) -> W.Code:
  body(k,Target.code())

def writes() -> G.Expr:
  G.Let{0n, G.Update{0n, 0n, G.Revise{G.Member{0n, 0n}, G.Pair{G.Name{1n}, G.Pair{G.Integer{0n}, G.Binary{S.BitOr{64n}, G.Column{G.Member{0n, 0n}, G.Pair{G.Name{1n}, G.Integer{0n}}}, G.Name{2n}}}}}},
    G.Update{0n, 1n, G.Revise{G.Member{0n, 1n}, G.Pair{G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Pair{G.Integer{0n}, G.Binary{S.BitOr{64n}, G.Column{G.Member{0n, 1n}, G.Pair{G.SignedShr{G.Name{1n}, G.Integer{6n}}, G.Integer{0n}}}, G.Name{3n}}}}}}}

def tree(k: Nat) -> G.Expr:
  G.Block{G.Let{0n, G.If{G.Binary{S.SignedLe{}, G.Length{G.Member{0n, 0n}}, G.Name{1n}}, G.Abort{}, G.Name{0n}},
    G.Let{0n, G.If{G.Binary{S.SignedLt{}, G.Binary{S.SignedMul{False{}}, G.Integer{k}, G.Length{G.Member{0n, 1n}}}, G.Length{G.Member{0n, 0n}}}, G.Abort{}, G.Name{0n}},
    writes()}}}

def any(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +w: Nat, +x: Nat, +y: Nat, +r: Nat, +a: Nat, +b: Nat, +m: Nat) ->
  {W.run(code(k),Target.inputs(xs,ys,w,x,y,r,a,b),m) == G.eval(tree(k),C.inputs(xs,ys,w,x,y),S.Modulo{m}) : S.Value}:
  +i = S.bits64(w)
  I.first(k,Z.compare(S.rows(xs),i),m,xs,ys,i,P.group(i),S.bits64(x),S.bits64(y),S.EmptyRecord{})

def linked() -> {code(64n) == Target.code() : W.Code}:
  {==}

def read() -> {tree(64n) == C.tree() : G.Expr}:
  {==}

def Target.execution(xs,ys,w,x,y,r,a,b,m):
  +xs = xs
  +ys = ys
  +w = w
  +x = x
  +y = y
  +r = r
  +a = a
  +b = b
  +m = m
  %linked() : {W.run(_,Target.inputs(xs,ys,w,x,y,r,a,b),m) == G.eval(C.tree(),C.inputs(xs,ys,w,x,y),S.Modulo{m}) : S.Value}
  %read() : {W.run(code(64n),Target.inputs(xs,ys,w,x,y,r,a,b),m) == G.eval(_,C.inputs(xs,ys,w,x,y),S.Modulo{m}) : S.Value}
  any(64n,xs,ys,w,x,y,r,a,b,m)
