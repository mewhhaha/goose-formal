import Base
import ./Wasm.bend as W
import ./Target.bend as T
import ./CodeSplit.bend as A
import ./ImageCode.bend as I
import ./SizeCode.bend as D

# The same classifier is a complete program and a child of the
# enum test. The proofs below check the chosen code in its context.
def candidate(c: W.Code) -> W.Code:
  match c:
    case W.If32{W.Step{_,W.Step{_,W.Call{_,_,body,_}}},_,_}: body
    case _: W.End{}

def select(+c: W.Code) -> W.Code:
  match c:
    case W.Block{W.Block{a,b},t}: W.Block{W.Block{a,b},t}
    case W.Block{body,_}: candidate(A.after(10n,body))
    case _: W.End{}

def raw() -> W.Code:
  select(T.code())

def main() -> W.Code:
  A.body(raw())

def decision() -> W.Code:
  A.block(22n,main())

def size(a: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{T.fold_index(),2n,a,
    W.Step{W.Const64{1n},W.Step{W.Eq64{},W.End{}}}}}}

def image(b: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{T.image_index(),2n,b,W.End{}}}}

def zero() -> W.Code:
  W.Step{W.False32{},W.End{}}

def one() -> W.Code:
  W.Step{W.True32{},W.End{}}

def search(b: W.Code) -> W.Code:
  W.Step{W.Get{9n},W.Step{W.Const64{9n},W.Step{W.Eq64{},
    W.If32{one(),image(b),W.End{}}}}}

def test(b: W.Code) -> W.Code:
  W.If32{search(b),zero(),A.after(7n,decision())}

def check(a: W.Code,b: W.Code) -> W.Code:
  W.If32{size(a),zero(),test(b)}

def fields(a: W.Code,b: W.Code) -> W.Code:
  A.take(5n,decision(),check(a,b))

def body(a: W.Code,b: W.Code) -> W.Code:
  A.swap(22n,main(),fields(a,b))

def whole(a: W.Code,b: W.Code) -> W.Code:
  A.swap(0n,raw(),body(a,b))

def linked(+d: Nat,+n: Nat) ->
  {W.embedded(raw(),T.queries(),d,n) == whole(D.linked(d,n),I.linked(d,n)) : W.Code}:
  {==}
