import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeLoad.bend as Header
import ./SizeCode.bend as V
import ./ImageCode.bend as U
import ./ImageTypeCode.bend as C
import ./Target.bend as T
import ./ImageTypeDispatch.bend as Tag

# The classifier's index can move when earlier functions are added.
# Reconstruct the entire wrapper including the call's arity and tail.
def index(c: W.Code) -> W.Immediate:
  match c:
    case W.If32{W.Step{_,W.Step{_,W.Call{id,_,_,_}}},_,_}: id
    case _: T.fold_index()

def target() -> W.Immediate:
  index(A.after(10n,A.body(T.code())))

def tail() -> W.Code:
  W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

def call(body: W.Code) -> W.Code:
  W.Step{W.Get{0n},W.Step{W.Get{1n},W.Call{target(),2n,body,W.End{}}}}

def whole(body: W.Code) -> W.Code:
  W.Block{A.take(10n,A.body(T.code()),W.If32{call(body),C.zero(),tail()}),last()}

def linked(+d: Nat,+n: Nat) ->
  {W.embedded(T.code(),T.queries(),d,n) == whole(C.whole(V.linked(d,n),U.linked(d,n))) : W.Code}:
  %C.linked(d,n) : {W.embedded(T.code(),T.queries(),d,n) == whole(_) : W.Code}
  {==}

def post(f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(last(),W.leave(W.exec(tail(),W.leave(f),m)),m)

def params(p: W.Slot,i: Nat) -> W.Locals:
  K.params(True{},p,i,W.BaseLocals{})

def ready(+p: W.Slot,+i: Nat,k: Nat) -> W.Locals:
  +h = Header.header(p)
  +base : W.Locals = W.SetAt{4n,W.Flag{False{}},W.SetAt{7n,W.Long{i},W.SetAt{3n,p,params(p,i)}}}
  W.SetAt{6n,W.Long{k},W.SetAt{8n,Header.table(h),W.SetAt{3n,h,W.SetAt{5n,h,base}}}}

def skip(ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},R.state(ys)}

def choice(+ys: List<&2,List<&2,Nat>>,+neg: Bool,+large: Bool,+inside: Bool,+en: Bool,yes: W.Flow) -> W.Flow:
  +no = skip(ys)
  Bool.pick(W.Flow,neg,no,Bool.pick(W.Flow,Bool.not(large),
    Bool.pick(W.Flow,inside,Bool.pick(W.Flow,en,yes,no),W.Trap{}),no))

def invoke(+body: W.Code,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  W.exec(call(body),R.start(ready(p,i,Tag.key(ys,i)),ys),m)

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+body: W.Code,+m: Nat) ->
  {R.finish(W.exec(whole(body),R.start(params(R.owner(a,xs),i),R.initial(a)),m)) ==
   choice(R.initial(a),Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(R.initial(a)))),
     Nat.is_lt(i,S.rows(R.initial(a))),Nat.is_eq(Tag.key(R.initial(a),i),9n),
     R.finish(post(invoke(body,R.owner(a,xs),i,R.initial(a),m),m))) : W.Flow}:
  {==}
