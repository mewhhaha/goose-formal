import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./CodeSplit.bend as A
import ./GuardScanCode.bend as C
import ./Target.bend as T
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./SizeLoad.bend as H
import ./Signed.bend as Z

def runner() -> W.Code:
  T.cc_self_run_body()

def tail() -> W.Code:
  W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}

def last() -> W.Code:
  W.Step{W.Get{2n},W.End{}}

# Preserve the index from the decoded call. Target.linkage binds it to
# the entire guarded body, and the nested linker visits its size call.
def call(site: W.Code,body: W.Code) -> W.Code:
  match site:
    case W.Call{i,2n,_,_}: W.Call{i,2n,body,tail()}
    case _: W.exhausted()

def whole(body: W.Code) -> W.Code:
  +main = A.body(runner())
  op = call(A.after(41n,main),body)
  W.Block{A.take(41n,main,op),last()}

def linked(+depth: Nat,+visits: Nat) ->
  {W.embedded(runner(),T.queries(),depth,visits) == whole(C.whole(C.size(depth,visits))) : W.Code}:
  %C.linked(depth,visits) : {W.embedded(runner(),T.queries(),depth,visits) == whole(_) : W.Code}
  {==}

def budget(+depth: Nat,+visits: Nat) ->
  {W.allowance(whole(C.whole(C.size(depth,visits)))) == W.scratch() : Nat}:
  C.budget(depth,visits)

def params(p: W.Slot,i: Nat) -> W.Locals:
  K.params(True{},p,i,W.BaseLocals{})

def read(+p: W.Slot,ls: W.Locals) -> W.Locals:
  +h = H.header(p)
  W.SetAt{4n,H.table(h),W.SetAt{3n,h,ls}}

def ready(+p: W.Slot,i: Nat) -> W.Locals:
  read(p,read(p,read(p,params(p,i))))

def post(f: W.Flow,+m: Nat,+n: Nat) -> W.Flow:
  W.limited(last(),W.leave(W.limited(tail(),f,m,n)),m,n)

def child(body: W.Code,p: W.Slot,j: Nat,ys: List<&2,List<&2,Nat>>,m: Nat,n: Nat) -> W.Flow:
  W.limited(body,R.start(K.params(False{},p,j,W.BaseLocals{}),ys),m,n)

def skip(ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{False{}},W.EmptyStack{}},R.state(ys)}

def load(+ge: Bool,+lt: Bool,ok: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,ge,W.Trap{},Bool.pick(W.Flow,lt,ok,W.Trap{}))

def choice(+ys: List<&2,List<&2,Nat>>,neg: Bool,+ge: Bool,+lt: Bool,kind: Bool,array: Bool,yes: W.Flow) -> W.Flow:
  +no = skip(ys)
  Bool.pick(W.Flow,neg,no,load(ge,lt,Bool.pick(W.Flow,kind,no,
    load(ge,lt,Bool.pick(W.Flow,Bool.not(array),load(ge,lt,yes),no)))))

def execute(+body: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+n: Nat) ->
  {R.finish(W.limited(whole(body),R.start(params(R.owner(a,xs),i),ys),m,n)) ==
    choice(ys,Cmp.is_lt(Z.compare(i,0n)),Nat.is_ge(i,S.rows(R.initial(a))),Nat.is_lt(i,S.rows(R.initial(a))),
      Nat.is_ne(S.cell(S.row_at(ys,i),0n),5n),Nat.is_ne(S.cell(S.row_at(ys,i),9n),3n),
      R.finish(post(W.resume(child(body,R.owner(a,xs),S.cell(S.row_at(ys,i),1n),ys,m,n),
        ready(R.owner(a,xs),i)),m,n))) : W.Flow}:
  {==}
