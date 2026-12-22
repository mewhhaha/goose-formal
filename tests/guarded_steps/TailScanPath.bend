import Base
import ./ScanFlow.bend as I
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./TailScanFlow.bend as L
import ./TailScanTarget.bend as Q

# The image receipt's node projection has the offsets used by this
# scan. The mutable Type projection additionally needs tail at +128.
# Other columns remain parameters to both nested executions.
def nodes(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,t},_}}: t
    case _: W.Unknown{}

def owner(+a: R.ABI,xs: List<&2,List<&2,Nat>>,extra: W.Slot) -> W.Slot:
  links : W.Slot = W.Header{R.addr(a,2n),nodes(R.owner(a,xs))}
  types : W.Slot = W.Header{R.addr(a,4n),W.Rows{R.addr(a,3n),180n,Q.columns(extra),R.initial(a)}}
  W.Record{R.addr(a,0n),0n,W.Cell{16n,links,W.Cell{20n,types,W.Unknown{}}}}

def registers(p: W.Slot,extra: W.Slot,+i: Nat,j: Nat,ls: W.Locals) -> W.Locals:
  at : W.Slot = W.Existing{i,W.RowData{180n,Q.columns(extra)},0n}
  base : W.Locals = W.SetAt{5n,at,W.SetAt{1n,W.Long{i},W.SetAt{0n,p,ls}}}
  W.SetAt{10n,W.Flag{False{}},W.SetAt{9n,W.Full32{j},W.SetAt{8n,W.Flag{True{}},base}}}

def pointer(t: W.Slot,k: Nat) -> W.Slot:
  match t:
    case W.Rows{ptr,n,W.ReadOnly{c},xs}: W.row_pointer(ptr,n,c,xs,k)
    case _: W.Unknown{}

def ready(+a: R.ABI,xs: List<&2,List<&2,Nat>>,+k: Nat,ls: W.Locals) -> W.Locals:
  +t = nodes(R.owner(a,xs))
  first : W.Locals = W.SetAt{13n,t,W.SetAt{11n,W.Header{R.addr(a,2n),t},ls}}
  W.SetAt{11n,pointer(t,k),W.SetAt{14n,W.Long{k},first}}

def back(ls: W.Locals,row: List<&2,Nat>,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{0n,W.SetAt{9n,W.Full32{S.cell(row,6n)},ls},R.state(ys)}

def fail(ls: W.Locals,ys: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Jump{1n,W.SetAt{8n,W.Flag{False{}},ls},R.state(ys)}

# Split only at actual continuation points in the decoded body.
def checks(fixed: W.Code,width: W.Code) -> W.Code:
  A.block(15n,A.block(51n,Q.ops(fixed,width)))

def reject(fixed: W.Code,width: W.Code) -> W.Code:
  A.after(1n,checks(fixed,width))

def next(fixed: W.Code,width: W.Code) -> W.Code:
  A.after(52n,Q.ops(fixed,width))

def suffix(fixed: W.Code,width: W.Code,n: Nat) -> W.Code:
  A.after(n,A.body(checks(fixed,width)))

def rest(+fixed: W.Code,+width: W.Code,n: Nat,u: W.Flow,+m: Nat) -> W.Flow:
  L.post(reject(fixed,width),next(fixed,width),I.run(suffix(fixed,width,n),u,m),m)

def call(c: W.Code,p: W.Slot,row: List<&2,Nat>,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  L.child(c,p,D.wide(row,10n),W.shared(ls),ys,m)

def active(+fixed: W.Code,+width: W.Code,p: W.Slot,row: List<&2,Nat>,+ls: W.Locals,
           ys: List<&2,List<&2,Nat>>,+m: Nat) -> W.Flow:
  F.path(rest(fixed,width,13n,W.resume(call(fixed,p,row,ls,ys,m),ls),m))

def visit(fixed: W.Code,width: W.Code,p: W.Slot,+row: List<&2,Nat>,+ls: W.Locals,
          +ys: List<&2,List<&2,Nat>>,m: Nat) -> W.Flow:
  Bool.pick(W.Flow,Nat.is_ne(B.single(19n,S.cell(row,1n)),0n),back(ls,row,ys),active(fixed,width,p,row,ls,ys,m))

def step(+fixed: W.Code,+width: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +extra: W.Slot,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat) -> W.Flow:
  +k = S.link(True{},j)
  +p = owner(a,xs,extra)
  +start = registers(p,extra,i,j,ls)
  +end : W.Flow = W.Jump{1n,start,R.state(ys)}
  +v = visit(fixed,width,p,S.row_at(xs,k),ready(a,xs,k,start),ys,m)
  Bool.pick(W.Flow,Cmp.is_lt(Z.compare32(j,0n)),end,
    Bool.pick(W.Flow,Nat.is_eq(k,S.cell(S.row_at(ys,i),16n)),end,
      Bool.pick(W.Flow,Nat.is_ge(k,S.rows(xs)),W.Trap{},Bool.pick(W.Flow,Nat.is_lt(k,S.rows(xs)),v,W.Trap{}))))

def actual(+fixed: W.Code,+width: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +extra: W.Slot,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat) ->
  {F.path(W.iteration(Q.ops(fixed,width),registers(owner(a,xs,extra),extra,i,j,ls),R.state(ys),m)) ==
    step(fixed,width,a,xs,ys,extra,i,j,ls,m) : W.Flow}:
  {==}
