import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Wasm.bend as W
import ./Target.bend as T
import ./Iteration.bend as I
import ./RowMemory.bend as Mem
import ./RowFlow.bend as Flow
import ./NumericState.bend as NS

def locals(+r: W.Slot,id: Nat,ls: W.Locals) -> W.Locals:
  at = Mem.address(Mem.payload(r),id)
  W.SetAt{3n,W.Long{2n},W.SetAt{8n,at,W.SetAt{3n,Mem.payload(r),
        W.SetAt{8n,Mem.head(r),W.SetAt{7n,W.Saved{},ls}}}}}

def seed(first: Nat,ls: W.Locals) -> W.Locals:
  match first:
    case 2n: ls
    case _: W.SetAt{3n,W.Long{first},ls}

def begin(+first: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{NS.limit(first)},W.SetAt{4n,W.Long{first},seed(first,ls)}}

def start(+xs: List<&2,List<&2,Nat>>,+id: Nat,+first: Nat,ptrs: Mem.Pointers,ls: W.Locals,+m: Nat) -> S.Value:
  +r = NS.program(xs,ptrs)
  entry = begin(first,locals(r,id,ls))
  flow = I.run(S.rows(xs),Flow.ops(),NS.ready(r,id,first,first,entry),m)
  NS.finish(1n+S.rows(xs),W.limited(W.End{},flow,m,1n+S.rows(xs)),m)

def select(+id: Nat,+r: List<&2,Nat>,two: S.Value,six: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_ne(S.cell(r,0n),4n)),
    S.choose(S.bit(Nat.is_eq(S.cell(r,0n),3n)),
      S.choose(S.bit(Nat.is_ne(S.cell(r,10n),1n)),
        S.choose(S.bit(Nat.is_eq(B.masked(64n,S.cell(r,5n),1n),0n)),two,six),S.word(5n)),S.word(id)),
    S.choose(S.bit(Nat.is_ne(S.cell(r,2n),32n)),S.word(11n),S.word(10n)))

def index(+order: Cmp,body: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),body,S.Fault{}))

def early(+id: Nat,body: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(id,0n))),
    S.choose(S.bit(Cmp.is_gt(Z.compare(id,11n))),body,S.word(id)),S.word(id))

def open(+xs: List<&2,List<&2,Nat>>,+id: Nat,+ptrs: Mem.Pointers,+ls: W.Locals,+m: Nat) -> S.Value:
  early(id,index(Nat.cmp(id,S.rows(xs)),select(id,S.row_at(xs,id),
    start(xs,id,2n,ptrs,ls,m),start(xs,id,6n,ptrs,ls,m))))

def enter(+xs: List<&2,List<&2,Nat>>,+ty: Nat,+r: Nat,+p: Nat,+h: Nat,+m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ty,r,p,h),m,xs) ==
    open(xs,S.bits64(ty),Mem.At{r,p,h},T.inputs(xs,ty,r,p,h),m) : S.Value}:
  {==}
