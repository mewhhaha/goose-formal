import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./LinkFrame.bend as F
import ./Cursor32.bend as D
import ./DeclCheck.bend as C

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, p: Nat, a: Nat, b: Nat) -> W.Slot:
  W.get(T.inputs(xs,0n,p,a,b),0n)

def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,head,_}}: head
    case _: W.Unknown{}

def rows(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,data},_}}: data
    case _: W.Unknown{}

def node(p: W.Slot, i: Nat) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,W.Rows{a,stride,cols,xs}},_}}:
      W.row_pointer(a,stride,cols,xs,i)
    case _: W.Unknown{}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Saved{},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Full32{j},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def finish(limit: Nat, f: W.Flow, m: Nat) -> S.Value:
  F.leave(limit,f,F.miss(),5n,2n,m)

def run(limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  finish(limit,I.run(n,ops(),ready(p,j,ls),m),m)

def start(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  f = I.run(n,ops(),ready(p,j,ls),m)
  finish(limit,W.limited(W.End{},f,m,limit),m)

def resume(+limit: Nat, +f: W.Flow, +m: Nat) ->
  {finish(limit,W.limited(W.End{},f,m,limit),m) == finish(limit,f,m) : S.Value}:
  %I.ended_with(f,m,limit) :
    {finish(limit,W.limited(W.End{},f,m,limit),m) == finish(limit,_,m) : S.Value}
  {==}

type Case is Data:
  Negative{}
  Clear{}
  Skipped{}
  Last{}

# A test is inlined twice with different local numbers. Both copies
# preserve the saved alias flag. Only the tag path sets its scratch
# row local a second time and compares the widened kind with 17.
def begin(p: W.Slot, i: Nat, tmp: Nat, alias: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{alias,W.Flag{False{}},W.SetAt{9n,W.Long{i},W.SetAt{tmp,p,ls}}}

def address(+p: W.Slot, +i: Nat, +tmp: Nat, alias: Nat, ls: W.Locals) -> W.Locals:
  base = begin(p,i,tmp,alias,ls)
  W.SetAt{tmp,node(p,i),W.SetAt{10n,rows(p),W.SetAt{tmp,header(p),base}}}

def returned(path: Case, +p: W.Slot, i: Nat, +row: List<&2,Nat>, +tmp: Nat,
             result: Nat, alias: Nat, ls: W.Locals) -> W.Locals:
  match path:
    case Negative{}:
      W.SetAt{result,W.Flag{False{}},begin(p,i,tmp,alias,ls)}
    case Clear{}:
      W.SetAt{result,W.Flag{False{}},address(p,i,tmp,alias,ls)}
    case Skipped{}:
      W.SetAt{result,W.Flag{False{}},W.SetAt{tmp,W.Full32{S.cell(row,2n)},address(p,i,tmp,alias,ls)}}
    case Last{}:
      W.SetAt{result,W.Flag{Nat.is_ne(C.tag(row),17n)},W.SetAt{tmp,W.Full32{S.cell(row,2n)},address(p,i,tmp,alias,ls)}}
