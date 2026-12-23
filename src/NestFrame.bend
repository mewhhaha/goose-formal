import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./NestCode.bend as C
import ./NestSpec.bend as L
import ./Cursor32.bend as D
import ./SelectedFlow.bend as F

# Addresses of the record, its rows and their header, and the other
# fields of the record. No code here reads those.
type ABI is Data:
  Memory{record: Nat, data: Nat, header: Nat, more: W.Slot}

def owner(+a: ABI, +xs: List<&2,List<&2,Nat>>) -> W.Slot:
  match a:
    case Memory{r,d,h,more}:
      W.Record{r,0n,W.Cell{16n,W.Header{h,W.Rows{d,64n,W.Column{16n,2n,W.Dword{},W.Column{24n,4n,W.Dword{},
        W.Column{32n,6n,W.Dword{},W.Column{36n,7n,W.Dword{},W.Column{40n,8n,W.Dword{},W.Column{44n,9n,W.Dword{},
        W.Column{52n,11n,W.Dword{},W.Unknown{}}}}}}}},xs}},more}}

def address(a: ABI, i: Nat) -> Nat:
  match a:
    case Memory{r,d,h,more}: Nat.add(d,Nat.mul(i,64n))

# A row pointer already holds the cells the walk reads.
def columns(+r: List<&2,Nat>, at: Nat) -> W.Slot:
  W.Record{at,0n,W.RowData{64n,W.Cell{16n,W.Full32{S.cell(r,2n)},W.Cell{24n,W.Full32{S.cell(r,4n)},
    W.Cell{32n,W.Full32{S.cell(r,6n)},W.Cell{36n,W.Full32{S.cell(r,7n)},W.Cell{40n,W.Full32{S.cell(r,8n)},
    W.Cell{44n,W.Full32{S.cell(r,9n)},W.Cell{52n,W.Full32{S.cell(r,11n)},W.Unknown{}}}}}}}}}}

type Shape is Data:
  Opened{data: W.Slot, header: W.Slot, top: Bool, base: W.Locals}
  Again{s1: W.Slot, s4: W.Slot, s8: W.Slot, s9: W.Slot, s10: W.Slot, s11: W.Slot, s12: W.Slot, s13: W.Slot, s14: W.Slot, s15: W.Slot, base: W.Locals}

def params(top: Bool, p: W.Slot, i: W.Slot, x: W.Slot, d: W.Slot, base: W.Locals) -> W.Locals:
  match top:
    case True{}: W.SetAt{3n,d,W.SetAt{2n,x,W.SetAt{1n,i,W.SetAt{0n,p,base}}}}
    case False{}: W.SetAt{0n,p,W.SetAt{1n,i,W.SetAt{2n,x,W.SetAt{3n,d,base}}}}

def locals(s: Shape, p: W.Slot, i: Nat, x: Nat, d: Nat, row: W.Slot, c: Nat) -> W.Locals:
  match s:
    case Opened{data,header,top,base}:
      W.SetAt{7n,W.Full32{c},W.SetAt{6n,row,W.SetAt{9n,data,W.SetAt{6n,header,W.SetAt{5n,W.Saved{},
        params(top,p,W.Long{i},W.Long{x},W.Long{d},base)}}}}}
    case Again{s1,s4,s8,s9,s10,s11,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,s11,W.SetAt{10n,s10,W.SetAt{9n,s9,W.SetAt{8n,s8,
        W.SetAt{7n,W.Full32{c},W.SetAt{6n,row,W.SetAt{5n,W.Saved{},W.SetAt{4n,s4,W.SetAt{3n,W.Long{d},W.SetAt{2n,W.Long{x},
        W.SetAt{1n,s1,W.SetAt{0n,p,base}}}}}}}}}}}}}}}}

def run(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def rows_in(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{h,rows},_}}: rows
    case _: W.Unknown{}

def header_in(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,header,_}}: header
    case _: W.Unknown{}

# The scratch locals after the walk has read the current sibling.
def looked(+a: ABI, +xs: List<&2,List<&2,Nat>>, c: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{D.wide(c)},W.SetAt{9n,rows_in(owner(a,xs)),W.SetAt{8n,header_in(owner(a,xs)),ls}}}

# A call starts with its own locals and keeps the caller's operands.
def called(child: W.Code, +a: ABI, +xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat, d: Nat, ls: W.Locals, m: Nat) -> W.Flow:
  W.nested_exec(child,run(params(False{},owner(a,xs),W.Long{i},W.Long{x},W.Long{S.sum(64n,d,1n)},W.shared(ls))),m)

def project(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: W.Run{W.BaseLocals{},s,st}
    case other: other

def finish(f: W.Flow) -> W.Flow:
  project(F.path(f))

def answer(ls: W.Locals, r: Maybe<&2,Bool>) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{b}: W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},W.Plain{W.Saved{}}}

def end(r: Maybe<&2,Bool>) -> W.Flow:
  answer(W.BaseLocals{},r)

# The function after its walk, from whichever branch left it.
def leave(child: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  W.nested_exec(C.exit(),W.leave(W.nested_exec(C.tail(child),W.leave(W.nested_exec(W.End{},W.leave(f),m)),m)),m)

def done(child: W.Code, f: W.Flow, +m: Nat) -> W.Flow:
  finish(leave(child,f,m))
