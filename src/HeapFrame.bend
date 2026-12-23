import Base
import ./Semantics.bend as S
import ./Cursor32.bend as D
import ./Wasm.bend as W
import ./HeapCode.bend as C
import ./NestFrame.bend as H

type Shape is Data:
  Opened{kind: Nat, row: W.Slot, data: W.Slot, header: W.Slot, top: Bool, base: W.Locals}
  Again{s1: W.Slot, s4: W.Slot, s7: W.Slot, s8: W.Slot, s9: W.Slot, s10: W.Slot, s11: W.Slot, s12: W.Slot, s13: W.Slot, s14: W.Slot, s15: W.Slot, base: W.Locals}

# The locals of a call once it has read its own row.
def ready(p: W.Slot, i: Nat, x: Nat, d: Nat, kind: Nat, row: W.Slot, data: W.Slot, header: W.Slot, top: Bool, base: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Full32{kind},W.SetAt{6n,row,W.SetAt{8n,data,W.SetAt{6n,header,W.SetAt{5n,W.Saved{},
    H.params(top,p,W.Long{i},W.Long{x},W.Long{d},base)}}}}}

# The locals of a visit with its cursor.
def locals(s: Shape, p: W.Slot, i: Nat, x: Nat, d: Nat, c: Nat) -> W.Locals:
  match s:
    case Opened{kind,row,data,header,top,base}:
      W.SetAt{6n,W.Full32{c},ready(p,i,x,d,kind,row,data,header,top,base)}
    case Again{s1,s4,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,s11,W.SetAt{10n,s10,W.SetAt{9n,s9,W.SetAt{8n,s8,
        W.SetAt{7n,s7,W.SetAt{6n,W.Full32{c},W.SetAt{5n,W.Saved{},W.SetAt{4n,s4,W.SetAt{3n,W.Long{d},W.SetAt{2n,W.Long{x},
        W.SetAt{1n,s1,W.SetAt{0n,p,base}}}}}}}}}}}}}}}}

# The locals after the walk has read the current sibling.
def looked(+a: H.ABI, +xs: List<&2,List<&2,Nat>>, c: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{9n,W.Long{D.wide(c)},W.SetAt{8n,H.rows_in(H.owner(a,xs)),W.SetAt{7n,H.header_in(H.owner(a,xs)),ls}}}

# The locals a backedge starts from. Only the cursor has a new value.
def again(+ls: W.Locals) -> Shape:
  Again{W.get(ls,1n),W.get(ls,4n),W.get(ls,7n),W.get(ls,8n),W.get(ls,9n),W.get(ls,10n),W.get(ls,11n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),W.get(ls,15n),ls}

def stepped(+a: H.ABI, +xs: List<&2,List<&2,Nat>>, +c: Nat, ls: W.Locals) -> Shape:
  again(W.SetAt{6n,W.Full32{S.cell(S.row_at(xs,D.wide(c)),6n)},looked(a,xs,c,ls)})

# The function after its main block.
def close(f: W.Flow, +m: Nat) -> W.Flow:
  H.finish(W.nested_exec(C.exit(),W.leave(f),m))

# The main block after its walk, from whichever branch left it.
def leave(f: W.Flow, +m: Nat) -> W.Flow:
  W.nested_exec(C.tail(),W.leave(W.nested_exec(W.End{},W.leave(f),m)),m)

def done(f: W.Flow, +m: Nat) -> W.Flow:
  close(leave(f,m),m)
