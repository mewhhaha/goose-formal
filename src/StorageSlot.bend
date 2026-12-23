import Base
import ./CodeSplit.bend as A
import ./LayoutSchedule.bend as V
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# The two vector headers of the record, in field order: the read-only
# nodes, then the type rows whose cache words change.
def nodes(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,h,_}}: h
    case _: W.Unknown{}

def types(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,h,_}}}: h
    case _: W.Unknown{}

def table(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,rows}: rows
    case _: W.Unknown{}

def base(t: W.Slot) -> W.Stack:
  match t:
    case W.Rows{ptr,n,c,xs}: W.Push{W.RowBase{ptr,n,c,xs},W.EmptyStack{}}
    case _: W.EmptyStack{}

def field(t: W.Slot,j: Nat) -> W.Slot:
  match t:
    case W.Rows{ptr,n,W.ReadOnly{c},xs}: W.row_pointer(ptr,n,c,xs,j)
    case _: W.Unknown{}

# A type row is read from the current table, not from its header.
def addr(t: W.Slot,i: Nat) -> W.Slot:
  match t:
    case W.Rows{_,stride,columns,_}: W.Existing{i,W.RowData{stride,columns},0n}
    case _: W.Unknown{}

def start(c: W.Code,ls: W.Locals,ys: List<&2,List<&2,Nat>>,v: W.Slot,s: W.Stack,m: Nat) -> W.Flow:
  W.exec(c,W.push(v,ls,s,R.state(ys)),m)

# The compiled bound test traps before the address is formed.
def bounded(+o: Cmp,next: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_ge(o),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(o),next,W.Trap{}))

def valid(sign: Cmp,+bound: Cmp,stop: W.Flow,next: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,Cmp.is_lt(sign),stop,bounded(bound,next))

def active(+o: Cmp,+next: W.Flow,ok: {Cmp.is_lt(o) == True{} : Bool}) ->
  {bounded(o,next) == next : W.Flow}:
  match o:
    case LT{}: {==}
    case EQ{}: V.absurd({W.Trap{} == next : W.Flow},V.impossible(ok))
    case GT{}: V.absurd({W.Trap{} == next : W.Flow},V.impossible(ok))

def leave(+f: W.Flow,+g: W.Flow,ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.leave(f)) == F.path(W.leave(g)) : W.Flow}:
  +x = F.path(W.leave(f))
  +y = F.path(W.leave(g))
  +z = F.path(W.leave(F.path(g)))
  Equal.trans(W.Flow,x,z,y,F.leave(f,F.path(g),ok),Equal.sym(W.Flow,y,z,F.leaving(g)))
