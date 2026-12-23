import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./BINDINGS.bend as B
import ./IntervalCode.bend as C
import ./IntervalSpec.bend as L
import ./Cursor32.bend as D
import ./SelectedFlow.bend as F

# A caller binds the arguments in another order.
def params(top: Bool, p: W.Slot, i: W.Slot, x: W.Slot, base: W.Locals) -> W.Locals:
  match top:
    case True{}: W.SetAt{2n,x,W.SetAt{1n,i,W.SetAt{0n,p,base}}}
    case False{}: W.SetAt{0n,p,W.SetAt{1n,i,W.SetAt{2n,x,base}}}

# The locals of a loop on its first visit, and after a backedge.
type Shape is Data:
  Opened{s4: W.Slot, s5: W.Slot, s6: W.Slot, s12: W.Slot, t12: W.Slot, i: W.Slot, top: Bool, base: W.Locals}
  Again{s1: W.Slot, s3: W.Slot, s5: W.Slot, s7: W.Slot, s8: W.Slot, s9: W.Slot, s10: W.Slot, s12: W.Slot, s13: W.Slot, s14: W.Slot, s15: W.Slot, base: W.Locals}

# Both ends of the set are known before either loop.
def opened(s4: W.Slot, s5: W.Slot, s6: W.Slot, s12: W.Slot, t12: W.Slot, i: W.Slot, top: Bool, base: W.Locals, p: W.Slot, x: Nat, f: Nat, c: Nat) -> W.Locals:
  W.SetAt{5n,W.Long{c},W.SetAt{6n,s6,W.SetAt{5n,s5,W.SetAt{12n,s12,W.SetAt{4n,W.Long{f},W.SetAt{4n,s4,W.SetAt{12n,t12,
    W.SetAt{11n,W.Saved{},params(top,p,i,W.Long{x},base)}}}}}}}}

# Reading in order: 4 is the first row, 5 and 7 the count, 6 the cursor.
def scanning(s: Shape, p: W.Slot, x: Nat, f: Nat, +c: Nat, i: Nat) -> W.Locals:
  match s:
    case Opened{s4,s5,s6,s12,t12,set,top,base}:
      W.SetAt{7n,W.Long{c},W.SetAt{6n,W.Long{i},opened(s4,s5,s6,s12,t12,set,top,base,p,x,f,c)}}
    case Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,W.Saved{},W.SetAt{10n,s10,W.SetAt{9n,s9,W.SetAt{8n,s8,
        W.SetAt{7n,W.Long{c},W.SetAt{6n,W.Long{i},W.SetAt{5n,W.Long{c},W.SetAt{4n,W.Long{f},W.SetAt{3n,s3,W.SetAt{2n,W.Long{x},
        W.SetAt{1n,s1,W.SetAt{0n,p,base}}}}}}}}}}}}}}}}

# Halving: 6 and 4 are the two ends.
def halving(s: Shape, p: W.Slot, x: Nat, f: Nat, c: Nat, low: Nat, high: Nat) -> W.Locals:
  match s:
    case Opened{s4,s5,s6,s12,t12,set,top,base}:
      W.SetAt{4n,W.Long{high},W.SetAt{6n,W.Long{low},opened(s4,s5,s6,s12,t12,set,top,base,p,x,f,c)}}
    case Again{s1,s3,s5,s7,s8,s9,s10,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,W.Saved{},W.SetAt{10n,s10,W.SetAt{9n,s9,W.SetAt{8n,s8,
        W.SetAt{7n,s7,W.SetAt{6n,W.Long{low},W.SetAt{5n,s5,W.SetAt{4n,W.Long{high},W.SetAt{3n,s3,W.SetAt{2n,W.Long{x},
        W.SetAt{1n,s1,W.SetAt{0n,p,base}}}}}}}}}}}}}}}}

def run(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def owner(a: B.ABI, sets: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>) -> W.Slot:
  B.record(0n,a,sets,xs)

def sets(a: B.ABI, sets: List<&2,List<&2,Nat>>) -> W.Slot:
  match a:
    case B.Memory{r,d,e,first,columns,rest}: W.Rows{d,37n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}},sets}

def table(a: B.ABI, xs: List<&2,List<&2,Nat>>) -> W.Slot:
  match a:
    case B.Memory{r,d,e,first,columns,rest}: W.Rows{e,27n,W.Column{0n,0n,W.Dword{},columns},xs}

def end(r: L.Reply) -> W.Flow:
  match r:
    case L.Broken{}: W.Trap{}
    case L.Missing{}: W.Run{W.BaseLocals{},W.Push{W.Limit{True{},0n},W.EmptyStack{}},W.Plain{W.Saved{}}}
    case L.At{i}: W.Run{W.BaseLocals{},W.Push{W.Long{i},W.EmptyStack{}},W.Plain{W.Saved{}}}

# What a visit that goes on leaves in the other locals.
def again(+ls: W.Locals) -> Shape:
  Again{W.get(ls,1n),W.get(ls,3n),W.get(ls,5n),W.get(ls,7n),W.get(ls,8n),W.get(ls,9n),W.get(ls,10n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),W.get(ls,15n),ls}

def looked(+a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, j: Nat, i: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{10n,W.Long{j},W.SetAt{9n,table(a,xs),W.SetAt{12n,B.record(184n,a,sets,xs),W.SetAt{8n,W.Long{i},ls}}}}

def probed(+a: B.ABI, +sets: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +j: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{7n,W.Long{L.key(xs,j)},W.SetAt{7n,table(a,xs),W.SetAt{12n,B.record(184n,a,sets,xs),W.SetAt{5n,W.Long{j},ls}}}}

def project(f: W.Flow) -> W.Flow:
  match f:
    case W.Run{ls,s,st}: W.Run{W.BaseLocals{},s,st}
    case other: other

def finish(f: W.Flow) -> W.Flow:
  project(F.path(f))

# The function after its loop, from whichever branch left it.
def scanned(+n: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  W.nested_exec(C.rest(n,3n,B.quote()),W.leave(W.nested_exec(C.rest(n,72n,C.main()),W.leave(W.nested_exec(C.rest(n,9n,C.short()),
    W.leave(W.nested_exec(W.End{},W.leave(f),m)),m)),m)),m)

def halved(+n: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  W.nested_exec(C.rest(n,3n,B.quote()),W.leave(W.nested_exec(C.rest(n,79n,C.main()),W.leave(W.nested_exec(W.End{},W.leave(f),m)),m)),m)
