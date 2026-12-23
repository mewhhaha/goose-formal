import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./EffectSpec.bend as E
import ./DeferSpec.bend as Q
import ./DeferCode.bend as C
import ./Cursor32.bend as D

# The two records of the call and their tables.
type Tables is Data:
  Tables{p: Nat, c: Nat, d0: Nat, h0: Nat, d1: Nat, h1: Nat, d2: Nat, nodes: List<&2,List<&2,Nat>>, symbols: List<&2,List<&2,Nat>>,
    stack: List<&2,List<&2,Nat>>, start: Nat, count: Nat}

def nodes(t: Tables) -> List<&2,List<&2,Nat>>:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: nodes

def symbols(t: Tables) -> List<&2,List<&2,Nat>>:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: symbols

def stack(t: Tables) -> List<&2,List<&2,Nat>>:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: stack

def start(t: Tables) -> Nat:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: start

def count(t: Tables) -> Nat:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: count

def program(at: Nat, t: Tables) -> W.Slot:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}:
      W.Record{p,at,W.Cell{16n,W.Header{h0,W.Rows{d0,64n,W.Column{16n,2n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}},nodes}},
        W.Cell{48n,W.Header{h1,W.Rows{d1,112n,W.Column{56n,7n,W.Word{},W.Unknown{}},symbols}},W.Unknown{}}}}

def checker(at: Nat, t: Tables) -> W.Slot:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}:
      W.Record{c,at,W.Cell{1056n,W.Inline{W.Rows{d2,114n,W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Word{},W.Unknown{}}},stack}},
        W.Cell{1424n,W.Long{start},W.Cell{1760n,W.Long{count},W.Unknown{}}}}}

# The frame holds a copy of the last entry read. Its size is fixed.
def frame() -> Nat:
  120n

def run(ls: W.Locals, held: W.Slot) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Copying{W.Saved{},120n,held}}

# The locals of the outer loop on its first visit, and after a backedge.
# Local 9 is the entry, 5 the frame and 4 the stack pointer.
type Outer is Data:
  First{}
  Again{s2: W.Slot, s7: W.Slot, s8: W.Slot, s10: W.Slot, s11: W.Slot, s12: W.Slot, s13: W.Slot, s14: W.Slot, s15: W.Slot, base: W.Locals}

def outer(s: Outer, +t: Tables, i: Nat) -> W.Locals:
  match s:
    case First{}:
      W.SetAt{6n,W.Flag{False{}},W.SetAt{9n,W.Long{i},W.SetAt{5n,W.Frame{0n},W.SetAt{4n,W.Saved{},W.SetAt{4n,W.Frame{120n},W.SetAt{3n,W.Frame{0n},
        W.SetAt{1n,checker(0n,t),W.SetAt{0n,program(0n,t),W.BaseLocals{}}}}}}}}}
    case Again{s2,s7,s8,s10,s11,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,s11,W.SetAt{10n,s10,W.SetAt{9n,W.Long{i},W.SetAt{8n,s8,
        W.SetAt{7n,s7,W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Frame{0n},W.SetAt{4n,W.Saved{},W.SetAt{3n,W.Frame{0n},W.SetAt{2n,s2,
        W.SetAt{1n,checker(0n,t),W.SetAt{0n,program(0n,t),base}}}}}}}}}}}}}}}}

def table(t: Tables) -> W.Slot:
  match t:
    case Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}: W.Rows{d0,64n,W.Column{16n,2n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}},nodes}

def entry(t: Tables, i: Nat) -> List<&2,Nat>:
  S.row_at(stack(t),i)

# The two columns of an entry that the copy in the frame keeps.
def held(+t: Tables, +i: Nat) -> W.Slot:
  W.Cell{0n,W.Long{S.cell(entry(t,i),0n)},W.Cell{16n,W.Long{S.cell(entry(t,i),2n)},W.Unknown{}}}

# The locals once an entry is copied and its node is looked up.
def looked(+t: Tables, +i: Nat, ls: W.Locals) -> W.Locals:
  match t:
    case Tables{+p,+c,+d0,+h0,+d1,+h1,+d2,+nodes,+symbols,+stack,+start,+count}:
      +t : Tables = Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}
      W.SetAt{11n,W.Long{S.cell(entry(t,i),0n)},W.SetAt{10n,table(t),W.SetAt{7n,W.Header{h0,table(t)},W.SetAt{9n,W.Long{Q.previous(i)},
        W.SetAt{8n,W.Record{Nat.add(d2,Nat.mul(i,114n)),0n,W.RowData{114n,held(t,i)}},W.SetAt{10n,W.Rows{d2,114n,W.Column{0n,0n,W.Word{},W.Column{16n,2n,W.Word{},W.Unknown{}}},stack},
        W.SetAt{8n,checker(1056n,t),W.SetAt{7n,W.Frame{0n},ls}}}}}}}}

# The same two kinds of visit in the inner loop. Local 10 is the function
# and 9 the next entry.
type Inner is Data:
  Enter{from: Outer}
  Back{s2: W.Slot, s8: W.Slot, s11: W.Slot, s12: W.Slot, s13: W.Slot, s14: W.Slot, s15: W.Slot, base: W.Locals}

def inner(s: Inner, +t: Tables, +i: Nat, at: Nat) -> W.Locals:
  match s:
    case Enter{o}: W.SetAt{7n,W.Flag{False{}},W.SetAt{10n,W.Long{at},looked(t,i,outer(o,t,i))}}
    case Back{s2,s8,s11,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,s11,W.SetAt{10n,W.Long{at},W.SetAt{9n,W.Long{Q.previous(i)},W.SetAt{8n,s8,
        W.SetAt{7n,W.Flag{False{}},W.SetAt{6n,W.Flag{False{}},W.SetAt{5n,W.Frame{0n},W.SetAt{4n,W.Saved{},W.SetAt{3n,W.Frame{0n},W.SetAt{2n,s2,
        W.SetAt{1n,checker(0n,t),W.SetAt{0n,program(0n,t),base}}}}}}}}}}}}}}}}

def outer_again(+ls: W.Locals) -> Outer:
  Again{W.get(ls,2n),W.get(ls,7n),W.get(ls,8n),W.get(ls,10n),W.get(ls,11n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),W.get(ls,15n),ls}

def inner_again(+ls: W.Locals) -> Inner:
  Back{W.get(ls,2n),W.get(ls,8n),W.get(ls,11n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),W.get(ls,15n),ls}

def go(code: W.Code, f: W.Flow, m: Nat) -> W.Flow:
  W.nested_within(code,f,m,120n)

# What the lookups of the inner loop leave behind, in order.
def kind(+t: Tables, ls: W.Locals) -> W.Locals:
  match t:
    case Tables{+p,+c,+d0,+h0,+d1,+h1,+d2,+nodes,+symbols,+stack,+start,+count}:
      +t : Tables = Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}
      W.SetAt{11n,table(t),W.SetAt{8n,W.Header{h0,table(t)},ls}}

def name(+t: Tables, at: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{12n,W.Long{at},kind(t,kind(t,ls))}

# The symbol a function node names, and the function that owns it.
def symbol(t: Tables, at: Nat) -> Nat:
  D.wide(S.cell(S.row_at(nodes(t),at),11n))

def owner(+t: Tables, at: Nat) -> Nat:
  S.cell(S.row_at(symbols(t),symbol(t,at)),7n)

def climbed(+t: Tables, +at: Nat, ls: W.Locals) -> W.Locals:
  match t:
    case Tables{+p,+c,+d0,+h0,+d1,+h1,+d2,+nodes,+symbols,+stack,+start,+count}:
      +t : Tables = Tables{p,c,d0,h0,d1,h1,d2,nodes,symbols,stack,start,count}
      W.SetAt{10n,W.Long{owner(t,at)},W.SetAt{12n,W.Long{symbol(t,at)},W.SetAt{13n,W.Long{at},W.SetAt{12n,table(t),W.SetAt{8n,W.Header{h0,table(t)},
        W.SetAt{11n,W.Rows{d1,112n,W.Column{56n,7n,W.Word{},W.Unknown{}},symbols},W.SetAt{8n,W.Header{h1,W.Rows{d1,112n,W.Column{56n,7n,W.Word{},W.Unknown{}},symbols}},name(t,at,ls)}}}}}}}

# The inner loop ends at a negative number, at a node that is no function
# value, or at one without a name.
type Stop is Data:
  Low{}
  Other{}
  Nameless{}

def stopped(k: Stop, +t: Tables, at: Nat, ls: W.Locals) -> W.Locals:
  match k:
    case Low{}: ls
    case Other{}: kind(t,ls)
    case Nameless{}: name(t,at,ls)

def left(depth: Nat, ls: W.Locals, held: W.Slot) -> W.Flow:
  W.Jump{depth,ls,W.Copying{W.Saved{},120n,held}}

def yes(ls: W.Locals) -> W.Locals:
  W.SetAt{2n,W.Flag{True{}},ls}

# Where the inner loop ends, for each answer of its walk.
def ended(r: E.Answer(), +t: Tables, +i: Nat, +s: Inner, +at: Nat, k: Stop) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{True{}}: left(4n,yes(inner(s,t,i,at)),held(t,i))
    case Some{False{}}: left(1n,stopped(k,t,at,inner(s,t,i,at)),held(t,i))

# The rest of a visit once its inner loop ends as a flow.
def finish(+visits: Nat, f: W.Flow, +next: W.Code, +m: Nat) -> W.Flow:
  go(W.Loop{W.End{},next},W.leave(go(A.after(63n,C.linked(C.turn(),visits)),W.leave(go(W.End{},W.leave(f),m)),m)),m)

# Where the outer loop ends: the last visit, what the frame held, and the
# visit of the inner loop that found a match.
type Last is Data:
  Last{s: Outer, i: Nat, held: W.Slot, v: Inner, j: Nat, at: Nat}

def over(r: E.Answer(), +t: Tables, l: Last) -> W.Flow:
  match r l:
    case None{} _: W.Trap{}
    case Some{True{}} Last{s,i,h,v,+j,at}: left(1n,yes(inner(v,t,j,at)),held(t,j))
    case Some{False{}} Last{s,i,h,v,j,at}: left(0n,outer(s,t,i),h)
