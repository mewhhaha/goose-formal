import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CodeSplit.bend as A
import ./BINDINGS.bend as B
import ./EffectSpec.bend as E
import ./EffectCode.bend as C
import ./IntervalSpec.bend as I
import ./IntervalFrame.bend as H
import ./IntervalWasm.bend as X
import ./Cursor32.bend as D

def run(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

# The caller's record and its five tables.
type Tables is Data:
  Tables{at: Nat, d0: Nat, d1: Nat, d2: Nat, d3: Nat, d4: Nat, roots: List<&2,List<&2,Nat>>, sets: List<&2,List<&2,Nat>>, xs: List<&2,List<&2,Nat>>,
    cs: List<&2,List<&2,Nat>>, frames: List<&2,List<&2,Nat>>}

def roots(c: Tables) -> List<&2,List<&2,Nat>>:
  match c:
    case Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}: roots

def sets(c: Tables) -> List<&2,List<&2,Nat>>:
  match c:
    case Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}: sets

def alternatives(c: Tables) -> List<&2,List<&2,Nat>>:
  match c:
    case Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}: xs

def cells(c: Tables) -> List<&2,List<&2,Nat>>:
  match c:
    case Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}: cs

def frames(c: Tables) -> List<&2,List<&2,Nat>>:
  match c:
    case Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}: frames

def record(at: Nat, c: Tables) -> W.Slot:
  match c:
    case Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}:
      W.Record{r,at,W.Cell{64n,W.Inline{W.Rows{d0,63n,W.Column{4n,1n,W.Dword{},W.Unknown{}},roots}},
        W.Cell{160n,W.Inline{W.Rows{d1,37n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}},sets}},
        W.Cell{184n,W.Inline{W.Rows{d2,27n,W.Column{0n,0n,W.Dword{},W.Column{16n,4n,W.Dword{},W.Unknown{}}},xs}},
        W.Cell{208n,W.Inline{W.Rows{d3,59n,W.Column{13n,4n,W.Dword{},W.Column{51n,18n,W.Dword{},W.Unknown{}}},cs}},
        W.Cell{256n,W.Inline{W.Rows{d4,704n,W.Column{172n,16n,W.Word{},W.Unknown{}},frames}},W.Unknown{}}}}}}}

# The locals of the outer loop on its first visit, and after a backedge.
# Local 5 is the alternative, 2 the frame, 4 the stack pointer.
type Outer is Data:
  First{s8: W.Slot, t5: W.Slot, s1: W.Slot}
  Again{s1: W.Slot, s3: W.Slot, s6: W.Slot, s7: W.Slot, s8: W.Slot, s9: W.Slot, s10: W.Slot, s11: W.Slot, s12: W.Slot, s13: W.Slot, s14: W.Slot, s15: W.Slot, base: W.Locals}

def outer(s: Outer, p: W.Slot, frame: Nat, i: Nat) -> W.Locals:
  match s:
    case First{s8,t5,s1}:
      W.SetAt{5n,W.Full32{i},W.SetAt{8n,s8,W.SetAt{5n,t5,W.SetAt{4n,W.Saved{},W.SetAt{2n,W.Long{frame},W.SetAt{1n,s1,W.SetAt{0n,p,W.BaseLocals{}}}}}}}}
    case Again{s1,s3,s6,s7,s8,s9,s10,s11,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,s11,W.SetAt{10n,s10,W.SetAt{9n,s9,W.SetAt{8n,s8,
        W.SetAt{7n,s7,W.SetAt{6n,s6,W.SetAt{5n,W.Full32{i},W.SetAt{4n,W.Saved{},W.SetAt{3n,s3,W.SetAt{2n,W.Long{frame},
        W.SetAt{1n,s1,W.SetAt{0n,p,base}}}}}}}}}}}}}}}}

def abi(c: Tables) -> B.ABI:
  match c:
    case Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}:
      B.Memory{r,d1,d2,W.Inline{W.Rows{d0,63n,W.Column{4n,1n,W.Dword{},W.Unknown{}},roots}},W.Column{16n,4n,W.Dword{},W.Unknown{}},
        W.Cell{208n,W.Inline{W.Rows{d3,59n,W.Column{13n,4n,W.Dword{},W.Column{51n,18n,W.Dword{},W.Unknown{}}},cs}},
        W.Cell{256n,W.Inline{W.Rows{d4,704n,W.Column{172n,16n,W.Word{},W.Unknown{}},frames}},W.Unknown{}}}}

# What the row of an alternative, its root and the frame leave behind.
def chosen(c: Tables, i: Nat, root: Nat, ls: W.Locals) -> W.Locals:
  match c:
    case Tables{+r,+d0,+d1,+d2,+d3,+d4,+roots,+sets,+xs,+cs,+frames}:
      W.SetAt{6n,W.Full32{root},W.SetAt{9n,W.Long{D.wide(i)},W.SetAt{8n,W.Rows{d2,27n,W.Column{0n,0n,W.Dword{},W.Column{16n,4n,W.Dword{},W.Unknown{}}},xs},
        W.SetAt{6n,record(184n,Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}),ls}}}}

def rooted(c: Tables, root: Nat, ls: W.Locals) -> W.Locals:
  match c:
    case Tables{+r,+d0,+d1,+d2,+d3,+d4,+roots,+sets,+xs,+cs,+frames}:
      W.SetAt{9n,W.Long{D.wide(root)},W.SetAt{8n,W.Rows{d0,63n,W.Column{4n,1n,W.Dword{},W.Unknown{}},roots},
        W.SetAt{7n,record(64n,Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}),ls}}}

def framed(c: Tables, i: Nat, ls: W.Locals) -> W.Locals:
  match c:
    case Tables{+r,+d0,+d1,+d2,+d3,+d4,+roots,+sets,+xs,+cs,+frames}:
      W.SetAt{8n,W.Long{i},W.SetAt{8n,W.Rows{d4,704n,W.Column{172n,16n,W.Word{},W.Unknown{}},frames},
        W.SetAt{7n,record(256n,Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}),ls}}}

# The same two kinds of visit in the inner loop. Local 8 is the cell and
# 6 the root.
type Inner is Data:
  Enter{from: Outer}
  Back{s1: W.Slot, s3: W.Slot, s7: W.Slot, s9: W.Slot, s10: W.Slot, s11: W.Slot, s12: W.Slot, s13: W.Slot, s14: W.Slot, s15: W.Slot, base: W.Locals}

def inner(s: Inner, +c: Tables, frame: Nat, +i: Nat, +root: Nat, j: Nat) -> W.Locals:
  match s:
    case Enter{o}: framed(c,j,rooted(c,root,chosen(c,i,root,outer(o,record(0n,c),frame,i))))
    case Back{s1,s3,s7,s9,s10,s11,s12,s13,s14,s15,base}:
      W.SetAt{15n,s15,W.SetAt{14n,s14,W.SetAt{13n,s13,W.SetAt{12n,s12,W.SetAt{11n,s11,W.SetAt{10n,s10,W.SetAt{9n,s9,W.SetAt{8n,W.Long{j},
        W.SetAt{7n,s7,W.SetAt{6n,W.Full32{root},W.SetAt{5n,W.Full32{i},W.SetAt{4n,W.Saved{},W.SetAt{3n,s3,W.SetAt{2n,W.Long{frame},
        W.SetAt{1n,s1,W.SetAt{0n,record(0n,c),base}}}}}}}}}}}}}}}}

def outer_again(+ls: W.Locals) -> Outer:
  Again{W.get(ls,1n),W.get(ls,3n),W.get(ls,6n),W.get(ls,7n),W.get(ls,8n),W.get(ls,9n),W.get(ls,10n),W.get(ls,11n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),W.get(ls,15n),ls}

def inner_again(+ls: W.Locals) -> Inner:
  Back{W.get(ls,1n),W.get(ls,3n),W.get(ls,7n),W.get(ls,9n),W.get(ls,10n),W.get(ls,11n),W.get(ls,12n),W.get(ls,13n),W.get(ls,14n),W.get(ls,15n),ls}

# The row of a cell, which stays in local 7 across the call.
def looked(c: Tables, +j: Nat, ls: W.Locals) -> W.Locals:
  match c:
    case Tables{+r,+d0,+d1,+d2,+d3,+d4,+roots,+sets,+xs,+cs,+frames}:
      +row = S.row_at(cs,j)
      W.SetAt{7n,W.Record{Nat.add(d3,Nat.mul(j,59n)),0n,W.RowData{59n,W.Cell{13n,W.Full32{S.cell(row,4n)},W.Cell{51n,W.Full32{S.cell(row,18n)},W.Unknown{}}}}},
        W.SetAt{9n,W.Rows{d3,59n,W.Column{13n,4n,W.Dword{},W.Column{51n,18n,W.Dword{},W.Unknown{}}},cs},
        W.SetAt{7n,record(208n,Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}),ls}}}

def stopped(ls: W.Locals) -> W.Flow:
  W.Jump{1n,ls,W.Plain{W.Saved{}}}

# The search of one cell, and what the walk does with its answer.
def called(+search: W.Code, +c: Tables, +root: Nat, +j: Nat, base: W.Locals, +m: Nat) -> W.Flow:
  W.nested_exec(search,H.run(H.params(False{},record(0n,c),W.Long{D.wide(S.cell(S.row_at(cells(c),j),4n))},W.Long{D.wide(root)},base)),m)

def answered(+search: W.Code, f: W.Flow, ls: W.Locals, +next: W.Code, +m: Nat) -> W.Flow:
  W.nested_exec(W.rewind(A.after(33n,C.paced(C.step(),0n,0n,search)),next),
    W.leave(W.nested_exec(A.after(15n,C.paced(C.query(),0n,0n,search)),W.resume(f,ls),m)),m)

def there(c: Tables, j: Nat) -> Nat:
  D.wide(S.cell(S.row_at(cells(c),j),18n))

# A hit leaves both loops with a true answer in local 3.
def hit(ls: W.Locals) -> W.Flow:
  W.Jump{5n,W.SetAt{3n,W.Flag{True{}},ls},W.Plain{W.Saved{}}}

def beyond(+c: Tables, +j: Nat, ls: W.Locals) -> Inner:
  inner_again(W.SetAt{8n,W.Long{there(c,j)},looked(c,j,ls)})

# Where the inner loop ends, for each answer of its walk.
def ended(r: E.Answer(), +c: Tables, +s: Inner, +frame: Nat, +i: Nat, +root: Nat, +j: Nat) -> W.Flow:
  match r:
    case None{}: W.Trap{}
    case Some{True{}}: hit(looked(c,j,inner(s,c,frame,i,root,j)))
    case Some{False{}}: stopped(inner(s,c,frame,i,root,j))

def following(c: Tables, i: Nat) -> Nat:
  S.cell(S.row_at(alternatives(c),D.wide(i)),4n)

# The locals once the next alternative is read.
def advanced(c: Tables, +i: Nat, ls: W.Locals) -> W.Locals:
  match c:
    case Tables{+r,+d0,+d1,+d2,+d3,+d4,+roots,+sets,+xs,+cs,+frames}:
      W.SetAt{5n,W.Full32{S.cell(S.row_at(xs,D.wide(i)),4n)},W.SetAt{9n,W.Long{D.wide(i)},
        W.SetAt{8n,W.Rows{d2,27n,W.Column{0n,0n,W.Dword{},W.Column{16n,4n,W.Dword{},W.Unknown{}}},xs},
        W.SetAt{6n,record(184n,Tables{r,d0,d1,d2,d3,d4,roots,sets,xs,cs,frames}),ls}}}}

# The rest of an alternative, after the inner loop.
def left(+visits: Nat, +search: W.Code, f: W.Flow, +next: W.Code, +m: Nat) -> W.Flow:
  W.nested_exec(W.rewind(A.after(42n,C.paced(C.turn(),visits,0n,search)),next),
    W.leave(W.nested_exec(A.after(44n,C.paced(C.choice(),visits,0n,search)),W.leave(W.nested_exec(W.End{},W.leave(f),m)),m)),m)

def met(ls: W.Locals) -> W.Flow:
  W.Jump{2n,ls,W.Plain{W.Saved{}}}

# Where the outer loop ends, for each answer of its walk.
type Last is Data:
  Last{from: Outer, i: Nat, within: Inner, at: Nat, root: Nat, j: Nat}

def over(r: E.Answer(), +c: Tables, +frame: Nat, l: Last) -> W.Flow:
  match r l:
    case None{} _: W.Trap{}
    case Some{True{}} Last{s,i,t,k,root,+j}: met(W.SetAt{3n,W.Flag{True{}},looked(c,j,inner(t,c,frame,k,root,j))})
    case Some{False{}} Last{s,i,t,k,root,j}: stopped(outer(s,record(0n,c),frame,i))
