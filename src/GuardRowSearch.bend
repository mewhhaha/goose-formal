import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./Wasm.bend as W
import ./Iteration.bend as I
import ./Target.bend as T
import ./PrefixSearch.bend as P
import ./GuardRow.bend as Q

# The loop that looks for an equal guard. It runs before the first write
# on the receiver as a read-only function would see it.
def loop(code: W.Code) -> W.Code:
  match code:
    case W.Loop{b,_}: b
    case W.Step{_,t}: loop(t)
    case W.Call{_,_,_,t}: loop(t)
    case W.Block{W.Loop{b,_},_}: b
    case W.Block{_,t}: loop(t)
    case _: W.End{}

def body(code: W.Code) -> W.Code:
  match code:
    case W.Block{b,_}: b
    case W.Step{_,t}: body(t)
    case W.IfVoid{_,t}: body(t)
    case _: W.End{}

def ops() -> W.Code:
  loop(body(T.code()))

def columns() -> W.Slot:
  W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Boolean{},W.Column{17n,3n,W.Word{},W.Column{25n,4n,W.Word{},W.Column{33n,5n,W.Boolean{},W.Column{34n,6n,W.Boolean{},W.Unknown{}}}}}}}}

type Memory is Data:
  At{record: Nat, data: Nat, header: Nat}

def cells(+xs: List<&2,List<&2,Nat>>, n: Nat, mem: Memory) -> W.Slot:
  match mem:
    case At{r,p,h}: W.Entry{0n,0n,W.Header{h,W.Rows{p,35n,W.Reserved{columns()},xs}},W.Entry{52n,13n,W.Long{n},W.Unknown{}}}

def owner(+xs: List<&2,List<&2,Nat>>, +n: Nat, +mem: Memory) -> W.Slot:
  match mem:
    case At{+r,+p,+h}: W.Record{r,0n,W.frozen(cells(xs,n,At{r,p,h}),xs)}

# The locals at the start of a visit.
def ready(+r: W.Slot, +n: Nat, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{17n,W.get(ls,17n),W.SetAt{16n,W.Long{n},W.SetAt{15n,W.Long{i},W.SetAt{14n,W.get(ls,14n),W.SetAt{13n,W.get(ls,13n),W.SetAt{12n,W.get(ls,12n),
    W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.Long{s},W.SetAt{4n,W.Long{a},W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.Long{f},W.SetAt{1n,W.Long{k},W.SetAt{0n,r,ls}}}}}}}}}}}}}}}}}}

# The locals after a visit has read its row and found it different.
def seen(+r: W.Slot, +i: Nat, +ls: W.Locals) -> W.Locals:
  match r:
    case W.Record{_,_,W.Cell{_,W.Header{h,W.Rows{+p,+stride,+cols,+xs}},_}}:
      W.SetAt{15n,W.Long{D.next(i)},W.SetAt{11n,W.row_pointer(p,stride,cols,xs,i),W.SetAt{18n,W.Rows{p,stride,cols,xs},
        W.SetAt{11n,W.Header{h,W.Rows{p,stride,cols,xs}},W.SetAt{17n,W.Long{i},ls}}}}}
    case _: ls

# The loop leaves at its end without a match, or leaves the function's
# outer block with one.
def out(f: W.Flow, +miss: S.Value, +hit: S.Value) -> S.Value:
  match f:
    case W.Jump{0n,_,end}: Bool.pick(S.Value,W.untouched(end),miss,S.Fault{})
    case W.Jump{1n,_,end}: Bool.pick(S.Value,W.untouched(end),hit,S.Fault{})
    case W.Fork{b,yes,no}: S.choose(S.bit(b),out(yes,miss,hit),out(no,miss,hit))
    case _: S.Fault{}

def rounds(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +m: Nat, i: Nat, +ls: W.Locals, miss: S.Value, hit: S.Value) -> S.Value:
  out(I.run(n,ops(),ready(owner(xs,limit,mem),limit,k,f,a,s,i,ls),m),miss,hit)

def turn(past: Cmp, order: Cmp, e0: Bool, e1: Bool, e2: Bool, e3: Bool, +miss: S.Value, +next: S.Value, hit: S.Value) -> S.Value:
  +order = order
  S.choose(S.bit(Cmp.is_ge(past)),miss,S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Bool.not(e0)),next,S.choose(S.bit(Bool.not(e1)),next,S.choose(S.bit(Bool.not(e2)),next,S.choose(S.bit(Bool.not(e3)),next,hit)))),S.Fault{})))

def visit(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +i: Nat, +miss: S.Value, +next: S.Value, +hit: S.Value) -> S.Value:
  +row = S.row_at(xs,i)
  turn(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),k),Nat.is_eq(S.cell(row,1n),f),Nat.is_eq(S.cell(row,3n),a),Nat.is_eq(S.cell(row,4n),s),miss,next,hit)

def exhausted(+xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +m: Nat, +i: Nat, +ls: W.Locals, +miss: S.Value, +hit: S.Value) ->
  {rounds(0n,xs,limit,mem,k,f,a,s,m,i,ls,miss,hit) == visit(xs,limit,k,f,a,s,i,miss,S.Fault{},hit) : S.Value}:
  match mem:
    case At{r,p,h}: {==}

def advance(+n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +m: Nat, +i: Nat, +ls: W.Locals, +miss: S.Value, +hit: S.Value) ->
  {rounds(1n+n,xs,limit,mem,k,f,a,s,m,i,ls,miss,hit) == visit(xs,limit,k,f,a,s,i,miss,
    rounds(n,xs,limit,mem,k,f,a,s,m,D.next(i),seen(owner(xs,limit,mem),i,ready(owner(xs,limit,mem),limit,k,f,a,s,i,ls)),miss,hit),hit) : S.Value}:
  match mem:
    case At{r,p,h}: {==}

def settled(past: Cmp, order: Cmp, e0: Bool, e1: Bool, e2: Bool, e3: Bool, +more: S.Value, +miss: S.Value, +hit: S.Value) ->
  {turn(past,order,e0,e1,e2,e3,miss,S.choose(more,hit,miss),hit) ==
   S.choose(S.choose(S.bit(Cmp.is_lt(past)),P.decide(Cmp.is_lt(order),Bool.and(e0,Bool.and(e1,Bool.and(e2,e3))),more),S.bit(False{})),hit,miss) : S.Value}:
  match past order e0 e1 e2 e3:
    case EQ{} _ _ _ _ _: {==}
    case GT{} _ _ _ _ _: {==}
    case LT{} EQ{} _ _ _ _: {==}
    case LT{} GT{} _ _ _ _: {==}
    case LT{} LT{} False{} _ _ _: {==}
    case LT{} LT{} True{} False{} _ _: {==}
    case LT{} LT{} True{} True{} False{} _: {==}
    case LT{} LT{} True{} True{} True{} False{}: {==}
    case LT{} LT{} True{} True{} True{} True{}: {==}

# Any locals that keep the arguments and the index give the same answer.
def run(n: Nat, +xs: List<&2,List<&2,Nat>>, +limit: Nat, +mem: Memory, +k: Nat, +f: Nat, +a: Nat, +s: Nat, +m: Nat, +i: Nat, +ls: W.Locals, +miss: S.Value, +hit: S.Value) ->
  {rounds(n,xs,limit,mem,k,f,a,s,m,i,ls,miss,hit) == S.choose(P.find(Q.rule(),1n+n,S.Modulo{m},xs,limit,[k,f,a,s],i),hit,miss) : S.Value}:
  match n:
    case 0n:
      +row = S.row_at(xs,i)
      %settled(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),k),Nat.is_eq(S.cell(row,1n),f),Nat.is_eq(S.cell(row,3n),a),Nat.is_eq(S.cell(row,4n),s),S.Fault{},miss,hit) :
        {rounds(0n,xs,limit,mem,k,f,a,s,m,i,ls,miss,hit) == _ : S.Value}
      exhausted(xs,limit,mem,k,f,a,s,m,i,ls,miss,hit)
    case 1n+ +j:
      +row = S.row_at(xs,i)
      +r = owner(xs,limit,mem)
      +more = P.find(Q.rule(),1n+j,S.Modulo{m},xs,limit,[k,f,a,s],D.next(i))
      %settled(Z.compare(i,limit),Nat.cmp(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),k),Nat.is_eq(S.cell(row,1n),f),Nat.is_eq(S.cell(row,3n),a),Nat.is_eq(S.cell(row,4n),s),more,miss,hit) :
        {rounds(1n+j,xs,limit,mem,k,f,a,s,m,i,ls,miss,hit) == _ : S.Value}
      %run(j,xs,limit,mem,k,f,a,s,m,D.next(i),seen(r,i,ready(r,limit,k,f,a,s,i,ls)),miss,hit) :
        {rounds(1n+j,xs,limit,mem,k,f,a,s,m,i,ls,miss,hit) == visit(xs,limit,k,f,a,s,i,miss,_,hit) : S.Value}
      advance(j,xs,limit,mem,k,f,a,s,m,i,ls,miss,hit)
