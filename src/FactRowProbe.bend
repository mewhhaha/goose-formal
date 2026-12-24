import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Target.bend as T
import ./FactRow.bend as Q

# The body of the function after the frame is opened.
def outer(code: W.Code) -> W.Code:
  match code:
    case W.Block{b,_}: b
    case W.Step{_,t}: outer(t)
    case W.IfVoid{_,t}: outer(t)
    case _: W.End{}

# The part after the test for a table without slots.
def hashed(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,t}: t
    case W.Step{_,t}: hashed(t)
    case W.IfVoid{_,t}: hashed(t)
    case _: W.End{}

def loop(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Loop{b,_},_}: b
    case W.Step{_,t}: loop(t)
    case W.Call{_,_,_,t}: loop(t)
    case _: W.End{}

# The code after a probe that found a free slot.
def insertion(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Loop{_,_},t}: t
    case W.Step{_,t}: insertion(t)
    case W.Call{_,_,_,t}: insertion(t)
    case _: W.End{}

def ops() -> W.Code:
  loop(hashed(outer(T.code())))

type Memory is Data:
  At{r: Nat, d0: Nat, d1: Nat, d2: Nat}

def fields(t: Q.Facts, mem: Memory) -> W.Slot:
  match t mem:
    case Q.Facts{xs,ys,zs,n,o} At{r,d0,d1,d2}:
      W.Entry{3n,3n,W.Rows{d0,16n,W.SliceAt{3n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Dword{},W.Unknown{}}}},xs},
        W.Entry{19n,5n,W.Rows{d1,16n,W.SliceAt{19n,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Dword{},W.Column{12n,2n,W.Dword{},W.Unknown{}}}}},ys},
        W.Entry{27n,6n,W.Rows{d2,4n,W.SliceAt{27n,W.Column{0n,0n,W.Dword{},W.Unknown{}}},zs},
        W.Entry{84n,15n,W.Long{n},W.Entry{100n,17n,W.Flag{o},W.Unknown{}}}}}}

def owner(+t: Q.Facts, +mem: Memory) -> W.Slot:
  match mem:
    case At{+r,+d0,+d1,+d2}: W.Owned{0n,W.Mutable{r,0n,fields(t,At{r,d0,d1,d2})}}

def state(t: Q.Facts, mem: Memory) -> W.State:
  W.Stores{W.Editing{W.Saved{},fields(t,mem)},W.Copying{W.Saved{},16n,W.Unknown{}}}

# The locals at the start of a visit.
def ready(+o: W.Slot, +k: Q.Sought, +m: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  match k:
    case Q.Sought{a,f,c}:
      W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.Long{i},W.SetAt{9n,W.Long{m},W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
        W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Frame{0n},W.SetAt{3n,W.Full32{c},W.SetAt{2n,W.Full32{f},W.SetAt{1n,W.Long{a},W.SetAt{0n,o,ls}}}}}}}}}}}}

def run(+code: W.Code, f: W.Flow, +m: Nat, +v: Nat) -> W.Flow:
  W.dispatch(~W.mixed_advance,~W.mixed_loop,~W.ordinary_call,code,f,m,v,10n,W.allowance(T.code()))

def close(code: W.Code) -> W.Code:
  match code:
    case W.Block{_,t}: t
    case W.Step{_,t}: close(t)
    case W.IfVoid{_,t}: close(t)
    case _: W.End{}

# The rest of the function after the loop was left.
def after(f: W.Flow, +m: Nat, +v: Nat) -> S.Value:
  W.observe_stores(run(close(T.code()),W.leave(run(insertion(hashed(outer(T.code()))),W.leave(f),m,v)),m,v))

def visited(+ls: W.Locals, st: W.State, +m: Nat) -> W.Flow:
  W.drive(~W.mixed_advance,~W.link_loop,ops(),W.Run{ls,W.EmptyStack{},st},m,10n,10n,W.allowance(ops()))

def spin(n: Nat, +ls: W.Locals, st: W.State, +m: Nat, +v: Nat) -> S.Value:
  match n:
    case 0n: S.Fault{}
    case 1n+j: after(W.mixed_rounds(j,ops(),visited(ls,st,m),m),m,v)

# What the program answers for each way to leave a visit.
def exits(f: W.Flow, +n: Nat, +m: Nat, +v: Nat) -> S.Value:
  match f:
    case W.Fork{b,yes,no}: S.choose(S.bit(b),exits(yes,n,m,v),exits(no,n,m,v))
    case W.Jump{0n,ls,st}: spin(n,W.prefix(12n,ls),st,m,v)
    case W.Jump{1n+d,ls,st}: after(W.Jump{d,ls,st},m,v)
    case other: after(other,m,v)

def forked(n: Nat, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat, +v: Nat) ->
  {after(W.mixed_rounds(n,ops(),W.Fork{b,yes,no},m),m,v) ==
   S.choose(S.bit(b),after(W.mixed_rounds(n,ops(),yes,m),m,v),after(W.mixed_rounds(n,ops(),no,m),m,v)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def jumped(n: Nat, +ls: W.Locals, +st: W.State, +m: Nat, +v: Nat) ->
  {after(W.mixed_rounds(n,ops(),W.Jump{0n,ls,st},m),m,v) == spin(n,W.prefix(12n,ls),st,m,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def other(n: Nat, +d: Nat, +ls: W.Locals, +st: W.State, +m: Nat, +v: Nat) ->
  {after(W.mixed_rounds(n,ops(),W.Jump{1n+d,ls,st},m),m,v) == after(W.Jump{d,ls,st},m,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def ran(n: Nat, +ls: W.Locals, +s: W.Stack, +st: W.State, +m: Nat, +v: Nat) ->
  {after(W.mixed_rounds(n,ops(),W.Run{ls,s,st},m),m,v) == after(W.Run{ls,s,st},m,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def exited(n: Nat, +s: W.Slot, +st: W.State, +m: Nat, +v: Nat) ->
  {after(W.mixed_rounds(n,ops(),W.Exited{s,st},m),m,v) == after(W.Exited{s,st},m,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def trapped(n: Nat, +m: Nat, +v: Nat) -> {after(W.mixed_rounds(n,ops(),W.Trap{},m),m,v) == S.Fault{} : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

def left(f: W.Flow, +n: Nat, +m: Nat, +v: Nat) ->
  {after(W.mixed_rounds(n,ops(),f,m),m,v) == exits(f,n,m,v) : S.Value}:
  match f:
    case W.Fork{+b,+yes,+no}:
      +l = after(W.mixed_rounds(n,ops(),yes,m),m,v)
      %left(yes,n,m,v) : {after(W.mixed_rounds(n,ops(),W.Fork{b,yes,no},m),m,v) == S.choose(S.bit(b),_,exits(no,n,m,v)) : S.Value}
      %left(no,n,m,v) : {after(W.mixed_rounds(n,ops(),W.Fork{b,yes,no},m),m,v) == S.choose(S.bit(b),l,_) : S.Value}
      forked(n,b,yes,no,m,v)
    case W.Jump{0n,ls,st}: jumped(n,ls,st,m,v)
    case W.Jump{1n+d,ls,st}: other(n,d,ls,st,m,v)
    case W.Run{ls,s,st}: ran(n,ls,s,st,m,v)
    case W.Exited{s,st}: exited(n,s,st,m,v)
    case W.Trap{}: trapped(n,m,v)

def rounds(n: Nat, +t: Q.Facts, +mem: Memory, +k: Q.Sought, +mask: Nat, i: Nat, +ls: W.Locals, +m: Nat, +v: Nat) -> S.Value:
  spin(n,ready(owner(t,mem),k,mask,i,ls),state(t,mem),m,v)
