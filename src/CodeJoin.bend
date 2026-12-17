import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

# Concatenation is structural. It never descends into a block, a
# callee, or the arms of a conditional.
# Split a straight-line prefix at a top-level conditional. Conditional
# code can occur in an enclosed body or an arbitrary continuation.
# A caller of compose must still match emit(prefix,tail) to its quote.
type Item is Data:
  PlainOp{i: W.Instr}
  EnterBlock{b: W.Code}
  EnterLoop{b: W.Code}
  DirectCall{i: W.Immediate,n: Nat,b: W.Code}

type Prefix is Data:
  DonePrefix{}
  MorePrefix{x: Item,xs: Prefix}

def prefix(c: W.Code) -> Prefix:
  match c:
    case W.Step{i,t}: MorePrefix{PlainOp{i},prefix(t)}
    case W.Block{b,t}: MorePrefix{EnterBlock{b},prefix(t)}
    case W.Loop{b,t}: MorePrefix{EnterLoop{b},prefix(t)}
    case W.Call{i,n,b,t}: MorePrefix{DirectCall{i,n,b},prefix(t)}
    case _: DonePrefix{}

def first(c: Item,tail: W.Code) -> W.Code:
  match c:
    case PlainOp{i}: W.Step{i,tail}
    case EnterBlock{b}: W.Block{b,tail}
    case EnterLoop{b}: W.Loop{b,tail}
    case DirectCall{i,n,b}: W.Call{i,n,b,tail}

def emit(p: Prefix,tail: W.Code) -> W.Code:
  match p:
    case DonePrefix{}: tail
    case MorePrefix{x,xs}: first(x,emit(xs,tail))

def stop(+c: W.Code,m: Nat) -> {W.Trap{} == W.exec(c,W.Trap{},m) : W.Flow}:
  match c:
    case W.End{}: {==}
    case W.Step{i,t}: {==}
    case W.Block{a,t}: {==}
    case W.Loop{a,t}: {==}
    case W.Call{i,n,b,t}: {==}
    case W.IfVoid{a,t}: {==}
    case W.IfElse{a,b,t}: {==}
    case W.If64{a,b,t}: {==}
    case W.If32{a,b,t}: {==}

def jump(+c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State) ->
  {W.Jump{d,ls,st} == W.exec(c,W.Jump{d,ls,st},m) : W.Flow}:
  match c:
    case W.End{}: {==}
    case W.Step{i,t}: {==}
    case W.Block{a,t}: {==}
    case W.Loop{a,t}: {==}
    case W.Call{i,n,b,t}: {==}
    case W.IfVoid{a,t}: {==}
    case W.IfElse{a,b,t}: {==}
    case W.If64{a,b,t}: {==}
    case W.If32{a,b,t}: {==}

def exit(+c: W.Code,m: Nat,+v: W.Slot,+st: W.State) ->
  {W.Exited{v,st} == W.exec(c,W.Exited{v,st},m) : W.Flow}:
  match c:
    case W.End{}: {==}
    case W.Step{i,t}: {==}
    case W.Block{a,t}: {==}
    case W.Loop{a,t}: {==}
    case W.Call{i,n,b,t}: {==}
    case W.IfVoid{a,t}: {==}
    case W.IfElse{a,b,t}: {==}
    case W.If64{a,b,t}: {==}
    case W.If32{a,b,t}: {==}

def end(+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(t,f,m) == W.exec(t,W.exec(W.End{},f,m),m) : W.Flow}:
  %Equal.sym(W.Flow,W.exec(W.End{},f,m),f,F.end_in(f,m,W.scratch())) :
    {W.exec(t,f,m) == W.exec(t,_,m) : W.Flow}
  {==}

def simple(+c: Item,+t: W.Code,+m: Nat,+ls: W.Locals,+s: W.Stack,+st: W.State) ->
  {W.exec(first(c,t),W.Run{ls,s,st},m) ==
   W.exec(t,W.exec(first(c,W.End{}),W.Run{ls,s,st},m),m) : W.Flow}:
  match c s:
    case PlainOp{i} s: end(t,W.step(i,s,ls,st,m),m)
    case EnterBlock{a} s:
      end(t,W.restore(s,W.leave(W.exec(a,W.Run{ls,W.EmptyStack{},st},m))),m)
    case DirectCall{_,+n,+a} +s:
      +q = W.invoke(a,n,s,st,W.shared(ls))
      called = W.machine(~W.bounded,a,W.call_entry(q,10n),m,W.call_limit(q,10n,10n),10n,W.unallocated(q,W.scratch()))
      end(t,W.restore(W.pending(n,s),W.return_to(q,called,ls)),m)
    case EnterLoop{+a} W.EmptyStack{}:
      end(t,W.bounded(a,ls,st,W.exec(a,W.Run{ls,W.EmptyStack{},st},m),m,10n),m)
    case EnterLoop{_} W.Push{_,_}: stop(t,m)

def split(+b: Bool,+x: W.Flow,+y: W.Flow,+whole: W.Code,+p: W.Code,+t: W.Code,+m: Nat,
          left: {W.exec(whole,x,m) == W.exec(t,W.exec(p,x,m),m) : W.Flow},
          right: {W.exec(whole,y,m) == W.exec(t,W.exec(p,y,m),m) : W.Flow}) ->
  {W.exec(whole,W.Fork{b,x,y},m) == W.exec(t,W.exec(p,W.Fork{b,x,y},m),m) : W.Flow}:
  +f : W.Flow = W.Fork{b,x,y}
  +lhs = W.exec(whole,f,m)
  +a = W.exec(p,x,m)
  +d = W.exec(p,y,m)
  +rhs : W.Flow = W.Fork{b,W.exec(t,a,m),W.exec(t,d,m)}
  %Equal.sym(W.Flow,W.exec(p,f,m),W.Fork{b,a,d},F.split(p,b,x,y,m)) :
    {lhs == W.exec(t,_,m) : W.Flow}
  %Equal.sym(W.Flow,W.exec(t,W.Fork{b,a,d},m),rhs,F.split(t,b,a,d,m)) :
    {lhs == _ : W.Flow}
  %left : {lhs == W.Fork{b,_,W.exec(t,d,m)} : W.Flow}
  %right : {lhs == W.Fork{b,W.exec(whole,x,m),_} : W.Flow}
  F.split(whole,b,x,y,m)

def single(+c: Item,+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(first(c,t),f,m) == W.exec(t,W.exec(first(c,W.End{}),f,m),m) : W.Flow}:
  match f:
    case W.Fork{b,+x,+y}:
      split(b,x,y,first(c,t),first(c,W.End{}),t,m,single(c,t,x,m),single(c,t,y,m))
    case W.Run{ls,s,st}: simple(c,t,m,ls,s,st)
    case W.Trap{}:
      %stop(first(c,W.End{}),m) : {W.exec(first(c,t),W.Trap{},m) == W.exec(t,_,m) : W.Flow}
      %stop(first(c,t),m) : {_ == W.exec(t,W.Trap{},m) : W.Flow}
      stop(t,m)
    case W.Jump{+d,+ls,+st}:
      +j : W.Flow = W.Jump{d,ls,st}
      %jump(first(c,W.End{}),m,d,ls,st) : {W.exec(first(c,t),j,m) == W.exec(t,_,m) : W.Flow}
      %jump(first(c,t),m,d,ls,st) : {_ == W.exec(t,j,m) : W.Flow}
      jump(t,m,d,ls,st)
    case W.Exited{+v,+st}:
      +j : W.Flow = W.Exited{v,st}
      %exit(first(c,W.End{}),m,v,st) : {W.exec(first(c,t),j,m) == W.exec(t,_,m) : W.Flow}
      %exit(first(c,t),m,v,st) : {_ == W.exec(t,j,m) : W.Flow}
      exit(t,m,v,st)

def compose(+p: Prefix,+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(emit(p,t),f,m) == W.exec(t,W.exec(emit(p,W.End{}),f,m),m) : W.Flow}:
  match p:
    case DonePrefix{}: end(t,f,m)
    case MorePrefix{+x,+xs}:
      +next = W.exec(first(x,W.End{}),f,m)
      +a = emit(xs,W.End{})
      +b = emit(xs,t)
      %Equal.sym(W.Flow,W.exec(first(x,b),f,m),W.exec(b,next,m),single(x,b,f,m)) :
        {_ == W.exec(t,W.exec(first(x,a),f,m),m) : W.Flow}
      %Equal.sym(W.Flow,W.exec(first(x,a),f,m),W.exec(a,next,m),single(x,a,f,m)) :
        {W.exec(b,next,m) == W.exec(t,_,m) : W.Flow}
      compose(xs,t,next,m)
