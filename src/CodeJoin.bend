import Base
import ./Wasm.bend as W

# Concatenation is structural. It never descends into a block, a
# callee, or the arms of a conditional.
# A conditional contributes one item with its original arms, so the
# tail starts after the operands are restored and its label is left.
# A caller of compose must still match emit(prefix,tail) to its quote.
type Item is Data:
  PlainOp{i: W.Instr}
  EnterBlock{b: W.Code}
  EnterLoop{b: W.Code}
  DirectCall{i: W.Immediate,n: Nat,b: W.Code}
  EnterIf32{a: W.Code,b: W.Code}
  EnterIf64{a: W.Code,b: W.Code}
  EnterIfElse{a: W.Code,b: W.Code}
  EnterIfVoid{a: W.Code}

type Prefix is Data:
  DonePrefix{}
  MorePrefix{x: Item,xs: Prefix}

def prefix(c: W.Code) -> Prefix:
  match c:
    case W.Step{i,t}: MorePrefix{PlainOp{i},prefix(t)}
    case W.Block{b,t}: MorePrefix{EnterBlock{b},prefix(t)}
    case W.Loop{b,t}: MorePrefix{EnterLoop{b},prefix(t)}
    case W.Call{i,n,b,t}: MorePrefix{DirectCall{i,n,b},prefix(t)}
    case W.If32{a,b,t}: MorePrefix{EnterIf32{a,b},prefix(t)}
    case W.If64{a,b,t}: MorePrefix{EnterIf64{a,b},prefix(t)}
    case W.IfElse{a,b,t}: MorePrefix{EnterIfElse{a,b},prefix(t)}
    case W.IfVoid{a,t}: MorePrefix{EnterIfVoid{a},prefix(t)}
    case W.End{}: DonePrefix{}

def first(c: Item,tail: W.Code) -> W.Code:
  match c:
    case PlainOp{i}: W.Step{i,tail}
    case EnterBlock{b}: W.Block{b,tail}
    case EnterLoop{b}: W.Loop{b,tail}
    case DirectCall{i,n,b}: W.Call{i,n,b,tail}
    case EnterIf32{a,b}: W.If32{a,b,tail}
    case EnterIf64{a,b}: W.If64{a,b,tail}
    case EnterIfElse{a,b}: W.IfElse{a,b,tail}
    case EnterIfVoid{a}: W.IfVoid{a,tail}

def emit(p: Prefix,tail: W.Code) -> W.Code:
  match p:
    case DonePrefix{}: tail
    case MorePrefix{x,xs}: first(x,emit(xs,tail))

# Every law below holds for any way to run a single instruction.
def go(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, c: W.Code, f: W.Flow, m: Nat, +limit: Nat) -> W.Flow:
  W.dispatch(~adv,~W.bounded,~W.ordinary_call,c,f,m,limit,limit,W.scratch())

def ended(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, f: W.Flow, m: Nat, +limit: Nat) ->
  {go(~adv,W.End{},f,m,limit) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split_go(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +c: W.Code, +b: Bool, +x: W.Flow, +y: W.Flow, +m: Nat, +limit: Nat) ->
  {go(~adv,c,W.Fork{b,x,y},m,limit) == W.Fork{b,go(~adv,c,x,m,limit),go(~adv,c,y,m,limit)} : W.Flow}:
  match c:
    case W.End{}:
      +both : W.Flow = W.Fork{b,go(~adv,W.End{},x,m,limit),go(~adv,W.End{},y,m,limit)}
      %ended(~adv,x,m,limit) : {W.Fork{b,_,y} == both : W.Flow}
      %ended(~adv,y,m,limit) : {W.Fork{b,go(~adv,W.End{},x,m,limit),_} == both : W.Flow}
      {==}
    case W.Step{i,t}: {==}
    case W.Block{a,t}: {==}
    case W.Loop{a,t}: {==}
    case W.Call{i,n,a,t}: {==}
    case W.IfVoid{a,t}: {==}
    case W.IfElse{a,d,t}: {==}
    case W.If64{a,d,t}: {==}
    case W.If32{a,d,t}: {==}

def stop_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +c: W.Code,m: Nat,+limit: Nat) -> {W.Trap{} == go(~adv,c,W.Trap{},m,limit) : W.Flow}:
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

def jump_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State,+limit: Nat) ->
  {W.Jump{d,ls,st} == go(~adv,c,W.Jump{d,ls,st},m,limit) : W.Flow}:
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

def exit_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +c: W.Code,m: Nat,+v: W.Slot,+st: W.State,+limit: Nat) ->
  {W.Exited{v,st} == go(~adv,c,W.Exited{v,st},m,limit) : W.Flow}:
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

def end_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {go(~adv,t,f,m,limit) == go(~adv,t,go(~adv,W.End{},f,m,limit),m,limit) : W.Flow}:
  %Equal.sym(W.Flow,go(~adv,W.End{},f,m,limit),f,ended(~adv,f,m,limit)) :
    {go(~adv,t,f,m,limit) == go(~adv,t,_,m,limit) : W.Flow}
  {==}

# A flag is the only admissible condition. Cover all slot variants
# once for the four conditional forms, including the trap before a tail
# that could otherwise return normally.
def Trapped_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +t: W.Code,+m: Nat,+limit: Nat) -> Type:
  {W.Trap{} == go(~adv,t,W.Trap{},m,limit) : W.Flow}

def reject_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +t: W.Code,+m: Nat,+limit: Nat) ->
  Trapped_by(~adv,t,m,limit) & Trapped_by(~adv,t,m,limit) & Trapped_by(~adv,t,m,limit) & Trapped_by(~adv,t,m,limit):
  (stop_by(~adv,t,m,limit),stop_by(~adv,t,m,limit),stop_by(~adv,t,m,limit),stop_by(~adv,t,m,limit))

def Joins_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +c: Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) -> Type:
  {go(~adv,first(c,t),f,m,limit) == go(~adv,t,go(~adv,first(c,W.End{}),f,m,limit),m,limit) : W.Flow}

def arms_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +x: W.Slot,+s: W.Stack,+a: W.Code,+b: W.Code,+t: W.Code,+m: Nat,+ls: W.Locals,+st: W.State,+limit: Nat) ->
  Joins_by(~adv,EnterIf32{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit) &
  Joins_by(~adv,EnterIf64{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit) &
  Joins_by(~adv,EnterIfElse{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit) &
  Joins_by(~adv,EnterIfVoid{a},t,W.Run{ls,W.Push{x,s},st},m,limit):
  match x:
    case W.Flag{+bit}:
      +entry : W.Flow = W.Run{ls,s,st}
      +empty : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +values = W.leave(W.Fork{bit,go(~adv,a,entry,m,limit),go(~adv,b,entry,m,limit)})
      +taken = go(~adv,a,empty,m,limit)
      (end_by(~adv,t,values,m,limit),end_by(~adv,t,values,m,limit),
       end_by(~adv,t,W.restore(s,W.leave(W.Fork{bit,taken,go(~adv,b,empty,m,limit)})),m,limit),
       end_by(~adv,t,W.restore(s,W.leave(W.Fork{bit,taken,empty})),m,limit))
    case W.Small{_}: reject_by(~adv,t,m,limit)
    case W.Large{_}: reject_by(~adv,t,m,limit)
    case W.Signed8{_}: reject_by(~adv,t,m,limit)
    case W.Signed16{_}: reject_by(~adv,t,m,limit)
    case W.Half{_}: reject_by(~adv,t,m,limit)
    case W.Full32{_}: reject_by(~adv,t,m,limit)
    case W.Float32{_}: reject_by(~adv,t,m,limit)
    case W.Float64{_}: reject_by(~adv,t,m,limit)
    case W.Extended{_}: reject_by(~adv,t,m,limit)
    case W.Raised{_,_}: reject_by(~adv,t,m,limit)
    case W.Limb{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Growable{_,_}: reject_by(~adv,t,m,limit)
    case W.Enlarge{_}: reject_by(~adv,t,m,limit)
    case W.Written{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Owned{_,_}: reject_by(~adv,t,m,limit)
    case W.LowMask{}: reject_by(~adv,t,m,limit)
    case W.AllOnes32{}: reject_by(~adv,t,m,limit)
    case W.Long{_}: reject_by(~adv,t,m,limit)
    case W.Limit{_,_}: reject_by(~adv,t,m,limit)
    case W.Power{_}: reject_by(~adv,t,m,limit)
    case W.Pattern{_}: reject_by(~adv,t,m,limit)
    case W.Length{_}: reject_by(~adv,t,m,limit)
    case W.Index{_,_}: reject_by(~adv,t,m,limit)
    case W.Packed{_,_,_}: reject_by(~adv,t,m,limit)
    case W.DirectSlice{_,_,_}: reject_by(~adv,t,m,limit)
    case W.EmptySlice{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Region{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.Low{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Shifted64{_,_}: reject_by(~adv,t,m,limit)
    case W.Pointer{_,_}: reject_by(~adv,t,m,limit)
    case W.Offset{_}: reject_by(~adv,t,m,limit)
    case W.Address{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Ref{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.Position{}: reject_by(~adv,t,m,limit)
    case W.Ending{_}: reject_by(~adv,t,m,limit)
    case W.Output{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.OutputView{_}: reject_by(~adv,t,m,limit)
    case W.GrowthHeader{_}: reject_by(~adv,t,m,limit)
    case W.Packing{_,_}: reject_by(~adv,t,m,limit)
    case W.Literals{_,_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.OutputBase{}: reject_by(~adv,t,m,limit)
    case W.OutputIndex{_}: reject_by(~adv,t,m,limit)
    case W.OutputCell{_}: reject_by(~adv,t,m,limit)
    case W.Image{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.Static{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Parcel{_}: reject_by(~adv,t,m,limit)
    case W.SliceBase{_}: reject_by(~adv,t,m,limit)
    case W.FrameView{_,_}: reject_by(~adv,t,m,limit)
    case W.Used64{_,_}: reject_by(~adv,t,m,limit)
    case W.Used{_,_}: reject_by(~adv,t,m,limit)
    case W.Pool{}: reject_by(~adv,t,m,limit)
    case W.Floor{}: reject_by(~adv,t,m,limit)
    case W.Frontier{_,_}: reject_by(~adv,t,m,limit)
    case W.Available{_,_}: reject_by(~adv,t,m,limit)
    case W.Available64{_,_}: reject_by(~adv,t,m,limit)
    case W.Wide{_}: reject_by(~adv,t,m,limit)
    case W.Octet{_}: reject_by(~adv,t,m,limit)
    case W.Record{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Cell{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Inline{_}: reject_by(~adv,t,m,limit)
    case W.Header{_,_}: reject_by(~adv,t,m,limit)
    case W.Rows{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.Reserved{_}: reject_by(~adv,t,m,limit)
    case W.ReadOnly{_}: reject_by(~adv,t,m,limit)
    case W.SliceAt{_,_}: reject_by(~adv,t,m,limit)
    case W.Batch{_,_}: reject_by(~adv,t,m,limit)
    case W.SavedLength{_,_}: reject_by(~adv,t,m,limit)
    case W.Published{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.PublishedBase{_,_}: reject_by(~adv,t,m,limit)
    case W.SavedOffset{_,_}: reject_by(~adv,t,m,limit)
    case W.SavedScale{_,_}: reject_by(~adv,t,m,limit)
    case W.NewCell{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Building{_,_,_,_,_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.RefWord{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Existing{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Changed{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Column{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.RowBase{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.Scaled{_,_}: reject_by(~adv,t,m,limit)
    case W.RowData{_,_}: reject_by(~adv,t,m,limit)
    case W.RowArgument{_,_}: reject_by(~adv,t,m,limit)
    case W.Mutable{_,_,_}: reject_by(~adv,t,m,limit)
    case W.Entry{_,_,_,_}: reject_by(~adv,t,m,limit)
    case W.Dest{_,_}: reject_by(~adv,t,m,limit)
    case W.Frame{_}: reject_by(~adv,t,m,limit)
    case W.Ceiling{}: reject_by(~adv,t,m,limit)
    case W.PageEnd{}: reject_by(~adv,t,m,limit)
    case W.PageStart{}: reject_by(~adv,t,m,limit)
    case W.Append{_}: reject_by(~adv,t,m,limit)
    case W.OpaqueBit{}: reject_by(~adv,t,m,limit)
    case W.PageCount{}: reject_by(~adv,t,m,limit)
    case W.Capacity{}: reject_by(~adv,t,m,limit)
    case W.Saved{}: reject_by(~adv,t,m,limit)
    case W.Mask{}: reject_by(~adv,t,m,limit)
    case W.Unknown{}: reject_by(~adv,t,m,limit)
    case W.DeferredCall{_,_,_,_,_}: reject_by(~adv,t,m,limit)

def i32_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins_by(~adv,EnterIf32{a,b},t,f,m,limit) & Joins_by(~adv,EnterIf64{a,b},t,f,m,limit) &
          Joins_by(~adv,EnterIfElse{a,b},t,f,m,limit) & Joins_by(~adv,EnterIfVoid{a},t,f,m,limit)) ->
  Joins_by(~adv,EnterIf32{a,b},t,f,m,limit):
  (ok,_,_,_) = proofs
  ok

def i64_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins_by(~adv,EnterIf32{a,b},t,f,m,limit) & Joins_by(~adv,EnterIf64{a,b},t,f,m,limit) &
          Joins_by(~adv,EnterIfElse{a,b},t,f,m,limit) & Joins_by(~adv,EnterIfVoid{a},t,f,m,limit)) ->
  Joins_by(~adv,EnterIf64{a,b},t,f,m,limit):
  (_,ok,_,_) = proofs
  ok

def otherwise_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins_by(~adv,EnterIf32{a,b},t,f,m,limit) & Joins_by(~adv,EnterIf64{a,b},t,f,m,limit) &
          Joins_by(~adv,EnterIfElse{a,b},t,f,m,limit) & Joins_by(~adv,EnterIfVoid{a},t,f,m,limit)) ->
  Joins_by(~adv,EnterIfElse{a,b},t,f,m,limit):
  (_,_,ok,_) = proofs
  ok

def empty_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins_by(~adv,EnterIf32{a,b},t,f,m,limit) & Joins_by(~adv,EnterIf64{a,b},t,f,m,limit) &
          Joins_by(~adv,EnterIfElse{a,b},t,f,m,limit) & Joins_by(~adv,EnterIfVoid{a},t,f,m,limit)) ->
  Joins_by(~adv,EnterIfVoid{a},t,f,m,limit):
  (_,_,_,ok) = proofs
  ok

def simple_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +c: Item,+t: W.Code,+m: Nat,+ls: W.Locals,+s: W.Stack,+st: W.State,+limit: Nat) ->
  {go(~adv,first(c,t),W.Run{ls,s,st},m,limit) ==
   go(~adv,t,go(~adv,first(c,W.End{}),W.Run{ls,s,st},m,limit),m,limit) : W.Flow}:
  match c s:
    case PlainOp{i} s: end_by(~adv,t,adv(i,s,ls,st,m,W.scratch()),m,limit)
    case EnterBlock{a} s:
      end_by(~adv,t,W.restore(s,W.leave(go(~adv,a,W.Run{ls,W.EmptyStack{},st},m,limit))),m,limit)
    case DirectCall{_,+n,+a} +s:
      +q = W.invoke(a,n,s,st,W.shared(ls))
      called = W.dispatch(~adv,~W.bounded,~W.ordinary_call,a,W.call_entry(q,limit),m,W.call_limit(q,limit,limit),limit,W.unallocated(q,W.scratch()))
      end_by(~adv,t,W.restore(W.pending(n,s),W.return_to(q,called,ls)),m,limit)
    case EnterLoop{+a} W.EmptyStack{}:
      end_by(~adv,t,W.bounded(a,ls,st,go(~adv,a,W.Run{ls,W.EmptyStack{},st},m,limit),m,limit),m,limit)
    case EnterLoop{_} W.Push{_,_}: stop_by(~adv,t,m,limit)
    case EnterIf32{+a,+b} W.Push{+x,+tail}:
      i32_by(~adv,a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,arms_by(~adv,x,tail,a,b,t,m,ls,st,limit))
    case EnterIf32{_,_} W.EmptyStack{}: stop_by(~adv,t,m,limit)
    case EnterIf64{+a,+b} W.Push{+x,+tail}:
      i64_by(~adv,a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,arms_by(~adv,x,tail,a,b,t,m,ls,st,limit))
    case EnterIf64{_,_} W.EmptyStack{}: stop_by(~adv,t,m,limit)
    case EnterIfElse{+a,+b} W.Push{+x,+tail}:
      otherwise_by(~adv,a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,arms_by(~adv,x,tail,a,b,t,m,ls,st,limit))
    case EnterIfElse{_,_} W.EmptyStack{}: stop_by(~adv,t,m,limit)
    case EnterIfVoid{+a} W.Push{+x,+tail}:
      empty_by(~adv,a,W.End{},t,W.Run{ls,W.Push{x,tail},st},m,limit,arms_by(~adv,x,tail,a,W.End{},t,m,ls,st,limit))
    case EnterIfVoid{_} W.EmptyStack{}: stop_by(~adv,t,m,limit)

def split_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +b: Bool,+x: W.Flow,+y: W.Flow,+whole: W.Code,+p: W.Code,+t: W.Code,+m: Nat,+limit: Nat,
          left: {go(~adv,whole,x,m,limit) == go(~adv,t,go(~adv,p,x,m,limit),m,limit) : W.Flow},
          right: {go(~adv,whole,y,m,limit) == go(~adv,t,go(~adv,p,y,m,limit),m,limit) : W.Flow}) ->
  {go(~adv,whole,W.Fork{b,x,y},m,limit) == go(~adv,t,go(~adv,p,W.Fork{b,x,y},m,limit),m,limit) : W.Flow}:
  +f : W.Flow = W.Fork{b,x,y}
  +lhs = go(~adv,whole,f,m,limit)
  +a = go(~adv,p,x,m,limit)
  +d = go(~adv,p,y,m,limit)
  +rhs : W.Flow = W.Fork{b,go(~adv,t,a,m,limit),go(~adv,t,d,m,limit)}
  %Equal.sym(W.Flow,go(~adv,p,f,m,limit),W.Fork{b,a,d},split_go(~adv,p,b,x,y,m,limit)) :
    {lhs == go(~adv,t,_,m,limit) : W.Flow}
  %Equal.sym(W.Flow,go(~adv,t,W.Fork{b,a,d},m,limit),rhs,split_go(~adv,t,b,a,d,m,limit)) :
    {lhs == _ : W.Flow}
  %left : {lhs == W.Fork{b,_,go(~adv,t,d,m,limit)} : W.Flow}
  %right : {lhs == W.Fork{b,go(~adv,whole,x,m,limit),_} : W.Flow}
  split_go(~adv,whole,b,x,y,m,limit)

def single_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +c: Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {go(~adv,first(c,t),f,m,limit) == go(~adv,t,go(~adv,first(c,W.End{}),f,m,limit),m,limit) : W.Flow}:
  match f:
    case W.Fork{b,+x,+y}:
      split_by(~adv,b,x,y,first(c,t),first(c,W.End{}),t,m,limit,single_by(~adv,c,t,x,m,limit),single_by(~adv,c,t,y,m,limit))
    case W.Run{ls,s,st}: simple_by(~adv,c,t,m,ls,s,st,limit)
    case W.Trap{}:
      %stop_by(~adv,first(c,W.End{}),m,limit) : {go(~adv,first(c,t),W.Trap{},m,limit) == go(~adv,t,_,m,limit) : W.Flow}
      %stop_by(~adv,first(c,t),m,limit) : {_ == go(~adv,t,W.Trap{},m,limit) : W.Flow}
      stop_by(~adv,t,m,limit)
    case W.Jump{+d,+ls,+st}:
      +j : W.Flow = W.Jump{d,ls,st}
      %jump_by(~adv,first(c,W.End{}),m,d,ls,st,limit) : {go(~adv,first(c,t),j,m,limit) == go(~adv,t,_,m,limit) : W.Flow}
      %jump_by(~adv,first(c,t),m,d,ls,st,limit) : {_ == go(~adv,t,j,m,limit) : W.Flow}
      jump_by(~adv,t,m,d,ls,st,limit)
    case W.Exited{+v,+st}:
      +j : W.Flow = W.Exited{v,st}
      %exit_by(~adv,first(c,W.End{}),m,v,st,limit) : {go(~adv,first(c,t),j,m,limit) == go(~adv,t,_,m,limit) : W.Flow}
      %exit_by(~adv,first(c,t),m,v,st,limit) : {_ == go(~adv,t,j,m,limit) : W.Flow}
      exit_by(~adv,t,m,v,st,limit)

def compose_by(~adv: W.Instr -> W.Stack -> W.Locals -> W.State -> Nat -> Nat -> W.Flow, +p: Prefix,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {go(~adv,emit(p,t),f,m,limit) == go(~adv,t,go(~adv,emit(p,W.End{}),f,m,limit),m,limit) : W.Flow}:
  match p:
    case DonePrefix{}: end_by(~adv,t,f,m,limit)
    case MorePrefix{+x,+xs}:
      +next = go(~adv,first(x,W.End{}),f,m,limit)
      +a = emit(xs,W.End{})
      +b = emit(xs,t)
      %Equal.sym(W.Flow,go(~adv,first(x,b),f,m,limit),go(~adv,b,next,m,limit),single_by(~adv,x,b,f,m,limit)) :
        {_ == go(~adv,t,go(~adv,first(x,a),f,m,limit),m,limit) : W.Flow}
      %Equal.sym(W.Flow,go(~adv,first(x,a),f,m,limit),go(~adv,a,next,m,limit),single_by(~adv,x,a,f,m,limit)) :
        {go(~adv,b,next,m,limit) == go(~adv,t,_,m,limit) : W.Flow}
      compose_by(~adv,xs,t,next,m,limit)

# The ordinary machine.
def stop_at(+c: W.Code,m: Nat,+limit: Nat) -> {W.Trap{} == W.limited(c,W.Trap{},m,limit) : W.Flow}:
  stop_by(~W.advance_step,c,m,limit)

def jump_at(+c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State,+limit: Nat) ->
  {W.Jump{d,ls,st} == W.limited(c,W.Jump{d,ls,st},m,limit) : W.Flow}:
  jump_by(~W.advance_step,c,m,d,ls,st,limit)

def exit_at(+c: W.Code,m: Nat,+v: W.Slot,+st: W.State,+limit: Nat) ->
  {W.Exited{v,st} == W.limited(c,W.Exited{v,st},m,limit) : W.Flow}:
  exit_by(~W.advance_step,c,m,v,st,limit)

def end_at(+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {W.limited(t,f,m,limit) == W.limited(t,W.limited(W.End{},f,m,limit),m,limit) : W.Flow}:
  end_by(~W.advance_step,t,f,m,limit)

def single_at(+c: Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {W.limited(first(c,t),f,m,limit) == W.limited(t,W.limited(first(c,W.End{}),f,m,limit),m,limit) : W.Flow}:
  single_by(~W.advance_step,c,t,f,m,limit)

def compose_at(+p: Prefix,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {W.limited(emit(p,t),f,m,limit) == W.limited(t,W.limited(emit(p,W.End{}),f,m,limit),m,limit) : W.Flow}:
  compose_by(~W.advance_step,p,t,f,m,limit)

# The ordinary W.exec entry point fixes the loop budget at ten.
def stop(+c: W.Code,m: Nat) -> {W.Trap{} == W.exec(c,W.Trap{},m) : W.Flow}:
  stop_at(c,m,10n)

def jump(+c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State) ->
  {W.Jump{d,ls,st} == W.exec(c,W.Jump{d,ls,st},m) : W.Flow}:
  jump_at(c,m,d,ls,st,10n)

def exit(+c: W.Code,m: Nat,+v: W.Slot,+st: W.State) ->
  {W.Exited{v,st} == W.exec(c,W.Exited{v,st},m) : W.Flow}:
  exit_at(c,m,v,st,10n)

def end(+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(t,f,m) == W.exec(t,W.exec(W.End{},f,m),m) : W.Flow}:
  end_at(t,f,m,10n)

def single(+c: Item,+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(first(c,t),f,m) == W.exec(t,W.exec(first(c,W.End{}),f,m),m) : W.Flow}:
  single_at(c,t,f,m,10n)

def compose(+p: Prefix,+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(emit(p,t),f,m) == W.exec(t,W.exec(emit(p,W.End{}),f,m),m) : W.Flow}:
  compose_at(p,t,f,m,10n)
