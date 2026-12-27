import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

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

def stop_in(+c: W.Code,m: Nat,+limit: Nat,+budget: Nat) -> {W.Trap{} == W.limited_in(c,W.Trap{},m,limit,budget) : W.Flow}:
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

def jump_in(+c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State,+limit: Nat,+budget: Nat) ->
  {W.Jump{d,ls,st} == W.limited_in(c,W.Jump{d,ls,st},m,limit,budget) : W.Flow}:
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

def exit_in(+c: W.Code,m: Nat,+v: W.Slot,+st: W.State,+limit: Nat,+budget: Nat) ->
  {W.Exited{v,st} == W.limited_in(c,W.Exited{v,st},m,limit,budget) : W.Flow}:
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

def end_in(+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) ->
  {W.limited_in(t,f,m,limit,budget) == W.limited_in(t,W.limited_in(W.End{},f,m,limit,budget),m,limit,budget) : W.Flow}:
  %Equal.sym(W.Flow,W.limited_in(W.End{},f,m,limit,budget),f,F.end_limit(f,m,budget,limit)) :
    {W.limited_in(t,f,m,limit,budget) == W.limited_in(t,_,m,limit,budget) : W.Flow}
  {==}

# A flag is the only admissible condition. Cover all slot variants
# once for the four conditional forms, including the trap before a tail
# that could otherwise return normally.
def Trapped_in(+t: W.Code,+m: Nat,+limit: Nat,+budget: Nat) -> Type:
  {W.Trap{} == W.limited_in(t,W.Trap{},m,limit,budget) : W.Flow}

def reject_in(+t: W.Code,+m: Nat,+limit: Nat,+budget: Nat) ->
  Trapped_in(t,m,limit,budget) & Trapped_in(t,m,limit,budget) & Trapped_in(t,m,limit,budget) & Trapped_in(t,m,limit,budget):
  (stop_in(t,m,limit,budget),stop_in(t,m,limit,budget),stop_in(t,m,limit,budget),stop_in(t,m,limit,budget))

def Joins_in(+c: Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) -> Type:
  {W.limited_in(first(c,t),f,m,limit,budget) == W.limited_in(t,W.limited_in(first(c,W.End{}),f,m,limit,budget),m,limit,budget) : W.Flow}

def arms_in(+x: W.Slot,+s: W.Stack,+a: W.Code,+b: W.Code,+t: W.Code,+m: Nat,+ls: W.Locals,+st: W.State,+limit: Nat,+budget: Nat) ->
  Joins_in(EnterIf32{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit,budget) &
  Joins_in(EnterIf64{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit,budget) &
  Joins_in(EnterIfElse{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit,budget) &
  Joins_in(EnterIfVoid{a},t,W.Run{ls,W.Push{x,s},st},m,limit,budget):
  match x:
    case W.Flag{+bit}:
      +entry : W.Flow = W.Run{ls,s,st}
      +empty : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +values = W.leave(W.Fork{bit,W.limited_in(a,entry,m,limit,budget),W.limited_in(b,entry,m,limit,budget)})
      +taken = W.limited_in(a,empty,m,limit,budget)
      (end_in(t,values,m,limit,budget),end_in(t,values,m,limit,budget),
       end_in(t,W.restore(s,W.leave(W.Fork{bit,taken,W.limited_in(b,empty,m,limit,budget)})),m,limit,budget),
       end_in(t,W.restore(s,W.leave(W.Fork{bit,taken,empty})),m,limit,budget))
    case W.Small{_}: reject_in(t,m,limit,budget)
    case W.Large{_}: reject_in(t,m,limit,budget)
    case W.Signed8{_}: reject_in(t,m,limit,budget)
    case W.Signed16{_}: reject_in(t,m,limit,budget)
    case W.Half{_}: reject_in(t,m,limit,budget)
    case W.Full32{_}: reject_in(t,m,limit,budget)
    case W.Float32{_}: reject_in(t,m,limit,budget)
    case W.Float64{_}: reject_in(t,m,limit,budget)
    case W.Extended{_}: reject_in(t,m,limit,budget)
    case W.Raised{_,_}: reject_in(t,m,limit,budget)
    case W.Limb{_,_,_}: reject_in(t,m,limit,budget)
    case W.LowMask{}: reject_in(t,m,limit,budget)
    case W.AllOnes32{}: reject_in(t,m,limit,budget)
    case W.Long{_}: reject_in(t,m,limit,budget)
    case W.Limit{_,_}: reject_in(t,m,limit,budget)
    case W.Power{_}: reject_in(t,m,limit,budget)
    case W.Pattern{_}: reject_in(t,m,limit,budget)
    case W.Length{_}: reject_in(t,m,limit,budget)
    case W.Index{_,_}: reject_in(t,m,limit,budget)
    case W.Packed{_,_,_}: reject_in(t,m,limit,budget)
    case W.DirectSlice{_,_,_}: reject_in(t,m,limit,budget)
    case W.EmptySlice{_,_,_}: reject_in(t,m,limit,budget)
    case W.Region{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.Low{_,_,_}: reject_in(t,m,limit,budget)
    case W.Shifted64{_,_}: reject_in(t,m,limit,budget)
    case W.Pointer{_,_}: reject_in(t,m,limit,budget)
    case W.Offset{_}: reject_in(t,m,limit,budget)
    case W.Address{_,_,_}: reject_in(t,m,limit,budget)
    case W.Ref{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.Position{}: reject_in(t,m,limit,budget)
    case W.Ending{_}: reject_in(t,m,limit,budget)
    case W.Output{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.OutputView{_}: reject_in(t,m,limit,budget)
    case W.GrowthHeader{_}: reject_in(t,m,limit,budget)
    case W.Packing{_,_}: reject_in(t,m,limit,budget)
    case W.Literals{_,_,_,_,_}: reject_in(t,m,limit,budget)
    case W.OutputBase{}: reject_in(t,m,limit,budget)
    case W.OutputIndex{_}: reject_in(t,m,limit,budget)
    case W.OutputCell{_}: reject_in(t,m,limit,budget)
    case W.Image{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.Static{_,_,_}: reject_in(t,m,limit,budget)
    case W.Parcel{_}: reject_in(t,m,limit,budget)
    case W.SliceBase{_}: reject_in(t,m,limit,budget)
    case W.FrameView{_,_}: reject_in(t,m,limit,budget)
    case W.Used64{_,_}: reject_in(t,m,limit,budget)
    case W.Used{_,_}: reject_in(t,m,limit,budget)
    case W.Pool{}: reject_in(t,m,limit,budget)
    case W.Floor{}: reject_in(t,m,limit,budget)
    case W.Frontier{_,_}: reject_in(t,m,limit,budget)
    case W.Available{_,_}: reject_in(t,m,limit,budget)
    case W.Available64{_,_}: reject_in(t,m,limit,budget)
    case W.Wide{_}: reject_in(t,m,limit,budget)
    case W.Octet{_}: reject_in(t,m,limit,budget)
    case W.Record{_,_,_}: reject_in(t,m,limit,budget)
    case W.Cell{_,_,_}: reject_in(t,m,limit,budget)
    case W.Inline{_}: reject_in(t,m,limit,budget)
    case W.Header{_,_}: reject_in(t,m,limit,budget)
    case W.Rows{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.Reserved{_}: reject_in(t,m,limit,budget)
    case W.Elastic{_}: reject_in(t,m,limit,budget)
    case W.ReadOnly{_}: reject_in(t,m,limit,budget)
    case W.Held{_}: reject_in(t,m,limit,budget)
    case W.SliceAt{_,_}: reject_in(t,m,limit,budget)
    case W.Growable{_,_}: reject_in(t,m,limit,budget)
    case W.Enlarge{_}: reject_in(t,m,limit,budget)
    case W.Batch{_,_}: reject_in(t,m,limit,budget)
    case W.SavedLength{_,_}: reject_in(t,m,limit,budget)
    case W.Published{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.PublishedBase{_,_}: reject_in(t,m,limit,budget)
    case W.SavedOffset{_,_}: reject_in(t,m,limit,budget)
    case W.SavedScale{_,_}: reject_in(t,m,limit,budget)
    case W.NewCell{_,_,_}: reject_in(t,m,limit,budget)
    case W.Building{_,_,_,_,_,_,_,_}: reject_in(t,m,limit,budget)
    case W.RefWord{_,_,_}: reject_in(t,m,limit,budget)
    case W.Existing{_,_,_}: reject_in(t,m,limit,budget)
    case W.Changed{_,_,_}: reject_in(t,m,limit,budget)
    case W.Column{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.RowBase{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.Scaled{_,_}: reject_in(t,m,limit,budget)
    case W.RowData{_,_}: reject_in(t,m,limit,budget)
    case W.RowArgument{_,_}: reject_in(t,m,limit,budget)
    case W.Mutable{_,_,_}: reject_in(t,m,limit,budget)
    case W.Entry{_,_,_,_}: reject_in(t,m,limit,budget)
    case W.Written{_,_,_}: reject_in(t,m,limit,budget)
    case W.Dest{_,_}: reject_in(t,m,limit,budget)
    case W.ScratchWords{_}: reject_in(t,m,limit,budget)
    case W.Frame{_}: reject_in(t,m,limit,budget)
    case W.Ceiling{}: reject_in(t,m,limit,budget)
    case W.PageEnd{}: reject_in(t,m,limit,budget)
    case W.PageStart{}: reject_in(t,m,limit,budget)
    case W.Listed{_}: reject_in(t,m,limit,budget)
    case W.Append{_}: reject_in(t,m,limit,budget)
    case W.OpaqueBit{}: reject_in(t,m,limit,budget)
    case W.PageCount{}: reject_in(t,m,limit,budget)
    case W.Capacity{}: reject_in(t,m,limit,budget)
    case W.Saved{}: reject_in(t,m,limit,budget)
    case W.Mask{}: reject_in(t,m,limit,budget)
    case W.Unknown{}: reject_in(t,m,limit,budget)
    case W.DeferredCall{_,_,_,_,_}: reject_in(t,m,limit,budget)
    case W.Apart{}: reject_in(t,m,limit,budget)
    case W.Owned{_,_}: reject_in(t,m,limit,budget)

def i32_in(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,
        proofs: Joins_in(EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(EnterIf32{a,b},t,f,m,limit,budget):
  (ok,_,_,_) = proofs
  ok

def i64_in(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,
        proofs: Joins_in(EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(EnterIf64{a,b},t,f,m,limit,budget):
  (_,ok,_,_) = proofs
  ok

def otherwise_in(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,
        proofs: Joins_in(EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(EnterIfElse{a,b},t,f,m,limit,budget):
  (_,_,ok,_) = proofs
  ok

def empty_in(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,
        proofs: Joins_in(EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(EnterIfVoid{a},t,f,m,limit,budget):
  (_,_,_,ok) = proofs
  ok

def simple_in(+c: Item,+t: W.Code,+m: Nat,+ls: W.Locals,+s: W.Stack,+st: W.State,+limit: Nat,+budget: Nat) ->
  {W.limited_in(first(c,t),W.Run{ls,s,st},m,limit,budget) ==
   W.limited_in(t,W.limited_in(first(c,W.End{}),W.Run{ls,s,st},m,limit,budget),m,limit,budget) : W.Flow}:
  match c s:
    case PlainOp{i} s: end_in(t,W.advance_step(i,s,ls,st,m,budget),m,limit,budget)
    case EnterBlock{a} s:
      end_in(t,W.restore(s,W.leave(W.limited_in(a,W.Run{ls,W.EmptyStack{},st},m,limit,budget))),m,limit,budget)
    case DirectCall{_,+n,+a} +s:
      +q = W.invoke(a,n,s,st,W.shared(ls))
      called = W.machine(~W.bounded,a,W.call_entry(q,limit),m,W.call_limit(q,limit,limit),limit,W.unallocated(q,budget))
      end_in(t,W.restore(W.pending(n,s),W.return_to(q,called,ls)),m,limit,budget)
    case EnterLoop{+a} W.EmptyStack{}:
      end_in(t,W.bounded(a,ls,st,W.limited_in(a,W.Run{ls,W.EmptyStack{},st},m,limit,budget),m,limit),m,limit,budget)
    case EnterLoop{_} W.Push{_,_}: stop_in(t,m,limit,budget)
    case EnterIf32{+a,+b} W.Push{+x,+tail}:
      i32_in(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,b,t,m,ls,st,limit,budget))
    case EnterIf32{_,_} W.EmptyStack{}: stop_in(t,m,limit,budget)
    case EnterIf64{+a,+b} W.Push{+x,+tail}:
      i64_in(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,b,t,m,ls,st,limit,budget))
    case EnterIf64{_,_} W.EmptyStack{}: stop_in(t,m,limit,budget)
    case EnterIfElse{+a,+b} W.Push{+x,+tail}:
      otherwise_in(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,b,t,m,ls,st,limit,budget))
    case EnterIfElse{_,_} W.EmptyStack{}: stop_in(t,m,limit,budget)
    case EnterIfVoid{+a} W.Push{+x,+tail}:
      empty_in(a,W.End{},t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,W.End{},t,m,ls,st,limit,budget))
    case EnterIfVoid{_} W.EmptyStack{}: stop_in(t,m,limit,budget)

def split_in(+b: Bool,+x: W.Flow,+y: W.Flow,+whole: W.Code,+p: W.Code,+t: W.Code,+m: Nat,+limit: Nat,+budget: Nat,
          left: {W.limited_in(whole,x,m,limit,budget) == W.limited_in(t,W.limited_in(p,x,m,limit,budget),m,limit,budget) : W.Flow},
          right: {W.limited_in(whole,y,m,limit,budget) == W.limited_in(t,W.limited_in(p,y,m,limit,budget),m,limit,budget) : W.Flow}) ->
  {W.limited_in(whole,W.Fork{b,x,y},m,limit,budget) == W.limited_in(t,W.limited_in(p,W.Fork{b,x,y},m,limit,budget),m,limit,budget) : W.Flow}:
  +f : W.Flow = W.Fork{b,x,y}
  +lhs = W.limited_in(whole,f,m,limit,budget)
  +a = W.limited_in(p,x,m,limit,budget)
  +d = W.limited_in(p,y,m,limit,budget)
  +rhs : W.Flow = W.Fork{b,W.limited_in(t,a,m,limit,budget),W.limited_in(t,d,m,limit,budget)}
  %Equal.sym(W.Flow,W.limited_in(p,f,m,limit,budget),W.Fork{b,a,d},F.split_limit(p,b,x,y,m,budget,limit)) :
    {lhs == W.limited_in(t,_,m,limit,budget) : W.Flow}
  %Equal.sym(W.Flow,W.limited_in(t,W.Fork{b,a,d},m,limit,budget),rhs,F.split_limit(t,b,a,d,m,budget,limit)) :
    {lhs == _ : W.Flow}
  %left : {lhs == W.Fork{b,_,W.limited_in(t,d,m,limit,budget)} : W.Flow}
  %right : {lhs == W.Fork{b,W.limited_in(whole,x,m,limit,budget),_} : W.Flow}
  F.split_limit(whole,b,x,y,m,budget,limit)

def single_in(+c: Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) ->
  {W.limited_in(first(c,t),f,m,limit,budget) == W.limited_in(t,W.limited_in(first(c,W.End{}),f,m,limit,budget),m,limit,budget) : W.Flow}:
  match f:
    case W.Fork{b,+x,+y}:
      split_in(b,x,y,first(c,t),first(c,W.End{}),t,m,limit,budget,single_in(c,t,x,m,limit,budget),single_in(c,t,y,m,limit,budget))
    case W.Run{ls,s,st}: simple_in(c,t,m,ls,s,st,limit,budget)
    case W.Trap{}:
      %stop_in(first(c,W.End{}),m,limit,budget) : {W.limited_in(first(c,t),W.Trap{},m,limit,budget) == W.limited_in(t,_,m,limit,budget) : W.Flow}
      %stop_in(first(c,t),m,limit,budget) : {_ == W.limited_in(t,W.Trap{},m,limit,budget) : W.Flow}
      stop_in(t,m,limit,budget)
    case W.Jump{+d,+ls,+st}:
      +j : W.Flow = W.Jump{d,ls,st}
      %jump_in(first(c,W.End{}),m,d,ls,st,limit,budget) : {W.limited_in(first(c,t),j,m,limit,budget) == W.limited_in(t,_,m,limit,budget) : W.Flow}
      %jump_in(first(c,t),m,d,ls,st,limit,budget) : {_ == W.limited_in(t,j,m,limit,budget) : W.Flow}
      jump_in(t,m,d,ls,st,limit,budget)
    case W.Exited{+v,+st}:
      +j : W.Flow = W.Exited{v,st}
      %exit_in(first(c,W.End{}),m,v,st,limit,budget) : {W.limited_in(first(c,t),j,m,limit,budget) == W.limited_in(t,_,m,limit,budget) : W.Flow}
      %exit_in(first(c,t),m,v,st,limit,budget) : {_ == W.limited_in(t,j,m,limit,budget) : W.Flow}
      exit_in(t,m,v,st,limit,budget)

def compose_in(+p: Prefix,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) ->
  {W.limited_in(emit(p,t),f,m,limit,budget) == W.limited_in(t,W.limited_in(emit(p,W.End{}),f,m,limit,budget),m,limit,budget) : W.Flow}:
  match p:
    case DonePrefix{}: end_in(t,f,m,limit,budget)
    case MorePrefix{+x,+xs}:
      +next = W.limited_in(first(x,W.End{}),f,m,limit,budget)
      +a = emit(xs,W.End{})
      +b = emit(xs,t)
      %Equal.sym(W.Flow,W.limited_in(first(x,b),f,m,limit,budget),W.limited_in(b,next,m,limit,budget),single_in(x,b,f,m,limit,budget)) :
        {_ == W.limited_in(t,W.limited_in(first(x,a),f,m,limit,budget),m,limit,budget) : W.Flow}
      %Equal.sym(W.Flow,W.limited_in(first(x,a),f,m,limit,budget),W.limited_in(a,next,m,limit,budget),single_in(x,a,f,m,limit,budget)) :
        {W.limited_in(b,next,m,limit,budget) == W.limited_in(t,_,m,limit,budget) : W.Flow}
      compose_in(xs,t,next,m,limit,budget)

# The budget is the number of pages a body may still use. W.limited
# fixes it at the scratch size.
def stop_at(+c: W.Code,m: Nat,+limit: Nat) -> {W.Trap{} == W.limited(c,W.Trap{},m,limit) : W.Flow}:
  stop_in(c,m,limit,W.scratch())

def jump_at(+c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State,+limit: Nat) ->
  {W.Jump{d,ls,st} == W.limited(c,W.Jump{d,ls,st},m,limit) : W.Flow}:
  jump_in(c,m,d,ls,st,limit,W.scratch())

def compose_at(+p: Prefix,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {W.limited(emit(p,t),f,m,limit) == W.limited(t,W.limited(emit(p,W.End{}),f,m,limit),m,limit) : W.Flow}:
  compose_in(p,t,f,m,limit,W.scratch())

# The ordinary W.exec entry point fixes the loop budget at ten.
def stop(+c: W.Code,m: Nat) -> {W.Trap{} == W.exec(c,W.Trap{},m) : W.Flow}:
  stop_at(c,m,10n)

def jump(+c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State) ->
  {W.Jump{d,ls,st} == W.exec(c,W.Jump{d,ls,st},m) : W.Flow}:
  jump_at(c,m,d,ls,st,10n)

def exit(+c: W.Code,m: Nat,+v: W.Slot,+st: W.State) ->
  {W.Exited{v,st} == W.exec(c,W.Exited{v,st},m) : W.Flow}:
  exit_in(c,m,v,st,10n,W.scratch())

def end(+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(t,f,m) == W.exec(t,W.exec(W.End{},f,m),m) : W.Flow}:
  end_in(t,f,m,10n,W.scratch())

def single(+c: Item,+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(first(c,t),f,m) == W.exec(t,W.exec(first(c,W.End{}),f,m),m) : W.Flow}:
  single_in(c,t,f,m,10n,W.scratch())

def compose(+p: Prefix,+t: W.Code,+f: W.Flow,+m: Nat) ->
  {W.exec(emit(p,t),f,m) == W.exec(t,W.exec(emit(p,W.End{}),f,m),m) : W.Flow}:
  compose_at(p,t,f,m,10n)
