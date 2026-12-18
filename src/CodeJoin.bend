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

# A flag is the only admissible condition. Cover all slot variants
# once for the four conditional forms, including the trap before a tail
# that could otherwise return normally.
def Trapped(+t: W.Code,+m: Nat) -> Type:
  {W.Trap{} == W.exec(t,W.Trap{},m) : W.Flow}

def reject(+t: W.Code,+m: Nat) ->
  Trapped(t,m) & Trapped(t,m) & Trapped(t,m) & Trapped(t,m):
  (stop(t,m),stop(t,m),stop(t,m),stop(t,m))

def Joins(+c: Item,+t: W.Code,+f: W.Flow,+m: Nat) -> Type:
  {W.exec(first(c,t),f,m) == W.exec(t,W.exec(first(c,W.End{}),f,m),m) : W.Flow}

def arms(+x: W.Slot,+s: W.Stack,+a: W.Code,+b: W.Code,+t: W.Code,+m: Nat,+ls: W.Locals,+st: W.State) ->
  Joins(EnterIf32{a,b},t,W.Run{ls,W.Push{x,s},st},m) &
  Joins(EnterIf64{a,b},t,W.Run{ls,W.Push{x,s},st},m) &
  Joins(EnterIfElse{a,b},t,W.Run{ls,W.Push{x,s},st},m) &
  Joins(EnterIfVoid{a},t,W.Run{ls,W.Push{x,s},st},m):
  match x:
    case W.Flag{+bit}:
      +entry : W.Flow = W.Run{ls,s,st}
      +empty : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +values = W.leave(W.Fork{bit,W.exec(a,entry,m),W.exec(b,entry,m)})
      +taken = W.exec(a,empty,m)
      (end(t,values,m),end(t,values,m),
       end(t,W.restore(s,W.leave(W.Fork{bit,taken,W.exec(b,empty,m)})),m),
       end(t,W.restore(s,W.leave(W.Fork{bit,taken,empty})),m))
    case W.Small{_}: reject(t,m)
    case W.Large{_}: reject(t,m)
    case W.Signed8{_}: reject(t,m)
    case W.Signed16{_}: reject(t,m)
    case W.Half{_}: reject(t,m)
    case W.Full32{_}: reject(t,m)
    case W.Float32{_}: reject(t,m)
    case W.Float64{_}: reject(t,m)
    case W.Extended{_}: reject(t,m)
    case W.Raised{_,_}: reject(t,m)
    case W.LowMask{}: reject(t,m)
    case W.AllOnes32{}: reject(t,m)
    case W.Long{_}: reject(t,m)
    case W.Limit{_,_}: reject(t,m)
    case W.Power{_}: reject(t,m)
    case W.Pattern{_}: reject(t,m)
    case W.Length{_}: reject(t,m)
    case W.Index{_,_}: reject(t,m)
    case W.Packed{_,_,_}: reject(t,m)
    case W.DirectSlice{_,_,_}: reject(t,m)
    case W.EmptySlice{_,_,_}: reject(t,m)
    case W.Region{_,_,_,_}: reject(t,m)
    case W.Low{_,_,_}: reject(t,m)
    case W.Shifted64{_,_}: reject(t,m)
    case W.Pointer{_,_}: reject(t,m)
    case W.Offset{_}: reject(t,m)
    case W.Address{_,_,_}: reject(t,m)
    case W.Ref{_,_,_,_}: reject(t,m)
    case W.Position{}: reject(t,m)
    case W.Output{_,_,_,_}: reject(t,m)
    case W.OutputView{_}: reject(t,m)
    case W.GrowthHeader{_}: reject(t,m)
    case W.Packing{_,_}: reject(t,m)
    case W.Literals{_,_,_,_,_}: reject(t,m)
    case W.OutputBase{}: reject(t,m)
    case W.OutputIndex{_}: reject(t,m)
    case W.OutputCell{_}: reject(t,m)
    case W.Image{_,_,_,_}: reject(t,m)
    case W.Static{_,_,_}: reject(t,m)
    case W.Parcel{_}: reject(t,m)
    case W.SliceBase{_}: reject(t,m)
    case W.FrameView{_,_}: reject(t,m)
    case W.Used64{_,_}: reject(t,m)
    case W.Used{_,_}: reject(t,m)
    case W.Pool{}: reject(t,m)
    case W.Floor{}: reject(t,m)
    case W.Frontier{_,_}: reject(t,m)
    case W.Available{_,_}: reject(t,m)
    case W.Available64{_,_}: reject(t,m)
    case W.Wide{_}: reject(t,m)
    case W.Octet{_}: reject(t,m)
    case W.Record{_,_,_}: reject(t,m)
    case W.Cell{_,_,_}: reject(t,m)
    case W.Inline{_}: reject(t,m)
    case W.Header{_,_}: reject(t,m)
    case W.Rows{_,_,_,_}: reject(t,m)
    case W.Reserved{_}: reject(t,m)
    case W.ReadOnly{_}: reject(t,m)
    case W.SliceAt{_,_}: reject(t,m)
    case W.Batch{_,_}: reject(t,m)
    case W.SavedLength{_,_}: reject(t,m)
    case W.Published{_,_,_,_}: reject(t,m)
    case W.PublishedBase{_,_}: reject(t,m)
    case W.SavedOffset{_,_}: reject(t,m)
    case W.SavedScale{_,_}: reject(t,m)
    case W.NewCell{_,_,_}: reject(t,m)
    case W.Building{_,_,_,_,_,_,_,_}: reject(t,m)
    case W.RefWord{_,_,_}: reject(t,m)
    case W.Existing{_,_,_}: reject(t,m)
    case W.Changed{_,_,_}: reject(t,m)
    case W.Column{_,_,_,_}: reject(t,m)
    case W.RowBase{_,_,_,_}: reject(t,m)
    case W.Scaled{_,_}: reject(t,m)
    case W.RowData{_,_}: reject(t,m)
    case W.RowArgument{_,_}: reject(t,m)
    case W.Mutable{_,_,_}: reject(t,m)
    case W.Entry{_,_,_,_}: reject(t,m)
    case W.Dest{_,_}: reject(t,m)
    case W.Frame{_}: reject(t,m)
    case W.Ceiling{}: reject(t,m)
    case W.PageEnd{}: reject(t,m)
    case W.PageStart{}: reject(t,m)
    case W.OpaqueBit{}: reject(t,m)
    case W.PageCount{}: reject(t,m)
    case W.Capacity{}: reject(t,m)
    case W.Saved{}: reject(t,m)
    case W.Mask{}: reject(t,m)
    case W.Unknown{}: reject(t,m)

def i32(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,
        proofs: Joins(EnterIf32{a,b},t,f,m) & Joins(EnterIf64{a,b},t,f,m) &
          Joins(EnterIfElse{a,b},t,f,m) & Joins(EnterIfVoid{a},t,f,m)) ->
  Joins(EnterIf32{a,b},t,f,m):
  (ok,_,_,_) = proofs
  ok

def i64(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,
        proofs: Joins(EnterIf32{a,b},t,f,m) & Joins(EnterIf64{a,b},t,f,m) &
          Joins(EnterIfElse{a,b},t,f,m) & Joins(EnterIfVoid{a},t,f,m)) ->
  Joins(EnterIf64{a,b},t,f,m):
  (_,ok,_,_) = proofs
  ok

def otherwise(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,
        proofs: Joins(EnterIf32{a,b},t,f,m) & Joins(EnterIf64{a,b},t,f,m) &
          Joins(EnterIfElse{a,b},t,f,m) & Joins(EnterIfVoid{a},t,f,m)) ->
  Joins(EnterIfElse{a,b},t,f,m):
  (_,_,ok,_) = proofs
  ok

def empty(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,
        proofs: Joins(EnterIf32{a,b},t,f,m) & Joins(EnterIf64{a,b},t,f,m) &
          Joins(EnterIfElse{a,b},t,f,m) & Joins(EnterIfVoid{a},t,f,m)) ->
  Joins(EnterIfVoid{a},t,f,m):
  (_,_,_,ok) = proofs
  ok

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
    case EnterIf32{+a,+b} W.Push{+x,+tail}:
      i32(a,b,t,W.Run{ls,W.Push{x,tail},st},m,arms(x,tail,a,b,t,m,ls,st))
    case EnterIf32{_,_} W.EmptyStack{}: stop(t,m)
    case EnterIf64{+a,+b} W.Push{+x,+tail}:
      i64(a,b,t,W.Run{ls,W.Push{x,tail},st},m,arms(x,tail,a,b,t,m,ls,st))
    case EnterIf64{_,_} W.EmptyStack{}: stop(t,m)
    case EnterIfElse{+a,+b} W.Push{+x,+tail}:
      otherwise(a,b,t,W.Run{ls,W.Push{x,tail},st},m,arms(x,tail,a,b,t,m,ls,st))
    case EnterIfElse{_,_} W.EmptyStack{}: stop(t,m)
    case EnterIfVoid{+a} W.Push{+x,+tail}:
      empty(a,W.End{},t,W.Run{ls,W.Push{x,tail},st},m,arms(x,tail,a,W.End{},t,m,ls,st))
    case EnterIfVoid{_} W.EmptyStack{}: stop(t,m)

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
