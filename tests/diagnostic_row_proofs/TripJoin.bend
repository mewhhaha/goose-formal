import Base
import ./Wasm.bend as W
import ./CodeJoin.bend as J
import ./SelectedFlow.bend as F
import ./TripFlow.bend as L

def limited(c:W.Code,f:W.Flow,m:Nat,+limit:Nat,budget:Nat) -> W.Flow:
  W.machine(~W.round_start,c,f,m,limit,limit,budget)

def stop_in(+c: W.Code,m: Nat,+limit: Nat,+budget: Nat) -> {W.Trap{} == limited(c,W.Trap{},m,limit,budget) : W.Flow}:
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
  {W.Jump{d,ls,st} == limited(c,W.Jump{d,ls,st},m,limit,budget) : W.Flow}:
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
  {W.Exited{v,st} == limited(c,W.Exited{v,st},m,limit,budget) : W.Flow}:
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
  {limited(t,f,m,limit,budget) == limited(t,limited(W.End{},f,m,limit,budget),m,limit,budget) : W.Flow}:
  %Equal.sym(W.Flow,limited(W.End{},f,m,limit,budget),f,L.ended(~W.round_start,limit,budget,f,m)) :
    {limited(t,f,m,limit,budget) == limited(t,_,m,limit,budget) : W.Flow}
  {==}

# A flag is the only admissible condition. Cover all slot variants
# once for the four conditional forms, including the trap before a tail
# that could otherwise return normally.
def Trapped_in(+t: W.Code,+m: Nat,+limit: Nat,+budget: Nat) -> Type:
  {W.Trap{} == limited(t,W.Trap{},m,limit,budget) : W.Flow}

def reject_in(+t: W.Code,+m: Nat,+limit: Nat,+budget: Nat) ->
  Trapped_in(t,m,limit,budget) & Trapped_in(t,m,limit,budget) & Trapped_in(t,m,limit,budget) & Trapped_in(t,m,limit,budget):
  (stop_in(t,m,limit,budget),stop_in(t,m,limit,budget),stop_in(t,m,limit,budget),stop_in(t,m,limit,budget))

def Joins_in(+c: J.Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) -> Type:
  {limited(J.first(c,t),f,m,limit,budget) == limited(t,limited(J.first(c,W.End{}),f,m,limit,budget),m,limit,budget) : W.Flow}

def arms_in(+x: W.Slot,+s: W.Stack,+a: W.Code,+b: W.Code,+t: W.Code,+m: Nat,+ls: W.Locals,+st: W.State,+limit: Nat,+budget: Nat) ->
  Joins_in(J.EnterIf32{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit,budget) &
  Joins_in(J.EnterIf64{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit,budget) &
  Joins_in(J.EnterIfElse{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit,budget) &
  Joins_in(J.EnterIfVoid{a},t,W.Run{ls,W.Push{x,s},st},m,limit,budget):
  match x:
    case W.Flag{+bit}:
      +entry : W.Flow = W.Run{ls,s,st}
      +empty : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +values = W.leave(W.Fork{bit,limited(a,entry,m,limit,budget),limited(b,entry,m,limit,budget)})
      +taken = limited(a,empty,m,limit,budget)
      (end_in(t,values,m,limit,budget),end_in(t,values,m,limit,budget),
       end_in(t,W.restore(s,W.leave(W.Fork{bit,taken,limited(b,empty,m,limit,budget)})),m,limit,budget),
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
    case W.Lasting{_}: reject_in(t,m,limit,budget)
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
        proofs: Joins_in(J.EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(J.EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(J.EnterIf32{a,b},t,f,m,limit,budget):
  (ok,_,_,_) = proofs
  ok

def i64_in(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,
        proofs: Joins_in(J.EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(J.EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(J.EnterIf64{a,b},t,f,m,limit,budget):
  (_,ok,_,_) = proofs
  ok

def otherwise_in(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,
        proofs: Joins_in(J.EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(J.EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(J.EnterIfElse{a,b},t,f,m,limit,budget):
  (_,_,ok,_) = proofs
  ok

def empty_in(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat,
        proofs: Joins_in(J.EnterIf32{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIf64{a,b},t,f,m,limit,budget) &
          Joins_in(J.EnterIfElse{a,b},t,f,m,limit,budget) & Joins_in(J.EnterIfVoid{a},t,f,m,limit,budget)) ->
  Joins_in(J.EnterIfVoid{a},t,f,m,limit,budget):
  (_,_,_,ok) = proofs
  ok

def simple_in(+c: J.Item,+t: W.Code,+m: Nat,+ls: W.Locals,+s: W.Stack,+st: W.State,+limit: Nat,+budget: Nat) ->
  {limited(J.first(c,t),W.Run{ls,s,st},m,limit,budget) ==
   limited(t,limited(J.first(c,W.End{}),W.Run{ls,s,st},m,limit,budget),m,limit,budget) : W.Flow}:
  match c s:
    case J.PlainOp{i} s: end_in(t,W.advance_step(i,s,ls,st,m,budget),m,limit,budget)
    case J.EnterBlock{a} s:
      end_in(t,W.restore(s,W.leave(limited(a,W.Run{ls,W.EmptyStack{},st},m,limit,budget))),m,limit,budget)
    case J.DirectCall{_,+n,+a} +s:
      +q = W.invoke(a,n,s,st,W.shared(ls))
      called = W.machine(~W.round_start,a,W.call_entry(q,limit),m,W.call_limit(q,limit,limit),limit,W.unallocated(q,budget))
      end_in(t,W.restore(W.pending(n,s),W.return_to(q,called,ls)),m,limit,budget)
    case J.EnterLoop{+a} W.EmptyStack{}:
      end_in(t,W.round_start(a,ls,st,limited(a,W.Run{ls,W.EmptyStack{},st},m,limit,budget),m,limit),m,limit,budget)
    case J.EnterLoop{_} W.Push{_,_}: stop_in(t,m,limit,budget)
    case J.EnterIf32{+a,+b} W.Push{+x,+tail}:
      i32_in(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,b,t,m,ls,st,limit,budget))
    case J.EnterIf32{_,_} W.EmptyStack{}: stop_in(t,m,limit,budget)
    case J.EnterIf64{+a,+b} W.Push{+x,+tail}:
      i64_in(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,b,t,m,ls,st,limit,budget))
    case J.EnterIf64{_,_} W.EmptyStack{}: stop_in(t,m,limit,budget)
    case J.EnterIfElse{+a,+b} W.Push{+x,+tail}:
      otherwise_in(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,b,t,m,ls,st,limit,budget))
    case J.EnterIfElse{_,_} W.EmptyStack{}: stop_in(t,m,limit,budget)
    case J.EnterIfVoid{+a} W.Push{+x,+tail}:
      empty_in(a,W.End{},t,W.Run{ls,W.Push{x,tail},st},m,limit,budget,arms_in(x,tail,a,W.End{},t,m,ls,st,limit,budget))
    case J.EnterIfVoid{_} W.EmptyStack{}: stop_in(t,m,limit,budget)

def split_in(+b: Bool,+x: W.Flow,+y: W.Flow,+whole: W.Code,+p: W.Code,+t: W.Code,+m: Nat,+limit: Nat,+budget: Nat,
          left: {limited(whole,x,m,limit,budget) == limited(t,limited(p,x,m,limit,budget),m,limit,budget) : W.Flow},
          right: {limited(whole,y,m,limit,budget) == limited(t,limited(p,y,m,limit,budget),m,limit,budget) : W.Flow}) ->
  {limited(whole,W.Fork{b,x,y},m,limit,budget) == limited(t,limited(p,W.Fork{b,x,y},m,limit,budget),m,limit,budget) : W.Flow}:
  +f : W.Flow = W.Fork{b,x,y}
  +lhs = limited(whole,f,m,limit,budget)
  +a = limited(p,x,m,limit,budget)
  +d = limited(p,y,m,limit,budget)
  +rhs : W.Flow = W.Fork{b,limited(t,a,m,limit,budget),limited(t,d,m,limit,budget)}
  %Equal.sym(W.Flow,limited(p,f,m,limit,budget),W.Fork{b,a,d},L.split(~W.round_start,limit,budget,p,b,x,y,m)) :
    {lhs == limited(t,_,m,limit,budget) : W.Flow}
  %Equal.sym(W.Flow,limited(t,W.Fork{b,a,d},m,limit,budget),rhs,L.split(~W.round_start,limit,budget,t,b,a,d,m)) :
    {lhs == _ : W.Flow}
  %left : {lhs == W.Fork{b,_,limited(t,d,m,limit,budget)} : W.Flow}
  %right : {lhs == W.Fork{b,limited(whole,x,m,limit,budget),_} : W.Flow}
  L.split(~W.round_start,limit,budget,whole,b,x,y,m)

def single_in(+c: J.Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) ->
  {limited(J.first(c,t),f,m,limit,budget) == limited(t,limited(J.first(c,W.End{}),f,m,limit,budget),m,limit,budget) : W.Flow}:
  match f:
    case W.Fork{b,+x,+y}:
      split_in(b,x,y,J.first(c,t),J.first(c,W.End{}),t,m,limit,budget,single_in(c,t,x,m,limit,budget),single_in(c,t,y,m,limit,budget))
    case W.Run{ls,s,st}: simple_in(c,t,m,ls,s,st,limit,budget)
    case W.Trap{}:
      %stop_in(J.first(c,W.End{}),m,limit,budget) : {limited(J.first(c,t),W.Trap{},m,limit,budget) == limited(t,_,m,limit,budget) : W.Flow}
      %stop_in(J.first(c,t),m,limit,budget) : {_ == limited(t,W.Trap{},m,limit,budget) : W.Flow}
      stop_in(t,m,limit,budget)
    case W.Jump{+d,+ls,+st}:
      +j : W.Flow = W.Jump{d,ls,st}
      %jump_in(J.first(c,W.End{}),m,d,ls,st,limit,budget) : {limited(J.first(c,t),j,m,limit,budget) == limited(t,_,m,limit,budget) : W.Flow}
      %jump_in(J.first(c,t),m,d,ls,st,limit,budget) : {_ == limited(t,j,m,limit,budget) : W.Flow}
      jump_in(t,m,d,ls,st,limit,budget)
    case W.Exited{+v,+st}:
      +j : W.Flow = W.Exited{v,st}
      %exit_in(J.first(c,W.End{}),m,v,st,limit,budget) : {limited(J.first(c,t),j,m,limit,budget) == limited(t,_,m,limit,budget) : W.Flow}
      %exit_in(J.first(c,t),m,v,st,limit,budget) : {_ == limited(t,j,m,limit,budget) : W.Flow}
      exit_in(t,m,v,st,limit,budget)

def compose_in(+p: J.Prefix,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,+budget: Nat) ->
  {limited(J.emit(p,t),f,m,limit,budget) == limited(t,limited(J.emit(p,W.End{}),f,m,limit,budget),m,limit,budget) : W.Flow}:
  match p:
    case J.DonePrefix{}: end_in(t,f,m,limit,budget)
    case J.MorePrefix{+x,+xs}:
      +next = limited(J.first(x,W.End{}),f,m,limit,budget)
      +a = J.emit(xs,W.End{})
      +b = J.emit(xs,t)
      %Equal.sym(W.Flow,limited(J.first(x,b),f,m,limit,budget),limited(b,next,m,limit,budget),single_in(x,b,f,m,limit,budget)) :
        {_ == limited(t,limited(J.first(x,a),f,m,limit,budget),m,limit,budget) : W.Flow}
      %Equal.sym(W.Flow,limited(J.first(x,a),f,m,limit,budget),limited(a,next,m,limit,budget),single_in(x,a,f,m,limit,budget)) :
        {limited(b,next,m,limit,budget) == limited(t,_,m,limit,budget) : W.Flow}
      compose_in(xs,t,next,m,limit,budget)

def end(+code:W.Code) -> {J.emit(J.prefix(code),W.End{}) == code : W.Code}:
  match code:
    case W.End{}: {==}
    case W.Step{+op,+t}:
      %end(t) : {W.Step{op,J.emit(J.prefix(t),W.End{})} == W.Step{op,_} : W.Code}
      {==}
    case W.Block{+b,+t}:
      %end(t) : {W.Block{b,J.emit(J.prefix(t),W.End{})} == W.Block{b,_} : W.Code}
      {==}
    case W.Loop{+b,+t}:
      %end(t) : {W.Loop{b,J.emit(J.prefix(t),W.End{})} == W.Loop{b,_} : W.Code}
      {==}
    case W.Call{+i,+n,+b,+t}:
      %end(t) : {W.Call{i,n,b,J.emit(J.prefix(t),W.End{})} == W.Call{i,n,b,_} : W.Code}
      {==}
    case W.IfVoid{+b,+t}:
      %end(t) : {W.IfVoid{b,J.emit(J.prefix(t),W.End{})} == W.IfVoid{b,_} : W.Code}
      {==}
    case W.IfElse{+a,+b,+t}:
      %end(t) : {W.IfElse{a,b,J.emit(J.prefix(t),W.End{})} == W.IfElse{a,b,_} : W.Code}
      {==}
    case W.If32{+a,+b,+t}:
      %end(t) : {W.If32{a,b,J.emit(J.prefix(t),W.End{})} == W.If32{a,b,_} : W.Code}
      {==}
    case W.If64{+a,+b,+t}:
      %end(t) : {W.If64{a,b,J.emit(J.prefix(t),W.End{})} == W.If64{a,b,_} : W.Code}
      {==}

def then(+code:W.Code,+tail:W.Code,+f:W.Flow,+m:Nat) ->
  {W.looped_within(J.emit(J.prefix(code),tail),f,m,3120n) ==
   W.looped_within(tail,W.looped_within(code,f,m,3120n),m,3120n) : W.Flow}:
  %end(code) :
    {W.looped_within(J.emit(J.prefix(code),tail),f,m,3120n) ==
     W.looped_within(tail,W.looped_within(_,f,m,3120n),m,3120n) : W.Flow}
  compose_in(J.prefix(code),tail,f,m,10n,3120n)

def step(+code:W.Code,+tail:W.Code,+f:W.Flow,+m:Nat,+g:W.Flow,
         ok:{F.path(W.looped_within(code,f,m,3120n)) == g : W.Flow}) ->
  {F.path(W.looped_within(J.emit(J.prefix(code),tail),f,m,3120n)) ==
   F.path(W.looped_within(tail,g,m,3120n)) : W.Flow}:
  +raw = W.looped_within(code,f,m,3120n)
  %Equal.sym(W.Flow,W.looped_within(J.emit(J.prefix(code),tail),f,m,3120n),
    W.looped_within(tail,raw,m,3120n),then(code,tail,f,m)) :
    {F.path(_) == F.path(W.looped_within(tail,g,m,3120n)) : W.Flow}
  L.exec(~W.round_start,10n,3120n,tail,raw,m,g,ok)
