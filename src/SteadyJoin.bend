import Base
import ./CodeJoin.bend as J
import ./Wasm.bend as W

# CodeJoin for the machine that repeats its locals, W.run_steady. It is
# written out for that machine: laws for any machine would make Bend add
# copies of the interpreter to a proof, and the check of the interpreter's
# declarations refuses those.
def go(c: W.Code, f: W.Flow, m: Nat, +limit: Nat) -> W.Flow:
  W.dispatch(~W.steady_step,~W.bounded,~W.ordinary_call,c,f,m,limit,limit,W.scratch())

def ended(f: W.Flow, m: Nat, +limit: Nat) ->
  {go(W.End{},f,m,limit) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split_go(+c: W.Code, +b: Bool, +x: W.Flow, +y: W.Flow, +m: Nat, +limit: Nat) ->
  {go(c,W.Fork{b,x,y},m,limit) == W.Fork{b,go(c,x,m,limit),go(c,y,m,limit)} : W.Flow}:
  match c:
    case W.End{}:
      +both : W.Flow = W.Fork{b,go(W.End{},x,m,limit),go(W.End{},y,m,limit)}
      %ended(x,m,limit) : {W.Fork{b,_,y} == both : W.Flow}
      %ended(y,m,limit) : {W.Fork{b,go(W.End{},x,m,limit),_} == both : W.Flow}
      {==}
    case W.Step{i,t}: {==}
    case W.Block{a,t}: {==}
    case W.Loop{a,t}: {==}
    case W.Call{i,n,a,t}: {==}
    case W.IfVoid{a,t}: {==}
    case W.IfElse{a,d,t}: {==}
    case W.If64{a,d,t}: {==}
    case W.If32{a,d,t}: {==}

def stop(+c: W.Code,m: Nat,+limit: Nat) -> {W.Trap{} == go(c,W.Trap{},m,limit) : W.Flow}:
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

def jump(+c: W.Code,m: Nat,+d: Nat,+ls: W.Locals,+st: W.State,+limit: Nat) ->
  {W.Jump{d,ls,st} == go(c,W.Jump{d,ls,st},m,limit) : W.Flow}:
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

def exit(+c: W.Code,m: Nat,+v: W.Slot,+st: W.State,+limit: Nat) ->
  {W.Exited{v,st} == go(c,W.Exited{v,st},m,limit) : W.Flow}:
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

def end(+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {go(t,f,m,limit) == go(t,go(W.End{},f,m,limit),m,limit) : W.Flow}:
  %Equal.sym(W.Flow,go(W.End{},f,m,limit),f,ended(f,m,limit)) :
    {go(t,f,m,limit) == go(t,_,m,limit) : W.Flow}
  {==}

# A flag is the only admissible condition. Cover all slot variants
# once for the four conditional forms, including the trap before a tail
# that could otherwise return normally.
def Trapped(+t: W.Code,+m: Nat,+limit: Nat) -> Type:
  {W.Trap{} == go(t,W.Trap{},m,limit) : W.Flow}

def reject(+t: W.Code,+m: Nat,+limit: Nat) ->
  Trapped(t,m,limit) & Trapped(t,m,limit) & Trapped(t,m,limit) & Trapped(t,m,limit):
  (stop(t,m,limit),stop(t,m,limit),stop(t,m,limit),stop(t,m,limit))

def Joins(+c: J.Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) -> Type:
  {go(J.first(c,t),f,m,limit) == go(t,go(J.first(c,W.End{}),f,m,limit),m,limit) : W.Flow}

def arms(+x: W.Slot,+s: W.Stack,+a: W.Code,+b: W.Code,+t: W.Code,+m: Nat,+ls: W.Locals,+st: W.State,+limit: Nat) ->
  Joins(J.EnterIf32{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit) &
  Joins(J.EnterIf64{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit) &
  Joins(J.EnterIfElse{a,b},t,W.Run{ls,W.Push{x,s},st},m,limit) &
  Joins(J.EnterIfVoid{a},t,W.Run{ls,W.Push{x,s},st},m,limit):
  match x:
    case W.Flag{+bit}:
      +entry : W.Flow = W.Run{ls,s,st}
      +empty : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +values = W.leave(W.Fork{bit,go(a,entry,m,limit),go(b,entry,m,limit)})
      +taken = go(a,empty,m,limit)
      (end(t,values,m,limit),end(t,values,m,limit),
       end(t,W.restore(s,W.leave(W.Fork{bit,taken,go(b,empty,m,limit)})),m,limit),
       end(t,W.restore(s,W.leave(W.Fork{bit,taken,empty})),m,limit))
    case W.Small{_}: reject(t,m,limit)
    case W.Large{_}: reject(t,m,limit)
    case W.Signed8{_}: reject(t,m,limit)
    case W.Signed16{_}: reject(t,m,limit)
    case W.Half{_}: reject(t,m,limit)
    case W.Full32{_}: reject(t,m,limit)
    case W.Float32{_}: reject(t,m,limit)
    case W.Float64{_}: reject(t,m,limit)
    case W.Extended{_}: reject(t,m,limit)
    case W.Raised{_,_}: reject(t,m,limit)
    case W.Limb{_,_,_}: reject(t,m,limit)
    case W.Growable{_,_}: reject(t,m,limit)
    case W.Enlarge{_}: reject(t,m,limit)
    case W.Listed{_}: reject(t,m,limit)
    case W.Written{_,_,_}: reject(t,m,limit)
    case W.Owned{_,_}: reject(t,m,limit)
    case W.LowMask{}: reject(t,m,limit)
    case W.AllOnes32{}: reject(t,m,limit)
    case W.Long{_}: reject(t,m,limit)
    case W.Limit{_,_}: reject(t,m,limit)
    case W.Power{_}: reject(t,m,limit)
    case W.Pattern{_}: reject(t,m,limit)
    case W.Length{_}: reject(t,m,limit)
    case W.Index{_,_}: reject(t,m,limit)
    case W.Packed{_,_,_}: reject(t,m,limit)
    case W.DirectSlice{_,_,_}: reject(t,m,limit)
    case W.EmptySlice{_,_,_}: reject(t,m,limit)
    case W.Region{_,_,_,_}: reject(t,m,limit)
    case W.Low{_,_,_}: reject(t,m,limit)
    case W.Shifted64{_,_}: reject(t,m,limit)
    case W.Pointer{_,_}: reject(t,m,limit)
    case W.Offset{_}: reject(t,m,limit)
    case W.Address{_,_,_}: reject(t,m,limit)
    case W.Ref{_,_,_,_}: reject(t,m,limit)
    case W.Position{}: reject(t,m,limit)
    case W.Ending{_}: reject(t,m,limit)
    case W.Output{_,_,_,_}: reject(t,m,limit)
    case W.OutputView{_}: reject(t,m,limit)
    case W.GrowthHeader{_}: reject(t,m,limit)
    case W.Packing{_,_}: reject(t,m,limit)
    case W.Literals{_,_,_,_,_}: reject(t,m,limit)
    case W.OutputBase{}: reject(t,m,limit)
    case W.OutputIndex{_}: reject(t,m,limit)
    case W.OutputCell{_}: reject(t,m,limit)
    case W.Image{_,_,_,_}: reject(t,m,limit)
    case W.Static{_,_,_}: reject(t,m,limit)
    case W.Parcel{_}: reject(t,m,limit)
    case W.SliceBase{_}: reject(t,m,limit)
    case W.FrameView{_,_}: reject(t,m,limit)
    case W.Held{_}: reject(t,m,limit)
    case W.Used64{_,_}: reject(t,m,limit)
    case W.Used{_,_}: reject(t,m,limit)
    case W.Pool{}: reject(t,m,limit)
    case W.Floor{}: reject(t,m,limit)
    case W.Frontier{_,_}: reject(t,m,limit)
    case W.Available{_,_}: reject(t,m,limit)
    case W.Available64{_,_}: reject(t,m,limit)
    case W.Wide{_}: reject(t,m,limit)
    case W.Octet{_}: reject(t,m,limit)
    case W.Record{_,_,_}: reject(t,m,limit)
    case W.Cell{_,_,_}: reject(t,m,limit)
    case W.Inline{_}: reject(t,m,limit)
    case W.Header{_,_}: reject(t,m,limit)
    case W.Rows{_,_,_,_}: reject(t,m,limit)
    case W.Reserved{_}: reject(t,m,limit)
    case W.Elastic{_}: reject(t,m,limit)
    case W.ReadOnly{_}: reject(t,m,limit)
    case W.SliceAt{_,_}: reject(t,m,limit)
    case W.Batch{_,_}: reject(t,m,limit)
    case W.SavedLength{_,_}: reject(t,m,limit)
    case W.Published{_,_,_,_}: reject(t,m,limit)
    case W.PublishedBase{_,_}: reject(t,m,limit)
    case W.SavedOffset{_,_}: reject(t,m,limit)
    case W.SavedScale{_,_}: reject(t,m,limit)
    case W.NewCell{_,_,_}: reject(t,m,limit)
    case W.Building{_,_,_,_,_,_,_,_}: reject(t,m,limit)
    case W.RefWord{_,_,_}: reject(t,m,limit)
    case W.Existing{_,_,_}: reject(t,m,limit)
    case W.Changed{_,_,_}: reject(t,m,limit)
    case W.Column{_,_,_,_}: reject(t,m,limit)
    case W.RowBase{_,_,_,_}: reject(t,m,limit)
    case W.Scaled{_,_}: reject(t,m,limit)
    case W.RowData{_,_}: reject(t,m,limit)
    case W.RowArgument{_,_}: reject(t,m,limit)
    case W.Mutable{_,_,_}: reject(t,m,limit)
    case W.Entry{_,_,_,_}: reject(t,m,limit)
    case W.Dest{_,_}: reject(t,m,limit)
    case W.ScratchWords{_}: reject(t,m,limit)
    case W.Frame{_}: reject(t,m,limit)
    case W.Ceiling{}: reject(t,m,limit)
    case W.PageEnd{}: reject(t,m,limit)
    case W.PageStart{}: reject(t,m,limit)
    case W.Append{_}: reject(t,m,limit)
    case W.OpaqueBit{}: reject(t,m,limit)
    case W.PageCount{}: reject(t,m,limit)
    case W.Capacity{}: reject(t,m,limit)
    case W.Saved{}: reject(t,m,limit)
    case W.Mask{}: reject(t,m,limit)
    case W.Unknown{}: reject(t,m,limit)
    case W.DeferredCall{_,_,_,_,_}: reject(t,m,limit)
    case W.Apart{}: reject(t,m,limit)

def i32(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins(J.EnterIf32{a,b},t,f,m,limit) & Joins(J.EnterIf64{a,b},t,f,m,limit) &
          Joins(J.EnterIfElse{a,b},t,f,m,limit) & Joins(J.EnterIfVoid{a},t,f,m,limit)) ->
  Joins(J.EnterIf32{a,b},t,f,m,limit):
  (ok,_,_,_) = proofs
  ok

def i64(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins(J.EnterIf32{a,b},t,f,m,limit) & Joins(J.EnterIf64{a,b},t,f,m,limit) &
          Joins(J.EnterIfElse{a,b},t,f,m,limit) & Joins(J.EnterIfVoid{a},t,f,m,limit)) ->
  Joins(J.EnterIf64{a,b},t,f,m,limit):
  (_,ok,_,_) = proofs
  ok

def otherwise(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins(J.EnterIf32{a,b},t,f,m,limit) & Joins(J.EnterIf64{a,b},t,f,m,limit) &
          Joins(J.EnterIfElse{a,b},t,f,m,limit) & Joins(J.EnterIfVoid{a},t,f,m,limit)) ->
  Joins(J.EnterIfElse{a,b},t,f,m,limit):
  (_,_,ok,_) = proofs
  ok

def empty(+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat,
        proofs: Joins(J.EnterIf32{a,b},t,f,m,limit) & Joins(J.EnterIf64{a,b},t,f,m,limit) &
          Joins(J.EnterIfElse{a,b},t,f,m,limit) & Joins(J.EnterIfVoid{a},t,f,m,limit)) ->
  Joins(J.EnterIfVoid{a},t,f,m,limit):
  (_,_,_,ok) = proofs
  ok

def simple(+c: J.Item,+t: W.Code,+m: Nat,+ls: W.Locals,+s: W.Stack,+st: W.State,+limit: Nat) ->
  {go(J.first(c,t),W.Run{ls,s,st},m,limit) ==
   go(t,go(J.first(c,W.End{}),W.Run{ls,s,st},m,limit),m,limit) : W.Flow}:
  match c s:
    case J.PlainOp{i} s: end(t,W.steady_step(i,s,ls,st,m,W.scratch()),m,limit)
    case J.EnterBlock{a} s:
      end(t,W.restore(s,W.leave(go(a,W.Run{ls,W.EmptyStack{},st},m,limit))),m,limit)
    case J.DirectCall{_,+n,+a} +s:
      +q = W.invoke(a,n,s,st,W.shared(ls))
      called = W.dispatch(~W.steady_step,~W.bounded,~W.ordinary_call,a,W.call_entry(q,limit),m,W.call_limit(q,limit,limit),limit,W.unallocated(q,W.scratch()))
      end(t,W.restore(W.pending(n,s),W.return_to(q,called,ls)),m,limit)
    case J.EnterLoop{+a} W.EmptyStack{}:
      end(t,W.bounded(a,ls,st,go(a,W.Run{ls,W.EmptyStack{},st},m,limit),m,limit),m,limit)
    case J.EnterLoop{_} W.Push{_,_}: stop(t,m,limit)
    case J.EnterIf32{+a,+b} W.Push{+x,+tail}:
      i32(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,arms(x,tail,a,b,t,m,ls,st,limit))
    case J.EnterIf32{_,_} W.EmptyStack{}: stop(t,m,limit)
    case J.EnterIf64{+a,+b} W.Push{+x,+tail}:
      i64(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,arms(x,tail,a,b,t,m,ls,st,limit))
    case J.EnterIf64{_,_} W.EmptyStack{}: stop(t,m,limit)
    case J.EnterIfElse{+a,+b} W.Push{+x,+tail}:
      otherwise(a,b,t,W.Run{ls,W.Push{x,tail},st},m,limit,arms(x,tail,a,b,t,m,ls,st,limit))
    case J.EnterIfElse{_,_} W.EmptyStack{}: stop(t,m,limit)
    case J.EnterIfVoid{+a} W.Push{+x,+tail}:
      empty(a,W.End{},t,W.Run{ls,W.Push{x,tail},st},m,limit,arms(x,tail,a,W.End{},t,m,ls,st,limit))
    case J.EnterIfVoid{_} W.EmptyStack{}: stop(t,m,limit)

def split(+b: Bool,+x: W.Flow,+y: W.Flow,+whole: W.Code,+p: W.Code,+t: W.Code,+m: Nat,+limit: Nat,
          left: {go(whole,x,m,limit) == go(t,go(p,x,m,limit),m,limit) : W.Flow},
          right: {go(whole,y,m,limit) == go(t,go(p,y,m,limit),m,limit) : W.Flow}) ->
  {go(whole,W.Fork{b,x,y},m,limit) == go(t,go(p,W.Fork{b,x,y},m,limit),m,limit) : W.Flow}:
  +f : W.Flow = W.Fork{b,x,y}
  +lhs = go(whole,f,m,limit)
  +a = go(p,x,m,limit)
  +d = go(p,y,m,limit)
  +rhs : W.Flow = W.Fork{b,go(t,a,m,limit),go(t,d,m,limit)}
  %Equal.sym(W.Flow,go(p,f,m,limit),W.Fork{b,a,d},split_go(p,b,x,y,m,limit)) :
    {lhs == go(t,_,m,limit) : W.Flow}
  %Equal.sym(W.Flow,go(t,W.Fork{b,a,d},m,limit),rhs,split_go(t,b,a,d,m,limit)) :
    {lhs == _ : W.Flow}
  %left : {lhs == W.Fork{b,_,go(t,d,m,limit)} : W.Flow}
  %right : {lhs == W.Fork{b,go(whole,x,m,limit),_} : W.Flow}
  split_go(whole,b,x,y,m,limit)

def single(+c: J.Item,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {go(J.first(c,t),f,m,limit) == go(t,go(J.first(c,W.End{}),f,m,limit),m,limit) : W.Flow}:
  match f:
    case W.Fork{b,+x,+y}:
      split(b,x,y,J.first(c,t),J.first(c,W.End{}),t,m,limit,single(c,t,x,m,limit),single(c,t,y,m,limit))
    case W.Run{ls,s,st}: simple(c,t,m,ls,s,st,limit)
    case W.Trap{}:
      %stop(J.first(c,W.End{}),m,limit) : {go(J.first(c,t),W.Trap{},m,limit) == go(t,_,m,limit) : W.Flow}
      %stop(J.first(c,t),m,limit) : {_ == go(t,W.Trap{},m,limit) : W.Flow}
      stop(t,m,limit)
    case W.Jump{+d,+ls,+st}:
      +j : W.Flow = W.Jump{d,ls,st}
      %jump(J.first(c,W.End{}),m,d,ls,st,limit) : {go(J.first(c,t),j,m,limit) == go(t,_,m,limit) : W.Flow}
      %jump(J.first(c,t),m,d,ls,st,limit) : {_ == go(t,j,m,limit) : W.Flow}
      jump(t,m,d,ls,st,limit)
    case W.Exited{+v,+st}:
      +j : W.Flow = W.Exited{v,st}
      %exit(J.first(c,W.End{}),m,v,st,limit) : {go(J.first(c,t),j,m,limit) == go(t,_,m,limit) : W.Flow}
      %exit(J.first(c,t),m,v,st,limit) : {_ == go(t,j,m,limit) : W.Flow}
      exit(t,m,v,st,limit)

def compose(+p: J.Prefix,+t: W.Code,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {go(J.emit(p,t),f,m,limit) == go(t,go(J.emit(p,W.End{}),f,m,limit),m,limit) : W.Flow}:
  match p:
    case J.DonePrefix{}: end(t,f,m,limit)
    case J.MorePrefix{+x,+xs}:
      +next = go(J.first(x,W.End{}),f,m,limit)
      +a = J.emit(xs,W.End{})
      +b = J.emit(xs,t)
      %Equal.sym(W.Flow,go(J.first(x,b),f,m,limit),go(b,next,m,limit),single(x,b,f,m,limit)) :
        {_ == go(t,go(J.first(x,a),f,m,limit),m,limit) : W.Flow}
      %Equal.sym(W.Flow,go(J.first(x,a),f,m,limit),go(a,next,m,limit),single(x,a,f,m,limit)) :
        {go(b,next,m,limit) == go(t,_,m,limit) : W.Flow}
      compose(xs,t,next,m,limit)
