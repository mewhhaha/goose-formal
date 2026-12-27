import Base
import ./Wasm.bend as W
import ./SelectedFlow.bend as F

# An induction principle for the part of the quote which has no
# table-bounded loops. Rewind emits empty labels and the alias resolver
# uses two one-pass loop forms. The proof caller must show that emit
# reconstructs its entire code, including the bodies of every call.
type Branch is Data:
  Word32{}
  Word64{}
  Both{}
  Void{}

type Part is Data:
  FixedEnd{}
  FixedOp{op: W.Instr, t: Part}
  Call{i: W.Immediate,n: Nat,a: Part,t: Part}
  Block{a: Part,t: Part}
  Label{t: Part}
  Aliases{a: Part,t: Part}
  AliasTest{a: Part,t: Part}
  Test{mode: Branch,a: Part,b: Part,t: Part}

def plan(c: W.Code) -> Part:
  match c:
    case W.End{}: FixedEnd{}
    case W.Step{i,t}: FixedOp{i,plan(t)}
    case W.Call{i,n,a,t}: Call{i,n,plan(a),plan(t)}
    case W.Block{a,t}: Block{plan(a),plan(t)}
    case W.Loop{W.End{},t}: Label{plan(t)}
    case W.Loop{W.Step{W.ReadAliases{},a},t}: Aliases{plan(a),plan(t)}
    case W.Loop{W.Step{W.Get{2n},W.Step{W.Eqz32{},a}},t}: AliasTest{plan(a),plan(t)}
    case W.Loop{_,_}: FixedOp{W.Unreachable{},FixedEnd{}}
    case W.IfVoid{a,t}: Test{Void{},plan(a),FixedEnd{},plan(t)}
    case W.IfElse{a,b,t}: Test{Both{},plan(a),plan(b),plan(t)}
    case W.If32{a,b,t}: Test{Word32{},plan(a),plan(b),plan(t)}
    case W.If64{a,b,t}: Test{Word64{},plan(a),plan(b),plan(t)}

def branch(mode: Branch,a: W.Code,b: W.Code,t: W.Code) -> W.Code:
  match mode:
    case Word32{}: W.If32{a,b,t}
    case Word64{}: W.If64{a,b,t}
    case Both{}: W.IfElse{a,b,t}
    case Void{}: W.IfVoid{a,t}

def emit(p: Part) -> W.Code:
  match p:
    case FixedEnd{}: W.End{}
    case FixedOp{i,t}: W.Step{i,emit(t)}
    case Call{i,n,a,t}: W.Call{i,n,emit(a),emit(t)}
    case Block{a,t}: W.Block{emit(a),emit(t)}
    case Label{t}: W.Loop{W.End{},emit(t)}
    case Aliases{a,t}: W.Loop{W.Step{W.ReadAliases{},emit(a)},emit(t)}
    case AliasTest{a,t}: W.Loop{W.Step{W.Get{2n},W.Step{W.Eqz32{},emit(a)}},emit(t)}
    case Test{mode,a,b,t}: branch(mode,emit(a),emit(b),emit(t))

def quote(c: W.Code) -> W.Code:
  emit(plan(c))

def Same(+c: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+k: Nat) -> Type:
  {W.limited_in(c,f,m,n,k) == W.limited_in(c,f,m,10n,k) : W.Flow}

def Stable(+c: W.Code,+m: Nat,+n: Nat) -> Type:
  @+f: W.Flow -> @+k: Nat -> Same(c,f,m,n,k)

def jump(+c: W.Code,+m: Nat,+n: Nat,+k: Nat,+d: Nat,+ls: W.Locals,+st: W.State) -> Same(c,W.Jump{d,ls,st},m,n,k):
  match c:
    case W.End{}: {==}
    case W.Step{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.Call{_,_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}

def trap(+c: W.Code,+m: Nat,+n: Nat,+k: Nat) -> Same(c,W.Trap{},m,n,k):
  match c:
    case W.End{}: {==}
    case W.Step{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.Call{_,_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}

def exit(+c: W.Code,+m: Nat,+n: Nat,+k: Nat,+x: W.Slot,+st: W.State) -> Same(c,W.Exited{x,st},m,n,k):
  match c:
    case W.End{}: {==}
    case W.Step{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.Call{_,_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}

def split(+c: W.Code,+m: Nat,+n: Nat,+b: Bool,+x: W.Flow,+y: W.Flow,+k: Nat,
          l: Same(c,x,m,n,k),r: Same(c,y,m,n,k)) -> Same(c,W.Fork{b,x,y},m,n,k):
  +left = W.limited_in(c,x,m,n,k)
  +right = W.limited_in(c,y,m,n,k)
  +out = W.limited_in(c,W.Fork{b,x,y},m,10n,k)
  %Equal.sym(W.Flow,W.limited_in(c,W.Fork{b,x,y},m,n,k),W.Fork{b,left,right},F.split_limit(c,b,x,y,m,k,n)) :
    {_ == out : W.Flow}
  %Equal.sym(W.Flow,left,W.limited_in(c,x,m,10n,k),l) :
    {W.Fork{b,_,right} == out : W.Flow}
  %Equal.sym(W.Flow,right,W.limited_in(c,y,m,10n,k),r) :
    {W.Fork{b,W.limited_in(c,x,m,10n,k),_} == out : W.Flow}
  Equal.sym(W.Flow,out,W.Fork{b,W.limited_in(c,x,m,10n,k),W.limited_in(c,y,m,10n,k)},F.split_limit(c,b,x,y,m,k,10n))

def invoked(+a: W.Code,+q: W.Invocation,+m: Nat,+n: Nat,+k: Nat,child: Stable(a,m,n)) ->
  {W.machine(~W.bounded,a,W.call_entry(q,n),m,W.call_limit(q,n,n),n,W.unallocated(q,k)) ==
   W.machine(~W.bounded,a,W.call_entry(q,10n),m,W.call_limit(q,10n,10n),10n,W.unallocated(q,k)) : W.Flow}:
  match q n:
    case W.Ordinary{f} _: child(f,k)
    case W.Segment{f,_,_,_,_,_,j} 0n: child(f,Nat.sub(k,j))
    case W.Segment{f,_,_,_,_,_,j} 1n+_: child(f,Nat.sub(k,j))

def call(+a: W.Code,+t: W.Code,+q: W.Invocation,+ls: W.Locals,+s: W.Stack,+m: Nat,+n: Nat,+k: Nat,
         child: Stable(a,m,n),tail: Stable(t,m,n)) ->
  {W.limited_in(t,W.restore(s,W.return_to(q,W.machine(~W.bounded,a,W.call_entry(q,n),m,
      W.call_limit(q,n,n),n,W.unallocated(q,k)),ls)),m,n,k) ==
   W.limited_in(t,W.restore(s,W.return_to(q,W.machine(~W.bounded,a,W.call_entry(q,10n),m,
      W.call_limit(q,10n,10n),10n,W.unallocated(q,k)),ls)),m,10n,k) : W.Flow}:
  +f = W.restore(s,W.return_to(q,W.machine(~W.bounded,a,W.call_entry(q,n),m,W.call_limit(q,n,n),n,W.unallocated(q,k)),ls))
  %invoked(a,q,m,n,k,child) : {W.limited_in(t,f,m,n,k) == W.limited_in(t,W.restore(s,W.return_to(q,_,ls)),m,10n,k) : W.Flow}
  tail(f,k)

def arms(+a: W.Code,+b: W.Code,+f: W.Flow,+bit: Bool,+m: Nat,+n: Nat,+k: Nat,
         yes: Stable(a,m,n),no: Stable(b,m,n)) ->
  {W.Fork{bit,W.limited_in(a,f,m,n,k),W.limited_in(b,f,m,n,k)} ==
   W.Fork{bit,W.limited_in(a,f,m,10n,k),W.limited_in(b,f,m,10n,k)} : W.Flow}:
  +l = W.limited_in(a,f,m,n,k)
  +r = W.limited_in(b,f,m,n,k)
  %yes(f,k) : {W.Fork{bit,l,r} == W.Fork{bit,_,W.limited_in(b,f,m,10n,k)} : W.Flow}
  %no(f,k) : {W.Fork{bit,l,r} == W.Fork{bit,l,_} : W.Flow}
  {==}

def flag(+mode: Branch,+a: W.Code,+b: W.Code,+t: W.Code,+ls: W.Locals,+s: W.Stack,+st: W.State,+bit: Bool,
         +m: Nat,+n: Nat,+k: Nat,yes: Stable(a,m,n),no: Stable(b,m,n),tail: Stable(t,m,n)) ->
  Same(branch(mode,a,b,t),W.Run{ls,W.Push{W.Flag{bit},s},st},m,n,k):
  match mode:
    case Word32{}:
      +f : W.Flow = W.Run{ls,s,st}
      +g = W.leave(W.Fork{bit,W.limited_in(a,f,m,n,k),W.limited_in(b,f,m,n,k)})
      %arms(a,b,f,bit,m,n,k,yes,no) : {W.limited_in(t,g,m,n,k) == W.limited_in(t,W.leave(_),m,10n,k) : W.Flow}
      tail(g,k)
    case Word64{}:
      +f : W.Flow = W.Run{ls,s,st}
      +g = W.leave(W.Fork{bit,W.limited_in(a,f,m,n,k),W.limited_in(b,f,m,n,k)})
      %arms(a,b,f,bit,m,n,k,yes,no) : {W.limited_in(t,g,m,n,k) == W.limited_in(t,W.leave(_),m,10n,k) : W.Flow}
      tail(g,k)
    case Both{}:
      +f : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +g = W.restore(s,W.leave(W.Fork{bit,W.limited_in(a,f,m,n,k),W.limited_in(b,f,m,n,k)}))
      %arms(a,b,f,bit,m,n,k,yes,no) : {W.limited_in(t,g,m,n,k) == W.limited_in(t,W.restore(s,W.leave(_)),m,10n,k) : W.Flow}
      tail(g,k)
    case Void{}:
      +f : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +g = W.restore(s,W.leave(W.Fork{bit,W.limited_in(a,f,m,n,k),f}))
      %yes(f,k) : {W.limited_in(t,g,m,n,k) == W.limited_in(t,W.restore(s,W.leave(W.Fork{bit,_,f})),m,10n,k) : W.Flow}
      tail(g,k)

def Checks(+mode: Branch,+a: W.Code,+b: W.Code,+t: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+k: Nat) -> Type:
  @yes: Stable(a,m,n) -> @no: Stable(b,m,n) -> @tail: Stable(t,m,n) ->
  Same(branch(mode,a,b,t),f,m,n,k)

def conditions(+a: W.Code,+b: W.Code,+t: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+n: Nat,+k: Nat,+s: W.Stack) ->
  Checks(Word32{},a,b,t,W.Run{ls,s,st},m,n,k) & Checks(Word64{},a,b,t,W.Run{ls,s,st},m,n,k) &
  Checks(Both{},a,b,t,W.Run{ls,s,st},m,n,k) & Checks(Void{},a,b,t,W.Run{ls,s,st},m,n,k):
  match s:
    case W.Push{W.Flag{+bit},+rest}:
      (yes => no => tail => flag(Word32{},a,b,t,ls,rest,st,bit,m,n,k,yes,no,tail),
       yes => no => tail => flag(Word64{},a,b,t,ls,rest,st,bit,m,n,k,yes,no,tail),
       yes => no => tail => flag(Both{},a,b,t,ls,rest,st,bit,m,n,k,yes,no,tail),
       yes => no => tail => flag(Void{},a,b,t,ls,rest,st,bit,m,n,k,yes,no,tail))
    case W.EmptyStack{}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Small{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Large{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Signed8{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Signed16{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Half{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Full32{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Float32{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Float64{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Extended{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Raised{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Limb{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.LowMask{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.AllOnes32{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Long{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Limit{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Power{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Pattern{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Length{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Index{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Packed{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.DirectSlice{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.EmptySlice{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Region{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Low{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Shifted64{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Pointer{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Offset{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Address{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Ref{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Position{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Ending{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Output{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.OutputView{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.GrowthHeader{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Packing{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Literals{_,_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.OutputBase{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.OutputIndex{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.OutputCell{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Image{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Static{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Parcel{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.SliceBase{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.FrameView{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Used64{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Used{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Pool{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Floor{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Frontier{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Available{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Available64{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Wide{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Octet{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Record{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Cell{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Inline{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Header{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Rows{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Reserved{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Elastic{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.ReadOnly{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Held{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.SliceAt{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Growable{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Enlarge{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Batch{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.SavedLength{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Published{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.PublishedBase{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.SavedOffset{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.SavedScale{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.NewCell{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Building{_,_,_,_,_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.RefWord{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Existing{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Changed{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Column{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.RowBase{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Scaled{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.RowData{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.RowArgument{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Mutable{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Entry{_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Written{_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Dest{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.ScratchWords{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Frame{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Ceiling{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.PageEnd{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.PageStart{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Listed{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Append{_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.OpaqueBit{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.PageCount{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Capacity{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Saved{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Mask{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Unknown{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Owned{_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.DeferredCall{_,_,_,_,_},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})
    case W.Push{W.Apart{},_}: (_=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==}, _=>_=>_=>{==})

def test(+mode: Branch,+a: W.Code,+b: W.Code,+t: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+n: Nat,+k: Nat,+s: W.Stack,
         proofs: Checks(Word32{},a,b,t,W.Run{ls,s,st},m,n,k) & Checks(Word64{},a,b,t,W.Run{ls,s,st},m,n,k) &
           Checks(Both{},a,b,t,W.Run{ls,s,st},m,n,k) & Checks(Void{},a,b,t,W.Run{ls,s,st},m,n,k)) ->
  Checks(mode,a,b,t,W.Run{ls,s,st},m,n,k):
  match mode:
    case Word32{}:
      (ok,_,_,_) = proofs
      ok
    case Word64{}:
      (_,ok,_,_) = proofs
      ok
    case Both{}:
      (_,_,ok,_) = proofs
      ok
    case Void{}:
      (_,_,_,ok) = proofs
      ok


# A local.get can trap on an unknown value before the test executes.
def fetched(+x: W.Slot,+a: W.Code,+ls: W.Locals,+st: W.State,+m: Nat,+n: Nat,+k: Nat,
            ok: Same(a,W.advance_step(W.Eqz32{},W.Push{x,W.EmptyStack{}},ls,st,m,k),m,n,k)) ->
  Same(W.Step{W.Eqz32{},a},W.push(x,ls,W.EmptyStack{},st),m,n,k):
  match x:
    case W.Flag{_}: ok
    case W.Small{_}: ok
    case W.Large{_}: ok
    case W.Signed8{_}: ok
    case W.Signed16{_}: ok
    case W.Half{_}: ok
    case W.Full32{_}: ok
    case W.Float32{_}: ok
    case W.Float64{_}: ok
    case W.Extended{_}: ok
    case W.Raised{_,_}: ok
    case W.Limb{_,_,_}: ok
    case W.LowMask{}: ok
    case W.AllOnes32{}: ok
    case W.Long{_}: ok
    case W.Limit{_,_}: ok
    case W.Power{_}: ok
    case W.Pattern{_}: ok
    case W.Length{_}: ok
    case W.Index{_,_}: ok
    case W.Packed{_,_,_}: ok
    case W.DirectSlice{_,_,_}: ok
    case W.EmptySlice{_,_,_}: ok
    case W.Region{_,_,_,_}: ok
    case W.Low{_,_,_}: ok
    case W.Shifted64{_,_}: ok
    case W.Pointer{_,_}: ok
    case W.Offset{_}: ok
    case W.Address{_,_,_}: ok
    case W.Ref{_,_,_,_}: ok
    case W.Position{}: ok
    case W.Ending{_}: ok
    case W.Output{_,_,_,_}: ok
    case W.OutputView{_}: ok
    case W.GrowthHeader{_}: ok
    case W.Packing{_,_}: ok
    case W.Literals{_,_,_,_,_}: ok
    case W.OutputBase{}: ok
    case W.OutputIndex{_}: ok
    case W.OutputCell{_}: ok
    case W.Image{_,_,_,_}: ok
    case W.Static{_,_,_}: ok
    case W.Parcel{_}: ok
    case W.SliceBase{_}: ok
    case W.FrameView{_,_}: ok
    case W.Used64{_,_}: ok
    case W.Used{_,_}: ok
    case W.Pool{}: ok
    case W.Floor{}: ok
    case W.Frontier{_,_}: ok
    case W.Available{_,_}: ok
    case W.Available64{_,_}: ok
    case W.Wide{_}: ok
    case W.Octet{_}: ok
    case W.Record{_,_,_}: ok
    case W.Cell{_,_,_}: ok
    case W.Inline{_}: ok
    case W.Header{_,_}: ok
    case W.Rows{_,_,_,_}: ok
    case W.Reserved{_}: ok
    case W.Elastic{_}: ok
    case W.ReadOnly{_}: ok
    case W.Held{_}: ok
    case W.SliceAt{_,_}: ok
    case W.Growable{_,_}: ok
    case W.Enlarge{_}: ok
    case W.Batch{_,_}: ok
    case W.SavedLength{_,_}: ok
    case W.Published{_,_,_,_}: ok
    case W.PublishedBase{_,_}: ok
    case W.SavedOffset{_,_}: ok
    case W.SavedScale{_,_}: ok
    case W.NewCell{_,_,_}: ok
    case W.Building{_,_,_,_,_,_,_,_}: ok
    case W.RefWord{_,_,_}: ok
    case W.Existing{_,_,_}: ok
    case W.Changed{_,_,_}: ok
    case W.Column{_,_,_,_}: ok
    case W.RowBase{_,_,_,_}: ok
    case W.Scaled{_,_}: ok
    case W.RowData{_,_}: ok
    case W.RowArgument{_,_}: ok
    case W.Mutable{_,_,_}: ok
    case W.Entry{_,_,_,_}: ok
    case W.Written{_,_,_}: ok
    case W.Dest{_,_}: ok
    case W.ScratchWords{_}: ok
    case W.Frame{_}: ok
    case W.Ceiling{}: ok
    case W.PageEnd{}: ok
    case W.PageStart{}: ok
    case W.Listed{_}: ok
    case W.Append{_}: ok
    case W.OpaqueBit{}: ok
    case W.PageCount{}: ok
    case W.Capacity{}: ok
    case W.Saved{}: ok
    case W.Mask{}: ok
    case W.Unknown{}: {==}
    case W.DeferredCall{_,_,_,_,_}: ok
    case W.Apart{}: ok
    case W.Owned{_,_}: ok

def stable(+p: Part,+m: Nat,+n: Nat,+f: W.Flow,+k: Nat) -> Same(emit(p),f,m,n,k):
  match p f:
    case p W.Fork{+b,+x,+y}:
      +p : Part = p
      split(emit(p),m,n,b,x,y,k,stable(p,m,n,x,k),stable(p,m,n,y,k))
    case p W.Jump{d,ls,st}: jump(emit(p),m,n,k,d,ls,st)
    case p W.Trap{}: trap(emit(p),m,n,k)
    case p W.Exited{x,st}: exit(emit(p),m,n,k,x,st)
    case FixedEnd{} W.Run{_,_,_}: {==}
    case FixedOp{op,t} W.Run{ls,s,st}: stable(t,m,n,W.advance_step(op,s,ls,st,m,k),k)
    case Block{+a,+t} W.Run{+ls,+s,+st}:
      +entry : W.Flow = W.Run{ls,W.EmptyStack{},st}
      +g = W.restore(s,W.leave(W.limited_in(emit(a),entry,m,n,k)))
      %stable(a,m,n,entry,k) :
        {W.limited_in(emit(t),g,m,n,k) == W.limited_in(emit(t),W.restore(s,W.leave(_)),m,10n,k) : W.Flow}
      stable(t,m,n,g,k)
    case Call{_,+arity,+a,+t} W.Run{+ls,+s,+st}:
      call(emit(a),emit(t),W.invoke(emit(a),arity,s,st,W.shared(ls)),ls,W.pending(arity,s),m,n,k,
        +q => +b => stable(a,m,n,q,b),+q => +b => stable(t,m,n,q,b))
    case Label{t} W.Run{ls,W.EmptyStack{},st}:
      stable(t,m,n,W.once(W.Run{ls,W.EmptyStack{},st}),k)
    case Label{_} W.Run{_,W.Push{_,_},_}: {==}
    case Aliases{+a,+t} W.Run{+ls,W.EmptyStack{},+st}:
      +entry = W.advance_step(W.ReadAliases{},W.EmptyStack{},ls,st,m,k)
      +g = W.once(W.limited_in(emit(a),entry,m,n,k))
      %stable(a,m,n,entry,k) :
        {W.limited_in(emit(t),g,m,n,k) == W.limited_in(emit(t),W.once(_),m,10n,k) : W.Flow}
      stable(t,m,n,g,k)
    case Aliases{_,_} W.Run{_,W.Push{_,_},_}: {==}
    case AliasTest{+a,+t} W.Run{+ls,W.EmptyStack{},+st}:
      +entry = W.advance_step(W.Eqz32{},W.Push{W.get(ls,2n),W.EmptyStack{}},ls,st,m,k)
      +g = W.once(W.limited_in(W.Step{W.Eqz32{},emit(a)},W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m,n,k))
      %fetched(W.get(ls,2n),emit(a),ls,st,m,n,k,stable(a,m,n,entry,k)) :
        {W.limited_in(emit(t),g,m,n,k) == W.limited_in(emit(t),W.once(_),m,10n,k) : W.Flow}
      stable(t,m,n,g,k)
    case AliasTest{_,_} W.Run{_,W.Push{_,_},_}: {==}
    case Test{mode,+a,+b,+t} W.Run{+ls,+s,+st}:
      test(mode,emit(a),emit(b),emit(t),ls,st,m,n,k,s,conditions(emit(a),emit(b),emit(t),ls,st,m,n,k,s),
        +u => +j => stable(a,m,n,u,j),+u => +j => stable(b,m,n,u,j),+u => +j => stable(t,m,n,u,j))

def same(+c: W.Code,+f: W.Flow,+m: Nat,+n: Nat,ok: {quote(c) == c : W.Code}) ->
  {W.limited(c,f,m,n) == W.exec(c,f,m) : W.Flow}:
  %ok : {W.limited(_,f,m,n) == W.exec(_,f,m) : W.Flow}
  stable(plan(c),m,n,f,W.scratch())
