import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as P

# A scalar return consists of one result and the restored stack
# pointer. Keep every other slot distinguishable, including addresses.
type Cell is Data:
  Integer{n: Nat}
  Boolean{b: Bool}
  Pointer{}
  # A constant such as -1, which the interpreter keeps by its bits.
  Edge{negative: Bool, bits: Nat}
  Other{s: W.Slot}

def cell(s: W.Slot) -> Cell:
  match s:
    case W.Long{n}: Integer{n}
    case W.Flag{b}: Boolean{b}
    case W.Saved{}: Pointer{}
    case W.Limit{b,k}: Edge{b,k}
    case x: Other{x}

def slot(s: Cell) -> W.Slot:
  match s:
    case Integer{n}: W.Long{n}
    case Boolean{b}: W.Flag{b}
    case Pointer{}: W.Saved{}
    case Edge{b,k}: W.Limit{b,k}
    case Other{x}: x

def inverse(+s: W.Slot) -> {slot(cell(s)) == s : W.Slot}:
  match s:
    case W.Flag{_}: {==}
    case W.Small{_}: {==}
    case W.Large{_}: {==}
    case W.Signed8{_}: {==}
    case W.Signed16{_}: {==}
    case W.Half{_}: {==}
    case W.Full32{_}: {==}
    case W.Float32{_}: {==}
    case W.Float64{_}: {==}
    case W.Extended{_}: {==}
    case W.Raised{_,_}: {==}
    case W.Limb{_,_,_}: {==}
    case W.LowMask{}: {==}
    case W.AllOnes32{}: {==}
    case W.Long{_}: {==}
    case W.Limit{_,_}: {==}
    case W.Power{_}: {==}
    case W.Pattern{_}: {==}
    case W.Length{_}: {==}
    case W.Index{_,_}: {==}
    case W.Packed{_,_,_}: {==}
    case W.DirectSlice{_,_,_}: {==}
    case W.EmptySlice{_,_,_}: {==}
    case W.Region{_,_,_,_}: {==}
    case W.Low{_,_,_}: {==}
    case W.Shifted64{_,_}: {==}
    case W.Pointer{_,_}: {==}
    case W.Offset{_}: {==}
    case W.Address{_,_,_}: {==}
    case W.Ref{_,_,_,_}: {==}
    case W.Position{}: {==}
    case W.Ending{_}: {==}
    case W.Output{_,_,_,_}: {==}
    case W.OutputView{_}: {==}
    case W.GrowthHeader{_}: {==}
    case W.Packing{_,_}: {==}
    case W.Literals{_,_,_,_,_}: {==}
    case W.OutputBase{}: {==}
    case W.OutputIndex{_}: {==}
    case W.OutputCell{_}: {==}
    case W.Image{_,_,_,_}: {==}
    case W.Static{_,_,_}: {==}
    case W.Parcel{_}: {==}
    case W.SliceBase{_}: {==}
    case W.FrameView{_,_}: {==}
    case W.Used64{_,_}: {==}
    case W.Used{_,_}: {==}
    case W.Pool{}: {==}
    case W.Floor{}: {==}
    case W.Frontier{_,_}: {==}
    case W.Available{_,_}: {==}
    case W.Available64{_,_}: {==}
    case W.Wide{_}: {==}
    case W.Octet{_}: {==}
    case W.Record{_,_,_}: {==}
    case W.Cell{_,_,_}: {==}
    case W.Inline{_}: {==}
    case W.Header{_,_}: {==}
    case W.Rows{_,_,_,_}: {==}
    case W.Reserved{_}: {==}
    case W.Elastic{_}: {==}
    case W.ReadOnly{_}: {==}
    case W.Held{_}: {==}
    case W.SliceAt{_,_}: {==}
    case W.Growable{_,_}: {==}
    case W.Enlarge{_}: {==}
    case W.Batch{_,_}: {==}
    case W.SavedLength{_,_}: {==}
    case W.Published{_,_,_,_}: {==}
    case W.PublishedBase{_,_}: {==}
    case W.SavedOffset{_,_}: {==}
    case W.SavedScale{_,_}: {==}
    case W.NewCell{_,_,_}: {==}
    case W.Building{_,_,_,_,_,_,_,_}: {==}
    case W.RefWord{_,_,_}: {==}
    case W.Existing{_,_,_}: {==}
    case W.Lasting{_}: {==}
    case W.Changed{_,_,_}: {==}
    case W.Column{_,_,_,_}: {==}
    case W.RowBase{_,_,_,_}: {==}
    case W.Scaled{_,_}: {==}
    case W.RowData{_,_}: {==}
    case W.RowArgument{_,_}: {==}
    case W.Mutable{_,_,_}: {==}
    case W.Entry{_,_,_,_}: {==}
    case W.Written{_,_,_}: {==}
    case W.Dest{_,_}: {==}
    case W.Frame{_}: {==}
    case W.Ceiling{}: {==}
    case W.PageEnd{}: {==}
    case W.PageStart{}: {==}
    case W.Listed{_}: {==}
    case W.Append{_}: {==}
    case W.OpaqueBit{}: {==}
    case W.PageCount{}: {==}
    case W.Capacity{}: {==}
    case W.Saved{}: {==}
    case W.Mask{}: {==}
    case W.Unknown{}: {==}
    case W.DeferredCall{_,_,_,_,_}: {==}
    case W.Apart{}: {==}
    case W.Owned{_,_}: {==}

def result(v: Cell, sp: Cell) -> S.Value:
  match v sp:
    case Integer{n} Pointer{}: S.word(n)
    case Boolean{b} Pointer{}: S.bit(b)
    case Edge{b,k} Pointer{}: S.boundary(b,k)
    case _ _: S.Fault{}

# Observe only leaves that can safely resume the caller. A fault or
# an unrecognized machine state cannot establish a successful call.
def project(f: W.Flow) -> S.Value:
  match f:
    case W.Fork{b,x,y}: S.choose(S.bit(b),project(x),project(y))
    case W.Run{ls,W.Push{v,W.EmptyStack{}},W.Plain{sp}}: result(cell(v),cell(sp))
    case _: S.Fault{}

def push(v: S.Atom, ls: W.Locals, saved: W.Stack) -> W.Flow:
  match v:
    case S.Word{n}: W.Run{ls,W.Push{W.Long{n},saved},W.Plain{W.Saved{}}}
    case S.Bit{b}: W.Run{ls,W.Push{W.Flag{b},saved},W.Plain{W.Saved{}}}
    case S.Limit{b,k}: W.Run{ls,W.Push{W.Limit{b,k},saved},W.Plain{W.Saved{}}}
    case _: W.Trap{}

def restore(v: W.Slot, sp: W.Slot, ls: W.Locals, saved: W.Stack) -> W.Flow:
  P.path(W.restore(saved,W.Run{ls,W.returned(W.Push{v,W.EmptyStack{}}),W.Plain{sp}}))

def Matches(value: S.Value, ls: W.Locals, s: W.Stack, f: W.Flow) -> Type:
  match value:
    case S.Good{v}: {f == push(v,ls,s) : W.Flow}
    case S.Fault{}: Unit

def answer(+x: Cell, +sp: Cell, +ls: W.Locals, +s: W.Stack) ->
  Matches(result(x,sp),ls,s,restore(slot(x),slot(sp),ls,s)):
  match x sp s:
    case Integer{_} Pointer{} W.EmptyStack{}: {==}
    case Integer{_} Pointer{} W.Push{_,_}: {==}
    case Boolean{_} Pointer{} W.EmptyStack{}: {==}
    case Boolean{_} Pointer{} W.Push{_,_}: {==}
    case Edge{_,_} Pointer{} W.EmptyStack{}: {==}
    case Edge{_,_} Pointer{} W.Push{_,_}: {==}
    case Integer{_} Integer{_} _: Unit{}
    case Integer{_} Boolean{_} _: Unit{}
    case Integer{_} Edge{_,_} _: Unit{}
    case Integer{_} Other{_} _: Unit{}
    case Boolean{_} Integer{_} _: Unit{}
    case Boolean{_} Boolean{_} _: Unit{}
    case Boolean{_} Edge{_,_} _: Unit{}
    case Boolean{_} Other{_} _: Unit{}
    case Edge{_,_} Integer{_} _: Unit{}
    case Edge{_,_} Boolean{_} _: Unit{}
    case Edge{_,_} Edge{_,_} _: Unit{}
    case Edge{_,_} Other{_} _: Unit{}
    case Pointer{} _ _: Unit{}
    case Other{_} _ _: Unit{}

def plain(+x: W.Slot, +sp: W.Slot, +ls: W.Locals, +s: W.Stack) ->
  Matches(result(cell(x),cell(sp)),ls,s,restore(x,sp,ls,s)):
  %inverse(x) : Matches(result(cell(x),cell(sp)),ls,s,restore(_,sp,ls,s))
  %inverse(sp) : Matches(result(cell(x),cell(sp)),ls,s,restore(slot(cell(x)),_,ls,s))
  answer(cell(x),cell(sp),ls,s)

def split(+b: Bool, +x: W.Flow, +y: W.Flow, +ls: W.Locals, +s: W.Stack,
          ih: Matches(S.choose(S.bit(b),project(x),project(y)),ls,s,
            P.path(W.restore(s,W.resume(Bool.pick(W.Flow,b,x,y),ls))))) ->
  Matches(project(W.Fork{b,x,y}),ls,s,P.path(W.restore(s,W.resume(W.Fork{b,x,y},ls)))):
  match b s:
    case True{} W.EmptyStack{}: ih
    case True{} W.Push{_,_}: ih
    case False{} W.EmptyStack{}: ih
    case False{} W.Push{_,_}: ih

def resume(+f: W.Flow, +ls: W.Locals, +s: W.Stack) ->
  Matches(project(f),ls,s,P.path(W.restore(s,W.resume(f,ls)))):
  match f:
    case W.Fork{True{},+x,+y}: split(True{},x,y,ls,s,resume(x,ls,s))
    case W.Fork{False{},+x,+y}: split(False{},x,y,ls,s,resume(y,ls,s))
    case W.Run{_,W.Push{v,W.EmptyStack{}},W.Plain{sp}}: plain(v,sp,ls,s)
    case W.Run{_,W.EmptyStack{},_}: Unit{}
    case W.Run{_,W.Push{_,W.Push{_,_}},_}: Unit{}
    case W.Run{_,_,W.FinalAppend{_,_,_}}: Unit{}
    case W.Run{_,_,W.Revising{_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Linking{_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Copying{_,_,_}}: Unit{}
    case W.Run{_,_,W.WordFrame{_,_,_}}: Unit{}
    case W.Run{_,_,W.Editing{_,_}}: Unit{}
    case W.Run{_,_,W.Writing{_,_,_,_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Borrowed{_,_,_}}: Unit{}
    case W.Run{_,_,W.Returning{_,_,_,_}}: Unit{}
    case W.Run{_,_,W.Stores{_,_}}: Unit{}
    case W.Trap{}: Unit{}
    case W.Jump{_,_,_}: Unit{}
    case W.Exited{_,_}: Unit{}

def call(+f: W.Flow, +ls: W.Locals, +s: W.Stack, +v: S.Atom,
         ok: {project(f) == S.Good{v} : S.Value}) ->
  {P.path(W.restore(s,W.resume(f,ls))) == push(v,ls,s) : W.Flow}:
  %ok : Matches(_,ls,s,P.path(W.restore(s,W.resume(f,ls))))
  resume(f,ls,s)
