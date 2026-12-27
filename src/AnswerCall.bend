import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./ArrayPathMachine.bend as P
import ./ArrayPathShape.bend as V
import ./LenTargetMachine.bend as E

# A query called by the function answers for it. Every path of the query
# has to leave exactly one Boolean and the output record, because the
# caller keeps only the top of the stack.
type Site is Data:
  Call{}
  Member{}

def after(w: Site) -> W.Code:
  match w:
    case Call{}: E.member()
    case Member{}: E.failure()

def flagged(+w: Site, +b: Bool, +y: W.Locals, +m: Nat, +limit: Nat, state: W.State, ok: V.Clean(P.leaf(W.Push{W.Flag{b},W.EmptyStack{}},state))) ->
  {E.returned(after(w),W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},state},y,m,limit) == P.leaf(W.Push{W.Flag{b},W.EmptyStack{}},state) : S.Value}:
  match w state:
    case Call{} W.Revising{_,_,_,_}: match ok:
    case Call{} W.Linking{_,_,_,_}: match ok:
    case Call{} W.Plain{_}: match ok:
    case Call{} W.FinalAppend{_,_,_}: match ok:
    case Call{} W.Copying{_,_,_}: match ok:
    case Call{} W.WordFrame{_,_,_}: match ok:
    case Call{} W.Editing{W.Flag{_},fields}: match ok:
    case Call{} W.Editing{W.Small{_},fields}: match ok:
    case Call{} W.Editing{W.Large{_},fields}: match ok:
    case Call{} W.Editing{W.Signed8{_},fields}: match ok:
    case Call{} W.Editing{W.Signed16{_},fields}: match ok:
    case Call{} W.Editing{W.Half{_},fields}: match ok:
    case Call{} W.Editing{W.Full32{_},fields}: match ok:
    case Call{} W.Editing{W.Float32{_},fields}: match ok:
    case Call{} W.Editing{W.Float64{_},fields}: match ok:
    case Call{} W.Editing{W.Extended{_},fields}: match ok:
    case Call{} W.Editing{W.Raised{_,_},fields}: match ok:
    case Call{} W.Editing{W.Limb{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.LowMask{},fields}: match ok:
    case Call{} W.Editing{W.AllOnes32{},fields}: match ok:
    case Call{} W.Editing{W.Long{_},fields}: match ok:
    case Call{} W.Editing{W.Limit{_,_},fields}: match ok:
    case Call{} W.Editing{W.Power{_},fields}: match ok:
    case Call{} W.Editing{W.Pattern{_},fields}: match ok:
    case Call{} W.Editing{W.Length{_},fields}: match ok:
    case Call{} W.Editing{W.Index{_,_},fields}: match ok:
    case Call{} W.Editing{W.Packed{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.DirectSlice{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.EmptySlice{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Region{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Low{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Shifted64{_,_},fields}: match ok:
    case Call{} W.Editing{W.Pointer{_,_},fields}: match ok:
    case Call{} W.Editing{W.Offset{_},fields}: match ok:
    case Call{} W.Editing{W.Address{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Ref{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Position{},fields}: match ok:
    case Call{} W.Editing{W.Output{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Apart{},fields}: match ok:
    case Call{} W.Editing{W.OutputView{_},fields}: match ok:
    case Call{} W.Editing{W.GrowthHeader{_},fields}: match ok:
    case Call{} W.Editing{W.Packing{_,_},fields}: match ok:
    case Call{} W.Editing{W.Literals{_,_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.OutputBase{},fields}: match ok:
    case Call{} W.Editing{W.OutputIndex{_},fields}: match ok:
    case Call{} W.Editing{W.OutputCell{_},fields}: match ok:
    case Call{} W.Editing{W.Image{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Static{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Parcel{_},fields}: match ok:
    case Call{} W.Editing{W.SliceBase{_},fields}: match ok:
    case Call{} W.Editing{W.FrameView{_,_},fields}: match ok:
    case Call{} W.Editing{W.Held{_},fields}: match ok:
    case Call{} W.Editing{W.Used64{_,_},fields}: match ok:
    case Call{} W.Editing{W.Used{_,_},fields}: match ok:
    case Call{} W.Editing{W.Pool{},fields}: match ok:
    case Call{} W.Editing{W.Floor{},fields}: match ok:
    case Call{} W.Editing{W.Frontier{_,_},fields}: match ok:
    case Call{} W.Editing{W.Available{_,_},fields}: match ok:
    case Call{} W.Editing{W.Available64{_,_},fields}: match ok:
    case Call{} W.Editing{W.Wide{_},fields}: match ok:
    case Call{} W.Editing{W.Octet{_},fields}: match ok:
    case Call{} W.Editing{W.Ending{_},fields}: match ok:
    case Call{} W.Editing{W.DeferredCall{_,_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Listed{_},fields}: match ok:
    case Call{} W.Editing{W.Append{_},fields}: match ok:
    case Call{} W.Editing{W.Record{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Cell{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Inline{_},fields}: match ok:
    case Call{} W.Editing{W.Header{_,_},fields}: match ok:
    case Call{} W.Editing{W.Rows{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Reserved{_},fields}: match ok:
    case Call{} W.Editing{W.Elastic{_},fields}: match ok:
    case Call{} W.Editing{W.ReadOnly{_},fields}: match ok:
    case Call{} W.Editing{W.SliceAt{_,_},fields}: match ok:
    case Call{} W.Editing{W.Growable{_,_},fields}: match ok:
    case Call{} W.Editing{W.Enlarge{_},fields}: match ok:
    case Call{} W.Editing{W.Batch{_,_},fields}: match ok:
    case Call{} W.Editing{W.SavedLength{_,_},fields}: match ok:
    case Call{} W.Editing{W.Published{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.PublishedBase{_,_},fields}: match ok:
    case Call{} W.Editing{W.SavedOffset{_,_},fields}: match ok:
    case Call{} W.Editing{W.SavedScale{_,_},fields}: match ok:
    case Call{} W.Editing{W.NewCell{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Building{_,_,_,_,_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.RefWord{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Existing{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Lasting{_},fields}: match ok:
    case Call{} W.Editing{W.Changed{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Column{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.RowBase{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Scaled{_,_},fields}: match ok:
    case Call{} W.Editing{W.RowData{_,_},fields}: match ok:
    case Call{} W.Editing{W.RowArgument{_,_},fields}: match ok:
    case Call{} W.Editing{W.Mutable{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Entry{_,_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Written{_,_,_},fields}: match ok:
    case Call{} W.Editing{W.Dest{_,_},fields}: match ok:
    case Call{} W.Editing{W.Frame{_},fields}: match ok:
    case Call{} W.Editing{W.Ceiling{},fields}: match ok:
    case Call{} W.Editing{W.PageEnd{},fields}: match ok:
    case Call{} W.Editing{W.PageStart{},fields}: match ok:
    case Call{} W.Editing{W.OpaqueBit{},fields}: match ok:
    case Call{} W.Editing{W.PageCount{},fields}: match ok:
    case Call{} W.Editing{W.Capacity{},fields}: match ok:
    case Call{} W.Editing{W.Saved{},fields}: {==}
    case Call{} W.Editing{W.Mask{},fields}: match ok:
    case Call{} W.Editing{W.Unknown{},fields}: match ok:
    case Call{} W.Editing{W.Owned{_,_},fields}: match ok:
    case Call{} W.Writing{_,_,_,_,_,_,_}: match ok:
    case Call{} W.Borrowed{_,_,_}: match ok:
    case Call{} W.Returning{_,_,_,_}: match ok:
    case Call{} W.Stores{_,_}: match ok:
    case Member{} W.Revising{_,_,_,_}: match ok:
    case Member{} W.Linking{_,_,_,_}: match ok:
    case Member{} W.Plain{_}: match ok:
    case Member{} W.FinalAppend{_,_,_}: match ok:
    case Member{} W.Copying{_,_,_}: match ok:
    case Member{} W.WordFrame{_,_,_}: match ok:
    case Member{} W.Editing{W.Flag{_},fields}: match ok:
    case Member{} W.Editing{W.Small{_},fields}: match ok:
    case Member{} W.Editing{W.Large{_},fields}: match ok:
    case Member{} W.Editing{W.Signed8{_},fields}: match ok:
    case Member{} W.Editing{W.Signed16{_},fields}: match ok:
    case Member{} W.Editing{W.Half{_},fields}: match ok:
    case Member{} W.Editing{W.Full32{_},fields}: match ok:
    case Member{} W.Editing{W.Float32{_},fields}: match ok:
    case Member{} W.Editing{W.Float64{_},fields}: match ok:
    case Member{} W.Editing{W.Extended{_},fields}: match ok:
    case Member{} W.Editing{W.Raised{_,_},fields}: match ok:
    case Member{} W.Editing{W.Limb{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.LowMask{},fields}: match ok:
    case Member{} W.Editing{W.AllOnes32{},fields}: match ok:
    case Member{} W.Editing{W.Long{_},fields}: match ok:
    case Member{} W.Editing{W.Limit{_,_},fields}: match ok:
    case Member{} W.Editing{W.Power{_},fields}: match ok:
    case Member{} W.Editing{W.Pattern{_},fields}: match ok:
    case Member{} W.Editing{W.Length{_},fields}: match ok:
    case Member{} W.Editing{W.Index{_,_},fields}: match ok:
    case Member{} W.Editing{W.Packed{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.DirectSlice{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.EmptySlice{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Region{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Low{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Shifted64{_,_},fields}: match ok:
    case Member{} W.Editing{W.Pointer{_,_},fields}: match ok:
    case Member{} W.Editing{W.Offset{_},fields}: match ok:
    case Member{} W.Editing{W.Address{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Ref{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Position{},fields}: match ok:
    case Member{} W.Editing{W.Output{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Apart{},fields}: match ok:
    case Member{} W.Editing{W.OutputView{_},fields}: match ok:
    case Member{} W.Editing{W.GrowthHeader{_},fields}: match ok:
    case Member{} W.Editing{W.Packing{_,_},fields}: match ok:
    case Member{} W.Editing{W.Literals{_,_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.OutputBase{},fields}: match ok:
    case Member{} W.Editing{W.OutputIndex{_},fields}: match ok:
    case Member{} W.Editing{W.OutputCell{_},fields}: match ok:
    case Member{} W.Editing{W.Image{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Static{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Parcel{_},fields}: match ok:
    case Member{} W.Editing{W.SliceBase{_},fields}: match ok:
    case Member{} W.Editing{W.FrameView{_,_},fields}: match ok:
    case Member{} W.Editing{W.Held{_},fields}: match ok:
    case Member{} W.Editing{W.Used64{_,_},fields}: match ok:
    case Member{} W.Editing{W.Used{_,_},fields}: match ok:
    case Member{} W.Editing{W.Pool{},fields}: match ok:
    case Member{} W.Editing{W.Floor{},fields}: match ok:
    case Member{} W.Editing{W.Frontier{_,_},fields}: match ok:
    case Member{} W.Editing{W.Available{_,_},fields}: match ok:
    case Member{} W.Editing{W.Available64{_,_},fields}: match ok:
    case Member{} W.Editing{W.Wide{_},fields}: match ok:
    case Member{} W.Editing{W.Octet{_},fields}: match ok:
    case Member{} W.Editing{W.Ending{_},fields}: match ok:
    case Member{} W.Editing{W.DeferredCall{_,_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Listed{_},fields}: match ok:
    case Member{} W.Editing{W.Append{_},fields}: match ok:
    case Member{} W.Editing{W.Record{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Cell{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Inline{_},fields}: match ok:
    case Member{} W.Editing{W.Header{_,_},fields}: match ok:
    case Member{} W.Editing{W.Rows{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Reserved{_},fields}: match ok:
    case Member{} W.Editing{W.Elastic{_},fields}: match ok:
    case Member{} W.Editing{W.ReadOnly{_},fields}: match ok:
    case Member{} W.Editing{W.SliceAt{_,_},fields}: match ok:
    case Member{} W.Editing{W.Growable{_,_},fields}: match ok:
    case Member{} W.Editing{W.Enlarge{_},fields}: match ok:
    case Member{} W.Editing{W.Batch{_,_},fields}: match ok:
    case Member{} W.Editing{W.SavedLength{_,_},fields}: match ok:
    case Member{} W.Editing{W.Published{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.PublishedBase{_,_},fields}: match ok:
    case Member{} W.Editing{W.SavedOffset{_,_},fields}: match ok:
    case Member{} W.Editing{W.SavedScale{_,_},fields}: match ok:
    case Member{} W.Editing{W.NewCell{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Building{_,_,_,_,_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.RefWord{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Existing{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Lasting{_},fields}: match ok:
    case Member{} W.Editing{W.Changed{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Column{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.RowBase{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Scaled{_,_},fields}: match ok:
    case Member{} W.Editing{W.RowData{_,_},fields}: match ok:
    case Member{} W.Editing{W.RowArgument{_,_},fields}: match ok:
    case Member{} W.Editing{W.Mutable{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Entry{_,_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Written{_,_,_},fields}: match ok:
    case Member{} W.Editing{W.Dest{_,_},fields}: match ok:
    case Member{} W.Editing{W.Frame{_},fields}: match ok:
    case Member{} W.Editing{W.Ceiling{},fields}: match ok:
    case Member{} W.Editing{W.PageEnd{},fields}: match ok:
    case Member{} W.Editing{W.PageStart{},fields}: match ok:
    case Member{} W.Editing{W.OpaqueBit{},fields}: match ok:
    case Member{} W.Editing{W.PageCount{},fields}: match ok:
    case Member{} W.Editing{W.Capacity{},fields}: match ok:
    case Member{} W.Editing{W.Saved{},fields}: {==}
    case Member{} W.Editing{W.Mask{},fields}: match ok:
    case Member{} W.Editing{W.Unknown{},fields}: match ok:
    case Member{} W.Editing{W.Owned{_,_},fields}: match ok:
    case Member{} W.Writing{_,_,_,_,_,_,_}: match ok:
    case Member{} W.Borrowed{_,_,_}: match ok:
    case Member{} W.Returning{_,_,_,_}: match ok:
    case Member{} W.Stores{_,_}: match ok:

def single(+w: Site, v: W.Slot, +y: W.Locals, +m: Nat, +limit: Nat, state: W.State, ok: V.Clean(P.leaf(W.Push{v,W.EmptyStack{}},state))) ->
  {E.returned(after(w),W.Run{W.BaseLocals{},W.Push{v,W.EmptyStack{}},state},y,m,limit) == P.leaf(W.Push{v,W.EmptyStack{}},state) : S.Value}:
  match v:
    case W.Flag{+b}: flagged(w,b,y,m,limit,state,ok)
    case W.Small{_}: match ok:
    case W.Large{_}: match ok:
    case W.Signed8{_}: match ok:
    case W.Signed16{_}: match ok:
    case W.Half{_}: match ok:
    case W.Full32{_}: match ok:
    case W.Float32{_}: match ok:
    case W.Float64{_}: match ok:
    case W.Extended{_}: match ok:
    case W.Raised{_,_}: match ok:
    case W.Limb{_,_,_}: match ok:
    case W.LowMask{}: match ok:
    case W.AllOnes32{}: match ok:
    case W.Long{_}: match ok:
    case W.Limit{_,_}: match ok:
    case W.Power{_}: match ok:
    case W.Pattern{_}: match ok:
    case W.Length{_}: match ok:
    case W.Index{_,_}: match ok:
    case W.Packed{_,_,_}: match ok:
    case W.DirectSlice{_,_,_}: match ok:
    case W.EmptySlice{_,_,_}: match ok:
    case W.Region{_,_,_,_}: match ok:
    case W.Low{_,_,_}: match ok:
    case W.Shifted64{_,_}: match ok:
    case W.Pointer{_,_}: match ok:
    case W.Offset{_}: match ok:
    case W.Address{_,_,_}: match ok:
    case W.Ref{_,_,_,_}: match ok:
    case W.Position{}: match ok:
    case W.Output{_,_,_,_}: match ok:
    case W.Apart{}: match ok:
    case W.OutputView{_}: match ok:
    case W.GrowthHeader{_}: match ok:
    case W.Packing{_,_}: match ok:
    case W.Literals{_,_,_,_,_}: match ok:
    case W.OutputBase{}: match ok:
    case W.OutputIndex{_}: match ok:
    case W.OutputCell{_}: match ok:
    case W.Image{_,_,_,_}: match ok:
    case W.Static{_,_,_}: match ok:
    case W.Parcel{_}: match ok:
    case W.SliceBase{_}: match ok:
    case W.FrameView{_,_}: match ok:
    case W.Held{_}: match ok:
    case W.Used64{_,_}: match ok:
    case W.Used{_,_}: match ok:
    case W.Pool{}: match ok:
    case W.Floor{}: match ok:
    case W.Frontier{_,_}: match ok:
    case W.Available{_,_}: match ok:
    case W.Available64{_,_}: match ok:
    case W.Wide{_}: match ok:
    case W.Octet{_}: match ok:
    case W.Ending{_}: match ok:
    case W.DeferredCall{_,_,_,_,_}: match ok:
    case W.Listed{_}: match ok:
    case W.Append{_}: match ok:
    case W.Record{_,_,_}: match ok:
    case W.Cell{_,_,_}: match ok:
    case W.Inline{_}: match ok:
    case W.Header{_,_}: match ok:
    case W.Rows{_,_,_,_}: match ok:
    case W.Reserved{_}: match ok:
    case W.Elastic{_}: match ok:
    case W.ReadOnly{_}: match ok:
    case W.SliceAt{_,_}: match ok:
    case W.Growable{_,_}: match ok:
    case W.Enlarge{_}: match ok:
    case W.Batch{_,_}: match ok:
    case W.SavedLength{_,_}: match ok:
    case W.Published{_,_,_,_}: match ok:
    case W.PublishedBase{_,_}: match ok:
    case W.SavedOffset{_,_}: match ok:
    case W.SavedScale{_,_}: match ok:
    case W.NewCell{_,_,_}: match ok:
    case W.Building{_,_,_,_,_,_,_,_}: match ok:
    case W.RefWord{_,_,_}: match ok:
    case W.Existing{_,_,_}: match ok:
    case W.Lasting{_}: match ok:
    case W.Changed{_,_,_}: match ok:
    case W.Column{_,_,_,_}: match ok:
    case W.RowBase{_,_,_,_}: match ok:
    case W.Scaled{_,_}: match ok:
    case W.RowData{_,_}: match ok:
    case W.RowArgument{_,_}: match ok:
    case W.Mutable{_,_,_}: match ok:
    case W.Entry{_,_,_,_}: match ok:
    case W.Written{_,_,_}: match ok:
    case W.Dest{_,_}: match ok:
    case W.Frame{_}: match ok:
    case W.Ceiling{}: match ok:
    case W.PageEnd{}: match ok:
    case W.PageStart{}: match ok:
    case W.OpaqueBit{}: match ok:
    case W.PageCount{}: match ok:
    case W.Capacity{}: match ok:
    case W.Saved{}: match ok:
    case W.Mask{}: match ok:
    case W.Unknown{}: match ok:
    case W.Owned{_,_}: match ok:

def ended(+w: Site, +ls: W.Locals, +stack: W.Stack, +y: W.Locals, +m: Nat, +limit: Nat, state: W.State, ok: V.Clean(P.leaf(stack,state))) ->
  {E.returned(after(w),W.Run{ls,stack,state},y,m,limit) == P.leaf(stack,state) : S.Value}:
  match stack:
    case W.EmptyStack{}: match ok:
    case W.Push{+v,W.EmptyStack{}}: single(w,v,y,m,limit,state,ok)
    case W.Push{_,W.Push{_,_}}: match ok:

def trapped(+w: Site, +y: W.Locals, +m: Nat, +limit: Nat) -> {E.returned(after(w),W.Trap{},y,m,limit) == S.Fault{} : S.Value}:
  match w:
    case Call{}: {==}
    case Member{}: {==}

def answered(+w: Site, +f: W.Flow, +y: W.Locals, +m: Nat, +limit: Nat, ok: V.Clean(P.strict(f))) ->
  {E.returned(after(w),f,y,m,limit) == P.strict(f) : S.Value}:
  match w f:
    case Call{} W.Run{ls,stack,state}: ended(Call{},ls,stack,y,m,limit,state,ok)
    case Call{} W.Jump{_,_,_}: match ok:
    case Call{} W.Exited{_,_}: match ok:
    case Call{} W.Fork{True{},yes,no}: answered(Call{},yes,y,m,limit,ok)
    case Call{} W.Fork{False{},yes,no}: answered(Call{},no,y,m,limit,ok)
    case Call{} W.Trap{}: trapped(Call{},y,m,limit)
    case Member{} W.Run{ls,stack,state}: ended(Member{},ls,stack,y,m,limit,state,ok)
    case Member{} W.Jump{_,_,_}: match ok:
    case Member{} W.Exited{_,_}: match ok:
    case Member{} W.Fork{True{},yes,no}: answered(Member{},yes,y,m,limit,ok)
    case Member{} W.Fork{False{},yes,no}: answered(Member{},no,y,m,limit,ok)
    case Member{} W.Trap{}: trapped(Member{},y,m,limit)
