import Base
import ./Wasm.bend as W

# A result is read through its slot. Name the three slots that a
# finished table query can leave, and recover the slot from its name.
# One enumeration then serves every reader of such a result.
type Name is Data:
  Bit{value: Bool}
  Kept{}
  Nothing{}
  Other{}

def kind(t: W.Slot) -> Name:
  match t:
    case W.Flag{b}: Bit{b}
    case W.Saved{}: Kept{}
    case W.Unknown{}: Nothing{}
    case _: Other{}

def slot(k: Name,t: W.Slot) -> W.Slot:
  match k:
    case Bit{b}: W.Flag{b}
    case Kept{}: W.Saved{}
    case Nothing{}: W.Unknown{}
    case Other{}: t

def exact(t: W.Slot) -> {t == slot(kind(t),t) : W.Slot}:
  match t:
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
    case W.Held{_}: {==}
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
    case W.SliceAt{_,_}: {==}
    case W.Batch{_,_}: {==}
    case W.Listed{_}: {==}
    case W.Append{_}: {==}
    case W.SavedLength{_,_}: {==}
    case W.Published{_,_,_,_}: {==}
    case W.Owned{_,_}: {==}
    case W.PublishedBase{_,_}: {==}
    case W.SavedOffset{_,_}: {==}
    case W.SavedScale{_,_}: {==}
    case W.NewCell{_,_,_}: {==}
    case W.Building{_,_,_,_,_,_,_,_}: {==}
    case W.RefWord{_,_,_}: {==}
    case W.Existing{_,_,_}: {==}
    case W.Changed{_,_,_}: {==}
    case W.Column{_,_,_,_}: {==}
    case W.RowBase{_,_,_,_}: {==}
    case W.Scaled{_,_}: {==}
    case W.RowData{_,_}: {==}
    case W.RowArgument{_,_}: {==}
    case W.Mutable{_,_,_}: {==}
    case W.Entry{_,_,_,_}: {==}
    case W.Dest{_,_}: {==}
    case W.ScratchWords{_}: {==}
    case W.Frame{_}: {==}
    case W.Ceiling{}: {==}
    case W.PageEnd{}: {==}
    case W.PageStart{}: {==}
    case W.OpaqueBit{}: {==}
    case W.PageCount{}: {==}
    case W.Capacity{}: {==}
    case W.Saved{}: {==}
    case W.Mask{}: {==}
    case W.Unknown{}: {==}
    case W.DeferredCall{_,_,_,_,_}: {==}
    case W.Apart{}: {==}
    case W.Limb{_,_,_}: {==}
    case W.Growable{_,_}: {==}
    case W.Enlarge{_}: {==}
    case W.Written{_,_,_}: {==}
