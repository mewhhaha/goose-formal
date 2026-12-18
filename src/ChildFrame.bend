import Base
import ./Wasm.bend as W

# Read the two table descriptors from the actual Program input.
def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,head,_}}: head
    case _: W.Unknown{}

def rows(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,data},_}}: data
    case _: W.Unknown{}

def address(data: W.Slot, i: Nat) -> W.Slot:
  match data:
    case W.Rows{base,stride,cols,xs}: W.row_pointer(base,stride,cols,xs,i)
    case _: W.Unknown{}

def second(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,head,_}}}: head
    case _: W.Unknown{}

def data(head: W.Slot) -> W.Slot:
  match head:
    case W.Header{_,base}: base
    case _: W.Unknown{}
