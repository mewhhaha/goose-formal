import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

# Retain a row pointer across two writes. Each load must see the
# latest value, even when the pointer predates both stores.
def columns() -> W.Slot:
  W.SliceAt{8n,W.Column{0n,0n,W.Dword{},W.Column{4n,1n,W.Word{},W.Column{12n,2n,W.Dword{},W.Unknown{}}}}}

def input(x: Nat, y: Nat) -> W.Locals:
  +rows : List<&2,List<&2,Nat>> = [[1n,2n,3n],[x,y,4n]]
  +fields : W.Slot = W.Entry{0n,0n,W.Long{7n},W.Entry{8n,1n,W.Rows{300n,16n,columns(),rows},W.Unknown{}}}
  +ptr = W.match_address(W.Editing{W.Saved{},fields},300n,16n,columns(),rows,1n)
  W.SetAt{1n,ptr,W.SetAt{0n,W.Mutable{100n,0n,fields},W.BaseLocals{}}}

def run(code: W.Code,x: Nat,y: Nat) -> S.Value:
  W.run(code,input(x,y),0n)

def at_word(rest: W.Code) -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Small32{4n},W.Step{W.Add32{},rest}}}

def copy_low() -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Get{1n},W.Step{W.Load32{0n},W.Step{W.Store32{12n},W.End{}}}}}

def copy_word() -> W.Code:
  W.Step{W.Get{0n},at_word(W.Step{W.Load64{},W.Step{W.Store64{},copy_low()}})}

def load_both() -> W.Code:
  W.Step{W.Get{1n},W.Step{W.Small32{37n},W.Step{W.Store32{0n},
    at_word(W.Step{W.Const64{11n},W.Step{W.Store64{},copy_word()}})}}}

def current(x: Nat,y: Nat) ->
  {run(load_both(),x,y) == S.Good{S.Field{0n,S.Word{11n},
    S.Field{1n,S.Table{[[1n,2n,3n],[37n,11n,37n]]},S.EmptyRecord{}}}} : S.Value}:
  {==}

def header(x: Nat,y: Nat) ->
  {run(W.Step{W.Get{0n},W.Step{W.Const64{1n},W.Step{W.StoreNext64{},W.End{}}}},x,y) ==
    S.Fault{} : S.Value}:
  {==}

def width(x: Nat,y: Nat) ->
  {run(W.Step{W.Get{1n},W.Step{W.Const64{1n},W.Step{W.Store64{},W.End{}}}},x,y) ==
    S.Fault{} : S.Value}:
  {==}
