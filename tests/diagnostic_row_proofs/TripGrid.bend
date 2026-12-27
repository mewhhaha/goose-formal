import Base
import ./Wasm.bend as W
import ./DiagnosticGrid.bend as D

# Canonical locations after refreshing a compiled loop header.
def ready(ls: W.Locals) -> W.Locals:
  W.new_round(32n,D.bases(ls))

def enter(key: Nat,j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{key,W.Long{j},ready(ls)}

def run(code: W.Code,ls: W.Locals,g: D.Grid,m: Nat) -> W.Flow:
  W.looped_within(code,W.Run{ls,W.EmptyStack{},D.state(g)},m,3120n)
