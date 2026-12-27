import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./DiagnosticIndex.bend as I

# Each working row and each initialization snapshot may hold a distinct
# write history. Extract just the four predecessor words for the update.
type Grid is Data:
  Rows{a: W.WordWrites,b: W.WordWrites,c: W.WordWrites,
       x: W.WordWrites,y: W.WordWrites,z: W.WordWrites}

def prev2(g: Grid) -> W.WordWrites:
  match g:
    case Rows{a,b,c,x,y,z}: a

def prev(g: Grid) -> W.WordWrites:
  match g:
    case Rows{a,b,c,x,y,z}: b

def curr(g: Grid) -> W.WordWrites:
  match g:
    case Rows{a,b,c,x,y,z}: c

def replace(g: Grid,a: W.WordWrites,b: W.WordWrites,c: W.WordWrites) -> W.State:
  match g:
    case Rows{old_a,old_b,old_c,x,y,z}: I.live(3120n,I.rows(a,b,c,x,y,z))

def state(+g: Grid) -> W.State:
  replace(g,prev2(g),prev(g),curr(g))

def bases(ls: W.Locals) -> W.Locals:
  W.SetAt{25n,W.Frame{1040n},W.SetAt{24n,W.Frame{520n},W.SetAt{23n,W.Frame{0n},ls}}}

# Integer addition uses the ordinary direct-slice ABI of the first
# argument. Neither of the input slices aliases the scratch rows.
def input(ptr: Nat,+text: List<&2,Nat>,ls: W.Locals) -> W.Locals:
  W.SetAt{0n,W.DirectSlice{ptr,S.count(text),text},ls}

def run(code: W.Code,ls: W.Locals,g: Grid,m: Nat) -> W.Flow:
  W.limited_in(code,W.Run{ls,W.EmptyStack{},state(g)},m,10n,3120n)
