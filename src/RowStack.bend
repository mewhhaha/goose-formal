import Base
import ./PROOF.bend as User
import ./Wasm.bend as W
import ./RowMemory.bend as Mem

# Both traversals snapshot a 40-byte binding before testing its
# fields. The extra ordinal parameter shifts the local numbering.
def columns(pair: Bool) -> W.Slot:
  match pair:
    case True{}:
      W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},W.Unknown{}}}}
    case False{}:
      W.Column{24n,3n,W.Word{},W.Column{32n,4n,W.Word{},W.Unknown{}}}

def program(xs: List<&2,List<&2,Nat>>, +ptrs: Mem.Pointers) -> W.Slot:
  a : W.Slot = W.Rows{Mem.first(ptrs),40n,columns(User.pair()),xs}
  W.Record{Mem.base(ptrs),0n,W.Cell{57n,W.Header{Mem.header(ptrs),a},W.Unknown{}}}

def initial(pair: Bool, r: W.Slot, n: Nat, ls: W.Locals) -> W.Locals:
  match pair:
    case True{}:
      W.SetAt{4n,W.Long{n},W.SetAt{9n,Mem.head(r),W.SetAt{8n,W.Frame{0n},
        W.SetAt{7n,W.Saved{},W.SetAt{7n,W.Frame{40n},W.SetAt{6n,W.Frame{0n},ls}}}}}}
    case False{}:
      W.SetAt{3n,W.Long{n},W.SetAt{8n,Mem.head(r),W.SetAt{7n,W.Frame{0n},
        W.SetAt{6n,W.Saved{},W.SetAt{6n,W.Frame{40n},W.SetAt{5n,W.Frame{0n},ls}}}}}}

def ready(pair: Bool, r: W.Slot, x: Nat, y: Nat, i: Nat, +ls: W.Locals) -> W.Locals:
  match pair:
    case True{}:
      W.SetAt{8n,W.Frame{0n},W.SetAt{7n,W.Saved{},W.SetAt{6n,W.Frame{0n},
        W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{i},W.SetAt{3n,W.get(ls,3n),
        W.SetAt{2n,W.Long{y},W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}
    case False{}:
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.Frame{0n},W.SetAt{6n,W.Saved{},
        W.SetAt{5n,W.Frame{0n},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Long{i},
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}

def advance(pair: Bool, +r: W.Slot, +j: Nat, ls: W.Locals) -> W.Locals:
  match pair:
    case True{}:
      W.SetAt{10n,Mem.address(Mem.payload(r),j),W.SetAt{5n,Mem.payload(r),W.SetAt{10n,Mem.head(r),
        W.SetAt{9n,W.Frame{0n},W.SetAt{4n,W.Long{j},ls}}}}}
    case False{}:
      W.SetAt{9n,Mem.address(Mem.payload(r),j),W.SetAt{4n,Mem.payload(r),W.SetAt{9n,Mem.head(r),
        W.SetAt{8n,W.Frame{0n},W.SetAt{3n,W.Long{j},ls}}}}}
