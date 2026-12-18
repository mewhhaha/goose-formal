import Base
import ./PROOF.bend as User
import ./Wasm.bend as W
import ./RowRange.bend as D
import ./RowBranch.bend as J
import ./RowMemory.bend as Mem

# Projections of the immutable receiver. The entry proof checks the
# offsets and column layout against the actual Wasm parameters.
def layout(style: J.Style, xs: List<&2,List<&2,Nat>>, p: Nat, pair: W.Slot, fields: W.Slot) -> W.Slot:
  match style:
    case J.Embedded{}: W.Rows{p,56n,W.Column{0n,0n,W.Word{},W.Unknown{}},xs}
    case J.Borrowed{}: W.Rows{p,35n,pair,xs}
    case J.Mapped{}: W.Rows{p,16n,pair,xs}
    case J.Copied{}:
      W.Rows{p,24n,Bool.pick(W.Slot,User.first_pair(),pair,fields),xs}
    case J.Classified{}: W.Rows{p,24n,fields,xs}

def table(style: J.Style, xs: List<&2,List<&2,Nat>>, p: Nat) -> W.Slot:
  layout(style,xs,p,W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}},
    W.Column{8n,1n,W.Word{},W.Column{16n,2n,W.Word{},W.Unknown{}}})

def receiver(style: J.Style, n: Nat, ptr: Nat, h: Nat, a: W.Slot) -> W.Slot:
  match style:
    case J.Embedded{}:
      W.Record{ptr,0n,W.Cell{1032n,W.Inline{a},W.Cell{1752n,W.Long{n},W.Unknown{}}}}
    case J.Borrowed{}:
      W.Record{ptr,0n,W.Cell{0n,W.Header{h,a},W.Cell{52n,W.Long{n},W.Unknown{}}}}
    case J.Mapped{}:
      W.Record{ptr,0n,W.Cell{22n,W.Header{h,a},W.Cell{54n,W.Long{n},W.Unknown{}}}}
    case _: W.Record{ptr,0n,W.Cell{106n,W.Header{h,a},W.Unknown{}}}

def program(xs: List<&2,List<&2,Nat>>, n: Nat, +ptrs: Mem.Pointers) -> W.Slot:
  receiver(User.style(),n,Mem.base(ptrs),Mem.header(ptrs),table(User.style(),xs,Mem.first(ptrs)))

def primary(+r: W.Slot, +x: Nat, +n: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{n},W.SetAt{5n,W.Long{i},
        W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.Saved{},W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},
        W.SetAt{0n,r,ls}}}}}}}}}

def ready(style: J.Style, +r: W.Slot, +x: Nat, +n: Nat, +i: Nat, +ls: W.Locals) -> W.Locals:
  match style:
    case J.Mapped{}:
      W.SetAt{8n,W.Saved{},W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.Long{n},
        W.SetAt{4n,W.Long{i},W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},
        W.SetAt{0n,r,ls}}}}}}}}}
    case J.Copied{}:
      W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,r,W.SetAt{8n,W.Frame{0n},
        W.SetAt{7n,W.Saved{},W.SetAt{6n,W.Frame{0n},W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{i},
        W.SetAt{3n,W.get(ls,3n),W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}}}}
    case J.Classified{}:
      W.SetAt{11n,W.get(ls,11n),W.SetAt{10n,W.Long{i},W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),
        W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,r,W.SetAt{5n,W.Frame{0n},W.SetAt{4n,W.Saved{},
        W.SetAt{3n,W.Frame{0n},W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{x},W.SetAt{0n,r,ls}}}}}}}}}}}}
    case _: primary(r,x,n,i,ls)

def initial(style: J.Style, +r: W.Slot, n: Nat, i: Nat, ls: W.Locals) -> W.Locals:
  match style:
    case J.Mapped{}:
      W.SetAt{5n,W.Long{n},W.SetAt{4n,W.Long{i},W.SetAt{8n,W.Saved{},ls}}}
    case J.Copied{}:
      W.SetAt{5n,W.Long{n},W.SetAt{4n,W.Long{i},W.SetAt{3n,Mem.payload(r),W.SetAt{10n,Mem.head(r),W.SetAt{9n,r,
        W.SetAt{8n,W.Frame{0n},W.SetAt{7n,W.Saved{},W.SetAt{7n,W.Frame{24n},W.SetAt{6n,W.Frame{0n},ls}}}}}}}}}
    case J.Classified{}:
      W.SetAt{11n,W.Long{n},W.SetAt{10n,W.Long{i},W.SetAt{9n,Mem.payload(r),W.SetAt{7n,Mem.head(r),W.SetAt{6n,r,
        W.SetAt{5n,W.Frame{0n},W.SetAt{4n,W.Saved{},W.SetAt{4n,W.Frame{24n},W.SetAt{3n,W.Frame{0n},ls}}}}}}}}}
    case _:
      W.SetAt{6n,W.Long{n},W.SetAt{5n,W.Long{i},W.SetAt{3n,W.Saved{},ls}}}

def advance(style: J.Style, +r: W.Slot, n: Nat, +i: Nat, ls: W.Locals) -> W.Locals:
  match style:
    case J.Embedded{}:
      W.SetAt{5n,W.Long{D.next(i)},W.SetAt{8n,Mem.payload(r),W.SetAt{4n,Mem.head(r),W.SetAt{7n,W.Long{i},ls}}}}
    case J.Borrowed{}:
      W.SetAt{5n,W.Long{D.next(i)},W.SetAt{4n,Mem.address(Mem.payload(r),i),W.SetAt{8n,Mem.payload(r),
        W.SetAt{4n,Mem.head(r),W.SetAt{7n,W.Long{i},ls}}}}}
    case J.Mapped{}:
      W.SetAt{4n,W.Long{D.next(i)},W.SetAt{7n,Mem.payload(r),W.SetAt{9n,Mem.head(r),W.SetAt{6n,W.Long{i},ls}}}}
    case J.Copied{}:
      W.SetAt{4n,W.Long{D.next(i)},W.SetAt{11n,Mem.address(Mem.payload(r),i),W.SetAt{10n,W.Frame{0n},
        W.SetAt{5n,W.Long{n},W.SetAt{3n,Mem.payload(r),W.SetAt{10n,Mem.head(r),ls}}}}}}
    case J.Classified{}:
      W.SetAt{10n,W.Long{D.next(i)},W.SetAt{8n,Mem.address(Mem.payload(r),i),W.SetAt{7n,W.Frame{0n},
        W.SetAt{11n,W.Long{n},W.SetAt{9n,Mem.payload(r),W.SetAt{7n,Mem.head(r),ls}}}}}}
