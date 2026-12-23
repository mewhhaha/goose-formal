import Base
import ./Bits.bend as B
import ./CacheFrame.bend as A
import ./CacheInline.bend as I
import ./CacheRound.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SpongeCode.bend as O
import ./SpongeStage.bend as G
import ./SpongeText.bend as T
import ./Wasm.bend as W
import ./SpongeStore.bend as V

# The bytes after the last full block. A loop packs them into one word.
def tail() -> W.Code: A.body(O.back(148n,O.root()))

# The locals after the five stores.
def stored(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals:
  V.end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,0n,0n,0n,0n,0n)

def locals0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals:
  stored(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)

def locals1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{4n,W.Long{S.count(xs)},W.SetAt{24n,W.Pointer{ptr,xs},W.SetAt{4n,W.Packed{ptr,S.count(xs),xs},W.SetAt{3n,W.Long{0n},W.SetAt{2n,W.Long{0n},locals0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)}}}}}

def at0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> W.Flow: W.Run{locals0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),W.EmptyStack{},O.editing(a,b,c,d,w)}
def at1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> W.Flow: W.Run{locals1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),W.EmptyStack{},O.editing(a,b,c,d,w)}

def end1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals: locals1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)
def lanes1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> T.Sponge: T.Lanes{a,b,c,d,w}
def end0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals: end1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)
def lanes0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> T.Sponge: lanes1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)

def ending(s: T.Sponge, ls: W.Locals) -> W.Flow:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: W.Run{ls,W.EmptyStack{},O.editing(a,b,c,d,k)}

def kept(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals) -> {lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls) == T.Lanes{a,b,c,d,w} : T.Sponge}:
  {==}

def work0(+rest: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(O.front(12n,O.back(6n,tail()),rest),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) == F.path(W.limited_in(rest,at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) : W.Flow}:
  {==}

def cut0() -> {O.front(12n,O.back(6n,tail()),O.back(18n,tail())) == O.back(6n,tail()) : W.Code}: {==}

def part0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(6n,tail()),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) == F.path(W.limited_in(O.back(18n,tail()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) : W.Flow}:
  %cut0() : {F.path(W.limited_in(_,at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) == F.path(W.limited_in(O.back(18n,tail()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) : W.Flow}
  work0(O.back(18n,tail()),a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u)

def chain1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(18n,tail()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) == F.path(W.limited_in(O.back(18n,tail()),ending(lanes1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),end1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)),m,l,u)) : W.Flow}: {==}

def chain0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(6n,tail()),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)) == F.path(W.limited_in(O.back(18n,tail()),ending(lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)),m,l,u)) : W.Flow}:
  Equal.trans(W.Flow,F.path(W.limited_in(O.back(6n,tail()),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)),F.path(W.limited_in(O.back(18n,tail()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),m,l,u)),F.path(W.limited_in(O.back(18n,tail()),ending(lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls),end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls)),m,l,u)),part0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u),chain1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,m,l,u))

