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

# The code after the block loop writes its five words to the record.

def locals0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals:
  O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)

def locals1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{b},W.SetAt{24n,W.Mutable{r,8n,h},W.SetAt{24n,W.Mutable{r,0n,h},locals0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)}}}

def locals2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{d},W.SetAt{24n,W.Mutable{r,24n,h},W.SetAt{2n,W.Long{c},W.SetAt{24n,W.Mutable{r,16n,h},locals1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)}}}}

def locals3(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals:
  W.SetAt{2n,W.Long{w},W.SetAt{24n,W.Mutable{r,32n,h},locals2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)}}

def at0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Flow: W.Run{locals0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),W.EmptyStack{},O.editing(oa,ob,oc,od,ok)}
def at1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Flow: W.Run{locals1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),W.EmptyStack{},O.editing(a,b,oc,od,ok)}
def at2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Flow: W.Run{locals2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),W.EmptyStack{},O.editing(a,b,c,od,ok)}
def at3(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Flow: W.Run{locals3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),W.EmptyStack{},O.editing(a,b,c,d,w)}

def end3(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals: locals3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)
def lanes3(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> T.Sponge: T.Lanes{a,b,c,d,w}
def end2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals: end3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)
def lanes2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> T.Sponge: lanes3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)
def end1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals: end2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)
def lanes1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> T.Sponge: lanes2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)
def end0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> W.Locals: end1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)
def lanes0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> T.Sponge: lanes1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)

def ending(s: T.Sponge, ls: W.Locals) -> W.Flow:
  match s:
    case T.Lanes{+a,+b,+c,+d,+k}: W.Run{ls,W.EmptyStack{},O.editing(a,b,c,d,k)}

def stored(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat) -> {lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok) == T.Lanes{a,b,c,d,w} : T.Sponge}:
  {==}

def work0(+rest: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(O.front(26n,O.back(77n,O.root()),rest),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(rest,at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}:
  {==}

def cut0() -> {O.front(26n,O.back(77n,O.root()),O.back(103n,O.root())) == O.back(77n,O.root()) : W.Code}: {==}

def part0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(77n,O.root()),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(103n,O.root()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}:
  %cut0() : {F.path(W.limited_in(_,at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(103n,O.root()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}
  work0(O.back(103n,O.root()),a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u)

def work1(+rest: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(O.front(25n,O.back(103n,O.root()),rest),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(rest,at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}:
  {==}

def cut1() -> {O.front(25n,O.back(103n,O.root()),O.back(128n,O.root())) == O.back(103n,O.root()) : W.Code}: {==}

def part1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(103n,O.root()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(128n,O.root()),at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}:
  %cut1() : {F.path(W.limited_in(_,at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(128n,O.root()),at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}
  work1(O.back(128n,O.root()),a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u)

def work2(+rest: W.Code, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(O.front(20n,O.back(128n,O.root()),rest),at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(rest,at3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}:
  {==}

def cut2() -> {O.front(20n,O.back(128n,O.root()),O.back(148n,O.root())) == O.back(128n,O.root()) : W.Code}: {==}

def part2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(128n,O.root()),at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(148n,O.root()),at3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}:
  %cut2() : {F.path(W.limited_in(_,at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(148n,O.root()),at3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) : W.Flow}
  work2(O.back(148n,O.root()),a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u)

def chain3(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(148n,O.root()),at3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(148n,O.root()),ending(lanes3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),end3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)) : W.Flow}: {==}

def chain2(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(128n,O.root()),at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(148n,O.root()),ending(lanes2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),end2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)) : W.Flow}:
  Equal.trans(W.Flow,F.path(W.limited_in(O.back(128n,O.root()),at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)),F.path(W.limited_in(O.back(148n,O.root()),at3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)),F.path(W.limited_in(O.back(148n,O.root()),ending(lanes2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),end2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)),part2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u),chain3(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u))

def chain1(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(103n,O.root()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(148n,O.root()),ending(lanes1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),end1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)) : W.Flow}:
  Equal.trans(W.Flow,F.path(W.limited_in(O.back(103n,O.root()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)),F.path(W.limited_in(O.back(128n,O.root()),at2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)),F.path(W.limited_in(O.back(148n,O.root()),ending(lanes1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),end1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)),part1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u),chain2(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u))

def chain0(+a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +xs: List<&2,Nat>, +ptr: Nat, +r: Nat, +h: W.Slot, +lim: Nat, +pos: Nat, +ls: W.Locals, +oa: Nat, +ob: Nat, +oc: Nat, +od: Nat, +ok: Nat, +m: Nat, +l: Nat, +u: Nat) -> {F.path(W.limited_in(O.back(77n,O.root()),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)) == F.path(W.limited_in(O.back(148n,O.root()),ending(lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)) : W.Flow}:
  Equal.trans(W.Flow,F.path(W.limited_in(O.back(77n,O.root()),at0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)),F.path(W.limited_in(O.back(103n,O.root()),at1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),m,l,u)),F.path(W.limited_in(O.back(148n,O.root()),ending(lanes0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok),end0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok)),m,l,u)),part0(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u),chain1(a,b,c,d,w,xs,ptr,r,h,lim,pos,ls,oa,ob,oc,od,ok,m,l,u))

