import Base
import ./CacheRound.bend as C
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SelectedFlow.bend as F
import ./SpongeCode.bend as O
import ./SpongePath.bend as P
import ./SpongeRun.bend as R
import ./SpongeText.bend as T
import ./Wasm.bend as W

# The loads of one block. Each one checks its own position and leaves the
# bytes so far on the stack.
def temp(+q: Nat, +ls: W.Locals) -> W.Locals: W.SetAt{22n,W.Long{q},ls}

def temps(+n: Nat, +pos: Nat, +ls: W.Locals) -> W.Locals:
  match n:
    case 0n: ls
    case 1n+k: temp(S.sum(64n,pos,1n+k),temps(k,pos,ls))

def word(+v: Nat) -> W.Stack: W.Push{W.Long{v},W.EmptyStack{}}

def guard(c: Cmp, +x: W.Flow) ->
  {F.path(W.Fork{Cmp.is_ge(c),W.Trap{},W.Fork{True{},W.Fork{Cmp.is_lt(c),x,W.Trap{}},W.Trap{}}}) ==
    Bool.pick(W.Flow,Cmp.is_lt(c),F.path(x),W.Trap{}) : W.Flow}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def byte0(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +m: Nat) ->
  {F.path(P.step(O.front(12n,O.back(4n,O.ops()),rest),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),W.EmptyStack{},st},m)) ==
    Bool.pick(W.Flow,R.held(xs,pos),F.path(P.step(rest,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),word(W.byte(xs,pos)),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(pos,S.count(xs)),P.step(rest,W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),word(W.byte(xs,pos)),st},m))

def byte1(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(O.front(18n,O.back(16n,O.ops()),rest),W.Run{O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls),word(acc),st},m)) ==
    Bool.pick(W.Flow,R.held(xs,S.sum(64n,pos,1n)),F.path(P.step(rest,W.Run{temps(1n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(8n,acc,W.byte(xs,S.sum(64n,pos,1n)))),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(S.sum(64n,pos,1n),S.count(xs)),P.step(rest,W.Run{temps(1n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(8n,acc,W.byte(xs,S.sum(64n,pos,1n)))),st},m))

def byte2(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(O.front(18n,O.back(34n,O.ops()),rest),W.Run{temps(1n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(acc),st},m)) ==
    Bool.pick(W.Flow,R.held(xs,S.sum(64n,pos,2n)),F.path(P.step(rest,W.Run{temps(2n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(16n,acc,W.byte(xs,S.sum(64n,pos,2n)))),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(S.sum(64n,pos,2n),S.count(xs)),P.step(rest,W.Run{temps(2n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(16n,acc,W.byte(xs,S.sum(64n,pos,2n)))),st},m))

def byte3(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(O.front(18n,O.back(52n,O.ops()),rest),W.Run{temps(2n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(acc),st},m)) ==
    Bool.pick(W.Flow,R.held(xs,S.sum(64n,pos,3n)),F.path(P.step(rest,W.Run{temps(3n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(24n,acc,W.byte(xs,S.sum(64n,pos,3n)))),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(S.sum(64n,pos,3n),S.count(xs)),P.step(rest,W.Run{temps(3n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(24n,acc,W.byte(xs,S.sum(64n,pos,3n)))),st},m))

def byte4(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(O.front(18n,O.back(70n,O.ops()),rest),W.Run{temps(3n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(acc),st},m)) ==
    Bool.pick(W.Flow,R.held(xs,S.sum(64n,pos,4n)),F.path(P.step(rest,W.Run{temps(4n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(32n,acc,W.byte(xs,S.sum(64n,pos,4n)))),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(S.sum(64n,pos,4n),S.count(xs)),P.step(rest,W.Run{temps(4n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(32n,acc,W.byte(xs,S.sum(64n,pos,4n)))),st},m))

def byte5(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(O.front(18n,O.back(88n,O.ops()),rest),W.Run{temps(4n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(acc),st},m)) ==
    Bool.pick(W.Flow,R.held(xs,S.sum(64n,pos,5n)),F.path(P.step(rest,W.Run{temps(5n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(40n,acc,W.byte(xs,S.sum(64n,pos,5n)))),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(S.sum(64n,pos,5n),S.count(xs)),P.step(rest,W.Run{temps(5n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(40n,acc,W.byte(xs,S.sum(64n,pos,5n)))),st},m))

def byte6(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(O.front(18n,O.back(106n,O.ops()),rest),W.Run{temps(5n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(acc),st},m)) ==
    Bool.pick(W.Flow,R.held(xs,S.sum(64n,pos,6n)),F.path(P.step(rest,W.Run{temps(6n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(48n,acc,W.byte(xs,S.sum(64n,pos,6n)))),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(S.sum(64n,pos,6n),S.count(xs)),P.step(rest,W.Run{temps(6n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(48n,acc,W.byte(xs,S.sum(64n,pos,6n)))),st},m))

def byte7(+rest: W.Code, +r: Nat, +h: W.Slot, +xs: List<&2,Nat>, +ptr: Nat, +lim: Nat, +a: Nat, +b: Nat, +c: Nat, +d: Nat, +w: Nat, +pos: Nat, +ls: W.Locals, +st: W.State, +acc: Nat, +m: Nat) ->
  {F.path(P.step(O.front(18n,O.back(124n,O.ops()),rest),W.Run{temps(6n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(acc),st},m)) ==
    Bool.pick(W.Flow,R.held(xs,S.sum(64n,pos,7n)),F.path(P.step(rest,W.Run{temps(7n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(56n,acc,W.byte(xs,S.sum(64n,pos,7n)))),st},m)),W.Trap{}) : W.Flow}:
  guard(Nat.cmp(S.sum(64n,pos,7n),S.count(xs)),P.step(rest,W.Run{temps(7n,pos,O.ready(r,h,xs,ptr,lim,a,b,c,d,w,pos,ls)),word(R.place(56n,acc,W.byte(xs,S.sum(64n,pos,7n)))),st},m))

