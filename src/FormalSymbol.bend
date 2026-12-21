import Base
import ./Bits.bend as B
import ./CodeSplit.bend as A
import ./Signed.bend as Z
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./Target.bend as T
import ./SymbolThreshold.bend as H

# A Pattern may also come from i32. Compare both steps with the existing
# two-Long semantics for exactly 64 bits, retaining the entire machine state.
def selected(+ok: Bool,+v: W.Slot,+ls: W.Locals,+s: W.Stack,+st: W.State) ->
  {W.push(Bool.pick(W.Slot,ok,v,W.Unknown{}),ls,s,st) ==
   Bool.pick(W.Flow,ok,W.push(v,ls,s,st),W.Trap{}) : W.Flow}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def compare_step(+xs: List<&2,Bool>,+x: Nat,+ls: W.Locals,+s: W.Stack,+st: W.State,+m: Nat,+b: Nat) ->
  {W.step_with(W.GtS64{},W.Push{W.Pattern{xs},W.Push{W.Long{x},s}},ls,st,m,b) ==
   Bool.pick(W.Flow,Nat.is_eq(B.width(xs),64n),
    W.step_with(W.GtS64{},W.Push{W.Long{B.value(xs)},W.Push{W.Long{x},s}},ls,st,m,b),W.Trap{}) : W.Flow}:
  selected(Nat.is_eq(B.width(xs),64n),W.compare(W.GtS64{},x,B.value(xs),m),ls,s,st)

def subtract_step(+xs: List<&2,Bool>,+x: Nat,+ls: W.Locals,+s: W.Stack,+st: W.State,+m: Nat,+b: Nat) ->
  {W.step_with(W.Sub64{},W.Push{W.Long{x},W.Push{W.Pattern{xs},s}},ls,st,m,b) ==
   Bool.pick(W.Flow,Nat.is_eq(B.width(xs),64n),
    W.step_with(W.Sub64{},W.Push{W.Long{x},W.Push{W.Long{B.value(xs)},s}},ls,st,m,b),W.Trap{}) : W.Flow}:
  selected(Nat.is_eq(B.width(xs),64n),W.compare(W.Sub64{},B.value(xs),x,m),ls,s,st)

# Two instruction sequences inside the actual returning guard. The block
# starts with an empty stack. The state, budget and loop limit are arbitrary.
def guard() -> W.Code:
  A.block(1n,A.block(2n,T.code()))

def compare_code(gs: List<&2,Nat>) -> W.Code:
  W.Step{W.Get{3n},W.Step{W.Magnitude64{gs},W.Step{W.GtS64{},W.End{}}}}

def subtract_code(gs: List<&2,Nat>) -> W.Code:
  W.Step{W.Magnitude64{gs},W.Step{W.Get{3n},W.Step{W.Sub64{},W.End{}}}}

def greater() -> {A.take(3n,guard(),W.End{}) == compare_code(H.groups()) : W.Code}:
  {==}

def distance() -> {A.take(3n,A.after(4n,guard()),W.End{}) == subtract_code(H.groups()) : W.Code}:
  {==}

def width() -> {Nat.is_eq(B.width(B.expand(H.groups(),64n)),64n) == True{} : Bool}:
  {==}

def signed_gt(+c: W.Code,+g: List<&2,Nat>,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+k: Nat,+b: Nat,
             shape: {c == compare_code(g) : W.Code},
             ok: {Nat.is_eq(B.width(B.expand(g,64n)),64n) == True{} : Bool}) ->
  {W.limited_in(c,W.Run{W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st},m,k,b) ==
   W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Flag{Cmp.is_gt(Z.compare(x,B.value(B.expand(g,64n))))},W.EmptyStack{}},st} : W.Flow}:
  %Equal.sym(W.Code,c,compare_code(g),shape) : {W.limited_in(_,W.Run{W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st},m,k,b) ==
   W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Flag{Cmp.is_gt(Z.compare(x,B.value(B.expand(g,64n))))},W.EmptyStack{}},st} : W.Flow}
  %Equal.sym(Bool,Nat.is_eq(B.width(B.expand(g,64n)),64n),True{},ok) :
    {W.limited_in(W.End{},W.push(Bool.pick(W.Slot,_,
      W.Flag{Cmp.is_gt(Z.compare(x,B.value(B.expand(g,64n))))},W.Unknown{}),
      W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st),m,k,b) ==
    W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Flag{Cmp.is_gt(Z.compare(x,B.value(B.expand(g,64n))))},W.EmptyStack{}},st} : W.Flow}
  {==}

def subtract(+c: W.Code,+g: List<&2,Nat>,+x: Nat,+ls: W.Locals,+st: W.State,+m: Nat,+k: Nat,+b: Nat,
             shape: {c == subtract_code(g) : W.Code},
             ok: {Nat.is_eq(B.width(B.expand(g,64n)),64n) == True{} : Bool}) ->
  {W.limited_in(c,W.Run{W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st},m,k,b) ==
   W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Long{S.difference(64n,B.value(B.expand(g,64n)),x)},W.EmptyStack{}},st} : W.Flow}:
  %Equal.sym(W.Code,c,subtract_code(g),shape) : {W.limited_in(_,W.Run{W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st},m,k,b) ==
   W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Long{S.difference(64n,B.value(B.expand(g,64n)),x)},W.EmptyStack{}},st} : W.Flow}
  %Equal.sym(Bool,Nat.is_eq(B.width(B.expand(g,64n)),64n),True{},ok) :
    {W.limited_in(W.End{},W.push(Bool.pick(W.Slot,_,
      W.Long{S.difference(64n,B.value(B.expand(g,64n)),x)},W.Unknown{}),
      W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st),m,k,b) ==
    W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Long{S.difference(64n,B.value(B.expand(g,64n)),x)},W.EmptyStack{}},st} : W.Flow}
  {==}

def greater_result(+x: Nat,+ls: W.Locals,+st: W.State,m: Nat,k: Nat,b: Nat) ->
  {W.limited_in(A.take(3n,guard(),W.End{}),W.Run{W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st},m,k,b) ==
   W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Flag{Cmp.is_gt(Z.compare(x,B.value(B.expand(H.groups(),64n))))},W.EmptyStack{}},st} : W.Flow}:
  signed_gt(A.take(3n,guard(),W.End{}),H.groups(),x,ls,st,m,k,b,greater(),width())

def distance_result(+x: Nat,+ls: W.Locals,+st: W.State,m: Nat,k: Nat,b: Nat) ->
  {W.limited_in(A.take(3n,A.after(4n,guard()),W.End{}),W.Run{W.SetAt{3n,W.Long{x},ls},W.EmptyStack{},st},m,k,b) ==
   W.Run{W.SetAt{3n,W.Long{x},ls},W.Push{W.Long{S.difference(64n,B.value(B.expand(H.groups(),64n)),x)},W.EmptyStack{}},st} : W.Flow}:
  subtract(A.take(3n,A.after(4n,guard()),W.End{}),H.groups(),x,ls,st,m,k,b,distance(),width())

# Rejections and a control through the entire optimized body.
def narrow() -> W.Slot:
  W.Pattern{B.expand([64n,123n,66n,127n,15n],32n)}

def wrong_compare(x: Nat,ls: W.Locals,s: W.Stack,st: W.State,m: Nat) ->
  {W.step(W.GtS64{},W.Push{narrow(),W.Push{W.Long{x},s}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def wrong_subtract(x: Nat,ls: W.Locals,s: W.Stack,st: W.State,m: Nat) ->
  {W.step(W.Sub64{},W.Push{W.Long{x},W.Push{narrow(),s}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def reversed_compare(xs: List<&2,Bool>,x: Nat,ls: W.Locals,s: W.Stack,st: W.State,m: Nat) ->
  {W.step(W.GtS64{},W.Push{W.Long{x},W.Push{W.Pattern{xs},s}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def reversed_subtract(xs: List<&2,Bool>,x: Nat,ls: W.Locals,s: W.Stack,st: W.State,m: Nat) ->
  {W.step(W.Sub64{},W.Push{W.Pattern{xs},W.Push{W.Long{x},s}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def short_compare(xs: List<&2,Bool>,ls: W.Locals,st: W.State,m: Nat) ->
  {W.step(W.GtS64{},W.Push{W.Pattern{xs},W.EmptyStack{}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def short_subtract(x: Nat,ls: W.Locals,st: W.State,m: Nat) ->
  {W.step(W.Sub64{},W.Push{W.Long{x},W.EmptyStack{}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def compare_i32(xs: List<&2,Bool>,x: Nat,ls: W.Locals,s: W.Stack,st: W.State,m: Nat) ->
  {W.step(W.GtS64{},W.Push{W.Pattern{xs},W.Push{W.Full32{x},s}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def subtract_i32(xs: List<&2,Bool>,x: Nat,ls: W.Locals,s: W.Stack,st: W.State,m: Nat) ->
  {W.step(W.Sub64{},W.Push{W.Full32{x},W.Push{W.Pattern{xs},s}},ls,st,m) == W.Trap{} : W.Flow}:
  {==}

def inputs(xs: List<&2,List<&2,Nat>>,p: Nat,h: Nat,d: Nat,s: Nat,f: Nat,e: Nat) -> W.Locals:
  cols : W.Slot = W.Column{24n,4n,W.Dword{},W.Column{32n,6n,W.Dword{},W.Column{52n,11n,W.Dword{},W.Unknown{}}}}
  table : W.Slot = W.Header{h,W.Rows{d,64n,cols,xs}}
  owner : W.Slot = W.Record{p,0n,W.Cell{16n,table,W.Unknown{}}}
  W.SetAt{3n,W.Long{e},W.SetAt{2n,W.Long{f},W.SetAt{1n,W.Long{s},W.SetAt{0n,owner,W.BaseLocals{}}}}}

def direct() ->
  {W.walk(T.code(),inputs([],0n,1n,2n,7n,0n,5n),0n,[]) == S.word(5n) : S.Value}:
  {==}
