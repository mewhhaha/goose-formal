import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as T
import ./ArrayGuard.bend as G

# A top-level step crosses a complete structured instruction, skipping
# both arms of conditionals and the body of a block, loop or call.
def after(k: Nat, c: W.Code) -> W.Code:
  match k c:
    case 0n rest: rest
    case 1n+n W.End{}: W.End{}
    case 1n+n W.Step{_,t}: after(n,t)
    case 1n+n W.Call{_,_,_,t}: after(n,t)
    case 1n+n W.Block{_,t}: after(n,t)
    case 1n+n W.Loop{_,t}: after(n,t)
    case 1n+n W.If64{_,_,t}: after(n,t)
    case 1n+n W.If32{_,_,t}: after(n,t)
    case 1n+n W.IfVoid{_,t}: after(n,t)
    case 1n+n W.IfElse{_,_,t}: after(n,t)

def block(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,t}: b
    case _: W.End{}

def no(c: W.Code) -> W.Code:
  match c:
    case W.If32{y,n,t}: n
    case _: W.End{}
def epi() -> W.Code:
  after(3n,T.code())

def main() -> W.Code:
  block(after(2n,T.code()))

def sizes() -> W.Code:
  after(213n,main())

def integers() -> W.Code:
  after(2n,sizes())

def tree(xs: List<&2,List<&2,Nat>>, r: Nat, d: Nat, h: Nat) -> W.Slot:
  W.get(T.inputs(xs,0n,0n,False{},r,d,h),0n)

def table(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,h,_}}: h
    case _: W.Unknown{}

def area(h: W.Slot) -> W.Slot:
  match h:
    case W.Header{_,rows}: rows
    case _: W.Unknown{}

def bounds(+h: W.Slot, ls: W.Locals) -> W.Locals:
  W.SetAt{5n,h,W.SetAt{5n,h,ls}}

def lookup(+h: W.Slot, +k: Nat, i: Nat, v: Nat, ls: W.Locals) -> W.Locals:
  W.SetAt{k,W.Long{v},W.SetAt{1n+k,W.Long{i},W.SetAt{k,area(h),W.SetAt{5n,h,ls}}}}

def pair(+h: W.Slot, +k: Nat, i: Nat, j: Nat, a: Nat, b: Nat, ls: W.Locals) -> W.Locals:
  lookup(h,1n+k,j,b,lookup(h,k,i,a,ls))

def kind(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat) -> W.Locals:
  +tab = table(tree(xs,r,d,h))
  ls : W.Locals = W.SetAt{4n,W.Saved{},T.inputs(xs,i,j,w,r,d,h)}
  pair(tab,6n,i,j,S.cell(S.row_at(xs,i),0n),S.cell(S.row_at(xs,j),0n),bounds(tab,ls))

def frame(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat) -> W.Locals:
  +tab = table(tree(xs,r,d,h))
  +a = S.cell(S.row_at(xs,i),1n)
  +b = S.cell(S.row_at(xs,j),1n)
  first = pair(tab,6n,i,j,a,b,kind(xs,i,j,w,r,d,h))
  pair(tab,8n,a,b,S.cell(S.row_at(xs,a),0n),S.cell(S.row_at(xs,b),0n),bounds(tab,first))

def ready(ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def finish(f: W.Flow, m: Nat) -> S.Value:
  W.observe(W.exec(epi(),W.leave(f),m))

def suffix(b: W.Code, t: W.Code, ls: W.Locals, +m: Nat) -> S.Value:
  finish(W.exec(W.Block{b,t},ready(ls),m),m)

def expression(b: W.Code, t: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat, m: Nat) -> S.Value:
  next = suffix(b,t,frame(xs,i,j,w,r,d,h),m)
  G.arrays(xs,i,j,G.kinds(xs,S.cell(S.row_at(xs,i),1n),S.cell(S.row_at(xs,j),1n),next))

# Replace a suffix at a structured instruction boundary. Supplying
# the actual block and tail recovers the complete quoted program.
def graft(k: Nat, c: W.Code, next: W.Code) -> W.Code:
  match k c:
    case 0n _: next
    case 1n+n W.End{}: W.End{}
    case 1n+n W.Step{i,t}: W.Step{i,graft(n,t,next)}
    case 1n+n W.Call{idx,a,b,t}: W.Call{idx,a,b,graft(n,t,next)}
    case 1n+n W.Block{b,t}: W.Block{b,graft(n,t,next)}
    case 1n+n W.Loop{b,t}: W.Loop{b,graft(n,t,next)}
    case 1n+n W.If64{y,z,t}: W.If64{y,z,graft(n,t,next)}
    case 1n+n W.If32{y,z,t}: W.If32{y,z,graft(n,t,next)}
    case 1n+n W.IfVoid{y,t}: W.IfVoid{y,graft(n,t,next)}
    case 1n+n W.IfElse{y,z,t}: W.IfElse{y,z,graft(n,t,next)}

def start(next: W.Code) -> W.Code:
  W.Step{W.ReadSP{},W.Step{W.Set{4n},W.Block{graft(213n,main(),next),epi()}}}

def cut(+b: W.Code, +t: W.Code, +xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool,
        +r: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run_in(start(W.Block{b,t}),T.inputs(xs,i,j,w,r,d,h),m,10n,48n) ==
   expression(b,t,xs,i,j,w,r,d,h,m) : S.Value}:
  {==}

def quote(+code: W.Code, +ls: W.Locals, +m: Nat, +other: W.Code, +out: S.Value,
          budget: {48n == W.allowance(code) : Nat}, exact: {other == code : W.Code},
          proof: {W.run_in(other,ls,m,10n,48n) == out : S.Value}) ->
  {W.run(code,ls,m) == out : S.Value}:
  %budget : {W.run_in(code,ls,m,10n,_) == out : S.Value}
  %exact : {W.run_in(_,ls,m,10n,48n) == out : S.Value}
  proof

def prefix(+xs: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +w: Bool, +r: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {W.run(T.code(),T.inputs(xs,i,j,w,r,d,h),m) == expression(block(sizes()),after(1n,sizes()),xs,i,j,w,r,d,h,m) : S.Value}:
  +b = block(sizes())
  +t = after(1n,sizes())
  quote(T.code(),T.inputs(xs,i,j,w,r,d,h),m,start(W.Block{b,t}),expression(block(sizes()),after(1n,sizes()),xs,i,j,w,r,d,h,m),
    {==},{==},cut(b,t,xs,i,j,w,r,d,h,m))
