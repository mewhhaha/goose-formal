import Base
import ./Bits.bend as B
import ./Leb.bend as D
import ./LebMachine.bend as H
import ./Parts.bend as Parts
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The generated alias only suggests a body. Its exact instructions
# have to satisfy emitted, start and step, and callers must prove
# this is the body they actually execute.
def code() -> W.Code:
  Target.writer0()

# The writer runs by itself here, so its frame is all that it has.
def space() -> Nat:
  W.allowance(code())

def k() -> H.Layout:
  H.layout_in(code(),space())

def ops() -> W.Code:
  H.body(code())

def emitted(+base: W.Locals, +fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {W.run_in(code(),H.arguments_in(base,ptr,xs,x),m,fuel,space()) == H.entry_in(base,k(),ops(),ptr,xs,x,m,fuel,fuel) : S.Value}:
  {==}

def start(+base: W.Locals, +n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {H.section_in(base,k(),ops(),ptr,xs,x,m,10n,n) == H.run(n,k(),ops(),H.start_in(base,k(),ptr,xs,x),ptr,xs,Nil{},x,m) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+i:
      {==}

def step(n: Nat, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat, +i: Nat, +m: Nat) ->
  {H.attempt(1n+n,k(),ops(),ls,ptr,xs,ys,x,i,i,m) == H.transition(n,k(),ops(),ls,ptr,xs,ys,x,i,m) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      {==}

# Iterate the exact instructions from the module. Each recursive call
# uses the real store and the locals that survived the back edge.
law traversal:
  for +n: Nat
  for +ls: W.Locals
  for +ptr: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +x: Nat
  for +m: Nat
  for fit: D.Fits(n,x)
  for room: H.Room(n,S.count(ys))
  {H.run(n,k(),ops(),ls,ptr,xs,ys,x,m) == S.Good{S.Buffer{xs,S.concat(ys,D.encode(n,x))}} : S.Value}

def traversal(n,ls,ptr,xs,ys,x,m,fit,room):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      +rhs : S.Value = S.Good{S.Buffer{xs,S.concat(ys,D.encode(1n+i,x))}}
      +a = H.run(1n+i,k(),ops(),ls,ptr,xs,ys,x,m)
      +b = H.transition(i,k(),ops(),ls,ptr,xs,ys,x,S.count(ys),m)
      Equal.trans(S.Value,a,b,rhs,step(i,ls,ptr,xs,ys,x,S.count(ys),m),
        H.advance(i,k(),ops(),ls,ptr,xs,ys,x,m,fit,room,
          +next => +bs => f => r => traversal(i,next,ptr,xs,bs,B.high(7n,x),m,f,r)))

def complete(+base: W.Locals, +n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat, fit: D.Fits(n,x), room: H.Room(n,0n)) ->
  {H.section_in(base,k(),ops(),ptr,xs,x,m,10n,n) == S.Good{S.Buffer{xs,D.encode(n,x)}} : S.Value}:
  +ls = H.start_in(base,k(),ptr,xs,x)
  +a = H.section_in(base,k(),ops(),ptr,xs,x,m,10n,n)
  +b = H.run(n,k(),ops(),ls,ptr,xs,Nil{},x,m)
  +c : S.Value = S.Good{S.Buffer{xs,D.encode(n,x)}}
  Equal.trans(S.Value,a,b,c,start(base,n,ptr,xs,x,m),traversal(n,ls,ptr,xs,Nil{},x,m,fit,room))

def pick(+base: W.Locals, +fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat,
         done: {H.section_in(base,k(),ops(),ptr,xs,x,m,fuel,fuel) == S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}) ->
  {W.run_in(code(),H.arguments_in(base,ptr,xs,x),m,fuel,space()) ==
   S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}:
  +slow = H.section_in(base,k(),ops(),ptr,xs,x,m,fuel,fuel)
  +expected : S.Value = S.Good{S.Buffer{xs,D.encode(10n,x)}}
  Equal.trans(S.Value,W.run_in(code(),H.arguments_in(base,ptr,xs,x),m,fuel,space()),
    H.entry_in(base,k(),ops(),ptr,xs,x,m,fuel,fuel),expected,
    emitted(base,fuel,ptr,xs,x,m),H.fast(xs,x,slow,done))

def correct_in(+base: W.Locals, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_in(code(),H.arguments_in(base,ptr,xs,B.low(64n,x)),m,10n,space()) ==
   S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  +v = B.low(64n,x)
  done = complete(base,10n,ptr,xs,v,m,D.word(x),H.capacity())
  pick(base,10n,ptr,xs,v,m,done)

# The code stays opaque while its own frame is put in.
def whole(+fn: W.Code, +ls: W.Locals, +m: Nat, +size: Nat, +to: S.Value, frame: {W.allowance(fn) == size : Nat},
          run: {W.run_in(fn,ls,m,10n,size) == to : S.Value}) -> {W.run(fn,ls,m) == to : S.Value}:
  %Equal.sym(Nat,W.allowance(fn),size,frame) : {W.run_in(fn,ls,m,10n,_) == to : S.Value}
  run

def ran(+base: W.Locals, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run(code(),H.arguments_in(base,ptr,xs,B.low(64n,x)),m) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  whole(code(),H.arguments_in(base,ptr,xs,B.low(64n,x)),m,space(),S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}},{==},correct_in(base,xs,x,ptr,m))

# The same for a caller's own copy of the writer. Its code and the
# result stay opaque while the two are joined.
def moved(+fn: W.Code, +own: W.Code, same: {fn == own : W.Code}, +ls: W.Locals, +m: Nat, +to: S.Value, run: {W.run(own,ls,m) == to : S.Value}) ->
  {W.run(fn,ls,m) == to : S.Value}:
  %Equal.sym(W.Code,fn,own,same) : {W.run(_,ls,m) == to : S.Value}
  run

def called_in(+base: W.Locals, +fn: W.Code, same: {fn == code() : W.Code}, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run(fn,H.arguments_in(base,ptr,xs,B.low(64n,x)),m) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  moved(fn,code(),same,H.arguments_in(base,ptr,xs,B.low(64n,x)),m,S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}},ran(base,xs,x,ptr,m))

def called(+fn: W.Code, same: {fn == code() : W.Code}, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run(fn,H.arguments_in(W.BaseLocals{},ptr,xs,B.low(64n,x)),m) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  moved(fn,code(),same,H.arguments_in(W.BaseLocals{},ptr,xs,B.low(64n,x)),m,S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}},ran(W.BaseLocals{},xs,x,ptr,m))
