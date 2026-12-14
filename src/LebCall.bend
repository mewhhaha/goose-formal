import Base
import ./Bits.bend as B
import ./Leb.bend as D
import ./LebMachine.bend as H
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

# The generated alias only suggests a body. Its exact instructions
# have to satisfy emitted, start and step, and callers must prove
# this is the body they actually execute.
def code() -> W.Code:
  Target.writer0()

def k() -> H.Layout:
  H.layout(code())

def ops() -> W.Code:
  H.body(code())

def emitted(+fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {W.run_with(code(),H.arguments(ptr,xs,x),m,fuel) == H.entry(k(),ops(),ptr,xs,x,m,fuel,fuel) : S.Value}:
  {==}

def start(+n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {H.section(k(),ops(),ptr,xs,x,m,10n,n) == H.run(n,k(),ops(),H.start(k(),ptr,xs,x),ptr,xs,Nil{},x,m) : S.Value}:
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

def complete(+n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat, fit: D.Fits(n,x), room: H.Room(n,0n)) ->
  {H.section(k(),ops(),ptr,xs,x,m,10n,n) == S.Good{S.Buffer{xs,D.encode(n,x)}} : S.Value}:
  +ls = H.start(k(),ptr,xs,x)
  +a = H.section(k(),ops(),ptr,xs,x,m,10n,n)
  +b = H.run(n,k(),ops(),ls,ptr,xs,Nil{},x,m)
  +c : S.Value = S.Good{S.Buffer{xs,D.encode(n,x)}}
  Equal.trans(S.Value,a,b,c,start(n,ptr,xs,x,m),traversal(n,ls,ptr,xs,Nil{},x,m,fit,room))

def pick(+fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat,
         done: {H.section(k(),ops(),ptr,xs,x,m,fuel,fuel) == S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}) ->
  {W.run_with(code(),H.arguments(ptr,xs,x),m,fuel) ==
   S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}:
  +slow = H.section(k(),ops(),ptr,xs,x,m,fuel,fuel)
  +expected : S.Value = S.Good{S.Buffer{xs,D.encode(10n,x)}}
  Equal.trans(S.Value,W.run_with(code(),H.arguments(ptr,xs,x),m,fuel),
    H.entry(k(),ops(),ptr,xs,x,m,fuel,fuel),expected,
    emitted(fuel,ptr,xs,x,m),H.fast(xs,x,slow,done))

def alias(+code: W.Code, +ls: W.Locals, +m: Nat) ->
  {W.run(code,ls,m) == W.run_with(code,ls,m,10n) : S.Value}:
  {==}

def correct(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run(code(),H.arguments(ptr,xs,B.low(64n,x)),m) ==
   S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  +v = B.low(64n,x)
  +ls = H.arguments(ptr,xs,v)
  done = complete(10n,ptr,xs,v,m,D.word(x),H.capacity())
  Equal.trans(S.Value,W.run(code(),ls,m),W.run_with(code(),ls,m,10n),
    S.Good{S.Buffer{xs,D.encode(10n,v)}},alias(code(),ls,m),
    pick(10n,ptr,xs,v,m,done))
