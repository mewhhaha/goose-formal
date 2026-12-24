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

def space() -> Nat:
  H.allowance(Target.code())

# The caller has at least one byte more than the writer needs. The exact
# number does not matter.
def k(extra: Nat) -> H.Layout:
  H.layout_in(code(),9n+extra)

def ops() -> W.Code:
  H.body(code())

def emitted(+extra: Nat, +base: W.Locals, +fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {W.run_in(code(),H.arguments_in(base,ptr,xs,x),m,fuel,9n+extra) == H.entry_in(base,k(extra),ops(),ptr,xs,x,m,fuel,fuel) : S.Value}:
  {==}

def start(+extra: Nat, +base: W.Locals, +n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {H.section_in(base,k(extra),ops(),ptr,xs,x,m,10n,n) == H.run(n,k(extra),ops(),H.start_in(base,k(extra),ptr,xs,x),ptr,xs,Nil{},x,m) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+i:
      {==}

def step(+extra: Nat, n: Nat, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat, +i: Nat, +m: Nat) ->
  {H.attempt(1n+n,k(extra),ops(),ls,ptr,xs,ys,x,i,i,m) == H.transition(n,k(extra),ops(),ls,ptr,xs,ys,x,i,m) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+j:
      {==}

# Iterate the exact instructions from the module. Each recursive call
# uses the real store and the locals that survived the back edge.
law traversal:
  for +extra: Nat
  for +n: Nat
  for +ls: W.Locals
  for +ptr: Nat
  for +xs: List<&2,Nat>
  for +ys: List<&2,Nat>
  for +x: Nat
  for +m: Nat
  for fit: D.Fits(n,x)
  for room: H.Room(n,S.count(ys))
  {H.run(n,k(extra),ops(),ls,ptr,xs,ys,x,m) == S.Good{S.Buffer{xs,S.concat(ys,D.encode(n,x))}} : S.Value}

def traversal(extra,n,ls,ptr,xs,ys,x,m,fit,room):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      +rhs : S.Value = S.Good{S.Buffer{xs,S.concat(ys,D.encode(1n+i,x))}}
      +a = H.run(1n+i,k(extra),ops(),ls,ptr,xs,ys,x,m)
      +b = H.transition(i,k(extra),ops(),ls,ptr,xs,ys,x,S.count(ys),m)
      Equal.trans(S.Value,a,b,rhs,step(extra,i,ls,ptr,xs,ys,x,S.count(ys),m),
        H.advance(i,k(extra),ops(),ls,ptr,xs,ys,x,m,fit,room,
          +next => +bs => f => r => traversal(extra,i,next,ptr,xs,bs,B.high(7n,x),m,f,r)))

def complete(+extra: Nat, +base: W.Locals, +n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat, fit: D.Fits(n,x), room: H.Room(n,0n)) ->
  {H.section_in(base,k(extra),ops(),ptr,xs,x,m,10n,n) == S.Good{S.Buffer{xs,D.encode(n,x)}} : S.Value}:
  +ls = H.start_in(base,k(extra),ptr,xs,x)
  +a = H.section_in(base,k(extra),ops(),ptr,xs,x,m,10n,n)
  +b = H.run(n,k(extra),ops(),ls,ptr,xs,Nil{},x,m)
  +c : S.Value = S.Good{S.Buffer{xs,D.encode(n,x)}}
  Equal.trans(S.Value,a,b,c,start(extra,base,n,ptr,xs,x,m),traversal(extra,n,ls,ptr,xs,Nil{},x,m,fit,room))

def pick(+extra: Nat, +base: W.Locals, +fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat,
         done: {H.section_in(base,k(extra),ops(),ptr,xs,x,m,fuel,fuel) == S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}) ->
  {W.run_in(code(),H.arguments_in(base,ptr,xs,x),m,fuel,9n+extra) ==
   S.Good{S.Buffer{xs,D.encode(10n,x)}} : S.Value}:
  +slow = H.section_in(base,k(extra),ops(),ptr,xs,x,m,fuel,fuel)
  +expected : S.Value = S.Good{S.Buffer{xs,D.encode(10n,x)}}
  Equal.trans(S.Value,W.run_in(code(),H.arguments_in(base,ptr,xs,x),m,fuel,9n+extra),
    H.entry_in(base,k(extra),ops(),ptr,xs,x,m,fuel,fuel),expected,
    emitted(extra,base,fuel,ptr,xs,x,m),H.fast(xs,x,slow,done))

def correct_at(+extra: Nat, +base: W.Locals, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_in(code(),H.arguments_in(base,ptr,xs,B.low(64n,x)),m,10n,9n+extra) ==
   S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  +v = B.low(64n,x)
  done = complete(extra,base,10n,ptr,xs,v,m,D.word(x),H.capacity())
  pick(extra,base,10n,ptr,xs,v,m,done)

def extra() -> Nat:
  Nat.sub(space(),9n)

def enough() -> {9n+extra() == space() : Nat}:
  {==}

def correct_in(+base: W.Locals, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_in(code(),H.arguments_in(base,ptr,xs,B.low(64n,x)),m,10n,space()) ==
   S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  %enough() : {W.run_in(code(),H.arguments_in(base,ptr,xs,B.low(64n,x)),m,10n,_) == S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}
  correct_at(extra(),base,xs,x,ptr,m)

def correct(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run_in(code(),H.arguments_in(W.BaseLocals{},ptr,xs,B.low(64n,x)),m,10n,space()) ==
   S.Good{S.Buffer{xs,D.encode(10n,B.low(64n,x))}} : S.Value}:
  correct_in(W.BaseLocals{},xs,x,ptr,m)
