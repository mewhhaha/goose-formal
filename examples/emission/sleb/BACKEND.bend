import Base
import ./Goose.bend as G
import ./Capture.bend as A
import ./Refine.bend as R
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Complement.bend as C
import ./Signed.bend as Z
import ./Sleb.bend as T
import ./SignedMachine.bend as K
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Target.bend as Target
import ./LebMachine.bend as H

def k() -> H.Layout:
  H.layout(Target.code())

def ops() -> W.Code:
  H.body(Target.code())

def emitted(+fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {W.run_with(Target.code(),H.arguments(ptr,xs,x),m,fuel) == K.entry(k(),ops(),ptr,xs,x,m,fuel) : S.Value}:
  {==}

def start(+n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +x: Nat, +m: Nat) ->
  {H.section(k(),ops(),ptr,xs,x,m,10n,2n+n) == H.run(2n+n,k(),ops(),H.start(k(),ptr,xs,x),ptr,xs,Nil{},x,m) : S.Value}:
  {==}

def step(n: Nat, +ls: W.Locals, +ptr: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +x: Nat, +i: Nat, +m: Nat) ->
  {H.attempt(1n+n,k(),ops(),ls,ptr,xs,ys,x,i,i,m) == K.transition(n,k(),ops(),ls,ptr,xs,ys,x,i,m) : S.Value}:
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
  for +s: Bool
  for +x: Nat
  for +m: Nat
  for valid: Z.Below(x,Z.weight(63n))
  for fit: T.Fits(n,x)
  for room: H.Room(n,S.count(ys))
  {H.run(n,k(),ops(),ls,ptr,xs,ys,C.word(64n,s,x),m) ==
   S.Good{S.Buffer{xs,S.concat(ys,T.encode(n,s,x))}} : S.Value}

def traversal(n,ls,ptr,xs,ys,s,x,m,valid,fit,room):
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      +v = C.word(64n,s,x)
      +rhs : S.Value = S.Good{S.Buffer{xs,S.concat(ys,T.encode(1n+i,s,x))}}
      +a = H.run(1n+i,k(),ops(),ls,ptr,xs,ys,v,m)
      +b = K.transition(i,k(),ops(),ls,ptr,xs,ys,v,S.count(ys),m)
      Equal.trans(S.Value,a,b,rhs,step(i,ls,ptr,xs,ys,v,S.count(ys),m),
        K.advance(i,k(),ops(),ls,ptr,xs,ys,s,x,m,C.twice(x,Z.weight(63n),valid),fit,room,
          +next => +bs => p => f => r => traversal(i,next,ptr,xs,bs,s,B.high(7n,x),m,p,f,r)))

def complete(+n: Nat, +ptr: Nat, +xs: List<&2,Nat>, +s: Bool, +x: Nat, +m: Nat,
             valid: Z.Below(x,Z.weight(63n)), fit: T.Fits(2n+n,x), room: H.Room(2n+n,0n)) ->
  {H.section(k(),ops(),ptr,xs,C.word(64n,s,x),m,10n,2n+n) == S.Good{S.Buffer{xs,T.encode(2n+n,s,x)}} : S.Value}:
  +v = C.word(64n,s,x)
  +ls = H.start(k(),ptr,xs,v)
  +a = H.section(k(),ops(),ptr,xs,v,m,10n,2n+n)
  +b = H.run(2n+n,k(),ops(),ls,ptr,xs,Nil{},v,m)
  +c : S.Value = S.Good{S.Buffer{xs,T.encode(2n+n,s,x)}}
  Equal.trans(S.Value,a,b,c,start(n,ptr,xs,v,m),traversal(2n+n,ls,ptr,xs,Nil{},s,x,m,valid,fit,room))

def pick(+fuel: Nat, +ptr: Nat, +xs: List<&2,Nat>, +s: Bool, +x: Nat, +m: Nat,
         valid: Z.Below(x,Z.weight(63n)),
         done: {H.section(k(),ops(),ptr,xs,C.word(64n,s,x),m,fuel,fuel) == S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}) ->
  {W.run_with(Target.code(),H.arguments(ptr,xs,C.word(64n,s,x)),m,fuel) ==
   S.Good{S.Buffer{xs,T.encode(10n,s,x)}} : S.Value}:
  +v = C.word(64n,s,x)
  +slow = H.section(k(),ops(),ptr,xs,v,m,fuel,fuel)
  +expected : S.Value = S.Good{S.Buffer{xs,T.encode(10n,s,x)}}
  Equal.trans(S.Value,W.run_with(Target.code(),H.arguments(ptr,xs,v),m,fuel),
    K.entry(k(),ops(),ptr,xs,v,m,fuel),expected,
    emitted(fuel,ptr,xs,v,m),K.fast(xs,s,x,slow,C.twice(x,Z.weight(63n),valid),done))

def alias(+code: W.Code, +ls: W.Locals, +m: Nat) ->
  {W.run(code,ls,m) == W.run_with(code,ls,m,10n) : S.Value}:
  {==}

def replace(+ptr: Nat, +xs: List<&2,Nat>, +v: Nat, +w: Nat, +m: Nat, +result: S.Value, eq: {v == w : Nat},
            ok: {W.run_with(Target.code(),H.arguments(ptr,xs,v),m,10n) == result : S.Value}) ->
  {W.run(Target.code(),H.arguments(ptr,xs,w),m) == result : S.Value}:
  +ls = H.arguments(ptr,xs,v)
  %eq : {W.run(Target.code(),H.arguments(ptr,xs,_),m) == result : S.Value}
  Equal.trans(S.Value,W.run(Target.code(),ls,m),W.run_with(Target.code(),ls,m,10n),
    result,alias(Target.code(),ls,m),ok)

def correct(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat) ->
  {W.run(Target.code(),H.arguments(ptr,xs,B.low(64n,x)),m) ==
   S.Good{S.Buffer{xs,T.encode(10n,B.test(63n,x),C.word(64n,B.test(63n,x),x))}} : S.Value}:
  +s = B.test(63n,x)
  +y = C.word(64n,s,x)
  +result : S.Value = S.Good{S.Buffer{xs,T.encode(10n,s,y)}}
  done = complete(8n,ptr,xs,s,y,m,C.magnitude(63n,x),T.capacity(x),H.capacity())
  replace(ptr,xs,C.word(64n,s,y),B.low(64n,x),m,result,C.inverse(64n,s,x),
    pick(10n,ptr,xs,s,y,m,C.magnitude(63n,x),done))

def arguments(+xs: List<&2,Nat>, +x: Nat, +ptr: Nat) ->
  {Target.inputs(xs,x,ptr) == H.arguments(ptr,xs,B.low(64n,x)) : W.Locals}:
  {==}

def Target.execution(xs,x,ptr,m):
  +xs = xs
  +x = x
  +ptr = ptr
  +m = m
  +v : S.Atom = S.Buffer{xs,T.encode(10n,B.test(63n,x),C.word(64n,B.test(63n,x),x))}
  +source = G.eval(A.tree(),A.inputs(xs,x),S.Modulo{m})
  %Equal.sym(W.Locals,Target.inputs(xs,x,ptr),H.arguments(ptr,xs,B.low(64n,x)),arguments(xs,x,ptr)) :
    {W.run(Target.code(),_,m) == source : S.Value}
  Equal.trans(S.Value,W.run(Target.code(),H.arguments(ptr,xs,B.low(64n,x)),m),S.Good{v},source,
    correct(xs,x,ptr,m),
    Equal.sym(S.Value,source,S.Good{v},R.returned(A.tree(),A.inputs(xs,x),m,v,L.emit(xs,x))))
