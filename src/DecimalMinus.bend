import Base
import ./Binding.bend as I
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Complement.bend as C
import ./Decimal.bend as N
import ./DecimalCall.bend as Loop
import ./DecimalCapacity.bend as K
import ./DecimalSite.bend as H
import ./DecimalWrite.bend as D
import ./Division.bend as V
import ./Grid.bend as G
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as T
import ./Wasm.bend as W

# The signed form writes digits from the end of a second array. Its
# loop stores a digit before it tests the quotient, then falls through.
type Tail is Data:
  Tail{body: W.Code, after: W.Code, rest: H.Rest}
  Nowhere{}

def signed_loop(body: W.Code,after: W.Code,rest: H.Rest) -> Tail:
  match body:
    case W.Step{W.Get{i},W.Step{W.True32{},W.Step{W.Sub32{},tail}}}:
      Tail{W.Step{W.Get{i},W.Step{W.True32{},W.Step{W.Sub32{},tail}}},after,rest}
    case _: Nowhere{}

def either(first: Tail,second: Tail) -> Tail:
  match first:
    case Nowhere{}: second
    case found: found

def find(code: W.Code,+rest: H.Rest) -> Tail:
  match code:
    case W.Step{_,tail}: find(tail,rest)
    case W.IfVoid{_,tail}: find(tail,rest)
    case W.If32{_,_,tail}: find(tail,rest)
    case W.Call{_,_,_,tail}: find(tail,rest)
    case W.Block{body,+tail}: either(find(body,H.Later{tail,rest}),find(tail,rest))
    case W.Loop{body,tail}: signed_loop(body,tail,rest)
    case _: Nowhere{}

def found() -> Tail:
  find(T.writer0(),H.Returns{})

def body_of(t: Tail) -> W.Code:
  match t:
    case Tail{body,_,_}: body
    case _: W.End{}

def after_of(t: Tail) -> W.Code:
  match t:
    case Tail{_,after,_}: after
    case _: W.End{}

def rest_of(t: Tail) -> H.Rest:
  match t:
    case Tail{_,_,rest}: rest
    case _: H.Returns{}

def ops() -> W.Code:
  body_of(found())

# Writes the minus sign and calls the append helper.
def after() -> W.Code:
  after_of(found())

def rest() -> H.Rest:
  rest_of(found())

# The code after the loop is at the same level, so no label is left.
def settle(a: W.Code,r: H.Rest,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  H.settle(Loop.site(),r,H.proceed(Loop.site(),a,f,m,limit),m,limit)

def follow(+a: W.Code,+r: H.Rest,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  match f:
    case W.Fork{t,x,y}: S.choose(S.bit(t),follow(a,r,x,m,limit),follow(a,r,y,m,limit))
    case other: settle(a,r,other,m,limit)

def followed(+a: W.Code,+r: H.Rest,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {settle(a,r,f,m,limit) == follow(a,r,f,m,limit) : S.Value}:
  match f:
    case W.Fork{+t,+x,+y}:
      +p = Loop.site()
      +l = H.proceed(p,a,x,m,limit)
      +k = H.proceed(p,a,y,m,limit)
      %followed(a,r,x,m,limit) :
        {settle(a,r,W.Fork{t,x,y},m,limit) == S.choose(S.bit(t),_,follow(a,r,y,m,limit)) : S.Value}
      %followed(a,r,y,m,limit) :
        {settle(a,r,W.Fork{t,x,y},m,limit) == S.choose(S.bit(t),settle(a,r,x,m,limit),_) : S.Value}
      %Equal.sym(W.Flow,H.proceed(p,a,W.Fork{t,x,y},m,limit),W.Fork{t,l,k},H.ahead(p,a,t,x,y,m,limit)) :
        {H.settle(p,r,_,m,limit) == S.choose(S.bit(t),H.settle(p,r,l,m,limit),H.settle(p,r,k,m,limit)) : S.Value}
      H.apart(p,r,t,l,k,m,limit)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def output(ptr: Nat,xs: List<&2,Nat>) -> W.Slot:
  H.output(Loop.site(),ptr,xs)

# The locals at the head of the loop, as the back edge arranges them.
def seed(+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,at: Nat,x: Nat) -> W.Locals:
  low : W.Locals = W.SetAt{3n,output(ptr,xs),W.SetAt{2n,W.Frame{0n},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,output(ptr,xs),ls}}}}
  mid : W.Locals = W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Frame{at},W.SetAt{5n,W.Flag{b},W.SetAt{4n,W.Frame{72n},low}}}}
  W.SetAt{11n,W.Wide{x},W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),mid}}}}

def carried(+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,at: Nat,x: Nat,i: Nat,q: Nat) -> W.Locals:
  W.SetAt{11n,W.Wide{q},W.SetAt{6n,W.Frame{i},seed(ls,b,ptr,xs,at,x)}}

def state(+xs: List<&2,Nat>,mem: W.Locals) -> W.State:
  H.state(Loop.site(),xs,mem)

def run(+n: Nat,+a: W.Code,+r: H.Rest,ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,at: Nat,x: Nat,mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  follow(a,r,W.rounds(n,ops(),W.scheduled(n,ops(),seed(ls,b,ptr,xs,at,x),state(xs,mem),m),m),m,limit)

# The stored byte keeps the low bits of the sum.
def ascii(r: Nat) -> Nat:
  B.low(8n,B.low(32n,48n+r))

def written(+a: W.Code,+r: H.Rest,ls: W.Locals,mem: W.Locals,+xs: List<&2,Nat>,+m: Nat,+limit: Nat) -> S.Value:
  settle(a,r,W.Run{ls,W.EmptyStack{},state(xs,mem)},m,limit)

# Every turn stores a digit. A zero quotient ends the loop.
def turned(+n: Nat,+a: W.Code,+r: H.Rest,+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,+at: Nat,+x: Nat,+i: Nat,+c: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  +fail = settle(a,r,W.Trap{},m,limit)
  +q = Nat.div(x,10n)
  +next = carried(ls,b,ptr,xs,at,x,i,q)
  +kept : W.Locals = W.SetAt{i,W.Small{c},mem}
  S.choose(S.bit(Nat.is_le(Nat.add(i,1n),72n)),
    S.choose(S.bit(Bool.not(Nat.is_eq(q,0n))),
      run(n,a,r,next,b,ptr,xs,i,q,kept,m,limit),
      written(a,r,next,kept,xs,m,limit)),fail)

def step(+n: Nat,+a: W.Code,+r: H.Rest,+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,+i: Nat,+x: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {run(1n+n,a,r,ls,b,ptr,xs,1n+i,x,mem,m,limit) == turned(n,a,r,ls,b,ptr,xs,1n+i,x,i,ascii(Nat.mod(x,10n)),mem,m,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

# The code after the loop, from any position of the finished digits.
def signed(+i: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  written(after(),rest(),carried(ls,True{},ptr,xs,at,x,i,q),H.digits(zs,i,mem),xs,m,limit)

def signed0(+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(72n,q,x,at,ls,ptr,xs,[],mem,m,limit) == Loop.result(xs,45n <> []) : S.Value}:
  {==}

def signed1(+d0: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(71n,q,x,at,ls,ptr,xs,[d0],mem,m,limit) == Loop.result(xs,45n <> [d0]) : S.Value}:
  {==}

def signed2(+d0: Nat,+d1: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(70n,q,x,at,ls,ptr,xs,[d0,d1],mem,m,limit) == Loop.result(xs,45n <> [d0,d1]) : S.Value}:
  {==}

def signed3(+d0: Nat,+d1: Nat,+d2: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(69n,q,x,at,ls,ptr,xs,[d0,d1,d2],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2]) : S.Value}:
  {==}

def signed4(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(68n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3]) : S.Value}:
  {==}

def signed5(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(67n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4]) : S.Value}:
  {==}

def signed6(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(66n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5]) : S.Value}:
  {==}

def signed7(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(65n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6]) : S.Value}:
  {==}

def signed8(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(64n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7]) : S.Value}:
  {==}

def signed9(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(63n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8]) : S.Value}:
  {==}

def signed10(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(62n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]) : S.Value}:
  {==}

def signed11(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(61n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10]) : S.Value}:
  {==}

def signed12(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(60n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11]) : S.Value}:
  {==}

def signed13(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(59n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]) : S.Value}:
  {==}

def signed14(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(58n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13]) : S.Value}:
  {==}

def signed15(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(57n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]) : S.Value}:
  {==}

def signed16(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(56n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15]) : S.Value}:
  {==}

def signed17(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(55n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]) : S.Value}:
  {==}

def signed18(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(54n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17]) : S.Value}:
  {==}

def signed19(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+d18: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(53n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18]) : S.Value}:
  {==}

def signed20(+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+d18: Nat,+d19: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(52n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19]) : S.Value}:
  {==}

# The position and the digits together reach the end of the frame.
def last(+i: Nat,+j: Nat,+zs: List<&2,Nat>,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
         span: {Nat.add(S.count(zs),i) == 72n : Nat},few: {Nat.add(S.count(zs),j) == 20n : Nat}) ->
  {signed(i,q,x,at,ls,ptr,xs,zs,mem,m,limit) == Loop.result(xs,45n <> zs) : S.Value}:
  match zs:
    case Nil{}:
      %Loop.position(i,0n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[],mem,m,limit) == Loop.result(xs,45n <> []) : S.Value}
      signed0(q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> Nil{}:
      %Loop.position(i,1n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0],mem,m,limit) == Loop.result(xs,45n <> [d0]) : S.Value}
      signed1(d0,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> Nil{}:
      %Loop.position(i,2n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1],mem,m,limit) == Loop.result(xs,45n <> [d0,d1]) : S.Value}
      signed2(d0,d1,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> Nil{}:
      %Loop.position(i,3n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2]) : S.Value}
      signed3(d0,d1,d2,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> Nil{}:
      %Loop.position(i,4n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3]) : S.Value}
      signed4(d0,d1,d2,d3,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> Nil{}:
      %Loop.position(i,5n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4]) : S.Value}
      signed5(d0,d1,d2,d3,d4,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> Nil{}:
      %Loop.position(i,6n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5]) : S.Value}
      signed6(d0,d1,d2,d3,d4,d5,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> Nil{}:
      %Loop.position(i,7n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6]) : S.Value}
      signed7(d0,d1,d2,d3,d4,d5,d6,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> Nil{}:
      %Loop.position(i,8n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7]) : S.Value}
      signed8(d0,d1,d2,d3,d4,d5,d6,d7,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> Nil{}:
      %Loop.position(i,9n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8]) : S.Value}
      signed9(d0,d1,d2,d3,d4,d5,d6,d7,d8,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> Nil{}:
      %Loop.position(i,10n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]) : S.Value}
      signed10(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> Nil{}:
      %Loop.position(i,11n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10]) : S.Value}
      signed11(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> Nil{}:
      %Loop.position(i,12n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11]) : S.Value}
      signed12(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> Nil{}:
      %Loop.position(i,13n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]) : S.Value}
      signed13(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> Nil{}:
      %Loop.position(i,14n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13]) : S.Value}
      signed14(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> Nil{}:
      %Loop.position(i,15n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]) : S.Value}
      signed15(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> Nil{}:
      %Loop.position(i,16n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15]) : S.Value}
      signed16(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> Nil{}:
      %Loop.position(i,17n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]) : S.Value}
      signed17(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> Nil{}:
      %Loop.position(i,18n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17]) : S.Value}
      signed18(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> Nil{}:
      %Loop.position(i,19n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18]) : S.Value}
      signed19(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> Nil{}:
      %Loop.position(i,20n,72n,span) : {signed(_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19]) : S.Value}
      signed20(d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,d19,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> +d20 <> +t:
      G.absurd({signed(i,q,x,at,ls,ptr,xs,d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> d20 <> t,mem,m,limit) ==
        Loop.result(xs,45n <> d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> d20 <> t) : S.Value},
        %few : Loop.Beyond(_)
        Unit{})

def digit(r: Nat,fit: Z.Below(r,10n)) -> {ascii(r) == Nat.add(48n,r) : Nat}:
  match r:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n: {==}
    case 4n: {==}
    case 5n: {==}
    case 6n: {==}
    case 7n: {==}
    case 8n: {==}
    case 9n: {==}
    case 10n++s: G.absurd({ascii(10n+s) == Nat.add(48n,10n+s) : Nat},G.never(s,fit))

def within(i: Nat,n: Nat,fit: Z.Below(i,1n+n)) -> {Nat.is_le(i,n) == True{} : Bool}:
  match i n:
    case 0n 0n: {==}
    case 1n+j 0n: G.absurd({Nat.is_le(1n+j,0n) == True{} : Bool},G.never(j,fit))
    case 0n 1n+_: {==}
    case 1n+j 1n+k: within(j,k,fit)

# The stored digit is in range. The quotient decides what follows.
def opened(+n: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+at: Nat,+x: Nat,+i: Nat,+c: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
           fit: Z.Below(i,72n)) ->
  {turned(n,after(),rest(),ls,True{},ptr,xs,at,x,i,c,mem,m,limit) ==
   S.choose(S.bit(Bool.not(Nat.is_eq(Nat.div(x,10n),0n))),
     run(n,after(),rest(),carried(ls,True{},ptr,xs,at,x,i,Nat.div(x,10n)),True{},ptr,xs,i,Nat.div(x,10n),W.SetAt{i,W.Small{c},mem},m,limit),
     written(after(),rest(),carried(ls,True{},ptr,xs,at,x,i,Nat.div(x,10n)),W.SetAt{i,W.Small{c},mem},xs,m,limit)) : S.Value}:
  +q = Nat.div(x,10n)
  +good = S.choose(S.bit(Bool.not(Nat.is_eq(q,0n))),
     run(n,after(),rest(),carried(ls,True{},ptr,xs,at,x,i,q),True{},ptr,xs,i,q,W.SetAt{i,W.Small{c},mem},m,limit),
     written(after(),rest(),carried(ls,True{},ptr,xs,at,x,i,q),W.SetAt{i,W.Small{c},mem},xs,m,limit))
  %Equal.sym(Bool,Nat.is_le(Nat.add(i,1n),72n),True{},
     %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : {Nat.is_le(_,72n) == True{} : Bool}
     within(i,71n,fit)) :
    {S.choose(S.bit(_),good,settle(after(),rest(),W.Trap{},m,limit)) == good : S.Value}
  {==}

# What the turn leaves: the last digit, or a smaller word to write.
def Left(+j: Nat,+i: Nat,+x: Nat,+q: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> Type:
  {S.choose(S.bit(Bool.not(Nat.is_eq(q,0n))),
     run(j,after(),rest(),carried(ls,True{},ptr,xs,at,x,i,q),True{},ptr,xs,i,q,H.digits(zs,i,mem),m,limit),
     signed(i,q,x,at,ls,ptr,xs,zs,mem,m,limit)) ==
   Loop.result(xs,45n <> S.decimal(j,q,zs)) : S.Value}

# The position is always 52 above the number of digits still allowed.
def Goal(+k: Nat,+at: Nat,+x: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> Type:
  {run(k,after(),rest(),ls,True{},ptr,xs,at,x,H.digits(zs,at,mem),m,limit) == Loop.result(xs,45n <> S.decimal(k,x,zs)) : S.Value}

def Span(+k: Nat,+at: Nat,+zs: List<&2,Nat>) -> Type:
  {Nat.add(S.count(zs),at) == 72n : Nat} & {Nat.add(S.count(zs),k) == 20n : Nat}

def again(+j: Nat,+i: Nat,+y: Nat,+q: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
          same: {Nat.div(1n+y,10n) == q : Nat},fit: Z.Below(i,72n),small: Z.Below(Nat.mod(1n+y,10n),10n),
          left: Left(j,i,1n+y,q,1n+i,ls,ptr,xs,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs,mem,m,limit)) ->
  Goal(1n+j,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit):
  +r = Nat.mod(1n+y,10n)
  +d = Nat.div(1n+y,10n)
  +old = H.digits(zs,1n+i,mem)
  +c = ascii(r)
  +answer = Loop.result(xs,45n <> S.decimal(1n+j,1n+y,zs))
  +next = S.choose(S.bit(Bool.not(Nat.is_eq(d,0n))),
     run(j,after(),rest(),carried(ls,True{},ptr,xs,1n+i,1n+y,i,d),True{},ptr,xs,i,d,W.SetAt{i,W.Small{c},old},m,limit),
     written(after(),rest(),carried(ls,True{},ptr,xs,1n+i,1n+y,i,d),W.SetAt{i,W.Small{c},old},xs,m,limit))
  +mid = turned(j,after(),rest(),ls,True{},ptr,xs,1n+i,1n+y,i,c,old,m,limit)
  Equal.trans(S.Value,run(1n+j,after(),rest(),ls,True{},ptr,xs,1n+i,1n+y,old,m,limit),mid,answer,
    step(j,after(),rest(),ls,True{},ptr,xs,i,1n+y,old,m,limit),
    Equal.trans(S.Value,mid,next,answer,opened(j,ls,ptr,xs,1n+i,1n+y,i,c,old,m,limit,fit),
      %Equal.sym(Nat,ascii(r),Nat.add(48n,r),digit(r,small)) :
        {S.choose(S.bit(Bool.not(Nat.is_eq(d,0n))),
           run(j,after(),rest(),carried(ls,True{},ptr,xs,1n+i,1n+y,i,d),True{},ptr,xs,i,d,W.SetAt{i,W.Small{_},old},m,limit),
           written(after(),rest(),carried(ls,True{},ptr,xs,1n+i,1n+y,i,d),W.SetAt{i,W.Small{_},old},xs,m,limit)) == answer : S.Value}
      %Equal.sym(Nat,d,q,same) :
        Left(j,i,1n+y,_,1n+i,ls,ptr,xs,Nat.add(48n,r) <> zs,mem,m,limit)
      left))

def Spans(+j: Nat,+i: Nat,+zs: List<&2,Nat>) -> Type:
  {Nat.add(52n,j) == i : Nat} & ({Nat.add(S.count(zs),1n+i) == 72n : Nat} & {Nat.add(S.count(zs),1n+j) == 20n : Nat})

def shift(+c: Nat,+i: Nat,+n: Nat,eq: {Nat.add(c,1n+i) == n : Nat}) -> {Nat.add(1n+c,i) == n : Nat}:
  %A.right_succ(c,i) : {_ == n : Nat}
  eq

# A zero quotient means that the last digit has just been stored.
def finished(+j: Nat,+i: Nat,+x: Nat,+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
             span: Spans(j,i,zs)) -> Left(j,i,x,0n,1n+i,ls,ptr,xs,c <> zs,mem,m,limit):
  (_,counts) = span
  (place,few) = counts
  %Equal.sym(List<&2,Nat>,S.decimal(j,0n,c <> zs),c <> zs,D.nothing(j,c <> zs)) :
    {signed(i,0n,x,1n+i,ls,ptr,xs,c <> zs,mem,m,limit) == Loop.result(xs,45n <> _) : S.Value}
  last(i,j,c <> zs,0n,x,1n+i,ls,ptr,xs,mem,m,limit,shift(S.count(zs),i,72n,place),shift(S.count(zs),j,20n,few))

def none(+i: Nat,+x: Nat,+q: Nat,+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
         span: Spans(0n,i,zs),bound: Z.Below(q,1n)) -> Left(0n,i,x,q,1n+i,ls,ptr,xs,c <> zs,mem,m,limit):
  match q:
    case 0n: finished(0n,i,x,c,ls,ptr,xs,zs,mem,m,limit,span)
    case 1n+w: G.absurd(Left(0n,i,x,1n+w,1n+i,ls,ptr,xs,c <> zs,mem,m,limit),G.never(w,bound))

def Again(+h: Nat,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> Type:
  @+e:Nat -> @+w:Nat -> @+ls:W.Locals -> @+zs:List<&2,Nat> -> Spans(h,e,zs) -> Z.Below(1n+w,K.power(1n+h,10n)) ->
    Goal(1n+h,1n+e,1n+w,ls,ptr,xs,zs,mem,m,limit)

def Zero(n: Nat) -> Type:
  match n:
    case 0n: Empty
    case 1n+_: Unit

def before(n: Nat) -> Nat:
  match n:
    case 0n: 0n
    case 1n+k: k

def next(+h: Nat,+e: Nat,+c: Nat,+zs: List<&2,Nat>,span: Spans(1n+h,1n+e,zs)) -> Spans(h,e,c <> zs):
  (at,counts) = span
  (place,few) = counts
  (%at : {Nat.add(52n,h) == before(_) : Nat} {==},
    (shift(S.count(zs),1n+e,72n,place),shift(S.count(zs),1n+h,20n,few)))

def some(+h: Nat,+i: Nat,+x: Nat,+q: Nat,+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
         span: Spans(1n+h,i,zs),bound: Z.Below(q,K.power(1n+h,10n)),ih: Again(h,ptr,xs,mem,m,limit)) ->
  Left(1n+h,i,x,q,1n+i,ls,ptr,xs,c <> zs,mem,m,limit):
  match i q:
    case 0n 0n: finished(1n+h,0n,x,c,ls,ptr,xs,zs,mem,m,limit,span)
    case 1n++e 0n: finished(1n+h,1n+e,x,c,ls,ptr,xs,zs,mem,m,limit,span)
    case 0n 1n++w:
      (at,_) = span
      G.absurd(Left(1n+h,0n,x,1n+w,1n,ls,ptr,xs,c <> zs,mem,m,limit),%at : Zero(_) Unit{})
    case 1n++e 1n++w:
      ih(e,w,carried(ls,True{},ptr,xs,2n+e,x,1n+e,1n+w),c <> zs,next(h,e,c,zs,span),bound)

def shared(+j: Nat,+i: Nat,+zs: List<&2,Nat>,at: {Nat.add(52n,j) == i : Nat},few: {Nat.add(S.count(zs),1n+j) == 20n : Nat},
           place: {Nat.add(S.count(zs),1n+i) == 72n : Nat} & {Nat.add(S.count(zs),1n+i) == 72n : Nat}) -> Z.Below(i,72n) & Spans(j,i,zs):
  (p,q) = place
  (%p : Z.Below(i,_)
    %Equal.sym(Nat,Nat.add(S.count(zs),1n+i),1n+Nat.add(S.count(zs),i),A.right_succ(S.count(zs),i)) : Z.Below(i,_)
    D.after_prefix(S.count(zs),i),
   (at,(q,few)))

def fitting(+j: Nat,+i: Nat,+zs: List<&2,Nat>,span: Spans(j,i,zs)) -> Z.Below(i,72n) & Spans(j,i,zs):
  (at,counts) = span
  (place,few) = counts
  shared(j,i,zs,at,few,R.duplicate(Nat,Nat.add(S.count(zs),1n+i),72n,place))

def Parts(+j: Nat,+y: Nat) -> Type:
  Z.Below(Nat.div(1n+y,10n),K.power(j,10n)) & Z.Below(Nat.mod(1n+y,10n),10n)

def final(+i: Nat,+y: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
          span: Z.Below(i,72n) & Spans(0n,i,zs),parts: Parts(0n,y)) -> Goal(1n,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit):
  (fit,spans) = span
  (less,small) = parts
  +r = Nat.mod(1n+y,10n)
  +d = Nat.div(1n+y,10n)
  again(0n,i,y,d,ls,ptr,xs,zs,mem,m,limit,{==},fit,small,none(i,1n+y,d,Nat.add(48n,r),ls,ptr,xs,zs,mem,m,limit,spans,less))

def longer(+h: Nat,+i: Nat,+y: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
           span: Z.Below(i,72n) & Spans(1n+h,i,zs),parts: Parts(1n+h,y),ih: Again(h,ptr,xs,mem,m,limit)) ->
  Goal(2n+h,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit):
  (fit,spans) = span
  (less,small) = parts
  +r = Nat.mod(1n+y,10n)
  +d = Nat.div(1n+y,10n)
  again(1n+h,i,y,d,ls,ptr,xs,zs,mem,m,limit,{==},fit,small,some(h,i,1n+y,d,Nat.add(48n,r),ls,ptr,xs,zs,mem,m,limit,spans,less,ih))

def parted(+j: Nat,+y: Nat,bound: Z.Below(1n+y,K.power(1n+j,10n))) -> Parts(j,y):
  N.places(9n,K.power(j,10n),1n+y,Nat.div(1n+y,10n),Nat.mod(1n+y,10n),bound,V.magnitude(1n+y,9n))

# Every turn stores one digit, and the last one is followed by the sign.
law traversal:
  for +j: Nat
  for +i: Nat
  for +y: Nat
  for +ls: W.Locals
  for +ptr: Nat
  for +xs: List<&2,Nat>
  for +zs: List<&2,Nat>
  for +mem: W.Locals
  for +m: Nat
  for +limit: Nat
  for span: Spans(j,i,zs)
  for bound: Z.Below(1n+y,K.power(1n+j,10n))
  Goal(1n+j,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit)

def traversal(j,i,y,ls,ptr,xs,zs,mem,m,limit,span,bound):
  match j:
    case 0n: final(i,y,ls,ptr,xs,zs,mem,m,limit,fitting(0n,i,zs,span),parted(0n,y,bound))
    case 1n++h:
      longer(h,i,y,ls,ptr,xs,zs,mem,m,limit,fitting(1n+h,i,zs,span),parted(1n+h,y,bound),
        +e => +w => +more => +ys => s => b => traversal(h,e,w,more,ptr,xs,ys,mem,m,limit,s,b))

# The locals and frame when the magnitude reaches the loop.
def ready(+b: Bool,ptr: Nat,xs: List<&2,Nat>,+x: Nat,+v: Nat) -> W.Locals:
  +o = output(ptr,xs)
  frame : W.Locals = W.SetAt{3n,W.Frame{0n},W.SetAt{3n,W.Frame{72n},W.SetAt{2n,W.Frame{0n},W.SetAt{1n,W.Wide{x},W.SetAt{0n,o,W.BaseLocals{}}}}}}
  word : W.Locals = W.SetAt{5n,W.Flag{False{}},W.SetAt{4n,W.Frame{40n},W.SetAt{11n,W.Wide{x},W.SetAt{3n,o,frame}}}}
  W.SetAt{6n,W.Frame{72n},W.SetAt{4n,W.Frame{72n},W.SetAt{11n,W.Wide{v},W.SetAt{5n,W.Flag{b},word}}}}

def section(+n: Nat,ls: W.Locals,ptr: Nat,+xs: List<&2,Nat>,v: Nat,+m: Nat,+limit: Nat) -> S.Value:
  settle(after(),rest(),W.rounds(n,ops(),W.Jump{0n,ls,state(xs,W.BaseLocals{})},m),m,limit)

def begin(+n: Nat,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+v: Nat,+m: Nat,+limit: Nat) ->
  {section(1n+n,ready(b,ptr,xs,x,v),ptr,xs,v,m,limit) ==
   run(n,after(),rest(),ready(b,ptr,xs,x,v),b,ptr,xs,72n,v,W.BaseLocals{},m,limit) : S.Value}:
  +ls = ready(b,ptr,xs,x,v)
  +f = W.rounds(n,ops(),W.scheduled(n,ops(),seed(ls,b,ptr,xs,72n,v),state(xs,W.BaseLocals{}),m),m)
  followed(after(),rest(),f,m,limit)

# A nonzero magnitude is written after a minus sign.
def negative(+n: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+v: Nat,+m: Nat,+limit: Nat,rounds: {21n == n : Nat},
             full: {Nat.is_eq(v,0n) == False{} : Bool},fit: Z.Below(v,Z.weight(64n))) ->
  {section(n,ready(True{},ptr,xs,x,v),ptr,xs,v,m,limit) == Loop.result(xs,45n <> D.text(v)) : S.Value}:
  match v:
    case 0n: I.impossible({section(n,ready(True{},ptr,xs,x,0n),ptr,xs,0n,m,limit) == Loop.result(xs,45n <> D.text(0n)) : S.Value},full)
    case 1n+y:
      %rounds : {section(_,ready(True{},ptr,xs,x,1n+y),ptr,xs,1n+y,m,limit) == Loop.result(xs,45n <> D.text(1n+y)) : S.Value}
      +ls = ready(True{},ptr,xs,x,1n+y)
      Equal.trans(S.Value,section(21n,ls,ptr,xs,1n+y,m,limit),run(20n,after(),rest(),ls,True{},ptr,xs,72n,1n+y,W.BaseLocals{},m,limit),
        Loop.result(xs,45n <> D.text(1n+y)),
        begin(20n,True{},ptr,xs,x,1n+y,m,limit),
        traversal(19n,71n,y,ls,ptr,xs,[],W.BaseLocals{},m,limit,({==},({==},{==})),K.capacity(1n+y,fit)))
