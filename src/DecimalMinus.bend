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
def settle(+cap: Nat,a: W.Code,r: H.Rest,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  H.settle(Loop.space(cap),r,H.proceed(Loop.space(cap),a,f,m,limit),m,limit)

def follow(+cap: Nat,+a: W.Code,+r: H.Rest,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  match f:
    case W.Fork{t,x,y}: S.choose(S.bit(t),follow(cap,a,r,x,m,limit),follow(cap,a,r,y,m,limit))
    case other: settle(cap,a,r,other,m,limit)

def followed(+cap: Nat,+a: W.Code,+r: H.Rest,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {settle(cap,a,r,f,m,limit) == follow(cap,a,r,f,m,limit) : S.Value}:
  match f:
    case W.Fork{+t,+x,+y}:
      +p = Loop.space(cap)
      +l = H.proceed(p,a,x,m,limit)
      +k = H.proceed(p,a,y,m,limit)
      %followed(cap,a,r,x,m,limit) :
        {settle(cap,a,r,W.Fork{t,x,y},m,limit) == S.choose(S.bit(t),_,follow(cap,a,r,y,m,limit)) : S.Value}
      %followed(cap,a,r,y,m,limit) :
        {settle(cap,a,r,W.Fork{t,x,y},m,limit) == S.choose(S.bit(t),settle(cap,a,r,x,m,limit),_) : S.Value}
      %Equal.sym(W.Flow,H.proceed(p,a,W.Fork{t,x,y},m,limit),W.Fork{t,l,k},H.ahead(p,a,t,x,y,m,limit)) :
        {H.settle(p,r,_,m,limit) == S.choose(S.bit(t),H.settle(p,r,l,m,limit),H.settle(p,r,k,m,limit)) : S.Value}
      H.apart(p,r,t,l,k,m,limit)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def output(+cap: Nat,ptr: Nat,xs: List<&2,Nat>) -> W.Slot:
  H.output(Loop.space(cap),ptr,xs)

# The locals at the head of the loop, as the back edge arranges them.
def seed(+cap: Nat,+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,at: Nat,x: Nat) -> W.Locals:
  low : W.Locals = W.SetAt{3n,output(cap,ptr,xs),W.SetAt{2n,W.Frame{0n},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,output(cap,ptr,xs),ls}}}}
  mid : W.Locals = W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Frame{at},W.SetAt{5n,W.Flag{b},W.SetAt{4n,W.Frame{72n},low}}}}
  W.SetAt{11n,W.Wide{x},W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),mid}}}}

def carried(+cap: Nat,+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,at: Nat,x: Nat,i: Nat,q: Nat) -> W.Locals:
  W.SetAt{11n,W.Wide{q},W.SetAt{6n,W.Frame{i},seed(cap,ls,b,ptr,xs,at,x)}}

def state(+cap: Nat,+xs: List<&2,Nat>,mem: W.Locals) -> W.State:
  H.state(Loop.space(cap),xs,mem)

def run(+cap: Nat,+n: Nat,+a: W.Code,+r: H.Rest,ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,at: Nat,x: Nat,mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  follow(cap,a,r,W.rounds(n,ops(),W.scheduled(n,ops(),seed(cap,ls,b,ptr,xs,at,x),state(cap,xs,mem),m),m),m,limit)

# The stored byte keeps the low bits of the sum.
def ascii(r: Nat) -> Nat:
  B.low(8n,B.low(32n,48n+r))

def written(+cap: Nat,+a: W.Code,+r: H.Rest,ls: W.Locals,mem: W.Locals,+xs: List<&2,Nat>,+m: Nat,+limit: Nat) -> S.Value:
  settle(cap,a,r,W.Run{ls,W.EmptyStack{},state(cap,xs,mem)},m,limit)

# Every turn stores a digit. A zero quotient ends the loop.
def turned(+cap: Nat,+n: Nat,+a: W.Code,+r: H.Rest,+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,+at: Nat,+x: Nat,+i: Nat,+c: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  +fail = settle(cap,a,r,W.Trap{},m,limit)
  +q = Nat.div(x,10n)
  +next = carried(cap,ls,b,ptr,xs,at,x,i,q)
  +kept : W.Locals = W.SetAt{i,W.Small{c},mem}
  S.choose(S.bit(Nat.is_le(Nat.add(i,1n),72n)),
    S.choose(S.bit(Bool.not(Nat.is_eq(q,0n))),
      run(cap,n,a,r,next,b,ptr,xs,i,q,kept,m,limit),
      written(cap,a,r,next,kept,xs,m,limit)),fail)

def step(+cap: Nat,+n: Nat,+a: W.Code,+r: H.Rest,+ls: W.Locals,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,+i: Nat,+x: Nat,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {run(cap,1n+n,a,r,ls,b,ptr,xs,1n+i,x,mem,m,limit) == turned(cap,n,a,r,ls,b,ptr,xs,1n+i,x,i,ascii(Nat.mod(x,10n)),mem,m,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+j: {==}

# The code after the loop, from any position of the finished digits.
def signed(+cap: Nat,+i: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  written(cap,after(),rest(),carried(cap,ls,True{},ptr,xs,at,x,i,q),H.digits(zs,i,mem),xs,m,limit)

def signed0(+extra: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(1n+extra,72n,q,x,at,ls,ptr,xs,[],mem,m,limit) == Loop.result(xs,45n <> []) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed1(+extra: Nat,+d0: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(2n+extra,71n,q,x,at,ls,ptr,xs,[d0],mem,m,limit) == Loop.result(xs,45n <> [d0]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed2(+extra: Nat,+d0: Nat,+d1: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(3n+extra,70n,q,x,at,ls,ptr,xs,[d0,d1],mem,m,limit) == Loop.result(xs,45n <> [d0,d1]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed3(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(4n+extra,69n,q,x,at,ls,ptr,xs,[d0,d1,d2],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed4(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(5n+extra,68n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed5(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(6n+extra,67n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed6(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(7n+extra,66n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed7(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(8n+extra,65n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed8(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(9n+extra,64n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed9(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(10n+extra,63n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed10(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(11n+extra,62n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed11(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(12n+extra,61n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed12(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(13n+extra,60n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed13(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(14n+extra,59n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed14(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(15n+extra,58n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed15(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(16n+extra,57n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed16(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(17n+extra,56n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed17(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(18n+extra,55n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed18(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(19n+extra,54n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

def signed19(+extra: Nat,+d0: Nat,+d1: Nat,+d2: Nat,+d3: Nat,+d4: Nat,+d5: Nat,+d6: Nat,+d7: Nat,+d8: Nat,+d9: Nat,+d10: Nat,+d11: Nat,+d12: Nat,+d13: Nat,+d14: Nat,+d15: Nat,+d16: Nat,+d17: Nat,+d18: Nat,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) ->
  {signed(20n+extra,53n,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18]) : S.Value}:
  match extra:
    case 0n: {==}
    case 1n+_: {==}

# There is one extra byte for the minus sign. A twentieth
# magnitude digit would contradict the starting bound.
def Beyond(n: Nat) -> Type:
  match n:
    case 20n+_: Unit
    case _: Empty

def last(+extra: Nat,+i: Nat,+j: Nat,+zs: List<&2,Nat>,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
         span: {Nat.add(S.count(zs),i) == 72n : Nat},few: {Nat.add(S.count(zs),j) == 19n : Nat}) ->
  {signed(Nat.add(1n+S.count(zs),extra),i,q,x,at,ls,ptr,xs,zs,mem,m,limit) == Loop.result(xs,45n <> zs) : S.Value}:
  match zs:
    case Nil{}:
      %Loop.position(i,0n,72n,span) : {signed(Nat.add(1n+S.count([]),extra),_,q,x,at,ls,ptr,xs,[],mem,m,limit) == Loop.result(xs,45n <> []) : S.Value}
      signed0(extra,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> Nil{}:
      %Loop.position(i,1n,72n,span) : {signed(Nat.add(1n+S.count([d0]),extra),_,q,x,at,ls,ptr,xs,[d0],mem,m,limit) == Loop.result(xs,45n <> [d0]) : S.Value}
      signed1(extra,d0,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> Nil{}:
      %Loop.position(i,2n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1]),extra),_,q,x,at,ls,ptr,xs,[d0,d1],mem,m,limit) == Loop.result(xs,45n <> [d0,d1]) : S.Value}
      signed2(extra,d0,d1,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> Nil{}:
      %Loop.position(i,3n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2]) : S.Value}
      signed3(extra,d0,d1,d2,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> Nil{}:
      %Loop.position(i,4n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3]) : S.Value}
      signed4(extra,d0,d1,d2,d3,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> Nil{}:
      %Loop.position(i,5n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4]) : S.Value}
      signed5(extra,d0,d1,d2,d3,d4,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> Nil{}:
      %Loop.position(i,6n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5]) : S.Value}
      signed6(extra,d0,d1,d2,d3,d4,d5,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> Nil{}:
      %Loop.position(i,7n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6]) : S.Value}
      signed7(extra,d0,d1,d2,d3,d4,d5,d6,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> Nil{}:
      %Loop.position(i,8n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7]) : S.Value}
      signed8(extra,d0,d1,d2,d3,d4,d5,d6,d7,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> Nil{}:
      %Loop.position(i,9n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8]) : S.Value}
      signed9(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> Nil{}:
      %Loop.position(i,10n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9]) : S.Value}
      signed10(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> Nil{}:
      %Loop.position(i,11n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10]) : S.Value}
      signed11(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> Nil{}:
      %Loop.position(i,12n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11]) : S.Value}
      signed12(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> Nil{}:
      %Loop.position(i,13n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12]) : S.Value}
      signed13(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> Nil{}:
      %Loop.position(i,14n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13]) : S.Value}
      signed14(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> Nil{}:
      %Loop.position(i,15n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14]) : S.Value}
      signed15(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> Nil{}:
      %Loop.position(i,16n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15]) : S.Value}
      signed16(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> Nil{}:
      %Loop.position(i,17n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16]) : S.Value}
      signed17(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> Nil{}:
      %Loop.position(i,18n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17]) : S.Value}
      signed18(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> Nil{}:
      %Loop.position(i,19n,72n,span) : {signed(Nat.add(1n+S.count([d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18]),extra),_,q,x,at,ls,ptr,xs,[d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18],mem,m,limit) == Loop.result(xs,45n <> [d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18]) : S.Value}
      signed19(extra,d0,d1,d2,d3,d4,d5,d6,d7,d8,d9,d10,d11,d12,d13,d14,d15,d16,d17,d18,q,x,at,ls,ptr,xs,mem,m,limit)
    case +d0 <> +d1 <> +d2 <> +d3 <> +d4 <> +d5 <> +d6 <> +d7 <> +d8 <> +d9 <> +d10 <> +d11 <> +d12 <> +d13 <> +d14 <> +d15 <> +d16 <> +d17 <> +d18 <> +d19 <> +t:
      G.absurd({signed(Nat.add(1n+S.count(d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> t),extra),i,q,x,at,ls,ptr,xs,d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> t,mem,m,limit) ==
        Loop.result(xs,45n <> d0 <> d1 <> d2 <> d3 <> d4 <> d5 <> d6 <> d7 <> d8 <> d9 <> d10 <> d11 <> d12 <> d13 <> d14 <> d15 <> d16 <> d17 <> d18 <> d19 <> t) : S.Value},
        %few : Beyond(_)
        Unit{})

def complete(+cap: Nat,+i: Nat,+j: Nat,+zs: List<&2,Nat>,+q: Nat,+x: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
             span: {Nat.add(S.count(zs),i) == 72n : Nat},few: {Nat.add(S.count(zs),j) == 19n : Nat},
             fit: G.Le(1n+S.count(zs),cap)) ->
  {signed(cap,i,q,x,at,ls,ptr,xs,zs,mem,m,limit) == Loop.result(xs,45n <> zs) : S.Value}:
  %Loop.split(1n+S.count(zs),cap,fit) : {signed(_,i,q,x,at,ls,ptr,xs,zs,mem,m,limit) == Loop.result(xs,45n <> zs) : S.Value}
  last(Nat.sub(cap,1n+S.count(zs)),i,j,zs,q,x,at,ls,ptr,xs,mem,m,limit,span,few)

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
def opened(+cap: Nat,+n: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+at: Nat,+x: Nat,+i: Nat,+c: Nat,+mem: W.Locals,+m: Nat,+limit: Nat,
           fit: Z.Below(i,72n)) ->
  {turned(cap,n,after(),rest(),ls,True{},ptr,xs,at,x,i,c,mem,m,limit) ==
   S.choose(S.bit(Bool.not(Nat.is_eq(Nat.div(x,10n),0n))),
     run(cap,n,after(),rest(),carried(cap,ls,True{},ptr,xs,at,x,i,Nat.div(x,10n)),True{},ptr,xs,i,Nat.div(x,10n),W.SetAt{i,W.Small{c},mem},m,limit),
     written(cap,after(),rest(),carried(cap,ls,True{},ptr,xs,at,x,i,Nat.div(x,10n)),W.SetAt{i,W.Small{c},mem},xs,m,limit)) : S.Value}:
  +q = Nat.div(x,10n)
  +good = S.choose(S.bit(Bool.not(Nat.is_eq(q,0n))),
     run(cap,n,after(),rest(),carried(cap,ls,True{},ptr,xs,at,x,i,q),True{},ptr,xs,i,q,W.SetAt{i,W.Small{c},mem},m,limit),
     written(cap,after(),rest(),carried(cap,ls,True{},ptr,xs,at,x,i,q),W.SetAt{i,W.Small{c},mem},xs,m,limit))
  %Equal.sym(Bool,Nat.is_le(Nat.add(i,1n),72n),True{},
     %Equal.sym(Nat,Nat.add(i,1n),1n+i,A.swap(i,1n)) : {Nat.is_le(_,72n) == True{} : Bool}
     within(i,71n,fit)) :
    {S.choose(S.bit(_),good,settle(cap,after(),rest(),W.Trap{},m,limit)) == good : S.Value}
  {==}

# The loop and the source decimal function both keep their original
# fuel. Each has one more turn than the bound on magnitude digits.
# What the turn leaves: the last digit, or a smaller word to write.
def Left(+cap: Nat,+j: Nat,+i: Nat,+x: Nat,+q: Nat,+at: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> Type:
  G.Le(1n+S.count(S.decimal(1n+j,q,zs)),cap) ->
  {S.choose(S.bit(Bool.not(Nat.is_eq(q,0n))),
     run(cap,1n+j,after(),rest(),carried(cap,ls,True{},ptr,xs,at,x,i,q),True{},ptr,xs,i,q,H.digits(zs,i,mem),m,limit),
     signed(cap,i,q,x,at,ls,ptr,xs,zs,mem,m,limit)) ==
   Loop.result(xs,45n <> S.decimal(1n+j,q,zs)) : S.Value}

# The position is always 53 above the number of digits still allowed.
def Goal(+cap: Nat,+k: Nat,+at: Nat,+x: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> Type:
  G.Le(1n+S.count(S.decimal(1n+k,x,zs)),cap) ->
  {run(cap,1n+k,after(),rest(),ls,True{},ptr,xs,at,x,H.digits(zs,at,mem),m,limit) == Loop.result(xs,45n <> S.decimal(1n+k,x,zs)) : S.Value}

def Span(+k: Nat,+at: Nat,+zs: List<&2,Nat>) -> Type:
  {Nat.add(S.count(zs),at) == 72n : Nat} & {Nat.add(S.count(zs),k) == 19n : Nat}

def again(+cap: Nat,+j: Nat,+i: Nat,+y: Nat,+q: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
          same: {Nat.div(1n+y,10n) == q : Nat},fit: Z.Below(i,72n),small: Z.Below(Nat.mod(1n+y,10n),10n),
          left: Left(cap,j,i,1n+y,q,1n+i,ls,ptr,xs,Nat.add(48n,Nat.mod(1n+y,10n)) <> zs,mem,m,limit)) ->
  Goal(cap,1n+j,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit):
  space_ok =>
  +r = Nat.mod(1n+y,10n)
  +d = Nat.div(1n+y,10n)
  agreed : Left(cap,j,i,1n+y,d,1n+i,ls,ptr,xs,Nat.add(48n,r) <> zs,mem,m,limit) =
    %Equal.sym(Nat,d,q,same) :
      Left(cap,j,i,1n+y,_,1n+i,ls,ptr,xs,Nat.add(48n,r) <> zs,mem,m,limit)
    left
  +old = H.digits(zs,1n+i,mem)
  +c = ascii(r)
  +answer = Loop.result(xs,45n <> S.decimal(2n+j,1n+y,zs))
  +next = S.choose(S.bit(Bool.not(Nat.is_eq(d,0n))),
     run(cap,1n+j,after(),rest(),carried(cap,ls,True{},ptr,xs,1n+i,1n+y,i,d),True{},ptr,xs,i,d,W.SetAt{i,W.Small{c},old},m,limit),
     written(cap,after(),rest(),carried(cap,ls,True{},ptr,xs,1n+i,1n+y,i,d),W.SetAt{i,W.Small{c},old},xs,m,limit))
  +mid = turned(cap,1n+j,after(),rest(),ls,True{},ptr,xs,1n+i,1n+y,i,c,old,m,limit)
  Equal.trans(S.Value,run(cap,2n+j,after(),rest(),ls,True{},ptr,xs,1n+i,1n+y,old,m,limit),mid,answer,
    step(cap,1n+j,after(),rest(),ls,True{},ptr,xs,i,1n+y,old,m,limit),
    Equal.trans(S.Value,mid,next,answer,opened(cap,1n+j,ls,ptr,xs,1n+i,1n+y,i,c,old,m,limit,fit),
      %Equal.sym(Nat,ascii(r),Nat.add(48n,r),digit(r,small)) :
        {S.choose(S.bit(Bool.not(Nat.is_eq(d,0n))),
           run(cap,1n+j,after(),rest(),carried(cap,ls,True{},ptr,xs,1n+i,1n+y,i,d),True{},ptr,xs,i,d,W.SetAt{i,W.Small{_},old},m,limit),
           written(cap,after(),rest(),carried(cap,ls,True{},ptr,xs,1n+i,1n+y,i,d),W.SetAt{i,W.Small{_},old},xs,m,limit)) == answer : S.Value}
      agreed(space_ok)))

def Spans(+j: Nat,+i: Nat,+zs: List<&2,Nat>) -> Type:
  {Nat.add(53n,j) == i : Nat} & ({Nat.add(S.count(zs),1n+i) == 72n : Nat} & {Nat.add(S.count(zs),1n+j) == 19n : Nat})

def shift(+c: Nat,+i: Nat,+n: Nat,eq: {Nat.add(c,1n+i) == n : Nat}) -> {Nat.add(1n+c,i) == n : Nat}:
  %A.right_succ(c,i) : {_ == n : Nat}
  eq

# A zero quotient means that the last digit has just been stored.
def finished(+cap: Nat,+j: Nat,+i: Nat,+x: Nat,+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
             span: Spans(j,i,zs)) -> Left(cap,j,i,x,0n,1n+i,ls,ptr,xs,c <> zs,mem,m,limit):
  (_,counts) = span
  (place,few) = counts
  space_ok =>
  %Equal.sym(List<&2,Nat>,S.decimal(1n+j,0n,c <> zs),c <> zs,D.nothing(1n+j,c <> zs)) :
    {signed(cap,i,0n,x,1n+i,ls,ptr,xs,c <> zs,mem,m,limit) == Loop.result(xs,45n <> _) : S.Value}
  complete(cap,i,j,c <> zs,0n,x,1n+i,ls,ptr,xs,mem,m,limit,shift(S.count(zs),i,72n,place),shift(S.count(zs),j,19n,few),
    %D.nothing(1n+j,c <> zs) : G.Le(1n+S.count(_),cap)
    space_ok)

def none(+cap: Nat,+i: Nat,+x: Nat,+q: Nat,+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
         span: Spans(0n,i,zs),bound: Z.Below(q,1n)) -> Left(cap,0n,i,x,q,1n+i,ls,ptr,xs,c <> zs,mem,m,limit):
  match q:
    case 0n: finished(cap,0n,i,x,c,ls,ptr,xs,zs,mem,m,limit,span)
    case 1n+w: G.absurd(Left(cap,0n,i,x,1n+w,1n+i,ls,ptr,xs,c <> zs,mem,m,limit),G.never(w,bound))

def Again(+cap: Nat,+h: Nat,+ptr: Nat,+xs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat) -> Type:
  @+e:Nat -> @+w:Nat -> @+ls:W.Locals -> @+zs:List<&2,Nat> -> Spans(h,e,zs) -> Z.Below(1n+w,K.power(1n+h,10n)) ->
    Goal(cap,1n+h,1n+e,1n+w,ls,ptr,xs,zs,mem,m,limit)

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
  (%at : {Nat.add(53n,h) == before(_) : Nat} {==},
    (shift(S.count(zs),1n+e,72n,place),shift(S.count(zs),1n+h,19n,few)))

def some(+cap: Nat,+h: Nat,+i: Nat,+x: Nat,+q: Nat,+c: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
         span: Spans(1n+h,i,zs),bound: Z.Below(q,K.power(1n+h,10n)),ih: Again(cap,h,ptr,xs,mem,m,limit)) ->
  Left(cap,1n+h,i,x,q,1n+i,ls,ptr,xs,c <> zs,mem,m,limit):
  match i q:
    case 0n 0n: finished(cap,1n+h,0n,x,c,ls,ptr,xs,zs,mem,m,limit,span)
    case 1n++e 0n: finished(cap,1n+h,1n+e,x,c,ls,ptr,xs,zs,mem,m,limit,span)
    case 0n 1n++w:
      (at,_) = span
      G.absurd(Left(cap,1n+h,0n,x,1n+w,1n,ls,ptr,xs,c <> zs,mem,m,limit),%at : Zero(_) Unit{})
    case 1n++e 1n++w:
      ih(e,w,carried(cap,ls,True{},ptr,xs,2n+e,x,1n+e,1n+w),c <> zs,next(h,e,c,zs,span),bound)

def shared(+j: Nat,+i: Nat,+zs: List<&2,Nat>,at: {Nat.add(53n,j) == i : Nat},few: {Nat.add(S.count(zs),1n+j) == 19n : Nat},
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

def final(+cap: Nat,+i: Nat,+y: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
          span: Z.Below(i,72n) & Spans(0n,i,zs),parts: Parts(0n,y)) -> Goal(cap,1n,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit):
  (fit,spans) = span
  (less,small) = parts
  +r = Nat.mod(1n+y,10n)
  +d = Nat.div(1n+y,10n)
  again(cap,0n,i,y,d,ls,ptr,xs,zs,mem,m,limit,{==},fit,small,none(cap,i,1n+y,d,Nat.add(48n,r),ls,ptr,xs,zs,mem,m,limit,spans,less))

def longer(+cap: Nat,+h: Nat,+i: Nat,+y: Nat,+ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,+zs: List<&2,Nat>,+mem: W.Locals,+m: Nat,+limit: Nat,
           span: Z.Below(i,72n) & Spans(1n+h,i,zs),parts: Parts(1n+h,y),ih: Again(cap,h,ptr,xs,mem,m,limit)) ->
  Goal(cap,2n+h,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit):
  (fit,spans) = span
  (less,small) = parts
  +r = Nat.mod(1n+y,10n)
  +d = Nat.div(1n+y,10n)
  again(cap,1n+h,i,y,d,ls,ptr,xs,zs,mem,m,limit,{==},fit,small,some(cap,h,i,1n+y,d,Nat.add(48n,r),ls,ptr,xs,zs,mem,m,limit,spans,less,ih))

def parted(+j: Nat,+y: Nat,bound: Z.Below(1n+y,K.power(1n+j,10n))) -> Parts(j,y):
  N.places(9n,K.power(j,10n),1n+y,Nat.div(1n+y,10n),Nat.mod(1n+y,10n),bound,V.magnitude(1n+y,9n))

# Every turn stores one digit, and the last one is followed by the sign.
law traversal:
  for +cap: Nat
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
  Goal(cap,1n+j,1n+i,1n+y,ls,ptr,xs,zs,mem,m,limit)

def traversal(cap,j,i,y,ls,ptr,xs,zs,mem,m,limit,span,bound):
  match j:
    case 0n: final(cap,i,y,ls,ptr,xs,zs,mem,m,limit,fitting(0n,i,zs,span),parted(0n,y,bound))
    case 1n++h:
      longer(cap,h,i,y,ls,ptr,xs,zs,mem,m,limit,fitting(1n+h,i,zs,span),parted(1n+h,y,bound),
        +e => +w => +more => +ys => s => b => traversal(cap,h,e,w,more,ptr,xs,ys,mem,m,limit,s,b))

# The locals and frame when the magnitude reaches the loop.
def ready(+cap: Nat,+b: Bool,ptr: Nat,xs: List<&2,Nat>,+x: Nat,+v: Nat) -> W.Locals:
  +o = output(cap,ptr,xs)
  frame : W.Locals = W.SetAt{3n,W.Frame{0n},W.SetAt{3n,W.Frame{72n},W.SetAt{2n,W.Frame{0n},W.SetAt{1n,W.Wide{x},W.SetAt{0n,o,W.BaseLocals{}}}}}}
  word : W.Locals = W.SetAt{5n,W.Flag{False{}},W.SetAt{4n,W.Frame{40n},W.SetAt{11n,W.Wide{x},W.SetAt{3n,o,frame}}}}
  W.SetAt{6n,W.Frame{72n},W.SetAt{4n,W.Frame{72n},W.SetAt{11n,W.Wide{v},W.SetAt{5n,W.Flag{b},word}}}}

def section(+cap: Nat,+n: Nat,ls: W.Locals,ptr: Nat,+xs: List<&2,Nat>,v: Nat,+m: Nat,+limit: Nat) -> S.Value:
  settle(cap,after(),rest(),W.rounds(n,ops(),W.Jump{0n,ls,state(cap,xs,W.BaseLocals{})},m),m,limit)

def begin(+cap: Nat,+n: Nat,+b: Bool,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+v: Nat,+m: Nat,+limit: Nat) ->
  {section(cap,1n+n,ready(cap,b,ptr,xs,x,v),ptr,xs,v,m,limit) ==
   run(cap,n,after(),rest(),ready(cap,b,ptr,xs,x,v),b,ptr,xs,72n,v,W.BaseLocals{},m,limit) : S.Value}:
  +ls = ready(cap,b,ptr,xs,x,v)
  +f = W.rounds(n,ops(),W.scheduled(n,ops(),seed(cap,ls,b,ptr,xs,72n,v),state(cap,xs,W.BaseLocals{}),m),m)
  followed(cap,after(),rest(),f,m,limit)

# A nonzero magnitude is written after a minus sign.
def negative(+cap: Nat,+n: Nat,+ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+v: Nat,+m: Nat,+limit: Nat,rounds: {21n == n : Nat},
             full: {Nat.is_eq(v,0n) == False{} : Bool},fit: Z.Below(v,K.power(19n,10n)),
             space_ok: G.Le(1n+S.count(D.text(v)),cap)) ->
  {section(cap,n,ready(cap,True{},ptr,xs,x,v),ptr,xs,v,m,limit) == Loop.result(xs,45n <> D.text(v)) : S.Value}:
  match v:
    case 0n: I.impossible({section(cap,n,ready(cap,True{},ptr,xs,x,0n),ptr,xs,0n,m,limit) == Loop.result(xs,45n <> D.text(0n)) : S.Value},full)
    case 1n+y:
      %rounds : {section(cap,_,ready(cap,True{},ptr,xs,x,1n+y),ptr,xs,1n+y,m,limit) == Loop.result(xs,45n <> D.text(1n+y)) : S.Value}
      +ls = ready(cap,True{},ptr,xs,x,1n+y)
      Equal.trans(S.Value,section(cap,21n,ls,ptr,xs,1n+y,m,limit),run(cap,20n,after(),rest(),ls,True{},ptr,xs,72n,1n+y,W.BaseLocals{},m,limit),
        Loop.result(xs,45n <> D.text(1n+y)),
        begin(cap,20n,True{},ptr,xs,x,1n+y,m,limit),
        traversal(cap,18n,71n,y,ls,ptr,xs,[],W.BaseLocals{},m,limit,({==},({==},{==})),fit)(space_ok))
