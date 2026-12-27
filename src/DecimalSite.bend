import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Wasm.bend as W

# The scratch array takes 20 bytes at the front of the frame and its
# zeroed temporary the next 20. Only the sizes around it differ.
type Site is Data:
  Site{spare: Nat, extra: Nat, budget: Nat}

def spare(p: Site) -> Nat:
  match p:
    case Site{n,_,_}: n

def extra(p: Site) -> Nat:
  match p:
    case Site{_,n,_}: n

def budget(p: Site) -> Nat:
  match p:
    case Site{_,_,n}: n

def top(p: Site) -> Nat:
  Nat.add(21n,extra(p))

# The proof below runs the body with these sizes, so a wrong guess
# cannot be proved.
def site(code: W.Code,room: Nat) -> Site:
  match code:
    case W.Step{W.ReadFrame{},W.Step{W.Tee{2n},W.Step{W.Small32{40n},_}}}: Site{room,19n,48n}
    case _: Site{room,51n,72n}

# The code that follows a loop, one level of blocks at a time.
type Rest is Data:
  Returns{}
  Later{code: W.Code, rest: Rest}

type Found is Data:
  Absent{}
  Turns{body: W.Code, rest: Rest}

def either(first: Found,second: Found) -> Found:
  match first:
    case Absent{}: second
    case found: found

# The loop that tests an i64 against zero, with everything after it.
def digit_loop(body: W.Code,rest: Rest) -> Found:
  match body:
    case W.Step{W.Get{i},W.Step{W.Const64{0n},W.Step{W.Le64{},tail}}}:
      Turns{W.Step{W.Get{i},W.Step{W.Const64{0n},W.Step{W.Le64{},tail}}},rest}
    case _: Absent{}

def find(code: W.Code,+rest: Rest) -> Found:
  match code:
    case W.Step{_,tail}: find(tail,rest)
    case W.IfVoid{_,tail}: find(tail,rest)
    case W.If32{_,_,tail}: find(tail,rest)
    case W.Call{_,_,_,tail}: find(tail,rest)
    case W.Block{body,+tail}: either(find(body,Later{tail,rest}),find(tail,rest))
    case W.Loop{body,W.End{}}: digit_loop(body,rest)
    case _: Absent{}

def body_of(f: Found) -> W.Code:
  match f:
    case Turns{body,_}: body
    case _: W.End{}

def rest_of(f: Found) -> Rest:
  match f:
    case Turns{_,rest}: rest
    case _: Returns{}

def turns(code: W.Code) -> W.Code:
  body_of(find(code,Returns{}))

def rest(code: W.Code) -> Rest:
  rest_of(find(code,Returns{}))

def output(p: Site,ptr: Nat,xs: List<&2,Nat>) -> W.Slot:
  W.Output{ptr,xs,spare(p),W.Unknown{}}

# The locals at the head of the loop, as the back edge arranges them.
def seed(p: Site,+ls: W.Locals,ptr: Nat,xs: List<&2,Nat>,at: Nat,x: Nat) -> W.Locals:
  low : W.Locals = W.SetAt{3n,W.Frame{0n},W.SetAt{2n,W.Frame{0n},W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,output(p,ptr,xs),ls}}}}
  mid : W.Locals = W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),low}}}}
  high : W.Locals = W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),W.SetAt{8n,W.get(ls,8n),mid}}}
  W.SetAt{12n,W.Wide{x},W.SetAt{11n,W.Long{at},high}}

def state(+p: Site,xs: List<&2,Nat>,mem: W.Locals) -> W.State:
  W.Writing{W.Saved{},xs,[],0n,0n,spare(p),W.Area{top(p),mem,W.Unknown{}}}

# The digits from their first position to the end of the array, in the
# order the loop stores them.
def digits(zs: List<&2,Nat>,+at: Nat,mem: W.Locals) -> W.Locals:
  match zs:
    case Nil{}: mem
    case b <> t: W.SetAt{at,W.Small{b},digits(t,1n+at,mem)}

def proceed(p: Site,code: W.Code,f: W.Flow,m: Nat,limit: Nat) -> W.Flow:
  W.limited_in(code,f,m,limit,budget(p))

def settle(+p: Site,r: Rest,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  match r:
    case Returns{}: W.observe(f)
    case Later{code,tail}: settle(p,tail,proceed(p,code,W.leave(f),m,limit),m,limit)

# Carry every path through the rest of the body before choosing one.
def follow(+p: Site,+r: Rest,f: W.Flow,+m: Nat,+limit: Nat) -> S.Value:
  match f:
    case W.Fork{t,x,y}: S.choose(S.bit(t),follow(p,r,x,m,limit),follow(p,r,y,m,limit))
    case other: settle(p,r,other,m,limit)

def run(+n: Nat,+ops: W.Code,+p: Site,+r: Rest,ls: W.Locals,ptr: Nat,+xs: List<&2,Nat>,at: Nat,x: Nat,mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  follow(p,r,W.rounds(n,ops,W.scheduled(n,ops,seed(p,ls,ptr,xs,at,x),state(p,xs,mem),m),m),m,limit)

# The stored byte keeps the low bits of a wrapping 64-bit sum.
def ascii(r: Nat) -> Nat:
  B.low(8n,B.low(32n,S.sum(64n,48n,r)))

def carried(p: Site,+ls: W.Locals,ptr: Nat,xs: List<&2,Nat>,at: Nat,x: Nat,+v: Nat,q: Nat,b: Nat) -> W.Locals:
  next : W.Locals = W.SetAt{4n,W.Frame{0n},W.SetAt{11n,W.Long{v},seed(p,ls,ptr,xs,at,x)}}
  W.SetAt{12n,W.Wide{q},W.SetAt{5n,W.Small{b},W.SetAt{4n,W.Frame{v},next}}}

# One continuing turn, with the bounds checks it performs.
def turned(n: Nat,ops: W.Code,+p: Site,+r: Rest,ls: W.Locals,+ptr: Nat,+xs: List<&2,Nat>,at: Nat,+x: Nat,+v: Nat,+c: Nat,mem: W.Locals,+m: Nat,+limit: Nat) -> S.Value:
  +fail = settle(p,r,W.Trap{},m,limit)
  +q = Nat.div(x,10n)
  S.choose(S.bit(Nat.is_ge(v,20n)),fail,S.choose(S.bit(Nat.is_le(v,top(p))),
    S.choose(S.bit(Nat.is_le(Nat.add(v,1n),top(p))),
      run(n,ops,p,r,carried(p,ls,ptr,xs,at,x,v,q,c),ptr,xs,v,q,W.SetAt{v,W.Small{c},mem},m,limit),fail),fail))

def zeros(at: Nat,mem: W.Locals) -> W.Locals:
  W.put_bytes(W.zeros(20n),at,mem)

# The zeroed temporary is copied over the array, then used as one.
def cleared() -> W.Locals:
  zeros(0n,zeros(20n,zeros(20n,W.BaseLocals{})))

def inputs(p: Site,ptr: Nat,xs: List<&2,Nat>,x: Nat) -> W.Locals:
  W.SetAt{1n,W.Wide{x},W.SetAt{0n,output(p,ptr,xs),W.BaseLocals{}}}

def ready(+p: Site,ptr: Nat,xs: List<&2,Nat>,+x: Nat) -> W.Locals:
  frame : W.Locals = W.SetAt{3n,W.Frame{0n},W.SetAt{3n,W.Frame{top(p)},W.SetAt{2n,W.Frame{0n},inputs(p,ptr,xs,x)}}}
  bases : W.Locals = W.SetAt{11n,W.Long{20n},W.SetAt{5n,W.Frame{20n},W.SetAt{4n,W.Frame{0n},frame}}}
  sizes : W.Locals = W.SetAt{8n,W.Flag{False{}},W.SetAt{7n,W.Flag{False{}},W.SetAt{6n,W.Offset{20n},bases}}}
  fill : W.Locals = W.SetAt{8n,W.Offset{20n},W.SetAt{10n,W.Flag{False{}},W.SetAt{9n,W.Frame{39n},sizes}}}
  W.SetAt{12n,W.Wide{x},W.SetAt{11n,W.Long{20n},fill}}

def section(n: Nat,ops: W.Code,+p: Site,r: Rest,ptr: Nat,+xs: List<&2,Nat>,+x: Nat,+m: Nat,+limit: Nat) -> S.Value:
  settle(p,r,proceed(p,W.End{},W.rounds(n,ops,W.Jump{0n,ready(p,ptr,xs,x),state(p,xs,cleared())},m),m,limit),m,limit)

def first(+n: Nat,+ops: W.Code,+p: Site,ptr: Nat,xs: List<&2,Nat>,+x: Nat,+m: Nat) -> W.Flow:
  +xs = xs
  +ptr = ptr
  W.rounds(n,ops,W.scheduled(n,ops,seed(p,ready(p,ptr,xs,x),ptr,xs,20n,x),state(p,xs,cleared()),m),m)

def ended(+p: Site,f: W.Flow,m: Nat,limit: Nat) -> {proceed(p,W.End{},f,m,limit) == f : W.Flow}:
  match f:
    case W.Fork{_,_,_}: {==}
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

# A test made while following one path equals the test of both results.
def ahead(+p: Site,+code: W.Code,+t: Bool,+l: W.Flow,+r: W.Flow,+m: Nat,+limit: Nat) ->
  {proceed(p,code,W.Fork{t,l,r},m,limit) == W.Fork{t,proceed(p,code,l,m,limit),proceed(p,code,r,m,limit)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,proceed(p,W.End{},l,m,limit),l,ended(p,l,m,limit)) :
        {W.Fork{t,l,r} == W.Fork{t,_,proceed(p,W.End{},r,m,limit)} : W.Flow}
      %Equal.sym(W.Flow,proceed(p,W.End{},r,m,limit),r,ended(p,r,m,limit)) : {W.Fork{t,l,r} == W.Fork{t,l,_} : W.Flow}
      {==}
    case W.Step{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}
    case W.Call{_,_,_,_}: {==}

def apart(+p: Site,+r: Rest,+t: Bool,+x: W.Flow,+y: W.Flow,+m: Nat,+limit: Nat) ->
  {settle(p,r,W.Fork{t,x,y},m,limit) == S.choose(S.bit(t),settle(p,r,x,m,limit),settle(p,r,y,m,limit)) : S.Value}:
  match r:
    case Returns{}: {==}
    case Later{+code,+tail}:
      +a = proceed(p,code,W.leave(x),m,limit)
      +b = proceed(p,code,W.leave(y),m,limit)
      %Equal.sym(W.Flow,proceed(p,code,W.Fork{t,W.leave(x),W.leave(y)},m,limit),W.Fork{t,a,b},ahead(p,code,t,W.leave(x),W.leave(y),m,limit)) :
        {settle(p,tail,_,m,limit) == S.choose(S.bit(t),settle(p,tail,a,m,limit),settle(p,tail,b,m,limit)) : S.Value}
      apart(p,tail,t,a,b,m,limit)

def followed(+p: Site,+r: Rest,+f: W.Flow,+m: Nat,+limit: Nat) ->
  {settle(p,r,f,m,limit) == follow(p,r,f,m,limit) : S.Value}:
  match f:
    case W.Fork{+t,+x,+y}:
      %followed(p,r,x,m,limit) :
        {settle(p,r,W.Fork{t,x,y},m,limit) == S.choose(S.bit(t),_,follow(p,r,y,m,limit)) : S.Value}
      %followed(p,r,y,m,limit) :
        {settle(p,r,W.Fork{t,x,y},m,limit) == S.choose(S.bit(t),settle(p,r,x,m,limit),_) : S.Value}
      apart(p,r,t,x,y,m,limit)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}
