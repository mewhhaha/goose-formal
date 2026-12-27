import Base
import ./Recursion.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Wasm.bend as W

# Follow one path through a long body. A Route counts the branches that
# decide themselves before the next one that depends on the inputs, and
# says which way that one goes. Path collects the equation for each such
# branch and ends in a claim about the final state. A proof of Path is a
# nest of pairs, one for each equation, around the proof of the claim.
#
# The machine never splits here, so a proof costs as much as its path. A
# run through all paths repeats the rest of the code after every branch.
type Route is Data:
  Ahead{}
  Turn{skip: Nat, taken: Bool, rest: Route}

# One result of an instruction. Name the side of a branch on the inputs.
def pick(r: Route, f: W.Flow, k: @+g: W.Flow -> Route -> Type) -> Type:
  match r f:
    case Turn{0n,True{},rest} W.Fork{b,x,y}: {b == True{} : Bool} & pick(rest,x,k)
    case Turn{0n,False{},rest} W.Fork{b,x,y}: {b == False{} : Bool} & pick(rest,y,k)
    case Turn{1n+n,taken,rest} W.Fork{True{},x,y}: pick(Turn{n,taken,rest},x,k)
    case Turn{1n+n,taken,rest} W.Fork{False{},x,y}: pick(Turn{n,taken,rest},y,k)
    case Ahead{} W.Fork{True{},x,y}: pick(Ahead{},x,k)
    case Ahead{} W.Fork{False{},x,y}: pick(Ahead{},y,k)
    case rest W.Run{ls,s,st}: k(W.Run{ls,s,st},rest)
    case rest W.Jump{d,ls,st}: k(W.Jump{d,ls,st},rest)
    case rest W.Exited{v,st}: k(W.Exited{v,st},rest)
    case rest W.Trap{}: k(W.Trap{},rest)

# The kernel evaluates an open term by name. Compute the entry of a call
# once, before each instruction of the callee looks at it again.
def base(ls: W.Locals, k: W.Locals -> Type) -> Type:
  match ls:
    case W.BaseLocals{}: k(W.BaseLocals{})
    case W.EmptyPages{}: k(W.EmptyPages{})
    case W.GlobalView{a,b,c,xs,rest}: k(W.GlobalView{a,b,c,xs,rest})
    case W.ImageAt{a,b,c,ptr,xs,rest}: k(W.ImageAt{a,b,c,ptr,xs,rest})
    case W.FlagAt{a,b,c,x,rest}: k(W.FlagAt{a,b,c,x,rest})
    case W.VariablesAt{places,record,rest}: k(W.VariablesAt{places,record,rest})
    case W.AnswersAt{slot,answers,rest}: k(W.AnswersAt{slot,answers,rest})
    case W.SetAt{i,v,rest}: k(W.SetAt{i,v,rest})

def called(c: W.Invocation, k: W.Invocation -> Type) -> Type:
  match c:
    case W.Ordinary{W.Run{ls,s,st}}: k(W.Ordinary{W.Run{ls,s,st}})
    case W.Ordinary{W.Jump{d,ls,st}}: k(W.Ordinary{W.Jump{d,ls,st}})
    case W.Ordinary{W.Exited{v,st}}: k(W.Ordinary{W.Exited{v,st}})
    case W.Ordinary{W.Fork{b,x,y}}: k(W.Ordinary{W.Fork{b,x,y}})
    case W.Ordinary{W.Trap{}}: k(W.Ordinary{W.Trap{}})
    case W.Segment{e,xs,ys,i,j,cap,top}: k(W.Segment{e,xs,ys,i,j,cap,top})

def run(code: W.Code, f: W.Flow, m: Nat, limit: Nat, inner: Nat, budget: Nat) -> W.Flow:
  W.drive(~W.literal_step,~W.literal_loop,code,f,m,limit,inner,budget)

# The flag that a conditional will test, and the operands below it. They
# are arguments of Path, so that it looks at the route before the flag.
type Held is Data:
  Bare{}
  Over{rest: W.Stack}

def under(s: W.Stack) -> Held:
  match s:
    case W.Push{W.Flag{b},rest}: Over{rest}
    case _: Bare{}

def held(f: W.Flow) -> Held:
  match f:
    case W.Run{ls,s,st}: under(s)
    case _: Bare{}

def top(s: W.Stack) -> Bool:
  match s:
    case W.Push{W.Flag{b},rest}: b
    case _: False{}

def bit(f: W.Flow) -> Bool:
  match f:
    case W.Run{ls,s,st}: top(s)
    case _: False{}

def Path(+code: W.Code, h: Held, r: Route, b: Bool, f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, k: @+g: W.Flow -> Route -> Type) -> Type:
  match code h r b f:
    case W.End{} _ r _ W.Run{ls,s,st}: k(W.Run{ls,s,st},r)
    case _ _ r _ W.Jump{d,ls,st}: k(W.Jump{d,ls,st},r)
    case _ _ r _ W.Exited{v,st}: k(W.Exited{v,st},r)
    case _ _ r _ W.Trap{}: k(W.Trap{},r)
    case W.Step{i,tail} _ r _ W.Run{ls,s,st}:
      pick(r,W.literal_step(i,s,ls,st,m,budget),+g => q => Path(tail,held(g),q,bit(g),g,m,limit,inner,budget,k))
    case W.Block{body,tail} _ r _ W.Run{ls,+s,st}:
      Path(body,Bare{},r,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => q => Path(tail,held(W.restore(s,W.leave(g))),q,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.Loop{+body,tail} _ r _ W.Run{+ls,W.EmptyStack{},+st}:
      pick(r,W.literal_loop(body,ls,st,run(body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),m,limit),
        +g => q => Path(tail,held(g),q,bit(g),g,m,limit,inner,budget,k))
    case W.Call{index,+arity,+body,tail} _ r _ W.Run{+ls,+s,+st}:
      base(W.shared(ls),b => called(W.invoke(body,arity,s,st,b),+c =>
        Path(body,held(W.call_entry(c,inner)),r,bit(W.call_entry(c,inner)),W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget),
          +g => q => pick(q,W.restore(W.pending(arity,s),W.return_to(c,g,ls)),+h => p => Path(tail,held(h),p,bit(h),h,m,limit,inner,budget,k)))))
    case W.IfVoid{yes,tail} Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(yes,Bare{},rest,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfVoid{yes,tail} Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(tail,held(W.restore(s,W.Run{ls,W.EmptyStack{},st})),rest,bit(W.restore(s,W.Run{ls,W.EmptyStack{},st})),W.restore(s,W.Run{ls,W.EmptyStack{},st}),m,limit,inner,budget,k)
    case W.IfVoid{yes,tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(yes,Bare{},Turn{n,taken,rest},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfVoid{yes,tail} Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(yes,Bare{},Ahead{},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfVoid{yes,tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(tail,held(W.restore(s,W.Run{ls,W.EmptyStack{},st})),Turn{n,taken,rest},bit(W.restore(s,W.Run{ls,W.EmptyStack{},st})),W.restore(s,W.Run{ls,W.EmptyStack{},st}),m,limit,inner,budget,k)
    case W.IfVoid{yes,tail} Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(tail,held(W.restore(s,W.Run{ls,W.EmptyStack{},st})),Ahead{},bit(W.restore(s,W.Run{ls,W.EmptyStack{},st})),W.restore(s,W.Run{ls,W.EmptyStack{},st}),m,limit,inner,budget,k)
    case W.IfElse{yes,no,tail} Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(yes,Bare{},rest,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(no,Bare{},rest,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(yes,Bare{},Turn{n,taken,rest},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(yes,Bare{},Ahead{},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(no,Bare{},Turn{n,taken,rest},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(no,Bare{},Ahead{},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(yes,under(s),rest,top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(no,under(s),rest,top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(yes,under(s),Turn{n,taken,rest},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(yes,under(s),Ahead{},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(no,under(s),Turn{n,taken,rest},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(no,under(s),Ahead{},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(yes,under(s),rest,top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(no,under(s),rest,top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(yes,under(s),Turn{n,taken,rest},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(yes,under(s),Ahead{},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(no,under(s),Turn{n,taken,rest},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(no,under(s),Ahead{},top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case _ _ _ _ _: Empty

def swap(+b: Bool, +o: Bool, -k: Bool -> Type, e: {b == o : Bool}, ok: k(o)) -> k(b):
  %Equal.sym(Bool,b,o,e) : k(_)
  ok

def picked(r: Route, +f: W.Flow, -k: @+g: W.Flow -> Route -> Type, -goal: Type,
           done: @t: Route -> k(F.path(f),t) -> goal, ok: pick(r,f,k)) -> goal:
  match r f:
    case Turn{0n,True{},rest} W.Fork{+b,+x,+y}:
      (e,more) = ok
      picked(rest,x,k,goal,t => out => done(t,swap(b,True{},c => k(Bool.pick(W.Flow,c,F.path(x),F.path(y)),t),e,out)),more)
    case Turn{0n,False{},rest} W.Fork{+b,+x,+y}:
      (e,more) = ok
      picked(rest,y,k,goal,t => out => done(t,swap(b,False{},c => k(Bool.pick(W.Flow,c,F.path(x),F.path(y)),t),e,out)),more)
    case Turn{1n+n,taken,rest} W.Fork{True{},+x,+y}: picked(Turn{n,taken,rest},x,k,goal,done,ok)
    case Turn{1n+n,taken,rest} W.Fork{False{},+x,+y}: picked(Turn{n,taken,rest},y,k,goal,done,ok)
    case Ahead{} W.Fork{True{},+x,+y}: picked(Ahead{},x,k,goal,done,ok)
    case Ahead{} W.Fork{False{},+x,+y}: picked(Ahead{},y,k,goal,done,ok)
    case r W.Run{ls,s,st}: done(r,ok)
    case r W.Jump{d,ls,st}: done(r,ok)
    case r W.Exited{v,st}: done(r,ok)
    case r W.Trap{}: done(r,ok)

def based(ls: W.Locals, -k: W.Locals -> Type, ok: base(ls,k)) -> k(ls):
  match ls:
    case W.BaseLocals{}: ok
    case W.EmptyPages{}: ok
    case W.GlobalView{a,b,c,xs,rest}: ok
    case W.ImageAt{a,b,c,ptr,xs,rest}: ok
    case W.FlagAt{a,b,c,x,rest}: ok
    case W.VariablesAt{places,record,rest}: ok
    case W.AnswersAt{slot,answers,rest}: ok
    case W.SetAt{i,v,rest}: ok

def entered(c: W.Invocation, -k: W.Invocation -> Type, ok: called(c,k)) -> k(c):
  match c:
    case W.Ordinary{W.Run{ls,s,st}}: ok
    case W.Ordinary{W.Jump{d,ls,st}}: ok
    case W.Ordinary{W.Exited{v,st}}: ok
    case W.Ordinary{W.Fork{b,x,y}}: ok
    case W.Ordinary{W.Trap{}}: ok
    case W.Segment{e,xs,ys,i,j,cap,top}: ok

def end(f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> {run(W.End{},f,m,limit,inner,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) ->
  {run(code,W.Fork{b,yes,no},m,limit,inner,budget) == W.Fork{b,run(code,yes,m,limit,inner,budget),run(code,no,m,limit,inner,budget)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,run(W.End{},yes,m,limit,inner,budget),yes,end(yes,m,limit,inner,budget)) :
        {W.Fork{b,yes,no} == W.Fork{b,_,run(W.End{},no,m,limit,inner,budget)} : W.Flow}
      %Equal.sym(W.Flow,run(W.End{},no,m,limit,inner,budget),no,end(no,m,limit,inner,budget)) : {W.Fork{b,yes,no} == W.Fork{b,yes,_} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through(+code: W.Code, +f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> {F.path(run(code,f,m,limit,inner,budget)) == F.path(run(code,F.path(f),m,limit,inner,budget)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      %Equal.sym(W.Flow,run(code,W.Fork{True{},yes,no},m,limit,inner,budget),W.Fork{True{},run(code,yes,m,limit,inner,budget),run(code,no,m,limit,inner,budget)},
        split(code,True{},yes,no,m,limit,inner,budget)) : {F.path(_) == F.path(run(code,F.path(yes),m,limit,inner,budget)) : W.Flow}
      through(code,yes,m,limit,inner,budget)
    case W.Fork{False{},+yes,+no}:
      %Equal.sym(W.Flow,run(code,W.Fork{False{},yes,no},m,limit,inner,budget),W.Fork{False{},run(code,yes,m,limit,inner,budget),run(code,no,m,limit,inner,budget)},
        split(code,False{},yes,no,m,limit,inner,budget)) : {F.path(_) == F.path(run(code,F.path(no),m,limit,inner,budget)) : W.Flow}
      through(code,no,m,limit,inner,budget)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

# Two flows with the same path leave the same path behind.
def next(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(run(code,g,m,limit,inner,budget)) == F.path(run(code,f,m,limit,inner,budget)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(run(code,g,m,limit,inner,budget)),F.path(run(code,F.path(g),m,limit,inner,budget)),through(code,g,m,limit,inner,budget)) :
    {_ == F.path(run(code,f,m,limit,inner,budget)) : W.Flow}
  %same : {F.path(run(code,_,m,limit,inner,budget)) == F.path(run(code,f,m,limit,inner,budget)) : W.Flow}
  Equal.sym(W.Flow,F.path(run(code,f,m,limit,inner,budget)),F.path(run(code,F.path(f),m,limit,inner,budget)),through(code,f,m,limit,inner,budget))

def carry(+code: W.Code, +f: W.Flow, +g: W.Flow, -t: Route, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, -k: @+g: W.Flow -> Route -> Type,
          same: {F.path(f) == F.path(g) : W.Flow}, ok: k(F.path(run(code,g,m,limit,inner,budget)),t)) -> k(F.path(run(code,f,m,limit,inner,budget)),t):
  %next(code,f,g,m,limit,inner,budget,same) : k(_,t)
  ok

def arms(+s: W.Stack, +f: W.Flow) -> {F.path(W.restore(s,W.leave(f))) == F.path(W.restore(s,W.leave(F.path(f)))) : W.Flow}:
  +a = F.path(W.restore(s,W.leave(f)))
  +g = F.path(f)
  %Equal.sym(W.Flow,F.path(W.restore(s,W.leave(g))),F.path(W.restore(s,F.path(W.leave(g)))),P.restored(s,W.leave(g))) :
    {a == _ : W.Flow}
  %F.leaving(f) : {a == F.path(W.restore(s,_)) : W.Flow}
  P.restored(s,W.leave(f))

def resumed(f: W.Flow, +ls: W.Locals) -> {F.path(W.resume(f,ls)) == F.path(W.resume(F.path(f),ls)) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: resumed(yes,ls)
    case W.Fork{False{},yes,no}: resumed(no,ls)
    case W.Run{a,s,st}: {==}
    case W.Jump{d,a,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

def returned(c: W.Invocation, +f: W.Flow, +ls: W.Locals) ->
  {F.path(W.return_to(c,f,ls)) == F.path(W.return_to(c,F.path(f),ls)) : W.Flow}:
  match c:
    case W.Ordinary{e}: resumed(f,ls)
    case W.Segment{+e,+xs,+ys,+i,+j,+cap,+top}:
      %F.observe(f) : {F.path(W.merge(W.observe(f),ls,xs,ys,i,j,cap,top)) == F.path(W.merge(_,ls,xs,ys,i,j,cap,top)) : W.Flow}
      {==}

# The caller's state after a call, from the path that the callee took.
def back(+c: W.Invocation, +s: W.Stack, +f: W.Flow, +ls: W.Locals) ->
  {F.path(W.restore(s,W.return_to(c,f,ls))) == F.path(F.path(W.restore(s,W.return_to(c,F.path(f),ls)))) : W.Flow}:
  +a = F.path(W.restore(s,W.return_to(c,f,ls)))
  +g = W.return_to(c,F.path(f),ls)
  %P.once(W.restore(s,g)) : {a == _ : W.Flow}
  %Equal.sym(W.Flow,F.path(W.restore(s,g)),F.path(W.restore(s,F.path(g))),P.restored(s,g)) : {a == _ : W.Flow}
  %returned(c,f,ls) : {a == F.path(W.restore(s,_)) : W.Flow}
  P.restored(s,W.return_to(c,f,ls))

def over(h: Held, +d: W.Stack) -> W.Stack:
  match h:
    case Over{rest}: rest
    case Bare{}: d

def below(+s: W.Stack, +t: W.Stack, e: {Over{s} == Over{t} : Held}) -> {s == t : W.Stack}:
  %e : {s == over(_,s) : W.Stack}
  {==}

def covers(h: Held) -> Type:
  match h:
    case Over{rest}: Unit
    case Bare{}: Empty

def bare(+s: W.Stack, e: {Over{s} == Bare{} : Held}) -> Empty:
  %e : covers(_)
  Unit{}

# Only a flag gives a conditional its operand.
def known(+u: W.Stack, +s: W.Stack, +b: Bool, -k: W.Stack -> Type, h1: {Over{s} == under(u) : Held}, h2: {b == top(u) : Bool},
          ok: k(W.Push{W.Flag{b},s})) -> k(u):
  match u:
    case W.EmptyStack{}: Empty.absurd(k(W.EmptyStack{}),bare(s,h1))
    case W.Push{W.Flag{+c},+rest}:
      %Equal.sym(W.Stack,rest,s,Equal.sym(W.Stack,s,rest,below(s,rest,h1))) : k(W.Push{W.Flag{c},_})
      %h2 : k(W.Push{W.Flag{_},s})
      ok
    case W.Push{W.Small{a},t}: Empty.absurd(k(W.Push{W.Small{a},t}),bare(s,h1))
    case W.Push{W.Listed{a},t}: Empty.absurd(k(W.Push{W.Listed{a},t}),bare(s,h1))
    case W.Push{W.Large{a},t}: Empty.absurd(k(W.Push{W.Large{a},t}),bare(s,h1))
    case W.Push{W.Signed8{a},t}: Empty.absurd(k(W.Push{W.Signed8{a},t}),bare(s,h1))
    case W.Push{W.Signed16{a},t}: Empty.absurd(k(W.Push{W.Signed16{a},t}),bare(s,h1))
    case W.Push{W.Half{a},t}: Empty.absurd(k(W.Push{W.Half{a},t}),bare(s,h1))
    case W.Push{W.Full32{a},t}: Empty.absurd(k(W.Push{W.Full32{a},t}),bare(s,h1))
    case W.Push{W.Float32{a},t}: Empty.absurd(k(W.Push{W.Float32{a},t}),bare(s,h1))
    case W.Push{W.Float64{a},t}: Empty.absurd(k(W.Push{W.Float64{a},t}),bare(s,h1))
    case W.Push{W.Extended{a},t}: Empty.absurd(k(W.Push{W.Extended{a},t}),bare(s,h1))
    case W.Push{W.Raised{a,b},t}: Empty.absurd(k(W.Push{W.Raised{a,b},t}),bare(s,h1))
    case W.Push{W.Limb{a,b,c},t}: Empty.absurd(k(W.Push{W.Limb{a,b,c},t}),bare(s,h1))
    case W.Push{W.LowMask{},t}: Empty.absurd(k(W.Push{W.LowMask{},t}),bare(s,h1))
    case W.Push{W.AllOnes32{},t}: Empty.absurd(k(W.Push{W.AllOnes32{},t}),bare(s,h1))
    case W.Push{W.Long{a},t}: Empty.absurd(k(W.Push{W.Long{a},t}),bare(s,h1))
    case W.Push{W.Limit{a,b},t}: Empty.absurd(k(W.Push{W.Limit{a,b},t}),bare(s,h1))
    case W.Push{W.Power{a},t}: Empty.absurd(k(W.Push{W.Power{a},t}),bare(s,h1))
    case W.Push{W.Pattern{a},t}: Empty.absurd(k(W.Push{W.Pattern{a},t}),bare(s,h1))
    case W.Push{W.Length{a},t}: Empty.absurd(k(W.Push{W.Length{a},t}),bare(s,h1))
    case W.Push{W.Index{a,b},t}: Empty.absurd(k(W.Push{W.Index{a,b},t}),bare(s,h1))
    case W.Push{W.Packed{a,b,c},t}: Empty.absurd(k(W.Push{W.Packed{a,b,c},t}),bare(s,h1))
    case W.Push{W.DirectSlice{a,b,c},t}: Empty.absurd(k(W.Push{W.DirectSlice{a,b,c},t}),bare(s,h1))
    case W.Push{W.EmptySlice{a,b,c},t}: Empty.absurd(k(W.Push{W.EmptySlice{a,b,c},t}),bare(s,h1))
    case W.Push{W.Region{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Region{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.Low{a,b,c},t}: Empty.absurd(k(W.Push{W.Low{a,b,c},t}),bare(s,h1))
    case W.Push{W.Shifted64{a,b},t}: Empty.absurd(k(W.Push{W.Shifted64{a,b},t}),bare(s,h1))
    case W.Push{W.Pointer{a,b},t}: Empty.absurd(k(W.Push{W.Pointer{a,b},t}),bare(s,h1))
    case W.Push{W.Offset{a},t}: Empty.absurd(k(W.Push{W.Offset{a},t}),bare(s,h1))
    case W.Push{W.Address{a,b,c},t}: Empty.absurd(k(W.Push{W.Address{a,b,c},t}),bare(s,h1))
    case W.Push{W.Ref{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Ref{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.Position{},t}: Empty.absurd(k(W.Push{W.Position{},t}),bare(s,h1))
    case W.Push{W.Output{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Output{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.OutputView{a},t}: Empty.absurd(k(W.Push{W.OutputView{a},t}),bare(s,h1))
    case W.Push{W.GrowthHeader{a},t}: Empty.absurd(k(W.Push{W.GrowthHeader{a},t}),bare(s,h1))
    case W.Push{W.Packing{a,b},t}: Empty.absurd(k(W.Push{W.Packing{a,b},t}),bare(s,h1))
    case W.Push{W.Literals{a,b,c,d,e},t}: Empty.absurd(k(W.Push{W.Literals{a,b,c,d,e},t}),bare(s,h1))
    case W.Push{W.OutputBase{},t}: Empty.absurd(k(W.Push{W.OutputBase{},t}),bare(s,h1))
    case W.Push{W.OutputIndex{a},t}: Empty.absurd(k(W.Push{W.OutputIndex{a},t}),bare(s,h1))
    case W.Push{W.OutputCell{a},t}: Empty.absurd(k(W.Push{W.OutputCell{a},t}),bare(s,h1))
    case W.Push{W.Ending{a},t}: Empty.absurd(k(W.Push{W.Ending{a},t}),bare(s,h1))
    case W.Push{W.DeferredCall{a,b,c,d,e},t}: Empty.absurd(k(W.Push{W.DeferredCall{a,b,c,d,e},t}),bare(s,h1))
    case W.Push{W.Image{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Image{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.Static{a,b,c},t}: Empty.absurd(k(W.Push{W.Static{a,b,c},t}),bare(s,h1))
    case W.Push{W.Parcel{a},t}: Empty.absurd(k(W.Push{W.Parcel{a},t}),bare(s,h1))
    case W.Push{W.SliceBase{a},t}: Empty.absurd(k(W.Push{W.SliceBase{a},t}),bare(s,h1))
    case W.Push{W.FrameView{a,b},t}: Empty.absurd(k(W.Push{W.FrameView{a,b},t}),bare(s,h1))
    case W.Push{W.Held{a},t}: Empty.absurd(k(W.Push{W.Held{a},t}),bare(s,h1))
    case W.Push{W.Used64{a,b},t}: Empty.absurd(k(W.Push{W.Used64{a,b},t}),bare(s,h1))
    case W.Push{W.Used{a,b},t}: Empty.absurd(k(W.Push{W.Used{a,b},t}),bare(s,h1))
    case W.Push{W.Pool{},t}: Empty.absurd(k(W.Push{W.Pool{},t}),bare(s,h1))
    case W.Push{W.Floor{},t}: Empty.absurd(k(W.Push{W.Floor{},t}),bare(s,h1))
    case W.Push{W.Frontier{a,b},t}: Empty.absurd(k(W.Push{W.Frontier{a,b},t}),bare(s,h1))
    case W.Push{W.Available{a,b},t}: Empty.absurd(k(W.Push{W.Available{a,b},t}),bare(s,h1))
    case W.Push{W.Available64{a,b},t}: Empty.absurd(k(W.Push{W.Available64{a,b},t}),bare(s,h1))
    case W.Push{W.Wide{a},t}: Empty.absurd(k(W.Push{W.Wide{a},t}),bare(s,h1))
    case W.Push{W.Octet{a},t}: Empty.absurd(k(W.Push{W.Octet{a},t}),bare(s,h1))
    case W.Push{W.Record{a,b,c},t}: Empty.absurd(k(W.Push{W.Record{a,b,c},t}),bare(s,h1))
    case W.Push{W.Cell{a,b,c},t}: Empty.absurd(k(W.Push{W.Cell{a,b,c},t}),bare(s,h1))
    case W.Push{W.Inline{a},t}: Empty.absurd(k(W.Push{W.Inline{a},t}),bare(s,h1))
    case W.Push{W.Header{a,b},t}: Empty.absurd(k(W.Push{W.Header{a,b},t}),bare(s,h1))
    case W.Push{W.Rows{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Rows{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.Reserved{a},t}: Empty.absurd(k(W.Push{W.Reserved{a},t}),bare(s,h1))
    case W.Push{W.Elastic{a},t}: Empty.absurd(k(W.Push{W.Elastic{a},t}),bare(s,h1))
    case W.Push{W.ReadOnly{a},t}: Empty.absurd(k(W.Push{W.ReadOnly{a},t}),bare(s,h1))
    case W.Push{W.Apart{},t}: Empty.absurd(k(W.Push{W.Apart{},t}),bare(s,h1))
    case W.Push{W.SliceAt{a,b},t}: Empty.absurd(k(W.Push{W.SliceAt{a,b},t}),bare(s,h1))
    case W.Push{W.Growable{a,b},t}: Empty.absurd(k(W.Push{W.Growable{a,b},t}),bare(s,h1))
    case W.Push{W.Enlarge{a},t}: Empty.absurd(k(W.Push{W.Enlarge{a},t}),bare(s,h1))
    case W.Push{W.Batch{a,b},t}: Empty.absurd(k(W.Push{W.Batch{a,b},t}),bare(s,h1))
    case W.Push{W.SavedLength{a,b},t}: Empty.absurd(k(W.Push{W.SavedLength{a,b},t}),bare(s,h1))
    case W.Push{W.Published{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Published{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.PublishedBase{a,b},t}: Empty.absurd(k(W.Push{W.PublishedBase{a,b},t}),bare(s,h1))
    case W.Push{W.SavedOffset{a,b},t}: Empty.absurd(k(W.Push{W.SavedOffset{a,b},t}),bare(s,h1))
    case W.Push{W.SavedScale{a,b},t}: Empty.absurd(k(W.Push{W.SavedScale{a,b},t}),bare(s,h1))
    case W.Push{W.NewCell{a,b,c},t}: Empty.absurd(k(W.Push{W.NewCell{a,b,c},t}),bare(s,h1))
    case W.Push{W.Building{a,b,c,d,e,f,g,h},t}: Empty.absurd(k(W.Push{W.Building{a,b,c,d,e,f,g,h},t}),bare(s,h1))
    case W.Push{W.RefWord{a,b,c},t}: Empty.absurd(k(W.Push{W.RefWord{a,b,c},t}),bare(s,h1))
    case W.Push{W.Existing{a,b,c},t}: Empty.absurd(k(W.Push{W.Existing{a,b,c},t}),bare(s,h1))
    case W.Push{W.Append{a},t}: Empty.absurd(k(W.Push{W.Append{a},t}),bare(s,h1))
    case W.Push{W.Changed{a,b,c},t}: Empty.absurd(k(W.Push{W.Changed{a,b,c},t}),bare(s,h1))
    case W.Push{W.Column{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Column{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.RowBase{a,b,c,d},t}: Empty.absurd(k(W.Push{W.RowBase{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.Scaled{a,b},t}: Empty.absurd(k(W.Push{W.Scaled{a,b},t}),bare(s,h1))
    case W.Push{W.RowData{a,b},t}: Empty.absurd(k(W.Push{W.RowData{a,b},t}),bare(s,h1))
    case W.Push{W.RowArgument{a,b},t}: Empty.absurd(k(W.Push{W.RowArgument{a,b},t}),bare(s,h1))
    case W.Push{W.Mutable{a,b,c},t}: Empty.absurd(k(W.Push{W.Mutable{a,b,c},t}),bare(s,h1))
    case W.Push{W.Entry{a,b,c,d},t}: Empty.absurd(k(W.Push{W.Entry{a,b,c,d},t}),bare(s,h1))
    case W.Push{W.Written{a,b,c},t}: Empty.absurd(k(W.Push{W.Written{a,b,c},t}),bare(s,h1))
    case W.Push{W.Dest{a,b},t}: Empty.absurd(k(W.Push{W.Dest{a,b},t}),bare(s,h1))
    case W.Push{W.ScratchWords{a},t}: Empty.absurd(k(W.Push{W.ScratchWords{a},t}),bare(s,h1))
    case W.Push{W.Frame{a},t}: Empty.absurd(k(W.Push{W.Frame{a},t}),bare(s,h1))
    case W.Push{W.Ceiling{},t}: Empty.absurd(k(W.Push{W.Ceiling{},t}),bare(s,h1))
    case W.Push{W.PageEnd{},t}: Empty.absurd(k(W.Push{W.PageEnd{},t}),bare(s,h1))
    case W.Push{W.PageStart{},t}: Empty.absurd(k(W.Push{W.PageStart{},t}),bare(s,h1))
    case W.Push{W.OpaqueBit{},t}: Empty.absurd(k(W.Push{W.OpaqueBit{},t}),bare(s,h1))
    case W.Push{W.PageCount{},t}: Empty.absurd(k(W.Push{W.PageCount{},t}),bare(s,h1))
    case W.Push{W.Capacity{},t}: Empty.absurd(k(W.Push{W.Capacity{},t}),bare(s,h1))
    case W.Push{W.Saved{},t}: Empty.absurd(k(W.Push{W.Saved{},t}),bare(s,h1))
    case W.Push{W.Mask{},t}: Empty.absurd(k(W.Push{W.Mask{},t}),bare(s,h1))
    case W.Push{W.Unknown{},t}: Empty.absurd(k(W.Push{W.Unknown{},t}),bare(s,h1))
    case W.Push{W.Owned{a,b},t}: Empty.absurd(k(W.Push{W.Owned{a,b},t}),bare(s,h1))

def along(+code: W.Code, h: Held, r: Route, b: Bool, +f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, -k: @+g: W.Flow -> Route -> Type, -goal: Type,
          done: @t: Route -> k(F.path(run(code,f,m,limit,inner,budget)),t) -> goal, +h1: {h == held(f) : Held}, +h2: {b == bit(f) : Bool},
          ok: Path(code,h,r,b,f,m,limit,inner,budget,k)) -> goal:
  match code h r b f:
    case W.IfVoid{+yes,+tail} Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,W.EmptyStack{},st}),rest,bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,True{},c => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.restore(s,W.leave(W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out)))),{==},{==},then),{==},{==},more)
    case W.IfVoid{+yes,+tail} Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop : W.Flow = W.Run{ls,W.EmptyStack{},st}
      along(tail,held(W.restore(s,W.leave(stop))),rest,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,False{},c => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.restore(s,W.leave(W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out)))),{==},{==},more)
    case W.IfVoid{+yes,+tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,W.EmptyStack{},st}),Turn{n,taken,rest},bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},then),{==},{==},ok)
    case W.IfVoid{+yes,+tail} Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,W.EmptyStack{},st}),Ahead{},bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},then),{==},{==},ok)
    case W.IfVoid{+yes,+tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop : W.Flow = W.Run{ls,W.EmptyStack{},st}
      along(tail,held(W.restore(s,W.leave(stop))),Turn{n,taken,rest},bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},ok)
    case W.IfVoid{+yes,+tail} Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop : W.Flow = W.Run{ls,W.EmptyStack{},st}
      along(tail,held(W.restore(s,W.leave(stop))),Ahead{},bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,W.EmptyStack{},st}),rest,bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,True{},c => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.restore(s,W.leave(W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.IfElse{+yes,+no,+tail} Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(no,held(W.Run{ls,W.EmptyStack{},st}),rest,bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,False{},c => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.restore(s,W.leave(W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.IfElse{+yes,+no,+tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,W.EmptyStack{},st}),Turn{n,taken,rest},bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,W.EmptyStack{},st}),Ahead{},bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{True{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(no,held(W.Run{ls,W.EmptyStack{},st}),Turn{n,taken,rest},bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(no,held(W.Run{ls,W.EmptyStack{},st}),Ahead{},bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(tail,held(W.restore(s,W.leave(g))),p,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(stop))),q,bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.restore(s,W.leave(W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,arms(s,W.Fork{False{},run(yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,s,st}),rest,bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,True{},c => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.leave(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If64{+yes,+no,+tail} Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(no,W.Run{ls,s,st},m,limit,inner,budget))
      along(no,held(W.Run{ls,s,st}),rest,bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,False{},c => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.leave(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If64{+yes,+no,+tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,s,st}),Turn{n,taken,rest},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,s,st}),Ahead{},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(no,W.Run{ls,s,st},m,limit,inner,budget))
      along(no,held(W.Run{ls,s,st}),Turn{n,taken,rest},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(no,W.Run{ls,s,st},m,limit,inner,budget))
      along(no,held(W.Run{ls,s,st}),Ahead{},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,s,st}),rest,bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,True{},c => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.leave(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If32{+yes,+no,+tail} Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(no,W.Run{ls,s,st},m,limit,inner,budget))
      along(no,held(W.Run{ls,s,st}),rest,bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,b,x => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,swap(b,False{},c => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(tail,W.leave(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If32{+yes,+no,+tail} Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,s,st}),Turn{n,taken,rest},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(yes,held(W.Run{ls,s,st}),Ahead{},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,True{},x => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(no,W.Run{ls,s,st},m,limit,inner,budget))
      along(no,held(W.Run{ls,s,st}),Turn{n,taken,rest},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(no,W.Run{ls,s,st},m,limit,inner,budget))
      along(no,held(W.Run{ls,s,st}),Ahead{},bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(tail,held(W.leave(g)),p,bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.leave(stop)),q,bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,known(u,s,False{},x => k(F.path(run(W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(tail,W.leave(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(yes,W.Run{ls,s,st},m,limit,inner,budget),run(no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.End{} _ r _ W.Run{+ls,+s,+st}: done(r,ok)
    case W.Step{_,_} _ r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.Step{_,_} _ r _ W.Exited{+v,+st}: done(r,ok)
    case W.Step{_,_} _ r _ W.Trap{}: done(r,ok)
    case W.Step{_,_} _ r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.Block{_,_} _ r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.Block{_,_} _ r _ W.Exited{+v,+st}: done(r,ok)
    case W.Block{_,_} _ r _ W.Trap{}: done(r,ok)
    case W.Block{_,_} _ r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.Loop{_,_} _ r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.Loop{_,_} _ r _ W.Exited{+v,+st}: done(r,ok)
    case W.Loop{_,_} _ r _ W.Trap{}: done(r,ok)
    case W.Loop{_,_} _ r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.Call{_,_,_,_} _ r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.Call{_,_,_,_} _ r _ W.Exited{+v,+st}: done(r,ok)
    case W.Call{_,_,_,_} _ r _ W.Trap{}: done(r,ok)
    case W.Call{_,_,_,_} _ r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.IfVoid{_,_} Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.IfVoid{_,_} Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,bare(s,h1))
    case W.IfVoid{_,_} Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.IfVoid{_,_} Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,bare(s,h1))
    case W.IfVoid{_,_} Bare{} r _ W.Trap{}: done(r,ok)
    case W.IfVoid{_,_} Over{+s} r _ W.Trap{}: Empty.absurd(goal,bare(s,h1))
    case W.IfVoid{_,_} Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.IfVoid{_,_} Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,bare(s,h1))
    case W.IfElse{_,_,_} Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.IfElse{_,_,_} Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,bare(s,h1))
    case W.IfElse{_,_,_} Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.IfElse{_,_,_} Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,bare(s,h1))
    case W.IfElse{_,_,_} Bare{} r _ W.Trap{}: done(r,ok)
    case W.IfElse{_,_,_} Over{+s} r _ W.Trap{}: Empty.absurd(goal,bare(s,h1))
    case W.IfElse{_,_,_} Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.IfElse{_,_,_} Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,bare(s,h1))
    case W.If64{_,_,_} Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.If64{_,_,_} Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,bare(s,h1))
    case W.If64{_,_,_} Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.If64{_,_,_} Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,bare(s,h1))
    case W.If64{_,_,_} Bare{} r _ W.Trap{}: done(r,ok)
    case W.If64{_,_,_} Over{+s} r _ W.Trap{}: Empty.absurd(goal,bare(s,h1))
    case W.If64{_,_,_} Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.If64{_,_,_} Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,bare(s,h1))
    case W.If32{_,_,_} Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.If32{_,_,_} Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,bare(s,h1))
    case W.If32{_,_,_} Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.If32{_,_,_} Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,bare(s,h1))
    case W.If32{_,_,_} Bare{} r _ W.Trap{}: done(r,ok)
    case W.If32{_,_,_} Over{+s} r _ W.Trap{}: Empty.absurd(goal,bare(s,h1))
    case W.If32{_,_,_} Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.If32{_,_,_} Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,bare(s,h1))
    case W.End{} _ r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.End{} _ r _ W.Exited{+v,+st}: done(r,ok)
    case W.End{} _ r _ W.Trap{}: done(r,ok)
    case W.End{} _ r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.IfVoid{_,_} Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.IfElse{_,_,_} Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.If64{_,_,_} Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.If32{_,_,_} Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.Loop{_,_} _ r _ W.Run{_,W.Push{_,_},_}: Empty.absurd(goal,ok)
    case W.Step{+i,+tail} _ r _ W.Run{+ls,+s,+st}:
      +f = W.literal_step(i,s,ls,st,m,budget)
      picked(r,f,+g => q => Path(tail,held(g),q,bit(g),g,m,limit,inner,budget,k),goal,q => then => along(tail,held(F.path(f)),q,bit(F.path(f)),F.path(f),m,limit,inner,budget,k,goal,
        t => out => done(t,carry(tail,f,F.path(f),t,m,limit,inner,budget,k,P.once(f),out)),{==},{==},then),ok)
    case W.Loop{+body,+tail} _ r _ W.Run{+ls,W.EmptyStack{},+st}:
      +f = W.literal_loop(body,ls,st,run(body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),m,limit)
      picked(r,f,+g => q => Path(tail,held(g),q,bit(g),g,m,limit,inner,budget,k),goal,q => then => along(tail,held(F.path(f)),q,bit(F.path(f)),F.path(f),m,limit,inner,budget,k,goal,
        t => out => done(t,carry(tail,f,F.path(f),t,m,limit,inner,budget,k,P.once(f),out)),{==},{==},then),ok)
    case W.Block{+body,+tail} _ r _ W.Run{+ls,+s,+st}:
      +f = run(body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)
      along(body,Bare{},r,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => q => Path(tail,held(W.restore(s,W.leave(g))),q,bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(tail,held(W.restore(s,W.leave(F.path(f)))),q,bit(W.restore(s,W.leave(F.path(f)))),W.restore(s,W.leave(F.path(f))),m,limit,inner,budget,k,goal,
          t => out => done(t,carry(tail,W.restore(s,W.leave(f)),W.restore(s,W.leave(F.path(f))),t,m,limit,inner,budget,k,arms(s,f),out)),{==},{==},then),{==},{==},ok)
    case W.Call{+index,+arity,+body,+tail} _ r _ W.Run{+ls,+s,+st}:
      +c = W.invoke(body,arity,s,st,W.shared(ls))
      +entry = W.call_entry(c,inner)
      +most = W.call_limit(c,limit,inner)
      +room = W.unallocated(c,budget)
      +f = run(body,entry,m,most,inner,room)
      +p = W.pending(arity,s)
      +g = W.restore(p,W.return_to(c,F.path(f),ls))
      along(body,held(entry),r,bit(entry),entry,m,most,inner,room,
        +g => q => pick(q,W.restore(p,W.return_to(c,g,ls)),+h => p => Path(tail,held(h),p,bit(h),h,m,limit,inner,budget,k)),goal,
        q => then => picked(q,g,+h => p => Path(tail,held(h),p,bit(h),h,m,limit,inner,budget,k),goal,
          z => more => along(tail,held(F.path(g)),z,bit(F.path(g)),F.path(g),m,limit,inner,budget,k,goal,
            t => out => done(t,carry(tail,W.restore(p,W.return_to(c,f,ls)),F.path(g),t,m,limit,inner,budget,k,back(c,p,f,ls),out)),{==},{==},more),then),{==},{==},
        entered(c,c => Path(body,held(W.call_entry(c,inner)),r,bit(W.call_entry(c,inner)),W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget),
          +g => q => pick(q,W.restore(p,W.return_to(c,g,ls)),+h => p => Path(tail,held(h),p,bit(h),h,m,limit,inner,budget,k))),
          based(W.shared(ls),b => called(W.invoke(body,arity,s,st,b),c =>
            Path(body,held(W.call_entry(c,inner)),r,bit(W.call_entry(c,inner)),W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget),
              +g => q => pick(q,W.restore(p,W.return_to(c,g,ls)),+h => p => Path(tail,held(h),p,bit(h),h,m,limit,inner,budget,k)))),ok)))

def Observes(v: S.Value) -> @+g: W.Flow -> Route -> Type:
  +g => r => {W.observe(g) == v : S.Value}

# What a proof of one case has to supply, with the frames that the code
# reserves given as a number. State it as a lemma of its own: together
# with the use of reached it takes far longer to check.
def Reaches(+code: W.Code, r: Route, ls: W.Locals, st: W.State, m: Nat, frames: Nat, v: S.Value) -> Type:
  Path(code,Bare{},r,False{},W.Run{ls,W.EmptyStack{},st},m,10n,10n,frames,Observes(v))

def reached(+code: W.Code, r: Route, +ls: W.Locals, +st: W.State, +m: Nat, +frames: Nat, +v: S.Value,
            space: {frames == W.reservation(code) : Nat}, ok: Reaches(code,r,ls,st,m,frames,v)) ->
  {W.observe(W.fixed_in(code,W.Run{ls,W.EmptyStack{},st},m,W.reservation(code))) == v : S.Value}:
  +f : W.Flow = W.Run{ls,W.EmptyStack{},st}
  %space : {W.observe(W.fixed_in(code,f,m,_)) == v : S.Value}
  +end = run(code,f,m,10n,10n,frames)
  %Equal.sym(S.Value,W.observe(end),W.observe(F.path(end)),F.observe(end)) : {_ == v : S.Value}
  along(code,Bare{},r,False{},f,m,10n,10n,frames,Observes(v),{W.observe(F.path(end)) == v : S.Value},t => out => out,{==},{==},ok)
