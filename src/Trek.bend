import Base
import ./Recursion.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Trail.bend as T
import ./Wasm.bend as W

# Follow one path through a body that keeps the rows of a table in index
# arrays. This is the method of Trail.bend for W.run_placed. A Cut names
# the flow behind a block, a loop or a call. The proof of that flow is one
# more equation, and the path goes on from there. It counts the blocks,
# loops and calls before that one. A loop with an unknown number of visits
# and a branch that both sides leave again need such a cut.
type Route is Data:
  Ahead{}
  Turn{skip: Nat, taken: Bool, rest: Route}
  Cut{skip: Nat, flow: W.Flow, rest: Route}

# A cut goes on from the flow that it names. Any other route walks through
# the block, loop or call.
def Across(r: Route, found: W.Flow, onward: @+g: W.Flow -> Route -> (@+h: W.Flow -> Route -> Type) -> Type, walk: Route -> (@+h: W.Flow -> Route -> Type) -> Type, k: @+h: W.Flow -> Route -> Type) -> Type:
  match r:
    case Cut{0n,+g,rest}: {F.path(found) == g : W.Flow} & onward(g,rest,k)
    case Cut{1n+n,g,rest}: walk(Cut{n,g,rest},k)
    case Turn{n,taken,rest}: walk(Turn{n,taken,rest},k)
    case Ahead{}: walk(Ahead{},k)

def across(r: Route, -found: W.Flow, -onward: @+g: W.Flow -> Route -> (@+h: W.Flow -> Route -> Type) -> Type, -walk: Route -> (@+h: W.Flow -> Route -> Type) -> Type, -k: @+h: W.Flow -> Route -> Type, -goal: Type, -held: Type, done: held,
           cut: @+g: W.Flow -> @rest: Route -> {F.path(found) == g : W.Flow} -> onward(g,rest,k) -> held -> goal,
           go: @t: Route -> walk(t,k) -> held -> goal, ok: Across(r,found,onward,walk,k)) -> goal:
  match r:
    case Cut{0n,+g,rest}:
      (e,more) = ok
      cut(g,rest,e,more,done)
    case Cut{1n+n,g,rest}: go(Cut{n,g,rest},ok,done)
    case Turn{n,taken,rest}: go(Turn{n,taken,rest},ok,done)
    case Ahead{}: go(Ahead{},ok,done)

def pick(r: Route, f: W.Flow, k: @+g: W.Flow -> Route -> Type) -> Type:
  match r f:
    case Turn{0n,True{},rest} W.Fork{b,x,y}: {b == True{} : Bool} & pick(rest,x,k)
    case Turn{0n,False{},rest} W.Fork{b,x,y}: {b == False{} : Bool} & pick(rest,y,k)
    case Turn{1n+n,taken,rest} W.Fork{True{},x,y}: pick(Turn{n,taken,rest},x,k)
    case Turn{1n+n,taken,rest} W.Fork{False{},x,y}: pick(Turn{n,taken,rest},y,k)
    case Ahead{} W.Fork{True{},x,y}: pick(Ahead{},x,k)
    case Cut{u0,v0,w0} W.Fork{True{},x,y}: pick(Cut{u0,v0,w0},x,k)
    case Ahead{} W.Fork{False{},x,y}: pick(Ahead{},y,k)
    case Cut{u0,v0,w0} W.Fork{False{},x,y}: pick(Cut{u0,v0,w0},y,k)
    case rest W.Run{ls,s,st}: k(W.Run{ls,s,st},rest)
    case rest W.Jump{d,ls,st}: k(W.Jump{d,ls,st},rest)
    case rest W.Exited{v,st}: k(W.Exited{v,st},rest)
    case rest W.Trap{}: k(W.Trap{},rest)

def run(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, code: W.Code, f: W.Flow, m: Nat, limit: Nat, inner: Nat, budget: Nat) -> W.Flow:
  W.dispatch(~W.note_advance,~handle,~W.note_call,code,f,m,limit,inner,budget)

# The flow behind a call.
def answered(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +body: W.Code, +arity: Nat, +ls: W.Locals, +s: W.Stack, +st: W.State, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> W.Flow:
  +c = W.invoke(body,arity,s,st,W.shared(ls))
  W.note_call(body,arity,s,st,ls,m,W.restore(W.pending(arity,s),
    W.return_to(c,run(~handle,body,W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget)),ls)))

def Path(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, h: T.Held, r: Route, b: Bool, f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, k: @+g: W.Flow -> Route -> Type) -> Type:
  match code h r b f:
    case W.End{} _ r _ W.Run{ls,s,st}: k(W.Run{ls,s,st},r)
    case _ _ r _ W.Jump{d,ls,st}: k(W.Jump{d,ls,st},r)
    case _ _ r _ W.Exited{v,st}: k(W.Exited{v,st},r)
    case _ _ r _ W.Trap{}: k(W.Trap{},r)
    case W.Step{i,tail} _ r _ W.Run{ls,s,st}:
      pick(r,W.note_advance(i,s,ls,st,m,budget),+g => q => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,k))
    case W.Block{+body,+tail} _ r _ W.Run{+ls,+s,+st}:
      Across(r,W.restore(s,W.leave(run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))),+g => q => k => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y)),
        r => k => Path(~handle,body,T.Bare{},r,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => q => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),q,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,+x => y => k(x,y))),k)
    case W.Loop{+body,+tail} _ r _ W.Run{+ls,W.EmptyStack{},+st}:
      Across(r,handle(body,ls,st,run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),m,limit),+g => q => k => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y)),
        r => k => pick(r,handle(body,ls,st,run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),m,limit), +g => q => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y))),k)
    case W.Call{index,+arity,+body,+tail} _ r _ W.Run{+ls,+s,+st}:
      Across(r,answered(~handle,body,arity,ls,s,st,m,limit,inner,budget),+g => q => k => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y)),
        r => k => T.base(W.shared(ls),b => T.called(W.invoke(body,arity,s,st,b),+c => Path(~handle,body,T.held(W.call_entry(c,inner)),r,T.bit(W.call_entry(c,inner)),W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget), +g => q => pick(q,W.note_call(body,arity,s,st,ls,m,W.restore(W.pending(arity,s),W.return_to(c,g,ls))),+h => p => Path(~handle,tail,T.held(h),p,T.bit(h),h,m,limit,inner,budget,+x => y => k(x,y)))))),k)
    case W.IfVoid{yes,tail} T.Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(~handle,yes,T.Bare{},rest,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfVoid{yes,tail} T.Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(~handle,tail,T.held(W.restore(s,W.Run{ls,W.EmptyStack{},st})),rest,T.bit(W.restore(s,W.Run{ls,W.EmptyStack{},st})),W.restore(s,W.Run{ls,W.EmptyStack{},st}),m,limit,inner,budget,k)
    case W.IfVoid{yes,tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.Bare{},Turn{n,taken,rest},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfVoid{yes,tail} T.Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.Bare{},Ahead{},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfVoid{yes,tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.Bare{},Cut{u0,v0,w0},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfVoid{yes,tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(~handle,tail,T.held(W.restore(s,W.Run{ls,W.EmptyStack{},st})),Turn{n,taken,rest},T.bit(W.restore(s,W.Run{ls,W.EmptyStack{},st})),W.restore(s,W.Run{ls,W.EmptyStack{},st}),m,limit,inner,budget,k)
    case W.IfVoid{yes,tail} T.Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(~handle,tail,T.held(W.restore(s,W.Run{ls,W.EmptyStack{},st})),Ahead{},T.bit(W.restore(s,W.Run{ls,W.EmptyStack{},st})),W.restore(s,W.Run{ls,W.EmptyStack{},st}),m,limit,inner,budget,k)
    case W.IfVoid{yes,tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,u,+st}:
      Path(~handle,tail,T.held(W.restore(s,W.Run{ls,W.EmptyStack{},st})),Cut{u0,v0,w0},T.bit(W.restore(s,W.Run{ls,W.EmptyStack{},st})),W.restore(s,W.Run{ls,W.EmptyStack{},st}),m,limit,inner,budget,k)
    case W.IfElse{yes,no,tail} T.Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(~handle,yes,T.Bare{},rest,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} T.Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(~handle,no,T.Bare{},rest,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.Bare{},Turn{n,taken,rest},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} T.Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.Bare{},Ahead{},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.Bare{},Cut{u0,v0,w0},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.Bare{},Turn{n,taken,rest},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} T.Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.Bare{},Ahead{},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.IfElse{yes,no,tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.Bare{},Cut{u0,v0,w0},False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(~handle,yes,T.under(s),rest,T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(~handle,no,T.under(s),rest,T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.under(s),Turn{n,taken,rest},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.under(s),Ahead{},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.under(s),Cut{u0,v0,w0},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.under(s),Turn{n,taken,rest},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.under(s),Ahead{},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If64{yes,no,tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.under(s),Cut{u0,v0,w0},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Turn{0n,True{},rest} b W.Run{+ls,u,+st}:
      {b == True{} : Bool} & Path(~handle,yes,T.under(s),rest,T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Turn{0n,False{},rest} b W.Run{+ls,u,+st}:
      {b == False{} : Bool} & Path(~handle,no,T.under(s),rest,T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.under(s),Turn{n,taken,rest},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Ahead{} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.under(s),Ahead{},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,u,+st}:
      Path(~handle,yes,T.under(s),Cut{u0,v0,w0},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.under(s),Turn{n,taken,rest},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Ahead{} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.under(s),Ahead{},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case W.If32{yes,no,tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,u,+st}:
      Path(~handle,no,T.under(s),Cut{u0,v0,w0},T.top(s),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k))
    case _ _ _ _ _: Empty

def picked(r: Route, +f: W.Flow, -k: @+g: W.Flow -> Route -> Type, -goal: Type,
           done: @t: Route -> k(F.path(f),t) -> goal, ok: pick(r,f,k)) -> goal:
  match r f:
    case Turn{0n,True{},rest} W.Fork{+b,+x,+y}:
      (e,more) = ok
      picked(rest,x,k,goal,t => out => done(t,T.swap(b,True{},c => k(Bool.pick(W.Flow,c,F.path(x),F.path(y)),t),e,out)),more)
    case Turn{0n,False{},rest} W.Fork{+b,+x,+y}:
      (e,more) = ok
      picked(rest,y,k,goal,t => out => done(t,T.swap(b,False{},c => k(Bool.pick(W.Flow,c,F.path(x),F.path(y)),t),e,out)),more)
    case Turn{1n+n,taken,rest} W.Fork{True{},+x,+y}: picked(Turn{n,taken,rest},x,k,goal,done,ok)
    case Turn{1n+n,taken,rest} W.Fork{False{},+x,+y}: picked(Turn{n,taken,rest},y,k,goal,done,ok)
    case Ahead{} W.Fork{True{},+x,+y}: picked(Ahead{},x,k,goal,done,ok)
    case Cut{u0,v0,w0} W.Fork{True{},+x,+y}: picked(Cut{u0,v0,w0},x,k,goal,done,ok)
    case Ahead{} W.Fork{False{},+x,+y}: picked(Ahead{},y,k,goal,done,ok)
    case Cut{u0,v0,w0} W.Fork{False{},+x,+y}: picked(Cut{u0,v0,w0},y,k,goal,done,ok)
    case r W.Run{ls,s,st}: done(r,ok)
    case r W.Jump{d,ls,st}: done(r,ok)
    case r W.Exited{v,st}: done(r,ok)
    case r W.Trap{}: done(r,ok)

def end(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> {run(~handle,W.End{},f,m,limit,inner,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) ->
  {run(~handle,code,W.Fork{b,yes,no},m,limit,inner,budget) == W.Fork{b,run(~handle,code,yes,m,limit,inner,budget),run(~handle,code,no,m,limit,inner,budget)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,run(~handle,W.End{},yes,m,limit,inner,budget),yes,end(~handle,yes,m,limit,inner,budget)) :
        {W.Fork{b,yes,no} == W.Fork{b,_,run(~handle,W.End{},no,m,limit,inner,budget)} : W.Flow}
      %Equal.sym(W.Flow,run(~handle,W.End{},no,m,limit,inner,budget),no,end(~handle,no,m,limit,inner,budget)) : {W.Fork{b,yes,no} == W.Fork{b,yes,_} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, +f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat) -> {F.path(run(~handle,code,f,m,limit,inner,budget)) == F.path(run(~handle,code,F.path(f),m,limit,inner,budget)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      %Equal.sym(W.Flow,run(~handle,code,W.Fork{True{},yes,no},m,limit,inner,budget),W.Fork{True{},run(~handle,code,yes,m,limit,inner,budget),run(~handle,code,no,m,limit,inner,budget)},
        split(~handle,code,True{},yes,no,m,limit,inner,budget)) : {F.path(_) == F.path(run(~handle,code,F.path(yes),m,limit,inner,budget)) : W.Flow}
      through(~handle,code,yes,m,limit,inner,budget)
    case W.Fork{False{},+yes,+no}:
      %Equal.sym(W.Flow,run(~handle,code,W.Fork{False{},yes,no},m,limit,inner,budget),W.Fork{False{},run(~handle,code,yes,m,limit,inner,budget),run(~handle,code,no,m,limit,inner,budget)},
        split(~handle,code,False{},yes,no,m,limit,inner,budget)) : {F.path(_) == F.path(run(~handle,code,F.path(no),m,limit,inner,budget)) : W.Flow}
      through(~handle,code,no,m,limit,inner,budget)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

# Two flows with the same path leave the same path behind.
def next(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, same: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(run(~handle,code,g,m,limit,inner,budget)) == F.path(run(~handle,code,f,m,limit,inner,budget)) : W.Flow}:
  %Equal.sym(W.Flow,F.path(run(~handle,code,g,m,limit,inner,budget)),F.path(run(~handle,code,F.path(g),m,limit,inner,budget)),through(~handle,code,g,m,limit,inner,budget)) :
    {_ == F.path(run(~handle,code,f,m,limit,inner,budget)) : W.Flow}
  %same : {F.path(run(~handle,code,_,m,limit,inner,budget)) == F.path(run(~handle,code,f,m,limit,inner,budget)) : W.Flow}
  Equal.sym(W.Flow,F.path(run(~handle,code,f,m,limit,inner,budget)),F.path(run(~handle,code,F.path(f),m,limit,inner,budget)),through(~handle,code,f,m,limit,inner,budget))

def carry(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, +f: W.Flow, +g: W.Flow, -t: Route, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, -k: @+g: W.Flow -> Route -> Type,
          same: {F.path(f) == F.path(g) : W.Flow}, ok: k(F.path(run(~handle,code,g,m,limit,inner,budget)),t)) -> k(F.path(run(~handle,code,f,m,limit,inner,budget)),t):
  %next(~handle,code,f,g,m,limit,inner,budget,same) : k(_,t)
  ok

# The answer of a query does not depend on the run of its body.
def asked(q: W.Question, +body: W.Code, +ls: W.Locals, +m: Nat, +f: W.Flow) ->
  {F.path(W.note_called(q,body,ls,m,f)) == F.path(W.note_called(q,body,ls,m,F.path(f))) : W.Flow}:
  match q:
    case W.Inquired{x,r,s,st,fields,edit}: {==}
    case W.Uninquired{}: P.once(f)

# The caller's state after a call, also when the call is a query.
def behind(+body: W.Code, +arity: Nat, +a: W.Stack, +st: W.State, +m: Nat, +c: W.Invocation, +s: W.Stack, +f: W.Flow, +ls: W.Locals) ->
  {F.path(W.note_call(body,arity,a,st,ls,m,W.restore(s,W.return_to(c,f,ls)))) ==
   F.path(F.path(W.note_call(body,arity,a,st,ls,m,W.restore(s,W.return_to(c,F.path(f),ls))))) : W.Flow}:
  +q = W.note_question(arity,a,st)
  +x = W.restore(s,W.return_to(c,f,ls))
  +y = W.restore(s,W.return_to(c,F.path(f),ls))
  +goal = F.path(W.note_called(q,body,ls,m,x))
  %P.once(W.note_called(q,body,ls,m,y)) : {goal == _ : W.Flow}
  %Equal.sym(W.Flow,F.path(W.note_called(q,body,ls,m,y)),F.path(W.note_called(q,body,ls,m,F.path(y))),asked(q,body,ls,m,y)) : {goal == _ : W.Flow}
  %Equal.sym(W.Flow,F.path(y),F.path(F.path(y)),P.once(y)) : {goal == F.path(W.note_called(q,body,ls,m,_)) : W.Flow}
  %T.back(c,s,f,ls) : {goal == F.path(W.note_called(q,body,ls,m,_)) : W.Flow}
  asked(q,body,ls,m,x)

def named(+f: W.Flow, +g: W.Flow, e: {F.path(f) == g : W.Flow}) -> {F.path(f) == F.path(g) : W.Flow}:
  %e : {F.path(f) == F.path(_) : W.Flow}
  P.once(f)

def along(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, h: T.Held, r: Route, b: Bool, +f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, -k: @+g: W.Flow -> Route -> Type, -goal: Type,
          done: @t: Route -> k(F.path(run(~handle,code,f,m,limit,inner,budget)),t) -> goal, +h1: {h == T.held(f) : T.Held}, +h2: {b == T.bit(f) : Bool},
          ok: Path(~handle,code,h,r,b,f,m,limit,inner,budget,k)) -> goal:
  match code h r b f:
    case W.IfVoid{+yes,+tail} T.Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),rest,T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,True{},c => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out)))),{==},{==},then),{==},{==},more)
    case W.IfVoid{+yes,+tail} T.Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop : W.Flow = W.Run{ls,W.EmptyStack{},st}
      along(~handle,tail,T.held(W.restore(s,W.leave(stop))),rest,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,False{},c => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out)))),{==},{==},more)
    case W.IfVoid{+yes,+tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),Turn{n,taken,rest},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},then),{==},{==},ok)
    case W.IfVoid{+yes,+tail} T.Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),Ahead{},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},then),{==},{==},ok)
    case W.IfVoid{+yes,+tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),Cut{u0,v0,w0},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},then),{==},{==},ok)
    case W.IfVoid{+yes,+tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop : W.Flow = W.Run{ls,W.EmptyStack{},st}
      along(~handle,tail,T.held(W.restore(s,W.leave(stop))),Turn{n,taken,rest},T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},ok)
    case W.IfVoid{+yes,+tail} T.Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop : W.Flow = W.Run{ls,W.EmptyStack{},st}
      along(~handle,tail,T.held(W.restore(s,W.leave(stop))),Ahead{},T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},ok)
    case W.IfVoid{+yes,+tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,+u,+st}:
      +stop : W.Flow = W.Run{ls,W.EmptyStack{},st}
      along(~handle,tail,T.held(W.restore(s,W.leave(stop))),Cut{u0,v0,w0},T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.IfVoid{yes,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),W.Run{ls,W.EmptyStack{},st}}),out))),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),rest,T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,True{},c => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,W.EmptyStack{},st}),rest,T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,False{},c => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),Turn{n,taken,rest},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),Ahead{},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,W.EmptyStack{},st}),Cut{u0,v0,w0},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{True{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,W.EmptyStack{},st}),Turn{n,taken,rest},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,W.EmptyStack{},st}),Ahead{},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.IfElse{+yes,+no,+tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,W.EmptyStack{},st}),Cut{u0,v0,w0},T.bit(W.Run{ls,W.EmptyStack{},st}),W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),p,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(stop))),q,T.bit(W.restore(s,W.leave(stop))),W.restore(s,W.leave(stop)),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.IfElse{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.restore(s,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)})),W.restore(s,W.leave(stop)),t,m,limit,inner,budget,k,T.arms(s,W.Fork{False{},run(~handle,yes,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),run(~handle,no,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} T.Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),rest,T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,True{},c => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If64{+yes,+no,+tail} T.Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),rest,T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,False{},c => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If64{+yes,+no,+tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),Turn{n,taken,rest},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} T.Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),Ahead{},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),Cut{u0,v0,w0},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),Turn{n,taken,rest},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} T.Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),Ahead{},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If64{+yes,+no,+tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),Cut{u0,v0,w0},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.If64{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} T.Over{+s} Turn{0n,True{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),rest,T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,True{},c => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If32{+yes,+no,+tail} T.Over{+s} Turn{0n,False{},rest} +b W.Run{+ls,+u,+st}:
      (e,more) = ok
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),rest,T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,b,x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,T.swap(b,False{},c => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,W.Push{W.Flag{c},s},st},m,limit,inner,budget)),t),e,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out)))),{==},{==},then),{==},{==},more)
    case W.If32{+yes,+no,+tail} T.Over{+s} Turn{1n+n,taken,rest} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),Turn{n,taken,rest},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} T.Over{+s} Ahead{} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),Ahead{},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} T.Over{+s} Cut{u0,v0,w0} True{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,yes,T.held(W.Run{ls,s,st}),Cut{u0,v0,w0},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,True{},x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{True{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} T.Over{+s} Turn{1n+n,taken,rest} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),Turn{n,taken,rest},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} T.Over{+s} Ahead{} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),Ahead{},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
    case W.If32{+yes,+no,+tail} T.Over{+s} Cut{u0,v0,w0} False{} W.Run{+ls,+u,+st}:
      +stop = F.path(run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget))
      along(~handle,no,T.held(W.Run{ls,s,st}),Cut{u0,v0,w0},T.bit(W.Run{ls,s,st}),W.Run{ls,s,st},m,limit,inner,budget,+g => p => Path(~handle,tail,T.held(W.leave(g)),p,T.bit(W.leave(g)),W.leave(g),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.leave(stop)),q,T.bit(W.leave(stop)),W.leave(stop),m,limit,inner,budget,k,goal,t => out => done(t,T.known(u,s,False{},x => k(F.path(run(~handle,W.If32{yes,no,tail},W.Run{ls,x,st},m,limit,inner,budget)),t),h1,h2,carry(~handle,tail,W.leave(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),W.leave(stop),t,m,limit,inner,budget,k,F.leaving(W.Fork{False{},run(~handle,yes,W.Run{ls,s,st},m,limit,inner,budget),run(~handle,no,W.Run{ls,s,st},m,limit,inner,budget)}),out))),{==},{==},then),{==},{==},ok)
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
    case W.IfVoid{_,_} T.Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.IfVoid{_,_} T.Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.IfVoid{_,_} T.Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.IfVoid{_,_} T.Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.IfVoid{_,_} T.Bare{} r _ W.Trap{}: done(r,ok)
    case W.IfVoid{_,_} T.Over{+s} r _ W.Trap{}: Empty.absurd(goal,T.bare(s,h1))
    case W.IfVoid{_,_} T.Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.IfVoid{_,_} T.Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,T.bare(s,h1))
    case W.IfElse{_,_,_} T.Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.IfElse{_,_,_} T.Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.IfElse{_,_,_} T.Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.IfElse{_,_,_} T.Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.IfElse{_,_,_} T.Bare{} r _ W.Trap{}: done(r,ok)
    case W.IfElse{_,_,_} T.Over{+s} r _ W.Trap{}: Empty.absurd(goal,T.bare(s,h1))
    case W.IfElse{_,_,_} T.Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.IfElse{_,_,_} T.Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,T.bare(s,h1))
    case W.If64{_,_,_} T.Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.If64{_,_,_} T.Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.If64{_,_,_} T.Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.If64{_,_,_} T.Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.If64{_,_,_} T.Bare{} r _ W.Trap{}: done(r,ok)
    case W.If64{_,_,_} T.Over{+s} r _ W.Trap{}: Empty.absurd(goal,T.bare(s,h1))
    case W.If64{_,_,_} T.Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.If64{_,_,_} T.Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,T.bare(s,h1))
    case W.If32{_,_,_} T.Bare{} r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.If32{_,_,_} T.Over{+s} r _ W.Jump{+d,+ls,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.If32{_,_,_} T.Bare{} r _ W.Exited{+v,+st}: done(r,ok)
    case W.If32{_,_,_} T.Over{+s} r _ W.Exited{+v,+st}: Empty.absurd(goal,T.bare(s,h1))
    case W.If32{_,_,_} T.Bare{} r _ W.Trap{}: done(r,ok)
    case W.If32{_,_,_} T.Over{+s} r _ W.Trap{}: Empty.absurd(goal,T.bare(s,h1))
    case W.If32{_,_,_} T.Bare{} r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.If32{_,_,_} T.Over{+s} r _ W.Fork{_,_,_}: Empty.absurd(goal,T.bare(s,h1))
    case W.End{} _ r _ W.Jump{+d,+ls,+st}: done(r,ok)
    case W.End{} _ r _ W.Exited{+v,+st}: done(r,ok)
    case W.End{} _ r _ W.Trap{}: done(r,ok)
    case W.End{} _ r _ W.Fork{_,_,_}: Empty.absurd(goal,ok)
    case W.IfVoid{_,_} T.Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.IfElse{_,_,_} T.Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.If64{_,_,_} T.Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.If32{_,_,_} T.Bare{} r _ W.Run{_,_,_}: Empty.absurd(goal,ok)
    case W.Loop{_,_} _ r _ W.Run{_,W.Push{_,_},_}: Empty.absurd(goal,ok)
    case W.Step{+i,+tail} _ r _ W.Run{+ls,+s,+st}:
      +f = W.note_advance(i,s,ls,st,m,budget)
      picked(r,f,+g => q => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,k),goal,q => then => along(~handle,tail,T.held(F.path(f)),q,T.bit(F.path(f)),F.path(f),m,limit,inner,budget,k,goal,
        t => out => done(t,carry(~handle,tail,f,F.path(f),t,m,limit,inner,budget,k,P.once(f),out)),{==},{==},then),ok)
    case W.Loop{+body,+tail} _ r _ W.Run{+ls,W.EmptyStack{},+st}:
      +f = handle(body,ls,st,run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),m,limit)
      +found = handle(body,ls,st,run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),m,limit)
      across(r,found,+g => q => k => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y)),
        r => k => pick(r,handle(body,ls,st,run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget),m,limit), +g => q => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y))),k,goal,
        (@t: Route -> k(F.path(run(~handle,W.Loop{body,tail},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)),t) -> goal),done,
        +g => rest => e => more => done => along(~handle,tail,T.held(g),rest,T.bit(g),g,m,limit,inner,budget,k,goal,t => out => done(t,carry(~handle,tail,found,g,t,m,limit,inner,budget,k,named(found,g,e),out)),{==},{==},more),
        r => ok => done => picked(r,f,+g => q => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,k),goal,q => then => along(~handle,tail,T.held(F.path(f)),q,T.bit(F.path(f)),F.path(f),m,limit,inner,budget,k,goal,
        t => out => done(t,carry(~handle,tail,f,F.path(f),t,m,limit,inner,budget,k,P.once(f),out)),{==},{==},then),ok),ok)
    case W.Block{+body,+tail} _ r _ W.Run{+ls,+s,+st}:
      +f = run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)
      +found = W.restore(s,W.leave(run(~handle,body,W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget)))
      across(r,found,+g => q => k => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y)),
        r => k => Path(~handle,body,T.Bare{},r,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => q => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),q,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,+x => y => k(x,y))),k,goal,
        (@t: Route -> k(F.path(run(~handle,W.Block{body,tail},W.Run{ls,s,st},m,limit,inner,budget)),t) -> goal),done,
        +g => rest => e => more => done => along(~handle,tail,T.held(g),rest,T.bit(g),g,m,limit,inner,budget,k,goal,t => out => done(t,carry(~handle,tail,found,g,t,m,limit,inner,budget,k,named(found,g,e),out)),{==},{==},more),
        r => ok => done => along(~handle,body,T.Bare{},r,False{},W.Run{ls,W.EmptyStack{},st},m,limit,inner,budget,+g => q => Path(~handle,tail,T.held(W.restore(s,W.leave(g))),q,T.bit(W.restore(s,W.leave(g))),W.restore(s,W.leave(g)),m,limit,inner,budget,k),goal,
        q => then => along(~handle,tail,T.held(W.restore(s,W.leave(F.path(f)))),q,T.bit(W.restore(s,W.leave(F.path(f)))),W.restore(s,W.leave(F.path(f))),m,limit,inner,budget,k,goal,
          t => out => done(t,carry(~handle,tail,W.restore(s,W.leave(f)),W.restore(s,W.leave(F.path(f))),t,m,limit,inner,budget,k,T.arms(s,f),out)),{==},{==},then),{==},{==},ok),ok)
    case W.Call{+index,+arity,+body,+tail} _ r _ W.Run{+ls,+s,+st}:
      +c = W.invoke(body,arity,s,st,W.shared(ls))
      +entry = W.call_entry(c,inner)
      +most = W.call_limit(c,limit,inner)
      +room = W.unallocated(c,budget)
      +f = run(~handle,body,entry,m,most,inner,room)
      +p = W.pending(arity,s)
      +g = W.note_call(body,arity,s,st,ls,m,W.restore(p,W.return_to(c,F.path(f),ls)))
      +found = answered(~handle,body,arity,ls,s,st,m,limit,inner,budget)
      across(r,found,+g => q => k => Path(~handle,tail,T.held(g),q,T.bit(g),g,m,limit,inner,budget,+x => y => k(x,y)),
        r => k => T.base(W.shared(ls),b => T.called(W.invoke(body,arity,s,st,b),+c => Path(~handle,body,T.held(W.call_entry(c,inner)),r,T.bit(W.call_entry(c,inner)),W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget), +g => q => pick(q,W.note_call(body,arity,s,st,ls,m,W.restore(W.pending(arity,s),W.return_to(c,g,ls))),+h => p => Path(~handle,tail,T.held(h),p,T.bit(h),h,m,limit,inner,budget,+x => y => k(x,y)))))),k,goal,
        (@t: Route -> k(F.path(run(~handle,W.Call{index,arity,body,tail},W.Run{ls,s,st},m,limit,inner,budget)),t) -> goal),done,
        +g => rest => e => more => done => along(~handle,tail,T.held(g),rest,T.bit(g),g,m,limit,inner,budget,k,goal,t => out => done(t,carry(~handle,tail,found,g,t,m,limit,inner,budget,k,named(found,g,e),out)),{==},{==},more),
        r => ok => done => along(~handle,body,T.held(entry),r,T.bit(entry),entry,m,most,inner,room,
        +g => q => pick(q,W.note_call(body,arity,s,st,ls,m,W.restore(p,W.return_to(c,g,ls))),+h => p => Path(~handle,tail,T.held(h),p,T.bit(h),h,m,limit,inner,budget,k)),goal,
        q => then => picked(q,g,+h => p => Path(~handle,tail,T.held(h),p,T.bit(h),h,m,limit,inner,budget,k),goal,
          z => more => along(~handle,tail,T.held(F.path(g)),z,T.bit(F.path(g)),F.path(g),m,limit,inner,budget,k,goal,
            t => out => done(t,carry(~handle,tail,W.note_call(body,arity,s,st,ls,m,W.restore(p,W.return_to(c,f,ls))),F.path(g),t,m,limit,inner,budget,k,behind(body,arity,s,st,m,c,p,f,ls),out)),{==},{==},more),then),{==},{==},
        T.entered(c,c => Path(~handle,body,T.held(W.call_entry(c,inner)),r,T.bit(W.call_entry(c,inner)),W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget),
          +g => q => pick(q,W.note_call(body,arity,s,st,ls,m,W.restore(p,W.return_to(c,g,ls))),+h => p => Path(~handle,tail,T.held(h),p,T.bit(h),h,m,limit,inner,budget,k))),
          T.based(W.shared(ls),b => T.called(W.invoke(body,arity,s,st,b),c =>
            Path(~handle,body,T.held(W.call_entry(c,inner)),r,T.bit(W.call_entry(c,inner)),W.call_entry(c,inner),m,W.call_limit(c,limit,inner),inner,W.unallocated(c,budget),
              +g => q => pick(q,W.note_call(body,arity,s,st,ls,m,W.restore(p,W.return_to(c,g,ls))),+h => p => Path(~handle,tail,T.held(h),p,T.bit(h),h,m,limit,inner,budget,k)))),ok))),ok)

# A stretch of the body ends in one flow.
def Lands(goal: W.Flow) -> @+g: W.Flow -> Route -> Type:
  +g => r => {g == goal : W.Flow}

def Leads(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, r: Route, f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, goal: W.Flow) -> Type:
  +f = f
  Path(~handle,code,T.held(f),r,T.bit(f),f,m,limit,inner,budget,Lands(goal))

def led(~handle: W.Code -> W.Locals -> W.State -> W.Flow -> Nat -> Nat -> W.Flow, +code: W.Code, r: Route, +f: W.Flow, +m: Nat, +limit: Nat, +inner: Nat, +budget: Nat, +goal: W.Flow,
        ok: Leads(~handle,code,r,f,m,limit,inner,budget,goal)) -> {F.path(run(~handle,code,f,m,limit,inner,budget)) == goal : W.Flow}:
  along(~handle,code,T.held(f),r,T.bit(f),f,m,limit,inner,budget,Lands(goal),{F.path(run(~handle,code,f,m,limit,inner,budget)) == goal : W.Flow},
    t => out => out,{==},{==},ok)

# The answer of the whole body.
def Answers(v: S.Value) -> @+g: W.Flow -> Route -> Type:
  +g => r => {W.rebuilt_answer(g) == v : S.Value}

def observe(f: W.Flow) -> {W.rebuilt_answer(f) == W.rebuilt_answer(F.path(f)) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: observe(yes)
    case W.Fork{False{},yes,no}: observe(no)
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}
    case W.Trap{}: {==}

def Reaches(+code: W.Code, r: Route, f: W.Flow, +m: Nat, +room: Nat, v: S.Value) -> Type:
  +f = f
  Path(~W.note_loop,code,T.held(f),r,T.bit(f),f,m,room,room,room,Answers(v))

def reached(+code: W.Code, r: Route, +f: W.Flow, +m: Nat, +room: Nat, +v: S.Value, ok: Reaches(code,r,f,m,room,v)) ->
  {W.rebuilt_answer(run(~W.note_loop,code,f,m,room,room,room)) == v : S.Value}:
  +end = run(~W.note_loop,code,f,m,room,room,room)
  %Equal.sym(S.Value,W.rebuilt_answer(end),W.rebuilt_answer(F.path(end)),observe(end)) : {_ == v : S.Value}
  along(~W.note_loop,code,T.held(f),r,T.bit(f),f,m,room,room,room,Answers(v),{W.rebuilt_answer(F.path(end)) == v : S.Value},t => out => out,{==},{==},ok)
