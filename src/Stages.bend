import Base
import ./CodeJoin.bend as J
import ./Semantics.bend as S
import ./Wasm.bend as W

# Check a long body one statement at a time. A stage runs a piece of the
# code to a tree of outcomes. The rest of the code and of every
# enclosing block then runs from each leaf.
def rest(ts: List<&2,W.Code>, f: W.Flow, +m: Nat) -> S.Value:
  match ts:
    case Nil{}: W.observe(f)
    case t <> us: rest(us,W.steadily(t,W.restore(W.EmptyStack{},W.leave(f)),m),m)

def forked(+ts: List<&2,W.Code>, +b: Bool, +x: W.Flow, +y: W.Flow, +m: Nat) ->
  {rest(ts,W.Fork{b,x,y},m) == S.choose(S.bit(b),rest(ts,x,m),rest(ts,y,m)) : S.Value}:
  match ts:
    case Nil{}: {==}
    case +t <> +us:
      +u = W.restore(W.EmptyStack{},W.leave(x))
      +v = W.restore(W.EmptyStack{},W.leave(y))
      %Equal.sym(W.Flow,W.steadily(t,W.Fork{b,u,v},m),W.Fork{b,W.steadily(t,u,m),W.steadily(t,v,m)},J.split_go(~W.steady_step,t,b,u,v,m,10n)) :
        {rest(us,_,m) == S.choose(S.bit(b),rest(us,W.steadily(t,u,m),m),rest(us,W.steadily(t,v,m),m)) : S.Value}
      forked(us,b,W.steadily(t,u,m),W.steadily(t,v,m),m)

def failed(+ts: List<&2,W.Code>, +m: Nat) -> {rest(ts,W.Trap{},m) == S.Fault{} : S.Value}:
  match ts:
    case Nil{}: {==}
    case +t <> +us:
      %J.stop_by(~W.steady_step,t,m,10n) : {rest(us,_,m) == S.Fault{} : S.Value}
      failed(us,m)

# The value of every leaf: k for a leaf that goes on with the next
# instruction, j for one that leaves open blocks. C holds the inputs
# that stay fixed.
def tree(~C: Data, ~k: C -> W.State -> S.Value, ~j: C -> Nat -> W.State -> S.Value, +c: C, f: W.Flow) -> S.Value:
  match f:
    case W.Fork{b,x,y}: S.choose(S.bit(b),tree(~C,~k,~j,c,x),tree(~C,~k,~j,c,y))
    case W.Run{ls,W.EmptyStack{},st}: k(c,st)
    case W.Jump{d,ls,st}: j(c,d,st)
    case _: S.Fault{}

# What a leaf has to show about its locals and state.
def Leaves(~C: Data, ~K: C -> W.Locals -> W.State -> Type, ~J: C -> Nat -> W.Locals -> W.State -> Type, +c: C, f: W.Flow) -> Type:
  match f:
    case W.Fork{b,x,y}: Leaves(~C,~K,~J,c,x) & Leaves(~C,~K,~J,c,y)
    case W.Run{ls,W.EmptyStack{},st}: K(c,ls,st)
    case W.Jump{d,ls,st}: J(c,d,ls,st)
    case W.Trap{}: Unit
    case _: Empty

def follow(~C: Data, ~size: C -> Nat, ~ts: List<&2,W.Code>, ~t: W.Code,
           ~k: C -> W.State -> S.Value, ~j: C -> Nat -> W.State -> S.Value,
           ~K: C -> W.Locals -> W.State -> Type, ~J: C -> Nat -> W.Locals -> W.State -> Type,
           ~next: @+c:C -> @+ls:W.Locals -> @+st:W.State -> @ok:K(c,ls,st) ->
             {rest(ts,W.steadily(t,W.Run{ls,W.EmptyStack{},st},size(c)),size(c)) == k(c,st) : S.Value},
           ~exit: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> @ok:J(c,d,ls,st) ->
             {rest(ts,W.Jump{d,ls,st},size(c)) == j(c,d,st) : S.Value},
           +c: C, +f: W.Flow, leaves: Leaves(~C,~K,~J,c,f)) ->
  {rest(ts,W.steadily(t,f,size(c)),size(c)) == tree(~C,~k,~j,c,f) : S.Value}:
  match f:
    case W.Fork{+b,+x,+y}:
      (left,right) = leaves
      +m = size(c)
      +whole = rest(ts,W.steadily(t,W.Fork{b,x,y},m),m)
      %follow(~C,~size,~ts,~t,~k,~j,~K,~J,~next,~exit,c,x,left) : {whole == S.choose(S.bit(b),_,tree(~C,~k,~j,c,y)) : S.Value}
      %follow(~C,~size,~ts,~t,~k,~j,~K,~J,~next,~exit,c,y,right) : {whole == S.choose(S.bit(b),rest(ts,W.steadily(t,x,m),m),_) : S.Value}
      %Equal.sym(W.Flow,W.steadily(t,W.Fork{b,x,y},m),W.Fork{b,W.steadily(t,x,m),W.steadily(t,y,m)},J.split_go(~W.steady_step,t,b,x,y,m,10n)) :
        {rest(ts,_,m) == S.choose(S.bit(b),rest(ts,W.steadily(t,x,m),m),rest(ts,W.steadily(t,y,m),m)) : S.Value}
      forked(ts,b,W.steadily(t,x,m),W.steadily(t,y,m),m)
    case W.Run{+ls,W.EmptyStack{},+st}: next(c,ls,st,leaves)
    case W.Run{ls,W.Push{v,s},st}:
      +m = size(c)
      Empty.absurd({rest(ts,W.steadily(t,W.Run{ls,W.Push{v,s},st},m),m) == S.Fault{} : S.Value},leaves)
    case W.Jump{+d,+ls,+st}:
      +m = size(c)
      %J.jump_by(~W.steady_step,t,m,d,ls,st,10n) : {rest(ts,_,m) == j(c,d,st) : S.Value}
      exit(c,d,ls,st,leaves)
    case W.Exited{v,st}:
      +m = size(c)
      Empty.absurd({rest(ts,W.steadily(t,W.Exited{v,st},m),m) == S.Fault{} : S.Value},leaves)
    case W.Trap{}:
      +m = size(c)
      %J.stop_by(~W.steady_step,t,m,10n) : {rest(ts,_,m) == S.Fault{} : S.Value}
      failed(ts,m)

# A piece of code runs to its own outcomes first.
def cut(+p: J.Prefix, +t: W.Code, +ls: W.Locals, +s: W.Stack, +st: W.State, +m: Nat) ->
  {W.steadily(J.emit(p,t),W.Run{ls,s,st},m) == W.steadily(t,W.steadily(J.emit(p,W.End{}),W.Run{ls,s,st},m),m) : W.Flow}:
  J.compose_by(~W.steady_step,p,t,W.Run{ls,s,st},m,10n)

# A stage starts by reading a local on an empty stack. The runner then
# repeats the first 18 locals, so only their current values matter.
def piece(+i: Nat, +q: J.Prefix, +ls: W.Locals, +st: W.State, +m: Nat) -> W.Flow:
  W.steadily(J.emit(q,W.End{}),W.step_with(W.Get{i},W.EmptyStack{},ls,st,m,W.scratch()),m)

def started(+i: Nat, +q: J.Prefix, +t: W.Code, +ls: W.Locals, +view: W.Locals, +st: W.State, +m: Nat,
            same: {W.prefix(18n,ls) == view : W.Locals}) ->
  {W.steadily(W.Step{W.Get{i},J.emit(q,t)},W.Run{ls,W.EmptyStack{},st},m) == W.steadily(t,piece(i,q,view,st,m),m) : W.Flow}:
  %same : {W.steadily(W.Step{W.Get{i},J.emit(q,t)},W.Run{ls,W.EmptyStack{},st},m) == W.steadily(t,piece(i,q,_,st,m),m) : W.Flow}
  J.compose_by(~W.steady_step,q,t,W.step_with(W.Get{i},W.EmptyStack{},W.prefix(18n,ls),st,m,W.scratch()),m,10n)

def stage(~C: Data, ~size: C -> Nat, ~ts: List<&2,W.Code>, ~i: Nat, ~q: J.Prefix, ~t: W.Code,
          ~k: C -> W.State -> S.Value, ~j: C -> Nat -> W.State -> S.Value,
          ~K: C -> W.Locals -> W.State -> Type, ~J: C -> Nat -> W.Locals -> W.State -> Type,
          ~next: @+c:C -> @+ls:W.Locals -> @+st:W.State -> @ok:K(c,ls,st) ->
            {rest(ts,W.steadily(t,W.Run{ls,W.EmptyStack{},st},size(c)),size(c)) == k(c,st) : S.Value},
          ~exit: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> @ok:J(c,d,ls,st) ->
            {rest(ts,W.Jump{d,ls,st},size(c)) == j(c,d,st) : S.Value},
          +c: C, +ls: W.Locals, +view: W.Locals, +st: W.State, same: {W.prefix(18n,ls) == view : W.Locals},
          leaves: Leaves(~C,~K,~J,c,piece(i,q,view,st,size(c)))) ->
  {rest(ts,W.steadily(W.Step{W.Get{i},J.emit(q,t)},W.Run{ls,W.EmptyStack{},st},size(c)),size(c)) ==
   tree(~C,~k,~j,c,piece(i,q,view,st,size(c))) : S.Value}:
  +m = size(c)
  %Equal.sym(W.Flow,W.steadily(W.Step{W.Get{i},J.emit(q,t)},W.Run{ls,W.EmptyStack{},st},m),W.steadily(t,piece(i,q,view,st,m),m),started(i,q,t,ls,view,st,m,same)) :
    {rest(ts,_,m) == tree(~C,~k,~j,c,piece(i,q,view,st,m)) : S.Value}
  follow(~C,~size,~ts,~t,~k,~j,~K,~J,~next,~exit,c,piece(i,q,view,st,m),leaves)
