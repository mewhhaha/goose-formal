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
def tree(~C: Data, ~k: @+c:C -> @+st:W.State -> S.Value, ~j: @+c:C -> @+d:Nat -> @+st:W.State -> S.Value, +c: C, f: W.Flow) -> S.Value:
  match f:
    case W.Fork{b,x,y}: S.choose(S.bit(b),tree(~C,~k,~j,c,x),tree(~C,~k,~j,c,y))
    case W.Run{ls,W.EmptyStack{},st}: k(c,st)
    case W.Jump{d,ls,st}: j(c,d,st)
    case _: S.Fault{}

# What a leaf has to show about its locals and state. It may use the
# answers to the tests that lead to it.
def Leaves(~C: Data, ~K: @+c:C -> @+ls:W.Locals -> @+st:W.State -> Type, ~J: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> Type, +c: C, f: W.Flow) -> Type:
  match f:
    case W.Fork{+b,x,y}: (@yes:{b == True{} : Bool} -> Leaves(~C,~K,~J,c,x)) & (@no:{b == False{} : Bool} -> Leaves(~C,~K,~J,c,y))
    case W.Run{ls,W.EmptyStack{},st}: K(c,ls,st)
    case W.Jump{d,ls,st}: J(c,d,ls,st)
    case W.Trap{}: Unit
    case _: Empty

# Most stages do not need the answers. They show all their leaves with one
# equation between two outcomes: what the leaves hold, and what they should.
# A claim per leaf would repeat every value computed on the way to it.
def nothing() -> W.Flow: W.Trap{}
def wrong() -> W.Flow: W.Run{W.BaseLocals{},W.EmptyStack{},W.Plain{W.Unknown{}}}

def held(~m: @+ls:W.Locals -> W.Locals, f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: W.Fork{b,held(~m,x),held(~m,y)}
    case W.Run{+ls,W.EmptyStack{},st}: W.Run{m(ls),W.EmptyStack{},st}
    case W.Jump{d,+ls,st}: W.Jump{d,m(ls),st}
    case W.Trap{}: nothing()
    case _: wrong()

def wanted(~C: Data, ~k: @+c:C -> @+ls:W.Locals -> @+st:W.State -> W.Flow, ~j: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> W.Flow, +c: C, f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: W.Fork{b,wanted(~C,~k,~j,c,x),wanted(~C,~k,~j,c,y)}
    case W.Run{ls,W.EmptyStack{},st}: k(c,ls,st)
    case W.Jump{d,ls,st}: j(c,d,ls,st)
    case _: nothing()

def is_wrong(f: W.Flow) -> Type:
  match f:
    case W.Trap{}: Empty
    case _: Unit

def refuted(e: {wrong() == nothing() : W.Flow}) -> Empty:
  %e : is_wrong(_)
  Unit{}

def jumped(+d: Nat, +ls: W.Locals, +st: W.State, e: {W.Jump{d,ls,st} == nothing() : W.Flow}) -> Empty:
  %e : is_wrong(_)
  Unit{}

# The two arms of a test, and the locals of a leaf.
def taken(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: x
    case _: W.Trap{}

def skipped(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: y
    case _: W.Trap{}

def locals(f: W.Flow) -> W.Locals:
  match f:
    case W.Run{ls,s,st}: ls
    case _: W.BaseLocals{}

def state(f: W.Flow) -> W.State:
  match f:
    case W.Run{ls,s,st}: st
    case _: W.Plain{W.Unknown{}}

# A jump's leaf read as an ordinary one.
def landed(f: W.Flow) -> W.Flow:
  match f:
    case W.Jump{d,ls,st}: W.Run{ls,W.EmptyStack{},st}
    case _: wrong()

def thrown(+d: Nat, +f: W.Flow) -> W.Flow: W.Jump{d,locals(f),state(f)}

def landed_same(+d: Nat, +ls: W.Locals, +st: W.State, +f: W.Flow, same: {W.Jump{d,ls,st} == f : W.Flow}) -> {W.Run{ls,W.EmptyStack{},st} == landed(f) : W.Flow}:
  %same : {W.Run{ls,W.EmptyStack{},st} == landed(_) : W.Flow}
  {==}

def state_same(+ls: W.Locals, +st: W.State, +f: W.Flow, same: {W.Run{ls,W.EmptyStack{},st} == f : W.Flow}) -> {st == state(f) : W.State}:
  %same : {st == state(_) : W.State}
  {==}

def locals_same(+ls: W.Locals, +st: W.State, +f: W.Flow, same: {W.Run{ls,W.EmptyStack{},st} == f : W.Flow}) -> {ls == locals(f) : W.Locals}:
  %same : {ls == locals(_) : W.Locals}
  {==}

def stopped(+ls: W.Locals, +st: W.State, e: {W.Run{ls,W.EmptyStack{},st} == nothing() : W.Flow}) -> Empty:
  %e : is_wrong(_)
  Unit{}

def left_same(+b: Bool, +x: W.Flow, +y: W.Flow, +f: W.Flow, same: {W.Fork{b,x,y} == f : W.Flow}) -> {x == taken(f) : W.Flow}:
  %same : {x == taken(_) : W.Flow}
  {==}

def right_same(+b: Bool, +x: W.Flow, +y: W.Flow, +f: W.Flow, same: {W.Fork{b,x,y} == f : W.Flow}) -> {y == skipped(f) : W.Flow}:
  %same : {y == skipped(_) : W.Flow}
  {==}

def answered(~C: Data, ~m: @+ls:W.Locals -> W.Locals, ~k: @+c:C -> @+ls:W.Locals -> @+st:W.State -> W.Flow, ~j: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> W.Flow,
             ~K: @+c:C -> @+ls:W.Locals -> @+st:W.State -> Type, ~J: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> Type,
             ~stay: @+c:C -> @+ls:W.Locals -> @+st:W.State -> @+e:{W.Run{m(ls),W.EmptyStack{},st} == k(c,ls,st) : W.Flow} -> K(c,ls,st),
             ~leave: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> @+e:{W.Jump{d,m(ls),st} == j(c,d,ls,st) : W.Flow} -> J(c,d,ls,st),
             +c: C, +f: W.Flow, +same: {held(~m,f) == wanted(~C,~k,~j,c,f) : W.Flow}) ->
  Leaves(~C,~K,~J,c,f):
  match f:
    case W.Fork{+b,+x,+y}:
      (e => answered(~C,~m,~k,~j,~K,~J,~stay,~leave,c,x,left_same(b,held(~m,x),held(~m,y),W.Fork{b,wanted(~C,~k,~j,c,x),wanted(~C,~k,~j,c,y)},same)),
       e => answered(~C,~m,~k,~j,~K,~J,~stay,~leave,c,y,right_same(b,held(~m,x),held(~m,y),W.Fork{b,wanted(~C,~k,~j,c,x),wanted(~C,~k,~j,c,y)},same)))
    case W.Run{+ls,W.EmptyStack{},+st}: stay(c,ls,st,same)
    case W.Run{ls,W.Push{v,s},st}: refuted(same)
    case W.Jump{+d,+ls,+st}: leave(c,d,ls,st,same)
    case W.Exited{v,st}: refuted(same)
    case W.Trap{}: Unit{}

# One stage does need an answer. What its leaves should hold depends on a test
# that comes after a few others, each of which stops the function on a no.
def wanted_by(~C: Data, ~k: @+v:Bool -> @+c:C -> @+ls:W.Locals -> @+st:W.State -> W.Flow, +v: Bool, +c: C, f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: W.Fork{b,wanted_by(~C,~k,v,c,x),wanted_by(~C,~k,v,c,y)}
    case W.Run{ls,W.EmptyStack{},st}: k(v,c,ls,st)
    case _: nothing()

def wanted_after(~C: Data, ~k: @+v:Bool -> @+c:C -> @+ls:W.Locals -> @+st:W.State -> W.Flow, ~test: @+c:C -> Bool, n: Nat, +c: C, f: W.Flow) -> W.Flow:
  match n f:
    case 0n W.Fork{b,x,y}: W.Fork{test(c),wanted_by(~C,~k,True{},c,x),wanted_by(~C,~k,False{},c,y)}
    case 1n+n W.Fork{b,x,y}: W.Fork{b,wanted_after(~C,~k,~test,n,c,x),nothing()}
    case _ _: W.Fork{True{},nothing(),nothing()}

def tested(f: W.Flow) -> Bool:
  match f:
    case W.Fork{b,x,y}: b
    case _: False{}

def is_fork(f: W.Flow) -> Type:
  match f:
    case W.Fork{b,x,y}: Unit
    case _: Empty

def unforked(+f: W.Flow, e: {W.Fork{True{},nothing(),nothing()} == f : W.Flow}) -> is_fork(f):
  %e : is_fork(_)
  Unit{}

def forkless(+b: Bool, +x: W.Flow, +y: W.Flow, e: {W.Fork{b,x,y} == nothing() : W.Flow}) -> Empty:
  %e : is_fork(_)
  Unit{}

def test_same(+b: Bool, +x: W.Flow, +y: W.Flow, +f: W.Flow, same: {W.Fork{b,x,y} == f : W.Flow}) -> {b == tested(f) : Bool}:
  %same : {b == tested(_) : Bool}
  {==}

def ended(~C: Data, ~m: @+ls:W.Locals -> W.Locals, ~K: @+c:C -> @+ls:W.Locals -> @+st:W.State -> Type, ~J: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> Type,
          +c: C, +f: W.Flow, same: {held(~m,f) == nothing() : W.Flow}) -> Leaves(~C,~K,~J,c,f):
  match f:
    case W.Fork{+b,+x,+y}: Empty.absurd(Leaves(~C,~K,~J,c,W.Fork{b,x,y}),forkless(b,held(~m,x),held(~m,y),same))
    case W.Run{+ls,W.EmptyStack{},+st}: Empty.absurd(K(c,ls,st),stopped(m(ls),st,same))
    case W.Run{ls,W.Push{v,s},st}: refuted(same)
    case W.Jump{+d,+ls,+st}: Empty.absurd(J(c,d,ls,st),jumped(d,m(ls),st,same))
    case W.Exited{v,st}: refuted(same)
    case W.Trap{}: Unit{}

def answered_by(~C: Data, ~m: @+ls:W.Locals -> W.Locals, ~k: @+v:Bool -> @+c:C -> @+ls:W.Locals -> @+st:W.State -> W.Flow, ~test: @+c:C -> Bool,
                ~K: @+c:C -> @+ls:W.Locals -> @+st:W.State -> Type, ~J: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> Type,
                ~stay: @+c:C -> @+ls:W.Locals -> @+st:W.State -> @+e:{W.Run{m(ls),W.EmptyStack{},st} == k(test(c),c,ls,st) : W.Flow} -> K(c,ls,st),
                +v: Bool, +c: C, +f: W.Flow, +told: {v == test(c) : Bool}, +same: {held(~m,f) == wanted_by(~C,~k,v,c,f) : W.Flow}) -> Leaves(~C,~K,~J,c,f):
  match f:
    case W.Fork{+b,+x,+y}:
      (e => answered_by(~C,~m,~k,~test,~K,~J,~stay,v,c,x,told,left_same(b,held(~m,x),held(~m,y),W.Fork{b,wanted_by(~C,~k,v,c,x),wanted_by(~C,~k,v,c,y)},same)),
       e => answered_by(~C,~m,~k,~test,~K,~J,~stay,v,c,y,told,right_same(b,held(~m,x),held(~m,y),W.Fork{b,wanted_by(~C,~k,v,c,x),wanted_by(~C,~k,v,c,y)},same)))
    case W.Run{+ls,W.EmptyStack{},+st}: stay(c,ls,st,%told : {W.Run{m(ls),W.EmptyStack{},st} == k(_,c,ls,st) : W.Flow} same)
    case W.Run{ls,W.Push{x,s},st}: refuted(same)
    case W.Jump{+d,+ls,+st}: Empty.absurd(J(c,d,ls,st),jumped(d,m(ls),st,same))
    case W.Exited{x,st}: refuted(same)
    case W.Trap{}: Unit{}

def answer_same(+b: Bool, +v: Bool, +t: Bool, yes: {b == v : Bool}, same: {b == t : Bool}) -> {v == t : Bool}:
  %yes : {_ == t : Bool}
  same

def answered_after(~C: Data, ~m: @+ls:W.Locals -> W.Locals, ~k: @+v:Bool -> @+c:C -> @+ls:W.Locals -> @+st:W.State -> W.Flow, ~test: @+c:C -> Bool,
                   ~K: @+c:C -> @+ls:W.Locals -> @+st:W.State -> Type, ~J: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> Type,
                   ~stay: @+c:C -> @+ls:W.Locals -> @+st:W.State -> @+e:{W.Run{m(ls),W.EmptyStack{},st} == k(test(c),c,ls,st) : W.Flow} -> K(c,ls,st),
                   n: Nat, +c: C, +f: W.Flow, +same: {held(~m,f) == wanted_after(~C,~k,~test,n,c,f) : W.Flow}) -> Leaves(~C,~K,~J,c,f):
  match n f:
    case 0n W.Fork{+b,+x,+y}:
      +l = wanted_by(~C,~k,True{},c,x)
      +r = wanted_by(~C,~k,False{},c,y)
      (e => answered_by(~C,~m,~k,~test,~K,~J,~stay,True{},c,x,answer_same(b,True{},test(c),e,test_same(b,held(~m,x),held(~m,y),W.Fork{test(c),l,r},same)),left_same(b,held(~m,x),held(~m,y),W.Fork{test(c),l,r},same)),
       e => answered_by(~C,~m,~k,~test,~K,~J,~stay,False{},c,y,answer_same(b,False{},test(c),e,test_same(b,held(~m,x),held(~m,y),W.Fork{test(c),l,r},same)),right_same(b,held(~m,x),held(~m,y),W.Fork{test(c),l,r},same)))
    case 1n+n W.Fork{+b,+x,+y}:
      +n = n
      +l = wanted_after(~C,~k,~test,n,c,x)
      (e => answered_after(~C,~m,~k,~test,~K,~J,~stay,n,c,x,left_same(b,held(~m,x),held(~m,y),W.Fork{b,l,nothing()},same)),
       e => ended(~C,~m,~K,~J,c,y,right_same(b,held(~m,x),held(~m,y),W.Fork{b,l,nothing()},same)))
    case 0n W.Run{+ls,W.EmptyStack{},+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Run{ls,W.EmptyStack{},st}),unforked(W.Run{m(ls),W.EmptyStack{},st},Equal.sym(W.Flow,W.Run{m(ls),W.EmptyStack{},st},W.Fork{True{},nothing(),nothing()},same)))
    case 0n W.Run{+ls,W.Push{+v,+s},+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Run{ls,W.Push{v,s},st}),unforked(wrong(),Equal.sym(W.Flow,wrong(),W.Fork{True{},nothing(),nothing()},same)))
    case 0n W.Jump{+d,+ls,+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Jump{d,ls,st}),unforked(W.Jump{d,m(ls),st},Equal.sym(W.Flow,W.Jump{d,m(ls),st},W.Fork{True{},nothing(),nothing()},same)))
    case 0n W.Exited{+v,+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Exited{v,st}),unforked(wrong(),Equal.sym(W.Flow,wrong(),W.Fork{True{},nothing(),nothing()},same)))
    case 0n W.Trap{}: Empty.absurd(Leaves(~C,~K,~J,c,W.Trap{}),unforked(nothing(),Equal.sym(W.Flow,nothing(),W.Fork{True{},nothing(),nothing()},same)))
    case 1n+n W.Run{+ls,W.EmptyStack{},+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Run{ls,W.EmptyStack{},st}),unforked(W.Run{m(ls),W.EmptyStack{},st},Equal.sym(W.Flow,W.Run{m(ls),W.EmptyStack{},st},W.Fork{True{},nothing(),nothing()},same)))
    case 1n+n W.Run{+ls,W.Push{+v,+s},+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Run{ls,W.Push{v,s},st}),unforked(wrong(),Equal.sym(W.Flow,wrong(),W.Fork{True{},nothing(),nothing()},same)))
    case 1n+n W.Jump{+d,+ls,+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Jump{d,ls,st}),unforked(W.Jump{d,m(ls),st},Equal.sym(W.Flow,W.Jump{d,m(ls),st},W.Fork{True{},nothing(),nothing()},same)))
    case 1n+n W.Exited{+v,+st}: Empty.absurd(Leaves(~C,~K,~J,c,W.Exited{v,st}),unforked(wrong(),Equal.sym(W.Flow,wrong(),W.Fork{True{},nothing(),nothing()},same)))
    case 1n+n W.Trap{}: Empty.absurd(Leaves(~C,~K,~J,c,W.Trap{}),unforked(nothing(),Equal.sym(W.Flow,nothing(),W.Fork{True{},nothing(),nothing()},same)))

def either(+b: Bool, +x: S.Value, +y: S.Value, +u: S.Value, +v: S.Value, yes: @e:{b == True{} : Bool} -> {x == u : S.Value}, no: @e:{b == False{} : Bool} -> {y == v : S.Value}) ->
  {S.choose(S.bit(b),x,y) == S.choose(S.bit(b),u,v) : S.Value}:
  match b:
    case True{}: yes({==})
    case False{}: no({==})

def follow(~C: Data, ~size: C -> Nat, ~ts: Unit -> List<&2,W.Code>, ~t: Unit -> W.Code,
           ~k: @+c:C -> @+st:W.State -> S.Value, ~j: @+c:C -> @+d:Nat -> @+st:W.State -> S.Value,
           ~K: @+c:C -> @+ls:W.Locals -> @+st:W.State -> Type, ~J: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> Type,
           ~next: @+c:C -> @+ls:W.Locals -> @+st:W.State -> @ok:K(c,ls,st) ->
             {rest(ts(Unit{}),W.steadily(t(Unit{}),W.Run{ls,W.EmptyStack{},st},size(c)),size(c)) == k(c,st) : S.Value},
           ~exit: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> @ok:J(c,d,ls,st) ->
             {rest(ts(Unit{}),W.Jump{d,ls,st},size(c)) == j(c,d,st) : S.Value},
           +c: C, +f: W.Flow, leaves: Leaves(~C,~K,~J,c,f)) ->
  {rest(ts(Unit{}),W.steadily(t(Unit{}),f,size(c)),size(c)) == tree(~C,~k,~j,c,f) : S.Value}:
  match f:
    case W.Fork{+b,+x,+y}:
      (left,right) = leaves
      +m = size(c)
      +l = rest(ts(Unit{}),W.steadily(t(Unit{}),x,m),m)
      +r = rest(ts(Unit{}),W.steadily(t(Unit{}),y,m),m)
      %either(b,l,r,tree(~C,~k,~j,c,x),tree(~C,~k,~j,c,y),
        e => follow(~C,~size,~ts,~t,~k,~j,~K,~J,~next,~exit,c,x,left(e)),e => follow(~C,~size,~ts,~t,~k,~j,~K,~J,~next,~exit,c,y,right(e))) :
        {rest(ts(Unit{}),W.steadily(t(Unit{}),W.Fork{b,x,y},m),m) == _ : S.Value}
      %Equal.sym(W.Flow,W.steadily(t(Unit{}),W.Fork{b,x,y},m),W.Fork{b,W.steadily(t(Unit{}),x,m),W.steadily(t(Unit{}),y,m)},J.split_go(~W.steady_step,t(Unit{}),b,x,y,m,10n)) :
        {rest(ts(Unit{}),_,m) == S.choose(S.bit(b),l,r) : S.Value}
      forked(ts(Unit{}),b,W.steadily(t(Unit{}),x,m),W.steadily(t(Unit{}),y,m),m)
    case W.Run{+ls,W.EmptyStack{},+st}: next(c,ls,st,leaves)
    case W.Run{ls,W.Push{v,s},st}:
      +m = size(c)
      Empty.absurd({rest(ts(Unit{}),W.steadily(t(Unit{}),W.Run{ls,W.Push{v,s},st},m),m) == S.Fault{} : S.Value},leaves)
    case W.Jump{+d,+ls,+st}:
      +m = size(c)
      %J.jump_by(~W.steady_step,t(Unit{}),m,d,ls,st,10n) : {rest(ts(Unit{}),_,m) == j(c,d,st) : S.Value}
      exit(c,d,ls,st,leaves)
    case W.Exited{v,st}:
      +m = size(c)
      Empty.absurd({rest(ts(Unit{}),W.steadily(t(Unit{}),W.Exited{v,st},m),m) == S.Fault{} : S.Value},leaves)
    case W.Trap{}:
      +m = size(c)
      %J.stop_by(~W.steady_step,t(Unit{}),m,10n) : {rest(ts(Unit{}),_,m) == S.Fault{} : S.Value}
      failed(ts(Unit{}),m)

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

def stage(~C: Data, ~size: C -> Nat, ~ts: Unit -> List<&2,W.Code>, ~i: Nat, ~t: Unit -> W.Code,
          ~k: @+c:C -> @+st:W.State -> S.Value, ~j: @+c:C -> @+d:Nat -> @+st:W.State -> S.Value,
          ~K: @+c:C -> @+ls:W.Locals -> @+st:W.State -> Type, ~J: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> Type,
          ~next: @+c:C -> @+ls:W.Locals -> @+st:W.State -> @ok:K(c,ls,st) ->
            {rest(ts(Unit{}),W.steadily(t(Unit{}),W.Run{ls,W.EmptyStack{},st},size(c)),size(c)) == k(c,st) : S.Value},
          ~exit: @+c:C -> @+d:Nat -> @+ls:W.Locals -> @+st:W.State -> @ok:J(c,d,ls,st) ->
            {rest(ts(Unit{}),W.Jump{d,ls,st},size(c)) == j(c,d,st) : S.Value},
          +q: J.Prefix, +c: C, +ls: W.Locals, +view: W.Locals, +st: W.State, +f: W.Flow, same: {W.prefix(18n,ls) == view : W.Locals},
          out: {piece(i,q,view,st,size(c)) == f : W.Flow}, leaves: Leaves(~C,~K,~J,c,f)) ->
  {rest(ts(Unit{}),W.steadily(W.Step{W.Get{i},J.emit(q,t(Unit{}))},W.Run{ls,W.EmptyStack{},st},size(c)),size(c)) ==
   tree(~C,~k,~j,c,f) : S.Value}:
  +m = size(c)
  %Equal.sym(W.Flow,W.steadily(W.Step{W.Get{i},J.emit(q,t(Unit{}))},W.Run{ls,W.EmptyStack{},st},m),W.steadily(t(Unit{}),piece(i,q,view,st,m),m),started(i,q,t(Unit{}),ls,view,st,m,same)) :
    {rest(ts(Unit{}),_,m) == tree(~C,~k,~j,c,f) : S.Value}
  %Equal.sym(W.Flow,piece(i,q,view,st,m),f,out) : {rest(ts(Unit{}),W.steadily(t(Unit{}),_,m),m) == tree(~C,~k,~j,c,f) : S.Value}
  follow(~C,~size,~ts,~t,~k,~j,~K,~J,~next,~exit,c,f,leaves)

def picked(+b: Bool, +x: Bool, +y: Bool, e: {b == True{} : Bool}) -> {x == Bool.pick(Bool,b,x,y) : Bool}:
  %Equal.sym(Bool,b,True{},e) : {x == Bool.pick(Bool,_,x,y) : Bool}
  {==}

def passed(+b: Bool, +x: Bool, +y: Bool, e: {b == False{} : Bool}) -> {y == Bool.pick(Bool,b,x,y) : Bool}:
  %Equal.sym(Bool,b,False{},e) : {y == Bool.pick(Bool,_,x,y) : Bool}
  {==}

# A test whose answer is known leaves one side.
def branch(b: Bool, x: W.Flow, y: W.Flow) -> W.Flow:
  match b:
    case True{}: x
    case False{}: y

# The value of a flow does not depend on the locals of its ends.
def bare(f: W.Flow) -> W.Flow:
  match f:
    case W.Fork{b,x,y}: branch(b,bare(x),bare(y))
    case W.Run{ls,W.EmptyStack{},st}: W.Run{W.BaseLocals{},W.EmptyStack{},st}
    case W.Jump{d,ls,st}: W.Jump{d,W.BaseLocals{},st}
    case _: W.Trap{}

def bare_tree(~C: Data, ~k: @+c:C -> @+st:W.State -> S.Value, ~j: @+c:C -> @+d:Nat -> @+st:W.State -> S.Value, +c: C, +f: W.Flow) ->
  {tree(~C,~k,~j,c,bare(f)) == tree(~C,~k,~j,c,f) : S.Value}:
  match f:
    case W.Fork{True{},+x,+y}: bare_tree(~C,~k,~j,c,x)
    case W.Fork{False{},+x,+y}: bare_tree(~C,~k,~j,c,y)
    case W.Run{+ls,W.EmptyStack{},+st}: {==}
    case W.Run{+ls,W.Push{+a,+s},+st}: {==}
    case W.Jump{+d,+ls,+st}: {==}
    case W.Trap{}: {==}
    case W.Exited{+v,+st}: {==}
