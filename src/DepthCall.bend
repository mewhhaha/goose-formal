import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as P
import ./CallPath.bend as Path
import ./CallResult.bend as Out
import ./LiteralTree.bend as L

# Optimized functions that call themselves and answer with a boolean. The
# body is one block. It stores each answer in the local after the
# parameters and leaves the block, and the code after it restores the
# stack pointer, which is kept in the local after the temporaries. The
# parameters are a record and a row, and a depth if there is a limit.
type Run is Data:
  With{modulus: Nat, visits: Nat, spare: Nat, limited: Bool}

def modulus(m: Run) -> Nat:
  match m:
    case With{a,b,c,_}: a

def visits(m: Run) -> Nat:
  match m:
    case With{a,b,c,_}: b

def spare(m: Run) -> Nat:
  match m:
    case With{a,b,c,_}: c

def limited(m: Run) -> Bool:
  match m:
    case With{_,_,_,d}: d

def slot(limited: Bool) -> Nat:
  match limited:
    case True{}: 3n
    case False{}: 2n

def frame(+m: Run) -> Nat:
  1n+Nat.add(slot(limited(m)),spare(m))

# The parts of the emitted function, cut at its blocks and its calls.
def main(c: W.Code) -> W.Code:
  match c:
    case W.Step{_,W.Step{_,W.Block{b,_}}}: b
    case _: W.End{}

def head(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,_}: b
    case _: W.End{}

def next(c: W.Code) -> W.Code:
  match c:
    case W.Block{_,t}: t
    case _: W.End{}

def before(c: W.Code) -> W.Code:
  match c:
    case W.Block{_,_}: W.End{}
    case W.Step{op,t}: W.Step{op,before(t)}
    case W.Call{i,n,b,t}: W.Call{i,n,b,before(t)}
    case W.If64{y,n,t}: W.If64{y,n,before(t)}
    case W.IfVoid{y,t}: W.IfVoid{y,before(t)}
    case _: W.End{}

def from(c: W.Code) -> W.Code:
  match c:
    case W.Block{b,t}: W.Block{b,t}
    case W.Step{_,t}: from(t)
    case W.Call{_,_,_,t}: from(t)
    case W.If64{_,_,t}: from(t)
    case W.IfVoid{_,t}: from(t)
    case _: W.End{}

def after(c: W.Code) -> W.Code:
  match c:
    case W.Call{_,3n,_,t}: t
    case W.Call{_,_,_,t}: after(t)
    case W.Step{_,t}: after(t)
    case _: W.End{}

def leave(+m: Run) -> W.Code:
  W.Step{W.Get{frame(m)},W.Step{W.WriteSP{},W.Step{W.Get{slot(limited(m))},W.End{}}}}

def store(d: Bool,n: Nat) -> W.Code:
  W.Step{W.Set{slot(d)},W.Step{W.Br{n},W.End{}}}

def ready(+ls: W.Locals) -> W.Flow:
  W.Run{ls,W.EmptyStack{},W.Plain{W.Saved{}}}

def jump(+ls: W.Locals,n: Nat) -> W.Flow:
  W.Jump{n,ls,W.Plain{W.Saved{}}}

def at(+c: W.Code,+f: W.Flow,+m: Run) -> W.Flow:
  W.limited(c,f,modulus(m),visits(m))

# A nested call returns a boolean or traps.
def Binary(v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Bit{_}}: Unit
    case _: Empty

def of(r: Maybe<&2,Bool>) -> S.Value:
  match r:
    case Some{b}: S.bit(b)
    case None{}: S.Fault{}

def kept(+v: S.Value,two: Binary(v)) -> {of(S.predicate(v)) == v : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Bit{_}}: {==}
    case S.Good{S.Word{_}}:
      match two:
    case S.Good{S.Limit{_,_}}:
      match two:
    case S.Good{S.Power{_}}:
      match two:
    case S.Good{S.Flags{_}}:
      match two:
    case S.Good{S.Int{_,_}}:
      match two:
    case S.Good{S.Float{_,_}}:
      match two:
    case S.Good{S.View{_,_,_}}:
      match two:
    case S.Good{S.Pair{_,_}}:
      match two:
    case S.Good{S.Buffer{_,_}}:
      match two:
    case S.Good{S.Table{_}}:
      match two:
    case S.Good{S.Row{_}}:
      match two:
    case S.Good{S.PendingRow{_}}:
      match two:
    case S.Good{S.EmptyRecord{}}:
      match two:
    case S.Good{S.Field{_,_,_}}:
      match two:

def ret(d: Bool,r: Maybe<&2,Bool>,+ls: W.Locals,n: Nat) -> W.Flow:
  match r:
    case Some{b}: jump(W.SetAt{slot(d),W.Flag{b},ls},n)
    case None{}: W.Trap{}

def pushed(r: Maybe<&2,Bool>,+ls: W.Locals) -> W.Flow:
  match r:
    case Some{b}: W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},W.Plain{W.Saved{}}}
    case None{}: W.Trap{}

def returned(r: Maybe<&2,Bool>,+f: W.Flow,+ls: W.Locals,ok: Out.Returns(of(r),ls,W.EmptyStack{},P.path(W.resume(f,ls)))) ->
  {P.path(W.resume(f,ls)) == pushed(r,ls) : W.Flow}:
  match r:
    case Some{_}: ok
    case None{}: ok

# The rest of a caller's code sees the answer of the call or a trap.
def answers(+c: W.Code,+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,+m: Run,eq: {Out.exact(f) == of(r) : S.Value}) ->
  {P.path(at(c,W.resume(f,ls),m)) == P.path(at(c,pushed(r,ls),m)) : W.Flow}:
  P.exec_at(c,W.resume(f,ls),modulus(m),visits(m),pushed(r,ls),
    returned(r,f,ls,%eq : Out.Returns(_,ls,W.EmptyStack{},P.path(W.resume(f,ls))) Out.resume(f,ls,W.EmptyStack{})))

def stored(r: Maybe<&2,Bool>,+ls: W.Locals,+m: Run) -> {P.path(at(store(limited(m),1n),pushed(r,ls),m)) == ret(limited(m),r,ls,1n) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

# The entry decodes its result with observe, a nested call with exact.
# Both only depend on the selected path.
def see(root: Bool,f: W.Flow) -> S.Value:
  match root:
    case True{}: W.observe(f)
    case False{}: Out.exact(f)

def selected(f: W.Flow) -> {Out.exact(f) == Out.exact(P.path(f)) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: selected(yes)
    case W.Fork{False{},yes,no}: selected(no)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def seen(root: Bool,+f: W.Flow) -> {see(root,f) == see(root,P.path(f)) : S.Value}:
  match root:
    case True{}: P.observe(f)
    case False{}: selected(f)

# The answer once the main block is left, and after a tail of that block.
def final(+root: Bool,+f: W.Flow,+m: Run) -> S.Value:
  see(root,P.path(at(leave(m),W.leave(f),m)))

def ends(+root: Bool,+t: W.Code,+f: W.Flow,+m: Run) -> S.Value:
  final(root,at(t,W.leave(f),m),m)

def move(+root: Bool,+t: W.Code,+f: W.Flow,+g: W.Flow,+m: Run,ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {ends(root,t,f,m) == ends(root,t,g,m) : S.Value}:
  +a = at(t,W.leave(f),m)
  +b = at(t,W.leave(g),m)
  %Path.block_at(leave(m),a,b,modulus(m),visits(m),Path.block_at(t,f,g,modulus(m),visits(m),ok)) : {ends(root,t,f,m) == see(root,_) : S.Value}
  {==}

def moved(+root: Bool,+t: W.Code,+f: W.Flow,+g: W.Flow,+m: Run,ok: {P.path(f) == g : W.Flow}) ->
  {ends(root,t,f,m) == ends(root,t,g,m) : S.Value}:
  +a = at(t,W.leave(f),m)
  +b = at(t,W.leave(g),m)
  +x = P.path(a)
  +y = P.path(b)
  +z = P.path(at(t,P.path(W.leave(g)),m))
  same = Equal.trans(W.Flow,x,z,y,P.exec_at(t,W.leave(f),modulus(m),visits(m),P.path(W.leave(g)),P.leave(f,g,ok)),
    Equal.sym(W.Flow,y,z,P.exec_at(t,W.leave(g),modulus(m),visits(m),P.path(W.leave(g)),{==})))
  %Path.block_at(leave(m),a,b,modulus(m),visits(m),same) : {ends(root,t,f,m) == see(root,_) : S.Value}
  {==}

# The same step without a block between the two parts.
def go(+root: Bool,+t: W.Code,+f: W.Flow,+g: W.Flow,+m: Run,ok: {P.path(f) == g : W.Flow}) ->
  {final(root,at(t,f,m),m) == final(root,at(t,g,m),m) : S.Value}:
  +a = at(t,f,m)
  +b = at(t,g,m)
  %Path.block_at(leave(m),a,b,modulus(m),visits(m),P.exec_at(t,f,modulus(m),visits(m),g,ok)) : {final(root,a,m) == see(root,_) : S.Value}
  {==}

def skips(t: W.Code,+ls: W.Locals,+m: Run) -> {at(t,jump(ls,0n),m) == jump(ls,0n) : W.Flow}:
  match t:
    case W.End{}: {==}
    case W.Step{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.Call{_,_,_,_}: {==}

def observed(root: Bool,b: Bool,ls: W.Locals) ->
  {see(root,W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},W.Plain{W.Saved{}}}) == S.bit(b) : S.Value}:
  match root:
    case True{}: {==}
    case False{}: {==}

def saves(m: Run,+v: W.Slot,+ls: W.Locals,ok: {W.get(ls,frame(m)) == W.Saved{} : W.Slot}) ->
  {W.get(W.SetAt{slot(limited(m)),v,ls},frame(m)) == W.Saved{} : W.Slot}:
  match m:
    case With{_,_,_,True{}}: ok
    case With{_,_,_,False{}}: ok

def reads(d: Bool,+v: W.Slot,+ls: W.Locals) -> {W.get(W.SetAt{slot(d),v,ls},slot(d)) == v : W.Slot}:
  match d:
    case True{}: {==}
    case False{}: {==}

def closed(+root: Bool,+b: Bool,+ls: W.Locals,+m: Run,ok: {W.get(ls,frame(m)) == W.Saved{} : W.Slot}) ->
  {final(root,jump(W.SetAt{slot(limited(m)),W.Flag{b},ls},0n),m) == S.bit(b) : S.Value}:
  +a = slot(limited(m))
  +ls2 : W.Locals = W.SetAt{a,W.Flag{b},ls}
  %Equal.sym(W.Slot,W.get(ls2,frame(m)),W.Saved{},saves(m,W.Flag{b},ls,ok)) :
    {see(root,P.path(at(W.Step{W.WriteSP{},W.Step{W.Get{a},W.End{}}},W.push(_,ls2,W.EmptyStack{},W.Plain{W.Saved{}}),m))) == S.bit(b) : S.Value}
  %Equal.sym(W.Slot,W.get(ls2,a),W.Flag{b},reads(limited(m),W.Flag{b},ls)) :
    {see(root,P.path(at(W.End{},W.push(_,ls2,W.EmptyStack{},W.Plain{W.Saved{}}),m))) == S.bit(b) : S.Value}
  observed(root,b,ls2)

def trapped(t: W.Code,+m: Run) -> {at(t,W.Trap{},m) == W.Trap{} : W.Flow}:
  match t:
    case W.End{}: {==}
    case W.Step{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.Call{_,_,_,_}: {==}

def nothing(root: Bool,+m: Run) -> {final(root,W.Trap{},m) == S.Fault{} : S.Value}:
  match root:
    case True{}: {==}
    case False{}: {==}

def fails(+root: Bool,+t: W.Code,+m: Run) -> {ends(root,t,W.Trap{},m) == S.Fault{} : S.Value}:
  %Equal.sym(W.Flow,at(t,W.Trap{},m),W.Trap{},trapped(t,m)) : {final(root,_,m) == S.Fault{} : S.Value}
  nothing(root,m)

# A recorded answer skips the remaining tests.
def recorded(+root: Bool,+t: W.Code,r: Maybe<&2,Bool>,+ls: W.Locals,+m: Run,saved: {W.get(ls,frame(m)) == W.Saved{} : W.Slot}) ->
  {ends(root,t,ret(limited(m),r,ls,1n),m) == of(r) : S.Value}:
  match r:
    case None{}: fails(root,t,m)
    case Some{+b}:
      %Equal.sym(W.Flow,at(t,jump(W.SetAt{slot(limited(m)),W.Flag{b},ls},0n),m),jump(W.SetAt{slot(limited(m)),W.Flag{b},ls},0n),skips(t,W.SetAt{slot(limited(m)),W.Flag{b},ls},m)) :
        {final(root,_,m) == S.bit(b) : S.Value}
      closed(root,b,ls,m,saved)

# The tests on a node, from its kind to the row of its symbol.
def pick(b: Bool,x: W.Flow,y: W.Flow) -> W.Flow:
  Bool.pick(W.Flow,b,x,y)

def inside(c: Cmp,x: W.Flow) -> W.Flow:
  +c = c
  pick(Cmp.is_ge(c),W.Trap{},pick(Cmp.is_lt(c),x,W.Trap{}))

# The second operand runs only if the first one holds.
def together(x: Maybe<&2,Bool>,y: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match x:
    case None{}: None{}
    case Some{True{}}: y
    case Some{False{}}: Some{False{}}

def settle(r: Maybe<&2,Bool>,+ls: W.Locals,+m: Run) -> {P.path(W.leave(P.path(at(store(limited(m),2n),pushed(r,ls),m)))) == ret(limited(m),r,ls,1n) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def twice(+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,+m: Run,eq: {Out.exact(f) == of(r) : S.Value}) ->
  {P.path(W.leave(at(store(limited(m),2n),W.resume(f,ls),m))) == ret(limited(m),r,ls,1n) : W.Flow}:
  +g = P.path(at(store(limited(m),2n),pushed(r,ls),m))
  Equal.trans(W.Flow,P.path(W.leave(at(store(limited(m),2n),W.resume(f,ls),m))),P.path(W.leave(g)),ret(limited(m),r,ls,1n),
    P.leave(at(store(limited(m),2n),W.resume(f,ls),m),g,answers(store(limited(m),2n),f,ls,r,m,eq)),settle(r,ls,m))

def once(+f: W.Flow,+ls: W.Locals,+r: Maybe<&2,Bool>,+m: Run,eq: {Out.exact(f) == of(r) : S.Value}) ->
  {P.path(at(store(limited(m),1n),W.resume(f,ls),m)) == ret(limited(m),r,ls,1n) : W.Flow}:
  Equal.trans(W.Flow,P.path(at(store(limited(m),1n),W.resume(f,ls),m)),P.path(at(store(limited(m),1n),pushed(r,ls),m)),ret(limited(m),r,ls,1n),
    answers(store(limited(m),1n),f,ls,r,m,eq),stored(r,ls,m))

def last(r: Maybe<&2,Bool>,+ls: W.Locals,+m: Run) ->
  {P.path(at(store(limited(m),1n),W.leave(at(W.End{},pushed(r,ls),m)),m)) == ret(limited(m),r,ls,1n) : W.Flow}:
  match r:
    case Some{_}: {==}
    case None{}: {==}

def conjunction(x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,+m: Run) -> {of(together(x,y)) == L.both(policy(m),of(x),of(y)) : S.Value}:
  match x:
    case None{}: {==}
    case Some{True{}}: {==}
    case Some{False{}}: {==}

# Every call answers with a boolean or fails.
def either(c: S.Value,x: S.Value,y: S.Value,yes: Binary(x),no: Binary(y)) -> Binary(S.choose(c,x,y)):
  match c:
    case S.Good{S.Bit{True{}}}: yes
    case S.Good{S.Bit{False{}}}: no
    case S.Fault{}: Unit{}
    case S.Good{S.Word{_}}: Unit{}
    case S.Good{S.Limit{_,_}}: Unit{}
    case S.Good{S.Power{_}}: Unit{}
    case S.Good{S.Flags{_}}: Unit{}
    case S.Good{S.Int{_,_}}: Unit{}
    case S.Good{S.Float{_,_}}: Unit{}
    case S.Good{S.View{_,_,_}}: Unit{}
    case S.Good{S.Pair{_,_}}: Unit{}
    case S.Good{S.Buffer{_,_}}: Unit{}
    case S.Good{S.Table{_}}: Unit{}
    case S.Good{S.Row{_}}: Unit{}
    case S.Good{S.PendingRow{_}}: Unit{}
    case S.Good{S.EmptyRecord{}}: Unit{}
    case S.Good{S.Field{_,_,_}}: Unit{}

def given(v: S.Value,x: S.Value,ok: Binary(x)) -> Binary(S.seq(v,x)):
  match v:
    case S.Fault{}: Unit{}
    case S.Good{_}: ok

def joined(+p: S.Policy,x: S.Value,y: S.Value,left: Binary(x),right: Binary(y)) -> Binary(L.both(p,x,y)):
  match x:
    case S.Fault{}: Unit{}
    case S.Good{S.Bit{True{}}}: right
    case S.Good{S.Bit{False{}}}: Unit{}
    case S.Good{S.Word{_}}:
      match left:
    case S.Good{S.Limit{_,_}}:
      match left:
    case S.Good{S.Power{_}}:
      match left:
    case S.Good{S.Flags{_}}:
      match left:
    case S.Good{S.Int{_,_}}:
      match left:
    case S.Good{S.Float{_,_}}:
      match left:
    case S.Good{S.View{_,_,_}}:
      match left:
    case S.Good{S.Pair{_,_}}:
      match left:
    case S.Good{S.Buffer{_,_}}:
      match left:
    case S.Good{S.Table{_}}:
      match left:
    case S.Good{S.Row{_}}:
      match left:
    case S.Good{S.PendingRow{_}}:
      match left:
    case S.Good{S.EmptyRecord{}}:
      match left:
    case S.Good{S.Field{_,_,_}}:
      match left:

def policy(m: Run) -> S.Policy:
  S.Modulo{modulus(m)}

def row(+s: List<&2,Nat>) -> S.Value:
  S.Good{S.Row{s}}

def leaves(+f: W.Flow,+g: W.Flow,ok: {P.path(f) == P.path(g) : W.Flow}) -> {P.path(W.leave(f)) == P.path(W.leave(g)) : W.Flow}:
  +a = P.path(W.leave(f))
  +b = P.path(W.leave(g))
  +c = P.path(W.leave(P.path(g)))
  Equal.trans(W.Flow,a,c,b,P.leave(f,P.path(g),ok),Equal.sym(W.Flow,b,c,P.leaving(g)))
