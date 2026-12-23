import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./ScalarCall.bend as A
import ./SelectedFlow.bend as P
import ./CallPath.bend as Path
import ./CallResult.bend as Out

# Lemmas for generated proofs about functions that call themselves. A
# nested call is one opaque reply, in the source and in the Wasm code.
type Reply is Data:
  Failed{}
  Truth{answer: Bool}

def of(r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Truth{b}: S.bit(b)

def bit(r: Maybe<&2,Bool>) -> Reply:
  match r:
    case Some{b}: Truth{b}
    case None{}: Failed{}

# Totality and the kind of an answer as Booleans, so that a proof can
# split their parts.
def Yes(b: Bool) -> Data:
  {b == True{} : Bool}

def Flag(b: Bool) -> Type:
  match b:
    case True{}: Unit
    case False{}: Empty

def never(ok: Yes(False{})) -> Empty:
  %Equal.sym(Bool,False{},True{},ok) : Flag(_)
  Unit{}

def answered(v: S.Value) -> Bool:
  match v:
    case S.Good{_}: True{}
    case S.Fault{}: False{}

def is_bit(v: S.Value) -> Bool:
  match v:
    case S.Fault{}: True{}
    case S.Good{S.Bit{_}}: True{}
    case _: False{}

def kept_bit(v: S.Value,ok: Yes(is_bit(v))) -> {of(bit(S.predicate(v))) == v : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Bit{_}}: {==}
    case S.Good{S.Word{+a}}: Empty.absurd({S.Fault{} == S.Good{S.Word{a}} : S.Value},never(ok))
    case S.Good{S.Limit{+a,+b}}: Empty.absurd({S.Fault{} == S.Good{S.Limit{a,b}} : S.Value},never(ok))
    case S.Good{S.Power{+a}}: Empty.absurd({S.Fault{} == S.Good{S.Power{a}} : S.Value},never(ok))
    case S.Good{S.Flags{+a}}: Empty.absurd({S.Fault{} == S.Good{S.Flags{a}} : S.Value},never(ok))
    case S.Good{S.Int{+a,+b}}: Empty.absurd({S.Fault{} == S.Good{S.Int{a,b}} : S.Value},never(ok))
    case S.Good{S.Float{+a,+b}}: Empty.absurd({S.Fault{} == S.Good{S.Float{a,b}} : S.Value},never(ok))
    case S.Good{S.View{+a,+b,+c}}: Empty.absurd({S.Fault{} == S.Good{S.View{a,b,c}} : S.Value},never(ok))
    case S.Good{S.Pair{+a,+b}}: Empty.absurd({S.Fault{} == S.Good{S.Pair{a,b}} : S.Value},never(ok))
    case S.Good{S.Buffer{+a,+b}}: Empty.absurd({S.Fault{} == S.Good{S.Buffer{a,b}} : S.Value},never(ok))
    case S.Good{S.Table{+a}}: Empty.absurd({S.Fault{} == S.Good{S.Table{a}} : S.Value},never(ok))
    case S.Good{S.Row{+a}}: Empty.absurd({S.Fault{} == S.Good{S.Row{a}} : S.Value},never(ok))
    case S.Good{S.PendingRow{+a}}: Empty.absurd({S.Fault{} == S.Good{S.PendingRow{a}} : S.Value},never(ok))
    case S.Good{S.EmptyRecord{}}: Empty.absurd({S.Fault{} == S.Good{S.EmptyRecord{}} : S.Value},never(ok))
    case S.Good{S.Field{+a,+b,+c}}: Empty.absurd({S.Fault{} == S.Good{S.Field{a,b,c}} : S.Value},never(ok))

# What is left to do in the caller once a nested call returns, from the
# innermost block outwards.
type Rest is Data:
  Then{code: W.Code}
  Unblock{}
  Keep{stack: W.Stack}

def after(todo: Rest,f: W.Flow,+m: Nat,+visits: Nat) -> W.Flow:
  match todo:
    case Then{c}: W.limited(c,f,m,visits)
    case Unblock{}: W.leave(f)
    case Keep{s}: W.restore(s,f)

def carry(todo: List<&2,Rest>,f: W.Flow,+m: Nat,+visits: Nat) -> W.Flow:
  match todo:
    case Nil{}: f
    case x <> more: carry(more,after(x,f,m,visits),m,visits)

def Same(f: W.Flow,g: W.Flow) -> Data:
  {P.path(f) == P.path(g) : W.Flow}

def kept_paths(+s: W.Stack,f: W.Flow) -> {P.path(W.restore_paths(s,f)) == P.path(W.restore_paths(s,P.path(f))) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: kept_paths(s,yes)
    case W.Fork{False{},yes,no}: kept_paths(s,no)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def once(f: W.Flow) -> {P.path(f) == P.path(P.path(f)) : W.Flow}:
  match f:
    case W.Fork{True{},yes,no}: once(yes)
    case W.Fork{False{},yes,no}: once(no)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def restored(s: W.Stack,+f: W.Flow) -> {P.path(W.restore(s,f)) == P.path(W.restore(s,P.path(f))) : W.Flow}:
  match s:
    case W.EmptyStack{}: once(f)
    case W.Push{+v,+rest}: kept_paths(W.Push{v,rest},f)

def selected(+x: Rest,+f: W.Flow,+m: Nat,+visits: Nat) -> Same(after(x,f,m,visits),after(x,P.path(f),m,visits)):
  match x:
    case Then{c}: P.exec_at(c,f,m,visits,P.path(f),{==})
    case Unblock{}: P.leaving(f)
    case Keep{s}: restored(s,f)

def step(+x: Rest,+f: W.Flow,+g: W.Flow,+m: Nat,+visits: Nat,ok: Same(f,g)) -> Same(after(x,f,m,visits),after(x,g,m,visits)):
  +a = P.path(after(x,f,m,visits))
  +b = P.path(after(x,g,m,visits))
  %Equal.sym(W.Flow,b,P.path(after(x,P.path(g),m,visits)),selected(x,g,m,visits)) : {a == _ : W.Flow}
  %ok : {a == P.path(after(x,_,m,visits)) : W.Flow}
  selected(x,f,m,visits)

def steps(todo: List<&2,Rest>,+f: W.Flow,+g: W.Flow,+m: Nat,+visits: Nat,ok: Same(f,g)) ->
  Same(carry(todo,f,m,visits),carry(todo,g,m,visits)):
  match todo:
    case Nil{}: ok
    case +x <> more: steps(more,after(x,f,m,visits),after(x,g,m,visits),m,visits,step(x,f,g,m,visits,ok))

# The entry decodes its result with observe, a nested call with exact.
def see(root: Bool,f: W.Flow) -> S.Value:
  match root:
    case True{}: W.observe(f)
    case False{}: Out.exact(f)

def exactly(f: W.Flow) -> {Out.exact(f) == Out.exact(P.path(f)) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: exactly(yes)
    case W.Fork{False{},yes,no}: exactly(no)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def seen(root: Bool,+f: W.Flow) -> {see(root,f) == see(root,P.path(f)) : S.Value}:
  match root:
    case True{}: P.observe(f)
    case False{}: exactly(f)

def alike(+root: Bool,+f: W.Flow,+g: W.Flow,ok: Same(f,g)) -> {see(root,f) == see(root,g) : S.Value}:
  %Equal.sym(S.Value,see(root,g),see(root,P.path(g)),seen(root,g)) : {see(root,f) == _ : S.Value}
  %ok : {see(root,f) == see(root,_) : S.Value}
  seen(root,f)

# The caller goes on with the reply on its stack, or traps.
def back(r: Reply,+ls: W.Locals) -> W.Flow:
  match r:
    case Failed{}: W.Trap{}
    case Truth{b}: W.Run{ls,W.Push{W.Flag{b},W.EmptyStack{}},W.Plain{W.Saved{}}}

def resumed(r: Reply,+f: W.Flow,+ls: W.Locals,ok: Out.Returns(of(r),ls,W.EmptyStack{},P.path(W.resume(f,ls)))) ->
  Same(W.resume(f,ls),back(r,ls)):
  match r:
    case Failed{}: ok
    case Truth{_}: ok

def call(+root: Bool,+todo: List<&2,Rest>,+f: W.Flow,+ls: W.Locals,+r: Reply,+m: Nat,+visits: Nat,ok: {Out.exact(f) == of(r) : S.Value}) ->
  {see(root,carry(todo,W.resume(f,ls),m,visits)) == see(root,carry(todo,back(r,ls),m,visits)) : S.Value}:
  alike(root,carry(todo,W.resume(f,ls),m,visits),carry(todo,back(r,ls),m,visits),
    steps(todo,W.resume(f,ls),back(r,ls),m,visits,
      resumed(r,f,ls,%ok : Out.Returns(_,ls,W.EmptyStack{},P.path(W.resume(f,ls))) Out.resume(f,ls,W.EmptyStack{}))))

# The rest of a caller, given the reply of the nested call.
def passes(+root: Bool,+todo: List<&2,Rest>,+f: W.Flow,+ls: W.Locals,+r: Reply,+m: Nat,+visits: Nat,+v: S.Value,
           ok: {Out.exact(f) == of(r) : S.Value},then: {see(root,carry(todo,back(r,ls),m,visits)) == v : S.Value}) ->
  {see(root,carry(todo,W.resume(f,ls),m,visits)) == v : S.Value}:
  %then : {see(root,carry(todo,W.resume(f,ls),m,visits)) == _ : S.Value}
  call(root,todo,f,ls,r,m,visits,ok)

def implies(a: Bool,b: Bool) -> Bool:
  match a:
    case True{}: b
    case False{}: True{}

def meant(+a: Bool,+b: Bool,on: Yes(a),ok: Yes(implies(a,b))) -> Yes(b):
  match a:
    case True{}: ok
    case False{}: Empty.absurd(Yes(b),never(on))

# A goal, or else a broken promise about a nested call. The goal comes
# first, so that only the promises it needs are looked at.
def unless(a: Bool,b: Bool) -> Bool:
  match a:
    case True{}: True{}
    case False{}: b

def trust(+goal: Bool,+promise: Bool,+rest: Bool,on: Yes(promise),ok: Yes(unless(goal,unless(Bool.not(promise),rest)))) -> Yes(unless(goal,rest)):
  match goal promise:
    case True{} _: {==}
    case False{} True{}: ok
    case False{} False{}: Empty.absurd(Yes(rest),never(on))

def settled(+goal: Bool,ok: Yes(unless(goal,False{}))) -> Yes(goal):
  match goal:
    case True{}: {==}
    case False{}: ok

def Shown(r: Maybe<&2,Bool>) -> Type:
  match r:
    case Some{True{}}: Unit
    case _: Empty

def holds(+b: Bool,ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> Yes(b):
  match b:
    case True{}: {==}
    case False{}: Empty.absurd(Yes(False{}),%Equal.sym(S.Value,S.bit(False{}),S.bit(True{}),ok) : Shown(S.predicate(_)) Unit{})

def present_bit(r: Maybe<&2,Bool>,ok: Yes(answered(of(bit(r))))) -> (&b: Bool -> {r == Some{b} : Maybe<&2,Bool>}):
  match r:
    case Some{+b}: (b,{==})
    case None{}: Empty.absurd((&b: Bool -> {None{} == Some{b} : Maybe<&2,Bool>}),never(ok))

# The answer itself, from its presence and its kind.
def given_bit(+v: S.Value,kind: Yes(is_bit(v)),ok: Yes(answered(v))) -> (&b: Bool -> {S.predicate(v) == Some{b} : Maybe<&2,Bool>}):
  present_bit(S.predicate(v),%Equal.sym(S.Value,of(bit(S.predicate(v))),v,kept_bit(v,kind)) : Yes(answered(_)) ok)

# A route that has ended is served, and one without a row is not. The
# number of steps left may be open.
def over(+o: Bool,n: Nat,todo: List<&2,S.Route>,+es: List<&2,S.Route>,+r: S.Value) -> {True{} == S.walked(o,n,todo,es,r,S.Ended{}) : Bool}:
  match n todo:
    case 0n Nil{}: {==}
    case 0n S.Route{_,_,_} <> _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+_ S.Route{_,_,_} <> _: {==}

def lost(+o: Bool,n: Nat,todo: List<&2,S.Route>,+es: List<&2,S.Route>,+r: S.Value) -> {False{} == S.walked(o,n,todo,es,r,S.Missing{}) : Bool}:
  match n todo:
    case 0n Nil{}: {==}
    case 0n S.Route{_,_,_} <> _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+_ S.Route{_,_,_} <> _: {==}
