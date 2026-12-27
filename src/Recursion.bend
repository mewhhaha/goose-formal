import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./ScalarCall.bend as A
import ./SelectedFlow.bend as P
import ./CallPath.bend as Path
import ./CallResult.bend as Out
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Residue.bend as R
import ./Arithmetic.bend as AR
import ./Positive.bend as Pos
import ./CloneDepth.bend as Depth
import ./LinkedGuard.bend as Link

# Lemmas for generated proofs about functions that call themselves. A
# nested call is one opaque reply, in the source and in the Wasm code.
type Reply is Data:
  Failed{}
  Truth{answer: Bool}
  Count{answer: Nat}
  # A constant such as -1, which the models keep by its bits.
  Edge{negative: Bool, bits: Nat}

def of(r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Truth{b}: S.bit(b)
    case Count{n}: S.word(n)
    case Edge{b,k}: S.boundary(b,k)

def bit(r: Maybe<&2,Bool>) -> Reply:
  match r:
    case Some{b}: Truth{b}
    case None{}: Failed{}

# The same for a query that answers a number.
def number(v: S.Value) -> Maybe<&2,Nat>:
  match v:
    case S.Good{S.Word{n}}: Some{n}
    case _: None{}

def count(r: Maybe<&2,Nat>) -> Reply:
  match r:
    case Some{n}: Count{n}
    case None{}: Failed{}

# The same for a query that can also answer such a constant.
type Numeral is Data:
  Exactly{answer: Nat}
  Constant{negative: Bool, bits: Nat}

def numeral(v: S.Value) -> Maybe<&2,Numeral>:
  match v:
    case S.Good{S.Word{n}}: Some{Exactly{n}}
    case S.Good{S.Limit{b,k}}: Some{Constant{b,k}}
    case _: None{}

def counted(r: Maybe<&2,Numeral>) -> Reply:
  match r:
    case Some{Exactly{n}}: Count{n}
    case Some{Constant{b,k}}: Edge{b,k}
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

# Both values are the same answer.
def matches(a: Bool,b: Bool) -> Bool:
  match a b:
    case True{} True{}: True{}
    case False{} False{}: True{}
    case True{} False{}: False{}
    case False{} True{}: False{}

def says(+a: Bool,v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: matches(a,b)
    case _: False{}

def agreed(a: S.Value,b: S.Value) -> Bool:
  match a:
    case S.Good{S.Bit{x}}: says(x,b)
    case _: False{}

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

def is_word(v: S.Value) -> Bool:
  match v:
    case S.Fault{}: True{}
    case S.Good{S.Word{_}}: True{}
    case _: False{}

def kept_word(v: S.Value,ok: Yes(is_word(v))) -> {of(count(number(v))) == v : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Bit{+a}}: Empty.absurd({S.Fault{} == S.Good{S.Bit{a}} : S.Value},never(ok))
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

def is_numeral(v: S.Value) -> Bool:
  match v:
    case S.Fault{}: True{}
    case S.Good{S.Word{_}}: True{}
    case S.Good{S.Limit{_,_}}: True{}
    case _: False{}

def kept_numeral(v: S.Value,ok: Yes(is_numeral(v))) -> {of(counted(numeral(v))) == v : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{S.Word{_}}: {==}
    case S.Good{S.Bit{+a}}: Empty.absurd({S.Fault{} == S.Good{S.Bit{a}} : S.Value},never(ok))
    case S.Good{S.Limit{_,_}}: {==}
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
    case Count{n}: W.Run{ls,W.Push{W.Long{n},W.EmptyStack{}},W.Plain{W.Saved{}}}
    case Edge{b,k}: W.Run{ls,W.Push{W.Limit{b,k},W.EmptyStack{}},W.Plain{W.Saved{}}}

def resumed(r: Reply,+f: W.Flow,+ls: W.Locals,ok: Out.Returns(of(r),ls,W.EmptyStack{},P.path(W.resume(f,ls)))) ->
  Same(W.resume(f,ls),back(r,ls)):
  match r:
    case Failed{}: ok
    case Truth{_}: ok
    case Count{_}: ok
    case Edge{_,_}: ok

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

# The two parts of an entry condition `a && rest`.
def first_part(+a: Bool,+rest: S.Value,ok: {S.choose(S.bit(a),rest,S.bit(False{})) == S.bit(True{}) : S.Value}) -> Yes(a):
  match a:
    case True{}: {==}
    case False{}: holds(False{},ok)

def last_part(+a: Bool,+rest: S.Value,ok: {S.choose(S.bit(a),rest,S.bit(False{})) == S.bit(True{}) : S.Value}) ->
  {rest == S.bit(True{}) : S.Value}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({rest == S.bit(True{}) : S.Value},never(holds(False{},ok)))

def matched(a: Bool,b: Bool,ok: Yes(matches(a,b))) -> {S.bit(a) == S.bit(b) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case False{} False{}: {==}
    case True{} False{}: Empty.absurd({S.bit(True{}) == S.bit(False{}) : S.Value},never(ok))
    case False{} True{}: Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},never(ok))

def said_same(+x: Bool,v: S.Value,ok: Yes(says(x,v))) -> {S.bit(x) == v : S.Value}:
  match v:
    case S.Good{S.Bit{+b}}: matched(x,b,ok)
    case S.Fault{}: Empty.absurd({S.bit(x) == S.Fault{} : S.Value},never(ok))
    case S.Good{S.Word{+a}}: Empty.absurd({S.bit(x) == S.Good{S.Word{a}} : S.Value},never(ok))
    case S.Good{S.Limit{+a,+b}}: Empty.absurd({S.bit(x) == S.Good{S.Limit{a,b}} : S.Value},never(ok))
    case S.Good{S.Power{+a}}: Empty.absurd({S.bit(x) == S.Good{S.Power{a}} : S.Value},never(ok))
    case S.Good{S.Flags{+a}}: Empty.absurd({S.bit(x) == S.Good{S.Flags{a}} : S.Value},never(ok))
    case S.Good{S.Int{+a,+b}}: Empty.absurd({S.bit(x) == S.Good{S.Int{a,b}} : S.Value},never(ok))
    case S.Good{S.Float{+a,+b}}: Empty.absurd({S.bit(x) == S.Good{S.Float{a,b}} : S.Value},never(ok))
    case S.Good{S.View{+a,+b,+c}}: Empty.absurd({S.bit(x) == S.Good{S.View{a,b,c}} : S.Value},never(ok))
    case S.Good{S.Pair{+a,+b}}: Empty.absurd({S.bit(x) == S.Good{S.Pair{a,b}} : S.Value},never(ok))
    case S.Good{S.Buffer{+a,+b}}: Empty.absurd({S.bit(x) == S.Good{S.Buffer{a,b}} : S.Value},never(ok))
    case S.Good{S.Table{+a}}: Empty.absurd({S.bit(x) == S.Good{S.Table{a}} : S.Value},never(ok))
    case S.Good{S.Row{+a}}: Empty.absurd({S.bit(x) == S.Good{S.Row{a}} : S.Value},never(ok))
    case S.Good{S.PendingRow{+a}}: Empty.absurd({S.bit(x) == S.Good{S.PendingRow{a}} : S.Value},never(ok))
    case S.Good{S.EmptyRecord{}}: Empty.absurd({S.bit(x) == S.Good{S.EmptyRecord{}} : S.Value},never(ok))
    case S.Good{S.Field{+a,+b,+c}}: Empty.absurd({S.bit(x) == S.Good{S.Field{a,b,c}} : S.Value},never(ok))

def agreed_same(v: S.Value,+w: S.Value,ok: Yes(agreed(v,w))) -> {v == w : S.Value}:
  match v:
    case S.Good{S.Bit{+x}}: said_same(x,w,ok)
    case S.Fault{}: Empty.absurd({S.Fault{} == w : S.Value},never(ok))
    case S.Good{S.Word{+a}}: Empty.absurd({S.Good{S.Word{a}} == w : S.Value},never(ok))
    case S.Good{S.Limit{+a,+b}}: Empty.absurd({S.Good{S.Limit{a,b}} == w : S.Value},never(ok))
    case S.Good{S.Power{+a}}: Empty.absurd({S.Good{S.Power{a}} == w : S.Value},never(ok))
    case S.Good{S.Flags{+a}}: Empty.absurd({S.Good{S.Flags{a}} == w : S.Value},never(ok))
    case S.Good{S.Int{+a,+b}}: Empty.absurd({S.Good{S.Int{a,b}} == w : S.Value},never(ok))
    case S.Good{S.Float{+a,+b}}: Empty.absurd({S.Good{S.Float{a,b}} == w : S.Value},never(ok))
    case S.Good{S.View{+a,+b,+c}}: Empty.absurd({S.Good{S.View{a,b,c}} == w : S.Value},never(ok))
    case S.Good{S.Pair{+a,+b}}: Empty.absurd({S.Good{S.Pair{a,b}} == w : S.Value},never(ok))
    case S.Good{S.Buffer{+a,+b}}: Empty.absurd({S.Good{S.Buffer{a,b}} == w : S.Value},never(ok))
    case S.Good{S.Table{+a}}: Empty.absurd({S.Good{S.Table{a}} == w : S.Value},never(ok))
    case S.Good{S.Row{+a}}: Empty.absurd({S.Good{S.Row{a}} == w : S.Value},never(ok))
    case S.Good{S.PendingRow{+a}}: Empty.absurd({S.Good{S.PendingRow{a}} == w : S.Value},never(ok))
    case S.Good{S.EmptyRecord{}}: Empty.absurd({S.Good{S.EmptyRecord{}} == w : S.Value},never(ok))
    case S.Good{S.Field{+a,+b,+c}}: Empty.absurd({S.Good{S.Field{a,b,c}} == w : S.Value},never(ok))

def present_bit(r: Maybe<&2,Bool>,ok: Yes(answered(of(bit(r))))) -> (&b: Bool -> {r == Some{b} : Maybe<&2,Bool>}):
  match r:
    case Some{+b}: (b,{==})
    case None{}: Empty.absurd((&b: Bool -> {None{} == Some{b} : Maybe<&2,Bool>}),never(ok))

# The answer itself, from its presence and its kind.
def given_bit(+v: S.Value,kind: Yes(is_bit(v)),ok: Yes(answered(v))) -> (&b: Bool -> {S.predicate(v) == Some{b} : Maybe<&2,Bool>}):
  present_bit(S.predicate(v),%Equal.sym(S.Value,of(bit(S.predicate(v))),v,kept_bit(v,kind)) : Yes(answered(_)) ok)

# The same for a query that answers a number.
def given_word(v: S.Value,kind: Yes(is_word(v)),ok: Yes(answered(v))) -> (&a: S.Atom -> {v == S.Good{a} : S.Value}):
  match v:
    case S.Good{+a}: (a,{==})
    case S.Fault{}: Empty.absurd((&a: S.Atom -> {S.Fault{} == S.Good{a} : S.Value}),never(ok))

def given_numeral(v: S.Value,kind: Yes(is_numeral(v)),ok: Yes(answered(v))) -> (&a: S.Atom -> {v == S.Good{a} : S.Value}):
  match v:
    case S.Good{+a}: (a,{==})
    case S.Fault{}: Empty.absurd((&a: S.Atom -> {S.Fault{} == S.Good{a} : S.Value}),never(ok))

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

# The locals of a loop are open. What each round leaves the same of them
# is a chain of single locals, which these lemmas read.
def item(i: Nat,ls: W.Locals) -> W.Slot:
  match i ls:
    case 0n W.SetAt{_,v,_}: v
    case 1n+i W.SetAt{_,_,ls}: item(i,ls)
    case _ _: W.Unknown{}

def under(n: Nat,ls: W.Locals) -> W.Locals:
  match n ls:
    case 1n+n W.SetAt{_,_,ls}: under(n,ls)
    case _ ls: ls

def slot(+i: Nat,+xs: W.Locals,+ys: W.Locals,ok: {xs == ys : W.Locals}) -> {item(i,xs) == item(i,ys) : W.Slot}:
  %ok : {item(i,xs) == item(i,_) : W.Slot}
  {==}

def below(+n: Nat,+xs: W.Locals,+ys: W.Locals,ok: {xs == ys : W.Locals}) -> {under(n,xs) == under(n,ys) : W.Locals}:
  %ok : {under(n,xs) == under(n,_) : W.Locals}
  {==}

# Each round of a loop stands in its own blocks, most with nothing after
# them. Without those, every round leaves the same work to the caller.
def nothing(f: W.Flow,+m: Nat,+visits: Nat) -> Same(W.limited(W.End{},f,m,visits),f):
  match f:
    case W.Fork{+b,yes,no}: {==}
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def trim(todo: List<&2,Rest>) -> List<&2,Rest>:
  match todo:
    case Nil{}: Nil{}
    case Then{W.End{}} <> more: trim(more)
    case x <> more: x <> trim(more)

def trims(todo: List<&2,Rest>,+f: W.Flow,+g: W.Flow,+m: Nat,+visits: Nat,+ok: Same(f,g)) ->
  Same(carry(todo,f,m,visits),carry(trim(todo),g,m,visits)):
  match todo:
    case Nil{}: ok
    case Then{W.End{}} <> more:
      trims(more,W.limited(W.End{},f,m,visits),g,m,visits,
        Equal.trans(W.Flow,P.path(W.limited(W.End{},f,m,visits)),P.path(f),P.path(g),nothing(f,m,visits),ok))
    case Then{W.Step{+a,+b}} <> more:
      trims(more,W.limited(W.Step{a,b},f,m,visits),W.limited(W.Step{a,b},g,m,visits),m,visits,step(Then{W.Step{a,b}},f,g,m,visits,ok))
    case Then{W.Block{+a,+b}} <> more:
      trims(more,W.limited(W.Block{a,b},f,m,visits),W.limited(W.Block{a,b},g,m,visits),m,visits,step(Then{W.Block{a,b}},f,g,m,visits,ok))
    case Then{W.Loop{+a,+b}} <> more:
      trims(more,W.limited(W.Loop{a,b},f,m,visits),W.limited(W.Loop{a,b},g,m,visits),m,visits,step(Then{W.Loop{a,b}},f,g,m,visits,ok))
    case Then{W.Call{+a,+b,+c,+d}} <> more:
      trims(more,W.limited(W.Call{a,b,c,d},f,m,visits),W.limited(W.Call{a,b,c,d},g,m,visits),m,visits,step(Then{W.Call{a,b,c,d}},f,g,m,visits,ok))
    case Then{W.IfVoid{+a,+b}} <> more:
      trims(more,W.limited(W.IfVoid{a,b},f,m,visits),W.limited(W.IfVoid{a,b},g,m,visits),m,visits,step(Then{W.IfVoid{a,b}},f,g,m,visits,ok))
    case Then{W.IfElse{+a,+b,+c}} <> more:
      trims(more,W.limited(W.IfElse{a,b,c},f,m,visits),W.limited(W.IfElse{a,b,c},g,m,visits),m,visits,step(Then{W.IfElse{a,b,c}},f,g,m,visits,ok))
    case Then{W.If32{+a,+b,+c}} <> more:
      trims(more,W.limited(W.If32{a,b,c},f,m,visits),W.limited(W.If32{a,b,c},g,m,visits),m,visits,step(Then{W.If32{a,b,c}},f,g,m,visits,ok))
    case Then{W.If64{+a,+b,+c}} <> more:
      trims(more,W.limited(W.If64{a,b,c},f,m,visits),W.limited(W.If64{a,b,c},g,m,visits),m,visits,step(Then{W.If64{a,b,c}},f,g,m,visits,ok))
    case Unblock{} <> more:
      trims(more,W.leave(f),W.leave(g),m,visits,step(Unblock{},f,g,m,visits,ok))
    case Keep{+s} <> more:
      trims(more,W.restore(s,f),W.restore(s,g),m,visits,step(Keep{s},f,g,m,visits,ok))

def trimmed(+todo: List<&2,Rest>,+f: W.Flow,+r: Reply,+m: Nat,+visits: Nat,ok: {Out.exact(carry(trim(todo),f,m,visits)) == of(r) : S.Value}) ->
  {Out.exact(carry(todo,f,m,visits)) == of(r) : S.Value}:
  %ok : {Out.exact(carry(todo,f,m,visits)) == _ : S.Value}
  alike(False{},carry(todo,f,m,visits),carry(trim(todo),f,m,visits),trims(todo,f,f,m,visits,{==}))

# A flow that holds a reply shows the same reply to the entry.
def is_reply(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Word{_}}: True{}
    case S.Good{S.Limit{_,_}}: True{}
    case v: is_bit(v)

def reply_of(r: Reply) -> Yes(is_reply(of(r))):
  match r:
    case Failed{}: {==}
    case Truth{_}: {==}
    case Count{_}: {==}
    case Edge{_,_}: {==}

def reply_like(+v: S.Value,+r: Reply,ok: {v == of(r) : S.Value}) -> Yes(is_reply(v)):
  %Equal.sym(S.Value,v,of(r),ok) : Yes(is_reply(_))
  reply_of(r)

def Shows(f: W.Flow,r: Reply) -> Data:
  {W.observe(f) == of(r) : S.Value}

def unlike(+f: W.Flow,+r: Reply,ok: {Out.unknown() == of(r) : S.Value}) -> Shows(f,r):
  Empty.absurd(Shows(f,r),never(reply_like(Out.unknown(),r,ok)))

def cells(x: A.Cell,sp: A.Cell,+ls: W.Locals) -> W.Flow:
  W.Run{ls,W.Push{A.slot(x),W.EmptyStack{}},W.Plain{A.slot(sp)}}

def shown_cells(x: A.Cell,sp: A.Cell,+ls: W.Locals,+r: Reply,ok: {Out.result(x,sp) == of(r) : S.Value}) -> Shows(cells(x,sp,ls),r):
  match x sp:
    case A.Integer{+n} A.Integer{+n2}: unlike(cells(A.Integer{n},A.Integer{n2},ls),r,ok)
    case A.Integer{+n} A.Boolean{+b2}: unlike(cells(A.Integer{n},A.Boolean{b2},ls),r,ok)
    case A.Integer{_} A.Pointer{}: ok
    case A.Integer{+n} A.Edge{+k2,+j2}: unlike(cells(A.Integer{n},A.Edge{k2,j2},ls),r,ok)
    case A.Integer{+n} A.Other{+s2}: unlike(cells(A.Integer{n},A.Other{s2},ls),r,ok)
    case A.Boolean{+b} A.Integer{+n2}: unlike(cells(A.Boolean{b},A.Integer{n2},ls),r,ok)
    case A.Boolean{+b} A.Boolean{+b2}: unlike(cells(A.Boolean{b},A.Boolean{b2},ls),r,ok)
    case A.Boolean{_} A.Pointer{}: ok
    case A.Boolean{+b} A.Edge{+k2,+j2}: unlike(cells(A.Boolean{b},A.Edge{k2,j2},ls),r,ok)
    case A.Boolean{+b} A.Other{+s2}: unlike(cells(A.Boolean{b},A.Other{s2},ls),r,ok)
    case A.Pointer{} A.Integer{+n2}: unlike(cells(A.Pointer{},A.Integer{n2},ls),r,ok)
    case A.Pointer{} A.Boolean{+b2}: unlike(cells(A.Pointer{},A.Boolean{b2},ls),r,ok)
    case A.Pointer{} A.Pointer{}: unlike(cells(A.Pointer{},A.Pointer{},ls),r,ok)
    case A.Pointer{} A.Edge{+k2,+j2}: unlike(cells(A.Pointer{},A.Edge{k2,j2},ls),r,ok)
    case A.Pointer{} A.Other{+s2}: unlike(cells(A.Pointer{},A.Other{s2},ls),r,ok)
    case A.Edge{+k,+j} A.Integer{+n2}: unlike(cells(A.Edge{k,j},A.Integer{n2},ls),r,ok)
    case A.Edge{+k,+j} A.Boolean{+b2}: unlike(cells(A.Edge{k,j},A.Boolean{b2},ls),r,ok)
    case A.Edge{_,_} A.Pointer{}: ok
    case A.Edge{+k,+j} A.Edge{+k2,+j2}: unlike(cells(A.Edge{k,j},A.Edge{k2,j2},ls),r,ok)
    case A.Edge{+k,+j} A.Other{+s2}: unlike(cells(A.Edge{k,j},A.Other{s2},ls),r,ok)
    case A.Other{+s} A.Integer{+n2}: unlike(cells(A.Other{s},A.Integer{n2},ls),r,ok)
    case A.Other{+s} A.Boolean{+b2}: unlike(cells(A.Other{s},A.Boolean{b2},ls),r,ok)
    case A.Other{+s} A.Pointer{}: unlike(cells(A.Other{s},A.Pointer{},ls),r,ok)
    case A.Other{+s} A.Edge{+k2,+j2}: unlike(cells(A.Other{s},A.Edge{k2,j2},ls),r,ok)
    case A.Other{+s} A.Other{+s2}: unlike(cells(A.Other{s},A.Other{s2},ls),r,ok)

def outside(f: W.Flow,+r: Reply,ok: {Out.exact(f) == of(r) : S.Value}) -> {W.observe(f) == of(r) : S.Value}:
  match f:
    case W.Fork{True{},yes,no}: outside(yes,r,ok)
    case W.Fork{False{},yes,no}: outside(no,r,ok)
    case W.Trap{}: ok
    case W.Run{+ls,W.Push{+v,W.EmptyStack{}},W.Plain{+sp}}:
      %A.inverse(v) : {W.observe(W.Run{ls,W.Push{_,W.EmptyStack{}},W.Plain{sp}}) == of(r) : S.Value}
      %A.inverse(sp) : {W.observe(W.Run{ls,W.Push{A.slot(A.cell(v)),W.EmptyStack{}},W.Plain{_}}) == of(r) : S.Value}
      shown_cells(A.cell(v),A.cell(sp),ls,r,ok)
    case W.Run{+ls,W.EmptyStack{},+st}: unlike(W.Run{ls,W.EmptyStack{},st},r,ok)
    case W.Run{+ls,W.Push{+x,W.Push{+y,+more}},+st}: unlike(W.Run{ls,W.Push{x,W.Push{y,more}},st},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.FinalAppend{+a,+b,+c}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.FinalAppend{a,b,c}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Revising{+a,+b,+c,+d}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Revising{a,b,c,d}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Linking{+a,+b,+c,+d}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Linking{a,b,c,d}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Copying{+a,+b,+c}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Copying{a,b,c}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.WordFrame{+a,+b,+c}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.WordFrame{a,b,c}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Editing{+a,+b}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Editing{a,b}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Writing{+a,+b,+c,+d,+e,+g,+h}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Writing{a,b,c,d,e,g,h}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Borrowed{+a,+b,+c}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Borrowed{a,b,c}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Returning{+a,+b,+c,+d}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Returning{a,b,c,d}},r,ok)
    case W.Run{+ls,W.Push{+x,W.EmptyStack{}},W.Stores{+a,+b}}: unlike(W.Run{ls,W.Push{x,W.EmptyStack{}},W.Stores{a,b}},r,ok)
    case W.Jump{+a,+b,+c}: unlike(W.Jump{a,b,c},r,ok)
    case W.Exited{+a,+b}: unlike(W.Exited{a,b},r,ok)

# One round for each row, and one for the end of the loop.
def more(n: Nat) -> Nat:
  1n+n

# Budgets of an induction that never run out before what they bound.
def within(a: Nat,b: Nat) -> Bool:
  match a b:
    case 0n _: True{}
    case 1n+a 1n+b: within(a,b)
    case 1n+_ 0n: False{}

def within_same(n: Nat) -> Yes(within(n,n)):
  match n:
    case 0n: {==}
    case 1n+n: within_same(n)

def less(n: Nat,m: Nat,ok: Yes(within(1n+n,m))) -> Yes(within(n,m)):
  match n m:
    case 0n _: {==}
    case 1n+a 0n: ok
    case 1n+a 1n+b: less(a,b,ok)

def landed(at: S.Place) -> Bool:
  match at:
    case S.Found{_,_}: True{}
    case _: False{}

# What a condition on the paths from a row says about the row itself and
# about each of its routes, taken alone.
def present(at: S.Place) -> Bool:
  match at:
    case S.Missing{}: False{}
    case _: True{}

def gone(at: S.Place) -> Bool:
  match at:
    case S.Ended{}: True{}
    case _: False{}

def onward(+m: Nat,j: Nat,todo: List<&2,S.Route>,+es: List<&2,S.Route>,+r: S.Value,+i: Nat,+row: List<&2,Nat>) -> Bool:
  match j todo:
    case 0n S.Route{gate,steps,returns} <> _:
      S.walked(False{},m,es,es,r,S.depart(S.follows(gate,i,row),steps,r,returns,S.Found{i,row}))
    case 1n+j _ <> more: onward(m,j,more,es,r,i,row)
    case _ Nil{}: True{}

def leads(+m: Nat,+j: Nat,+es: List<&2,S.Route>,+r: S.Value,at: S.Place) -> Bool:
  match at:
    case S.Found{+i,+row}: onward(m,j,es,es,r,i,row)
    case _: True{}

def standing(n: Nat,todo: List<&2,S.Route>,+es: List<&2,S.Route>,+r: S.Value,at: S.Place,
             ok: Yes(S.walked(False{},n,todo,es,r,at))) -> Yes(present(at)):
  match n todo at:
    case _ _ S.Ended{}: {==}
    case _ _ S.Found{_,_}: {==}
    case 0n Nil{} S.Missing{}: ok
    case 1n+_ Nil{} S.Missing{}: ok
    case 0n S.Route{_,_,_} <> _ S.Missing{}: ok
    case 1n+_ S.Route{_,_,_} <> _ S.Missing{}: ok

def spent(todo: List<&2,S.Route>,+es: List<&2,S.Route>,+r: S.Value,at: S.Place,
          ok: Yes(S.walked(False{},0n,todo,es,r,at))) -> Yes(gone(at)):
  match todo at:
    case _ S.Ended{}: {==}
    case Nil{} S.Found{_,_}: ok
    case S.Route{_,_,_} <> _ S.Found{_,_}: ok
    case Nil{} S.Missing{}: ok
    case S.Route{_,_,_} <> _ S.Missing{}: ok

def left_of(a: Bool,b: Bool,ok: Yes(Bool.and(a,b))) -> Yes(a):
  match a:
    case True{}: {==}
    case False{}: ok

def right_of(a: Bool,b: Bool,ok: Yes(Bool.and(a,b))) -> Yes(b):
  match a:
    case True{}: ok
    case False{}: Empty.absurd(Yes(b),never(ok))

def leaving(j: Nat,+m: Nat,todo: List<&2,S.Route>,+es: List<&2,S.Route>,+r: S.Value,+i: Nat,+row: List<&2,Nat>,
            +ok: Yes(S.walked(False{},1n+m,todo,es,r,S.Found{i,row}))) -> Yes(onward(m,j,todo,es,r,i,row)):
  match j todo:
    case 0n Nil{}: {==}
    case 1n+_ Nil{}: {==}
    case 0n S.Route{+gate,+steps,+returns} <> +more:
      left_of(S.walked(False{},m,es,es,r,S.depart(S.follows(gate,i,row),steps,r,returns,S.Found{i,row})),
        S.walked(False{},1n+m,more,es,r,S.Found{i,row}),ok)
    case 1n+j S.Route{+gate,+steps,+returns} <> +more:
      leaving(j,m,more,es,r,i,row,
        right_of(S.walked(False{},m,es,es,r,S.depart(S.follows(gate,i,row),steps,r,returns,S.Found{i,row})),
          S.walked(False{},1n+m,more,es,r,S.Found{i,row}),ok))

def led(+j: Nat,+m: Nat,+es: List<&2,S.Route>,+r: S.Value,at: S.Place,
        +ok: Yes(S.walked(False{},1n+m,es,es,r,at))) -> Yes(leads(m,j,es,r,at)):
  match at:
    case S.Ended{}: {==}
    case S.Missing{}: {==}
    case S.Found{+i,+row}: leaving(j,m,es,es,r,i,row,ok)

def apart(at: S.Place,on: Yes(landed(at)),off: Yes(gone(at))) -> Empty:
  match at:
    case S.Ended{}: never(on)
    case S.Missing{}: never(on)
    case S.Found{_,_}: never(off)

# A goal follows from some of the facts that a proof was given.
def some(xs: List<&2,Bool>) -> Bool:
  match xs:
    case Nil{}: False{}
    case x <> xs: unless(x,some(xs))

def chosen(keep: List<&2,Bool>,xs: List<&2,Bool>) -> List<&2,Bool>:
  match keep xs:
    case True{} <> keep x <> xs: x <> chosen(keep,xs)
    case False{} <> keep _ <> xs: chosen(keep,xs)
    case _ _: Nil{}

def picked(keep: List<&2,Bool>,xs: List<&2,Bool>,ok: Yes(some(chosen(keep,xs)))) -> Yes(some(xs)):
  match keep xs:
    case Nil{} Nil{}: ok
    case Nil{} x <> xs: Empty.absurd(Yes(some(x <> xs)),never(ok))
    case True{} <> _ Nil{}: ok
    case False{} <> _ Nil{}: ok
    case True{} <> _ True{} <> _: {==}
    case True{} <> keep False{} <> xs: picked(keep,xs,ok)
    case False{} <> _ True{} <> _: {==}
    case False{} <> keep False{} <> xs: picked(keep,xs,ok)

def truth(+b: Bool,ok: {True{} == b : Bool}) -> Yes(b):
  Equal.sym(Bool,True{},b,ok)

# A signed index that passed `0 <= i && i < n` is below n as a number too.
def upward(c: Cmp,ok: {True{} == Bool.not(Cmp.is_lt(c)) : Bool}) -> {True{} == Cmp.is_ge(c) : Bool}:
  match c:
    case LT{}: ok
    case EQ{}: {==}
    case GT{}: {==}

def short(c: Cmp,ok: {True{} == Bool.not(Cmp.is_ge(c)) : Bool}) -> {True{} == Cmp.is_lt(c) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: ok
    case GT{}: ok

# A link that was tested before it was widened.
def widened(+x: Nat,ok: {True{} == Bool.not(Cmp.is_lt(Z.compare32(x,0n))) : Bool}) ->
  {True{} == Bool.not(Cmp.is_lt(Z.compare(B.extend(31n,32n,x),0n))) : Bool}:
  %Link.zero(x) : {True{} == Bool.not(Cmp.is_lt(_)) : Bool}
  ok

def widened_link(+x: Nat,ok: {True{} == Cmp.is_ge(Z.compare32(x,0n)) : Bool}) ->
  {True{} == Cmp.is_ge(Z.compare(B.extend(31n,32n,x),0n)) : Bool}:
  %Link.zero(x) : {True{} == Cmp.is_ge(_) : Bool}
  ok

def inside_signs(a: Bool,b: Bool,+i: Nat,+n: Nat,up: {True{} == Cmp.is_ge(Z.order(a,False{},i,0n)) : Bool},
                 below: {True{} == Cmp.is_lt(Z.order(a,b,i,n)) : Bool}) -> {True{} == Cmp.is_lt(Nat.cmp(i,n)) : Bool}:
  match a b:
    case False{} False{}: below
    case False{} True{}: Empty.absurd({True{} == Cmp.is_lt(Nat.cmp(i,n)) : Bool},never(Equal.sym(Bool,True{},False{},below)))
    case True{} _: Empty.absurd({True{} == Cmp.is_lt(Nat.cmp(i,n)) : Bool},never(Equal.sym(Bool,True{},False{},up)))

def inside(+i: Nat,+n: Nat,up: {True{} == Cmp.is_ge(Z.compare(i,0n)) : Bool},below: {True{} == Cmp.is_lt(Z.compare(i,n)) : Bool}) ->
  {True{} == Cmp.is_lt(Nat.cmp(i,n)) : Bool}:
  inside_signs(Z.high(63n,i),Z.high(63n,n),i,n,up,below)

# A number that a nested call adds one to. It has to be a word, and
# below the limit of its test the sum is one again without an overflow.
def word_at(k: Nat,d: Nat) -> Bool:
  Nat.is_lt(d,Z.weight(k))

def shown_below(a: Nat,b: Nat,ok: Z.Below(a,b)) -> Yes(Nat.is_lt(a,b)):
  match a b:
    case _ 0n: Empty.absurd(Yes(Nat.is_lt(a,0n)),ok)
    case 0n 1n+_: {==}
    case 1n+i 1n+j: shown_below(i,j,ok)

def is_below(a: Nat,b: Nat,ok: Yes(Nat.is_lt(a,b))) -> Z.Below(a,b):
  match a b:
    case 0n 0n: never(ok)
    case 1n+_ 0n: never(ok)
    case 0n 1n+_: Unit{}
    case 1n+i 1n+j: is_below(i,j,ok)

def low_below(+k: Nat,+x: Nat) -> Z.Below(B.low(k,x),Z.weight(k)):
  %B.size(k,x) : Z.Below(B.value(B.digits(k,x)),Z.weight(_))
  B.bounded(B.digits(k,x))

def lowered_at(+k: Nat,+x: Nat) -> Yes(word_at(k,B.low(k,x))):
  shown_below(B.low(k,x),Z.weight(k),low_below(k,x))

def lowered(+x: Nat) -> Yes(word_at(64n,B.low(64n,x))):
  lowered_at(64n,x)

def summed_at(+k: Nat,+x: Nat,+y: Nat) -> Yes(word_at(k,S.sum(k,x,y))):
  %Equal.sym(Nat,S.sum(k,x,y),Nat.mod(Nat.add(x,y),Z.weight(k)),AR.addition(k,x,y)) : Yes(word_at(k,_))
  shown_below(Nat.mod(Nat.add(x,y),Z.weight(k)),Z.weight(k),R.fits(Z.mask(k),Nat.add(x,y)))

def summed(+x: Nat,+y: Nat) -> Yes(word_at(64n,S.sum(64n,x,y))):
  summed_at(64n,x,y)

def room_at(+c: Cmp,+safe: Bool,ok: {Cmp.is_gt(c) == False{} : Bool} -> {safe == True{} : Bool}) -> Yes(implies(Cmp.is_le(c),safe)):
  match c:
    case LT{}: ok({==})
    case EQ{}: ok({==})
    case GT{}: {==}

def word_below(+k: Nat,+d: Nat,ok: Yes(word_at(k,d))) -> Z.Below(d,Z.weight(k)):
  is_below(d,Z.weight(k),ok)

def small(+limit: Nat,fit: Z.Below(limit,Z.weight(8n))) -> Z.Below(limit,Z.weight(Nat.add(55n,8n))):
  Pos.widen(55n,8n,limit,fit)

# The bounds of a concrete limit are `small(limit,Unit{})`.
def room(+d: Nat,+limit: Nat,fit: Z.Below(limit,Z.weight(63n)) & Z.Below(limit,Z.weight(63n)),
         next: Z.Below(1n+limit,Z.weight(63n)),ok: Yes(word_at(64n,d))) ->
  Yes(implies(Cmp.is_le(Z.compare(d,limit)),S.safe(S.Plus{},63n,d,1n))):
  room_at(Z.compare(d,limit),S.safe(S.Plus{},63n,d,1n),
    open => Depth.valid_at(63n,d,limit,word_below(64n,d,ok),open,fit,small(1n,Unit{}),next))

# Two fields with equal values pass the same tests.
def equal_values(x: Nat,y: Nat,ok: {True{} == Cmp.is_eq(Nat.cmp(x,y)) : Bool}) -> {x == y : Nat}:
  match x y:
    case 0n 0n: {==}
    case 0n 1n+j: Empty.absurd({0n == 1n+j : Nat},%ok : Shown(Some{_}) Unit{})
    case 1n+i 0n: Empty.absurd({1n+i == 0n : Nat},%ok : Shown(Some{_}) Unit{})
    case 1n+ +i 1n+ +j: %equal_values(i,j,ok) : {1n+i == 1n+_ : Nat} {==}

def equal_test(+x: Nat,+y: Nat,+c: Nat,ok: {True{} == Cmp.is_eq(Nat.cmp(x,y)) : Bool}) ->
  {Cmp.is_eq(Nat.cmp(x,c)) == Cmp.is_eq(Nat.cmp(y,c)) : Bool}:
  %equal_values(x,y,ok) : {Cmp.is_eq(Nat.cmp(x,c)) == Cmp.is_eq(Nat.cmp(_,c)) : Bool}
  {==}

# The same facts about a path through two tables.
def tour_over(n: Nat,todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,+open: Bool) ->
  {True{} == S.toured(n,1n,0n,todo,hops,full,r,S.Ended{},open) : Bool}:
  match n todo:
    case 0n Nil{}: {==}
    case 0n S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 1n+_ Nil{}: {==}
    case 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _: {==}

def tour_lost(n: Nat,stage: Nat,f: Nat,todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,+open: Bool) ->
  {False{} == S.toured(n,stage,f,todo,hops,full,r,S.Missing{},open) : Bool}:
  match n stage f todo:
    case 0n 0n 0n Nil{}: {==}
    case 0n 0n 0n S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 0n 0n 1n+_ Nil{}: {==}
    case 0n 0n 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 0n 1n 0n Nil{}: {==}
    case 0n 1n 0n S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 0n 1n 1n+_ Nil{}: {==}
    case 0n 1n 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 0n 2n+_ 0n Nil{}: {==}
    case 0n 2n+_ 0n S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 0n 2n+_ 1n+_ Nil{}: {==}
    case 0n 2n+_ 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 1n+_ 0n 0n Nil{}: {==}
    case 1n+_ 0n 0n S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 1n+_ 0n 1n+_ Nil{}: {==}
    case 1n+_ 0n 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 1n+_ 1n 0n Nil{}: {==}
    case 1n+_ 1n 0n S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 1n+_ 1n 1n+_ Nil{}: {==}
    case 1n+_ 1n 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 1n+_ 2n+_ 0n Nil{}: {==}
    case 1n+_ 2n+_ 0n S.Hop{_,_,S.Route{_,_,_}} <> _: {==}
    case 1n+_ 2n+_ 1n+_ Nil{}: {==}
    case 1n+_ 2n+_ 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _: {==}

# The j-th hop, from a place that has the budgets 1n+m and g left.
def ahead(+m: Nat,stage: Nat,+g: Nat,j: Nat,todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,+i: Nat,+row: List<&2,Nat>,+open: Bool) -> Bool:
  match stage j todo:
    case 0n 0n S.Hop{second,into,S.Route{gate,steps,returns}} <> _:
      +next = S.depart(Bool.and(second,S.follows(gate,i,row)),steps,r,returns,S.Found{i,row})
      Bool.pick(Bool,into,S.toured(1n+m,0n,g,hops,hops,full,r,next,open),S.toured(m,1n,0n,hops,hops,full,r,next,open))
    case 1n 0n S.Hop{second,into,S.Route{gate,steps,returns}} <> _:
      +next = S.depart(Bool.and(Bool.not(second),S.follows(gate,i,row)),steps,r,returns,S.Found{i,row})
      Bool.pick(Bool,into,S.toured(1n+m,0n,full,hops,hops,full,r,next,open),S.toured(m,1n,0n,hops,hops,full,r,next,open))
    case +s 1n+j _ <> more: ahead(m,s,g,j,more,hops,full,r,i,row,open)
    case _ _ _: True{}

def hopping(+m: Nat,+stage: Nat,+g: Nat,+j: Nat,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,at: S.Place,+open: Bool) -> Bool:
  match at:
    case S.Found{+i,+row}: ahead(m,stage,g,j,hops,hops,full,r,i,row,open)
    case _: True{}

def tour_standing(stage: Nat,+m: Nat,f: Nat,todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,at: S.Place,+open: Bool,
                  ok: Yes(S.toured(1n+m,stage,f,todo,hops,full,r,at,open))) -> Yes(present(at)):
  match stage f todo at:
    case _ _ _ S.Ended{}: {==}
    case _ _ _ S.Found{_,_}: {==}
    case 0n 0n Nil{} S.Missing{}: ok
    case 0n 0n S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: ok
    case 0n 1n+_ Nil{} S.Missing{}: ok
    case 0n 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: ok
    case 1n 0n Nil{} S.Missing{}: ok
    case 1n 0n S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: ok
    case 1n 1n+_ Nil{} S.Missing{}: ok
    case 1n 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: ok
    case 2n+_ 0n Nil{} S.Missing{}: ok
    case 2n+_ 0n S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: ok
    case 2n+_ 1n+_ Nil{} S.Missing{}: ok
    case 2n+_ 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: ok

def tour_spent(todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,at: S.Place,
               ok: Yes(S.toured(0n,1n,0n,todo,hops,full,r,at,False{}))) -> Yes(gone(at)):
  match todo at:
    case _ S.Ended{}: {==}
    case Nil{} S.Found{_,_}: ok
    case S.Hop{_,_,S.Route{_,_,_}} <> _ S.Found{_,_}: ok
    case Nil{} S.Missing{}: ok
    case S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: ok

def outward(j: Nat,+m: Nat,todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,+i: Nat,+row: List<&2,Nat>,+open: Bool,
            +ok: Yes(S.toured(1n+m,1n,0n,todo,hops,full,r,S.Found{i,row},open))) -> Yes(ahead(m,1n,0n,j,todo,hops,full,r,i,row,open)):
  match j todo:
    case 0n Nil{}: {==}
    case 1n+_ Nil{}: {==}
    case 0n S.Hop{+second,+into,S.Route{+gate,+steps,+returns}} <> +more:
      left_of(ahead(m,1n,0n,0n,S.Hop{second,into,S.Route{gate,steps,returns}} <> more,hops,full,r,i,row,open),
        S.toured(1n+m,1n,0n,more,hops,full,r,S.Found{i,row},open),ok)
    case 1n+j S.Hop{+second,+into,S.Route{+gate,+steps,+returns}} <> +more:
      outward(j,m,more,hops,full,r,i,row,open,
        right_of(ahead(m,1n,0n,0n,S.Hop{second,into,S.Route{gate,steps,returns}} <> more,hops,full,r,i,row,open),
          S.toured(1n+m,1n,0n,more,hops,full,r,S.Found{i,row},open),ok))

def sideways(j: Nat,+m: Nat,+g: Nat,todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,+i: Nat,+row: List<&2,Nat>,+open: Bool,
             +ok: Yes(S.toured(1n+m,0n,1n+g,todo,hops,full,r,S.Found{i,row},open))) -> Yes(ahead(m,0n,g,j,todo,hops,full,r,i,row,open)):
  match j todo:
    case 0n Nil{}: {==}
    case 1n+_ Nil{}: {==}
    case 0n S.Hop{+second,+into,S.Route{+gate,+steps,+returns}} <> +more:
      left_of(ahead(m,0n,g,0n,S.Hop{second,into,S.Route{gate,steps,returns}} <> more,hops,full,r,i,row,open),
        S.toured(1n+m,0n,1n+g,more,hops,full,r,S.Found{i,row},open),ok)
    case 1n+j S.Hop{+second,+into,S.Route{+gate,+steps,+returns}} <> +more:
      sideways(j,m,g,more,hops,full,r,i,row,open,
        right_of(ahead(m,0n,g,0n,S.Hop{second,into,S.Route{gate,steps,returns}} <> more,hops,full,r,i,row,open),
          S.toured(1n+m,0n,1n+g,more,hops,full,r,S.Found{i,row},open),ok))

def hop_first(+j: Nat,+m: Nat,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,at: S.Place,+open: Bool,
              +ok: Yes(S.toured(1n+m,1n,0n,hops,hops,full,r,at,open))) -> Yes(hopping(m,1n,0n,j,hops,full,r,at,open)):
  match at:
    case S.Ended{}: {==}
    case S.Missing{}: {==}
    case S.Found{+i,+row}: outward(j,m,hops,hops,full,r,i,row,open,ok)

def hop_second(+j: Nat,+m: Nat,+g: Nat,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,at: S.Place,+open: Bool,
               +ok: Yes(S.toured(1n+m,0n,1n+g,hops,hops,full,r,at,open))) -> Yes(hopping(m,0n,g,j,hops,full,r,at,open)):
  match at:
    case S.Ended{}: {==}
    case S.Missing{}: {==}
    case S.Found{+i,+row}: sideways(j,m,g,hops,hops,full,r,i,row,open,ok)

# A loop without a visit left owes nothing, since its path cannot go on.
def past(+a: Bool,+b: Bool,ok: Yes(b)) -> Yes(implies(a,b)):
  match a:
    case True{}: ok
    case False{}: {==}

def idle(n: Nat,todo: List<&2,S.Hop>,+hops: List<&2,S.Hop>,+full: Nat,+r: S.Value,at: S.Place,+open: Bool,+b: Bool) ->
  Yes(implies(S.toured(n,0n,0n,todo,hops,full,r,at,open),b)):
  match n todo at:
    case 0n Nil{} S.Ended{}: {==}
    case 0n Nil{} S.Missing{}: {==}
    case 0n Nil{} S.Found{_,_}: {==}
    case 0n S.Hop{_,_,S.Route{_,_,_}} <> _ S.Ended{}: {==}
    case 0n S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: {==}
    case 0n S.Hop{_,_,S.Route{_,_,_}} <> _ S.Found{_,_}: {==}
    case 1n+_ Nil{} S.Ended{}: {==}
    case 1n+_ Nil{} S.Missing{}: {==}
    case 1n+_ Nil{} S.Found{_,_}: {==}
    case 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _ S.Ended{}: {==}
    case 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _ S.Missing{}: {==}
    case 1n+_ S.Hop{_,_,S.Route{_,_,_}} <> _ S.Found{_,_}: {==}
