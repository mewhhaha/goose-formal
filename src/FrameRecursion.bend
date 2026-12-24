import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as P
import ./CallResult.bend as Out
import ./Recursion.bend as Rec

# The lemmas of Recursion.bend on the rest of a caller, for queries that
# keep a row in a stack frame of their own while they call themselves.
def ended(f: W.Flow,+m: Nat,+visits: Nat,+room: Nat) -> {W.apart_run(W.End{},f,m,visits,room) == f : W.Flow}:
  match f:
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Fork{_,_,_}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code,+b: Bool,+yes: W.Flow,+no: W.Flow,+m: Nat,+visits: Nat,+room: Nat) ->
  {W.apart_run(code,W.Fork{b,yes,no},m,visits,room) == W.Fork{b,W.apart_run(code,yes,m,visits,room),W.apart_run(code,no,m,visits,room)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,W.apart_run(W.End{},yes,m,visits,room),yes,ended(yes,m,visits,room)) :
        {W.Fork{b,yes,no} == W.Fork{b,_,W.apart_run(W.End{},no,m,visits,room)} : W.Flow}
      %Equal.sym(W.Flow,W.apart_run(W.End{},no,m,visits,room),no,ended(no,m,visits,room)) :
        {W.Fork{b,yes,no} == W.Fork{b,yes,_} : W.Flow}
      {==}
    case W.Step{_,_}: {==}
    case W.Loop{_,_}: {==}
    case W.Block{_,_}: {==}
    case W.If32{_,_,_}: {==}
    case W.If64{_,_,_}: {==}
    case W.IfVoid{_,_}: {==}
    case W.IfElse{_,_,_}: {==}
    case W.Call{_,_,_,_}: {==}

def through(+code: W.Code,+f: W.Flow,+m: Nat,+visits: Nat,+room: Nat) ->
  Rec.Same(W.apart_run(code,f,m,visits,room),W.apart_run(code,P.path(f),m,visits,room)):
  match f:
    case W.Fork{True{},+yes,+no}:
      +whole : W.Flow = W.Fork{True{},yes,no}
      %Equal.sym(W.Flow,W.apart_run(code,whole,m,visits,room),W.Fork{True{},W.apart_run(code,yes,m,visits,room),W.apart_run(code,no,m,visits,room)},
        split(code,True{},yes,no,m,visits,room)) : {P.path(_) == P.path(W.apart_run(code,P.path(yes),m,visits,room)) : W.Flow}
      through(code,yes,m,visits,room)
    case W.Fork{False{},+yes,+no}:
      +whole : W.Flow = W.Fork{False{},yes,no}
      %Equal.sym(W.Flow,W.apart_run(code,whole,m,visits,room),W.Fork{False{},W.apart_run(code,yes,m,visits,room),W.apart_run(code,no,m,visits,room)},
        split(code,False{},yes,no,m,visits,room)) : {P.path(_) == P.path(W.apart_run(code,P.path(no),m,visits,room)) : W.Flow}
      through(code,no,m,visits,room)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def after(todo: Rec.Rest,f: W.Flow,+m: Nat,+visits: Nat,+room: Nat) -> W.Flow:
  match todo:
    case Rec.Then{c}: W.apart_run(c,f,m,visits,room)
    case Rec.Unblock{}: W.leave(f)
    case Rec.Keep{s}: W.restore(s,f)

def carry(todo: List<&2,Rec.Rest>,f: W.Flow,+m: Nat,+visits: Nat,+room: Nat) -> W.Flow:
  match todo:
    case Nil{}: f
    case x <> more: carry(more,after(x,f,m,visits,room),m,visits,room)

def selected(+x: Rec.Rest,+f: W.Flow,+m: Nat,+visits: Nat,+room: Nat) -> Rec.Same(after(x,f,m,visits,room),after(x,P.path(f),m,visits,room)):
  match x:
    case Rec.Then{c}: through(c,f,m,visits,room)
    case Rec.Unblock{}: P.leaving(f)
    case Rec.Keep{s}: Rec.restored(s,f)

def step(+x: Rec.Rest,+f: W.Flow,+g: W.Flow,+m: Nat,+visits: Nat,+room: Nat,ok: Rec.Same(f,g)) ->
  Rec.Same(after(x,f,m,visits,room),after(x,g,m,visits,room)):
  +a = P.path(after(x,f,m,visits,room))
  +b = P.path(after(x,g,m,visits,room))
  %Equal.sym(W.Flow,b,P.path(after(x,P.path(g),m,visits,room)),selected(x,g,m,visits,room)) : {a == _ : W.Flow}
  %ok : {a == P.path(after(x,_,m,visits,room)) : W.Flow}
  selected(x,f,m,visits,room)

def steps(todo: List<&2,Rec.Rest>,+f: W.Flow,+g: W.Flow,+m: Nat,+visits: Nat,+room: Nat,ok: Rec.Same(f,g)) ->
  Rec.Same(carry(todo,f,m,visits,room),carry(todo,g,m,visits,room)):
  match todo:
    case Nil{}: ok
    case +x <> more: steps(more,after(x,f,m,visits,room),after(x,g,m,visits,room),m,visits,room,step(x,f,g,m,visits,room,ok))

# The caller gets its frame back on the path that the call took.
def given_back(+c: W.State,f: W.Flow) -> Rec.Same(W.give_back(c,f),W.give_back(c,P.path(f))):
  match f:
    case W.Fork{True{},yes,no}: given_back(c,yes)
    case W.Fork{False{},yes,no}: given_back(c,no)
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def back(+c: W.State,+r: Rec.Reply,+ls: W.Locals) -> W.Flow:
  W.give_back(c,Rec.back(r,ls))

def resumed(+c: W.State,+f: W.Flow,+g: W.Flow,ok: Rec.Same(f,g)) -> Rec.Same(W.give_back(c,f),W.give_back(c,g)):
  +a = P.path(W.give_back(c,f))
  %Equal.sym(W.Flow,P.path(W.give_back(c,g)),P.path(W.give_back(c,P.path(g))),given_back(c,g)) : {a == _ : W.Flow}
  %ok : {a == P.path(W.give_back(c,_)) : W.Flow}
  given_back(c,f)

# The rest of a caller, given the reply of the nested call.
def passes(+root: Bool,+todo: List<&2,Rec.Rest>,+c: W.State,+f: W.Flow,+ls: W.Locals,+r: Rec.Reply,+m: Nat,+visits: Nat,+room: Nat,+v: S.Value,
           ok: {Out.exact(f) == Rec.of(r) : S.Value},then: {Rec.see(root,carry(todo,back(c,r,ls),m,visits,room)) == v : S.Value}) ->
  {Rec.see(root,carry(todo,W.give_back(c,W.resume(f,ls)),m,visits,room)) == v : S.Value}:
  %then : {Rec.see(root,carry(todo,W.give_back(c,W.resume(f,ls)),m,visits,room)) == _ : S.Value}
  Rec.alike(root,carry(todo,W.give_back(c,W.resume(f,ls)),m,visits,room),carry(todo,back(c,r,ls),m,visits,room),
    steps(todo,W.give_back(c,W.resume(f,ls)),back(c,r,ls),m,visits,room,
      resumed(c,W.resume(f,ls),Rec.back(r,ls),
        Rec.resumed(r,f,ls,%ok : Out.Returns(_,ls,W.EmptyStack{},P.path(W.resume(f,ls))) Out.resume(f,ls,W.EmptyStack{})))))

# Each round of a loop stands in its own blocks, most with nothing after
# them, see Rec.trim.
def nothing(f: W.Flow,+m: Nat,+visits: Nat,+room: Nat) -> Rec.Same(W.apart_run(W.End{},f,m,visits,room),f):
  match f:
    case W.Fork{+b,yes,no}: {==}
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def trims(todo: List<&2,Rec.Rest>,+f: W.Flow,+g: W.Flow,+m: Nat,+visits: Nat,+room: Nat,+ok: Rec.Same(f,g)) ->
  Rec.Same(carry(todo,f,m,visits,room),carry(Rec.trim(todo),g,m,visits,room)):
  match todo:
    case Nil{}: ok
    case Rec.Then{W.End{}} <> more:
      trims(more,W.apart_run(W.End{},f,m,visits,room),g,m,visits,room,
        Equal.trans(W.Flow,P.path(W.apart_run(W.End{},f,m,visits,room)),P.path(f),P.path(g),nothing(f,m,visits,room),ok))
    case Rec.Then{W.Step{+a,+b}} <> more:
      trims(more,W.apart_run(W.Step{a,b},f,m,visits,room),W.apart_run(W.Step{a,b},g,m,visits,room),m,visits,room,step(Rec.Then{W.Step{a,b}},f,g,m,visits,room,ok))
    case Rec.Then{W.Block{+a,+b}} <> more:
      trims(more,W.apart_run(W.Block{a,b},f,m,visits,room),W.apart_run(W.Block{a,b},g,m,visits,room),m,visits,room,step(Rec.Then{W.Block{a,b}},f,g,m,visits,room,ok))
    case Rec.Then{W.Loop{+a,+b}} <> more:
      trims(more,W.apart_run(W.Loop{a,b},f,m,visits,room),W.apart_run(W.Loop{a,b},g,m,visits,room),m,visits,room,step(Rec.Then{W.Loop{a,b}},f,g,m,visits,room,ok))
    case Rec.Then{W.Call{+a,+b,+c,+d}} <> more:
      trims(more,W.apart_run(W.Call{a,b,c,d},f,m,visits,room),W.apart_run(W.Call{a,b,c,d},g,m,visits,room),m,visits,room,step(Rec.Then{W.Call{a,b,c,d}},f,g,m,visits,room,ok))
    case Rec.Then{W.IfVoid{+a,+b}} <> more:
      trims(more,W.apart_run(W.IfVoid{a,b},f,m,visits,room),W.apart_run(W.IfVoid{a,b},g,m,visits,room),m,visits,room,step(Rec.Then{W.IfVoid{a,b}},f,g,m,visits,room,ok))
    case Rec.Then{W.IfElse{+a,+b,+c}} <> more:
      trims(more,W.apart_run(W.IfElse{a,b,c},f,m,visits,room),W.apart_run(W.IfElse{a,b,c},g,m,visits,room),m,visits,room,step(Rec.Then{W.IfElse{a,b,c}},f,g,m,visits,room,ok))
    case Rec.Then{W.If32{+a,+b,+c}} <> more:
      trims(more,W.apart_run(W.If32{a,b,c},f,m,visits,room),W.apart_run(W.If32{a,b,c},g,m,visits,room),m,visits,room,step(Rec.Then{W.If32{a,b,c}},f,g,m,visits,room,ok))
    case Rec.Then{W.If64{+a,+b,+c}} <> more:
      trims(more,W.apart_run(W.If64{a,b,c},f,m,visits,room),W.apart_run(W.If64{a,b,c},g,m,visits,room),m,visits,room,step(Rec.Then{W.If64{a,b,c}},f,g,m,visits,room,ok))
    case Rec.Unblock{} <> more:
      trims(more,W.leave(f),W.leave(g),m,visits,room,step(Rec.Unblock{},f,g,m,visits,room,ok))
    case Rec.Keep{+s} <> more:
      trims(more,W.restore(s,f),W.restore(s,g),m,visits,room,step(Rec.Keep{s},f,g,m,visits,room,ok))

def trimmed(+todo: List<&2,Rec.Rest>,+f: W.Flow,+r: Rec.Reply,+m: Nat,+visits: Nat,+room: Nat,ok: {Out.exact(carry(Rec.trim(todo),f,m,visits,room)) == Rec.of(r) : S.Value}) ->
  {Out.exact(carry(todo,f,m,visits,room)) == Rec.of(r) : S.Value}:
  %ok : {Out.exact(carry(todo,f,m,visits,room)) == _ : S.Value}
  Rec.alike(False{},carry(todo,f,m,visits,room),carry(Rec.trim(todo),f,m,visits,room),trims(todo,f,f,m,visits,room,{==}))
