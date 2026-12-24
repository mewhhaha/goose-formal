import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./SelectedFlow.bend as P
import ./CallResult.bend as Out
import ./Recursion.bend as Rec

# The lemmas of src/Recursion.bend for a run with a limit for each loop. The
# caller of a recursive query goes on with its opaque reply.
def end(f: W.Flow, m: Nat, budget: Nat) -> {W.looped_within(W.End{},f,m,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{d,ls,s}: {==}
    case W.Exited{v,s}: {==}
    case W.Fork{b,x,y}: {==}
    case W.Trap{}: {==}

def split(+code: W.Code, +b: Bool, +yes: W.Flow, +no: W.Flow, +m: Nat, +budget: Nat) ->
  {W.looped_within(code,W.Fork{b,yes,no},m,budget) == W.Fork{b,W.looped_within(code,yes,m,budget),W.looped_within(code,no,m,budget)} : W.Flow}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,yes,W.looped_within(W.End{},yes,m,budget),Equal.sym(W.Flow,W.looped_within(W.End{},yes,m,budget),yes,end(yes,m,budget))) :
        {W.Fork{b,_,no} == W.Fork{b,W.looped_within(W.End{},yes,m,budget),W.looped_within(W.End{},no,m,budget)} : W.Flow}
      %end(no,m,budget) :
        {W.Fork{b,W.looped_within(W.End{},yes,m,budget),_} == W.Fork{b,W.looped_within(W.End{},yes,m,budget),W.looped_within(W.End{},no,m,budget)} : W.Flow}
      {==}
    case W.Step{op,tail}: {==}
    case W.Loop{body,tail}: {==}
    case W.Block{body,tail}: {==}
    case W.If32{a,b,c}: {==}
    case W.If64{a,b,c}: {==}
    case W.IfVoid{a,b}: {==}
    case W.IfElse{a,b,c}: {==}
    case W.Call{i,n,f,t}: {==}

def through(+code: W.Code, +f: W.Flow, +m: Nat, +budget: Nat) ->
  {P.path(W.looped_within(code,f,m,budget)) == P.path(W.looped_within(code,P.path(f),m,budget)) : W.Flow}:
  match f:
    case W.Fork{True{},+yes,+no}:
      +branch : W.Flow = W.Fork{True{},yes,no}
      %Equal.sym(W.Flow,W.looped_within(code,branch,m,budget),W.Fork{True{},W.looped_within(code,yes,m,budget),W.looped_within(code,no,m,budget)},
        split(code,True{},yes,no,m,budget)) : {P.path(_) == P.path(W.looped_within(code,P.path(yes),m,budget)) : W.Flow}
      through(code,yes,m,budget)
    case W.Fork{False{},+yes,+no}:
      +branch : W.Flow = W.Fork{False{},yes,no}
      %Equal.sym(W.Flow,W.looped_within(code,branch,m,budget),W.Fork{False{},W.looped_within(code,yes,m,budget),W.looped_within(code,no,m,budget)},
        split(code,False{},yes,no,m,budget)) : {P.path(_) == P.path(W.looped_within(code,P.path(no),m,budget)) : W.Flow}
      through(code,no,m,budget)
    case W.Run{locals,stack,state}: {==}
    case W.Jump{depth,locals,state}: {==}
    case W.Exited{value,state}: {==}
    case W.Trap{}: {==}

def after(todo: Rec.Rest,f: W.Flow,+m: Nat,+budget: Nat) -> W.Flow:
  match todo:
    case Rec.Then{c}: W.looped_within(c,f,m,budget)
    case Rec.Unblock{}: W.leave(f)
    case Rec.Keep{s}: W.restore(s,f)

def carry(todo: List<&2,Rec.Rest>,f: W.Flow,+m: Nat,+budget: Nat) -> W.Flow:
  match todo:
    case Nil{}: f
    case x <> more: carry(more,after(x,f,m,budget),m,budget)

def selected(+x: Rec.Rest,+f: W.Flow,+m: Nat,+budget: Nat) -> Rec.Same(after(x,f,m,budget),after(x,P.path(f),m,budget)):
  match x:
    case Rec.Then{c}: through(c,f,m,budget)
    case Rec.Unblock{}: P.leaving(f)
    case Rec.Keep{s}: Rec.restored(s,f)

def step(+x: Rec.Rest,+f: W.Flow,+g: W.Flow,+m: Nat,+budget: Nat,ok: Rec.Same(f,g)) -> Rec.Same(after(x,f,m,budget),after(x,g,m,budget)):
  +a = P.path(after(x,f,m,budget))
  +b = P.path(after(x,g,m,budget))
  %Equal.sym(W.Flow,b,P.path(after(x,P.path(g),m,budget)),selected(x,g,m,budget)) : {a == _ : W.Flow}
  %ok : {a == P.path(after(x,_,m,budget)) : W.Flow}
  selected(x,f,m,budget)

def steps(todo: List<&2,Rec.Rest>,+f: W.Flow,+g: W.Flow,+m: Nat,+budget: Nat,ok: Rec.Same(f,g)) ->
  Rec.Same(carry(todo,f,m,budget),carry(todo,g,m,budget)):
  match todo:
    case Nil{}: ok
    case +x <> more: steps(more,after(x,f,m,budget),after(x,g,m,budget),m,budget,step(x,f,g,m,budget,ok))

def call(+root: Bool,+todo: List<&2,Rec.Rest>,+f: W.Flow,+ls: W.Locals,+r: Rec.Reply,+m: Nat,+budget: Nat,ok: {Out.exact(f) == Rec.of(r) : S.Value}) ->
  {Rec.see(root,carry(todo,W.resume(f,ls),m,budget)) == Rec.see(root,carry(todo,Rec.back(r,ls),m,budget)) : S.Value}:
  Rec.alike(root,carry(todo,W.resume(f,ls),m,budget),carry(todo,Rec.back(r,ls),m,budget),
    steps(todo,W.resume(f,ls),Rec.back(r,ls),m,budget,
      Rec.resumed(r,f,ls,%ok : Out.Returns(_,ls,W.EmptyStack{},P.path(W.resume(f,ls))) Out.resume(f,ls,W.EmptyStack{}))))

def passes(+root: Bool,+todo: List<&2,Rec.Rest>,+f: W.Flow,+ls: W.Locals,+r: Rec.Reply,+m: Nat,+budget: Nat,+v: S.Value,
           ok: {Out.exact(f) == Rec.of(r) : S.Value},then: {Rec.see(root,carry(todo,Rec.back(r,ls),m,budget)) == v : S.Value}) ->
  {Rec.see(root,carry(todo,W.resume(f,ls),m,budget)) == v : S.Value}:
  %then : {Rec.see(root,carry(todo,W.resume(f,ls),m,budget)) == _ : S.Value}
  call(root,todo,f,ls,r,m,budget,ok)

def nothing(f: W.Flow,+m: Nat,+budget: Nat) -> Rec.Same(W.looped_within(W.End{},f,m,budget),f):
  match f:
    case W.Fork{+b,yes,no}: {==}
    case W.Run{_,_,_}: {==}
    case W.Jump{_,_,_}: {==}
    case W.Exited{_,_}: {==}
    case W.Trap{}: {==}

def trims(todo: List<&2,Rec.Rest>,+f: W.Flow,+g: W.Flow,+m: Nat,+budget: Nat,+ok: Rec.Same(f,g)) ->
  Rec.Same(carry(todo,f,m,budget),carry(Rec.trim(todo),g,m,budget)):
  match todo:
    case Nil{}: ok
    case Rec.Then{W.End{}} <> more:
      trims(more,W.looped_within(W.End{},f,m,budget),g,m,budget,
        Equal.trans(W.Flow,P.path(W.looped_within(W.End{},f,m,budget)),P.path(f),P.path(g),nothing(f,m,budget),ok))
    case Rec.Then{W.Step{+a,+b}} <> more:
      trims(more,W.looped_within(W.Step{a,b},f,m,budget),W.looped_within(W.Step{a,b},g,m,budget),m,budget,step(Rec.Then{W.Step{a,b}},f,g,m,budget,ok))
    case Rec.Then{W.Block{+a,+b}} <> more:
      trims(more,W.looped_within(W.Block{a,b},f,m,budget),W.looped_within(W.Block{a,b},g,m,budget),m,budget,step(Rec.Then{W.Block{a,b}},f,g,m,budget,ok))
    case Rec.Then{W.Loop{+a,+b}} <> more:
      trims(more,W.looped_within(W.Loop{a,b},f,m,budget),W.looped_within(W.Loop{a,b},g,m,budget),m,budget,step(Rec.Then{W.Loop{a,b}},f,g,m,budget,ok))
    case Rec.Then{W.Call{+a,+b,+c,+d}} <> more:
      trims(more,W.looped_within(W.Call{a,b,c,d},f,m,budget),W.looped_within(W.Call{a,b,c,d},g,m,budget),m,budget,step(Rec.Then{W.Call{a,b,c,d}},f,g,m,budget,ok))
    case Rec.Then{W.IfVoid{+a,+b}} <> more:
      trims(more,W.looped_within(W.IfVoid{a,b},f,m,budget),W.looped_within(W.IfVoid{a,b},g,m,budget),m,budget,step(Rec.Then{W.IfVoid{a,b}},f,g,m,budget,ok))
    case Rec.Then{W.IfElse{+a,+b,+c}} <> more:
      trims(more,W.looped_within(W.IfElse{a,b,c},f,m,budget),W.looped_within(W.IfElse{a,b,c},g,m,budget),m,budget,step(Rec.Then{W.IfElse{a,b,c}},f,g,m,budget,ok))
    case Rec.Then{W.If32{+a,+b,+c}} <> more:
      trims(more,W.looped_within(W.If32{a,b,c},f,m,budget),W.looped_within(W.If32{a,b,c},g,m,budget),m,budget,step(Rec.Then{W.If32{a,b,c}},f,g,m,budget,ok))
    case Rec.Then{W.If64{+a,+b,+c}} <> more:
      trims(more,W.looped_within(W.If64{a,b,c},f,m,budget),W.looped_within(W.If64{a,b,c},g,m,budget),m,budget,step(Rec.Then{W.If64{a,b,c}},f,g,m,budget,ok))
    case Rec.Unblock{} <> more:
      trims(more,W.leave(f),W.leave(g),m,budget,step(Rec.Unblock{},f,g,m,budget,ok))
    case Rec.Keep{+s} <> more:
      trims(more,W.restore(s,f),W.restore(s,g),m,budget,step(Rec.Keep{s},f,g,m,budget,ok))

def trimmed(+todo: List<&2,Rec.Rest>,+f: W.Flow,+r: Rec.Reply,+m: Nat,+budget: Nat,ok: {Out.exact(carry(Rec.trim(todo),f,m,budget)) == Rec.of(r) : S.Value}) ->
  {Out.exact(carry(todo,f,m,budget)) == Rec.of(r) : S.Value}:
  %ok : {Out.exact(carry(todo,f,m,budget)) == _ : S.Value}
  Rec.alike(False{},carry(todo,f,m,budget),carry(Rec.trim(todo),f,m,budget),trims(todo,f,f,m,budget,{==}))
