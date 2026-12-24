import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Wasm.bend as W
import ./Bits.bend as B

# Proofs about a local record that is changed by one branch after the
# other. Each step keeps the code and the source behind it as variables,
# so the work grows with the number of branches, not with their paths.

# The code behind the block that contains the body, up to the result.
def finish(+rest: W.Code, f: W.Flow, +m: Nat, +budget: Nat) -> S.Value:
  W.observe_draft(W.draft_run(rest,W.restore(W.EmptyStack{},W.leave(f)),m,budget))

# Empty code changes nothing, whatever the flow turns out to be.
def ended(f: W.Flow, +m: Nat, +budget: Nat) -> {W.draft_run(W.End{},f,m,budget) == f : W.Flow}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Fork{a,b,c}: {==}
    case W.Trap{}: {==}

def shown(f: W.Flow, +m: Nat, +budget: Nat) ->
  {W.observe_draft(f) == W.observe_draft(W.draft_run(W.End{},f,m,budget)) : S.Value}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Fork{a,b,c}: {==}
    case W.Trap{}: {==}

def last(b: Bool, x: W.Flow, y: W.Flow, +m: Nat, +budget: Nat) ->
  {finish(W.End{},W.Fork{b,x,y},m,budget) == S.choose(S.bit(b),finish(W.End{},x,m,budget),finish(W.End{},y,m,budget)) : S.Value}:
  match b:
    case True{}: shown(W.restore(W.EmptyStack{},W.leave(x)),m,budget)
    case False{}: shown(W.restore(W.EmptyStack{},W.leave(y)),m,budget)

def through(+exit: W.Code, b: Bool, x: W.Flow, y: W.Flow, +m: Nat, +budget: Nat) ->
  {finish(exit,W.Fork{b,x,y},m,budget) == S.choose(S.bit(b),finish(exit,x,m,budget),finish(exit,y,m,budget)) : S.Value}:
  match exit:
    case W.End{}: last(b,x,y,m,budget)
    case W.Step{i,t}: {==}
    case W.Block{a,t}: {==}
    case W.Loop{a,t}: {==}
    case W.Call{i,n,b,t}: {==}
    case W.IfVoid{a,t}: {==}
    case W.IfElse{a,b,t}: {==}
    case W.If32{a,b,t}: {==}
    case W.If64{a,b,t}: {==}

# Both arms run the same code behind the branch.
def fork(+code: W.Code, +exit: W.Code, +b: Bool, +x: W.Flow, +y: W.Flow, +m: Nat, +budget: Nat) ->
  {finish(exit,W.draft_run(code,W.Fork{b,x,y},m,budget),m,budget) ==
   S.choose(S.bit(b),finish(exit,W.draft_run(code,x,m,budget),m,budget),finish(exit,W.draft_run(code,y,m,budget),m,budget)) : S.Value}:
  match code:
    case W.End{}:
      %Equal.sym(W.Flow,W.draft_run(W.End{},x,m,budget),x,ended(x,m,budget)) :
        {finish(exit,W.Fork{b,x,y},m,budget) == S.choose(S.bit(b),finish(exit,_,m,budget),finish(exit,W.draft_run(W.End{},y,m,budget),m,budget)) : S.Value}
      %Equal.sym(W.Flow,W.draft_run(W.End{},y,m,budget),y,ended(y,m,budget)) :
        {finish(exit,W.Fork{b,x,y},m,budget) == S.choose(S.bit(b),finish(exit,x,m,budget),finish(exit,_,m,budget)) : S.Value}
      through(exit,b,x,y,m,budget)
    case W.Step{+i,+t}: through(exit,b,W.draft_run(W.Step{i,t},x,m,budget),W.draft_run(W.Step{i,t},y,m,budget),m,budget)
    case W.Block{+a,+t}: through(exit,b,W.draft_run(W.Block{a,t},x,m,budget),W.draft_run(W.Block{a,t},y,m,budget),m,budget)
    case W.Loop{+a,+t}: through(exit,b,W.draft_run(W.Loop{a,t},x,m,budget),W.draft_run(W.Loop{a,t},y,m,budget),m,budget)
    case W.Call{+i,+n,+c,+t}: through(exit,b,W.draft_run(W.Call{i,n,c,t},x,m,budget),W.draft_run(W.Call{i,n,c,t},y,m,budget),m,budget)
    case W.IfVoid{+a,+t}: through(exit,b,W.draft_run(W.IfVoid{a,t},x,m,budget),W.draft_run(W.IfVoid{a,t},y,m,budget),m,budget)
    case W.IfElse{+a,+c,+t}: through(exit,b,W.draft_run(W.IfElse{a,c,t},x,m,budget),W.draft_run(W.IfElse{a,c,t},y,m,budget),m,budget)
    case W.If32{+a,+c,+t}: through(exit,b,W.draft_run(W.If32{a,c,t},x,m,budget),W.draft_run(W.If32{a,c,t},y,m,budget),m,budget)
    case W.If64{+a,+c,+t}: through(exit,b,W.draft_run(W.If64{a,c,t},x,m,budget),W.draft_run(W.If64{a,c,t},y,m,budget),m,budget)

# Every way through one statement, with the same code behind it. Decided
# checks disappear by conversion, and only the open branches remain.
def total(+code: W.Code, +exit: W.Code, f: W.Flow, +m: Nat, +budget: Nat) -> S.Value:
  match f:
    case W.Fork{b,x,y}: S.choose(S.bit(b),total(code,exit,x,m,budget),total(code,exit,y,m,budget))
    case other: finish(exit,W.draft_run(code,other,m,budget),m,budget)

def decide(b: Bool, -x: S.Value, -y: S.Value, -u: S.Value, -v: S.Value, yes: {x == u : S.Value}, no: {y == v : S.Value}) ->
  {S.choose(S.bit(b),x,y) == S.choose(S.bit(b),u,v) : S.Value}:
  match b:
    case True{}: yes
    case False{}: no

def spread(+code: W.Code, +exit: W.Code, f: W.Flow, +m: Nat, +budget: Nat) ->
  {finish(exit,W.draft_run(code,f,m,budget),m,budget) == total(code,exit,f,m,budget) : S.Value}:
  match f:
    case W.Run{a,b,c}: {==}
    case W.Jump{a,b,c}: {==}
    case W.Exited{a,b}: {==}
    case W.Trap{}: {==}
    case W.Fork{+b,+x,+y}:
      Equal.trans(S.Value,finish(exit,W.draft_run(code,W.Fork{b,x,y},m,budget),m,budget),
        S.choose(S.bit(b),finish(exit,W.draft_run(code,x,m,budget),m,budget),finish(exit,W.draft_run(code,y,m,budget),m,budget)),
        S.choose(S.bit(b),total(code,exit,x,m,budget),total(code,exit,y,m,budget)),
        fork(code,exit,b,x,y,m,budget),
        decide(b,finish(exit,W.draft_run(code,x,m,budget),m,budget),finish(exit,W.draft_run(code,y,m,budget),m,budget),
          total(code,exit,x,m,budget),total(code,exit,y,m,budget),
          spread(code,exit,x,m,budget),spread(code,exit,y,m,budget)))

# A 32-bit field holds a number or the constant -1.
type Held is Data:
  Natural{value: Nat}
  AllOnes{}

def slot(h: Held) -> W.Slot:
  match h:
    case Natural{n}: W.Full32{n}
    case AllOnes{}: W.AllOnes32{}

def atom(h: Held) -> S.Atom:
  match h:
    case Natural{n}: S.Word{n}
    case AllOnes{}: S.Flags{B.expand([127n,127n,127n,127n,15n],32n)}

def value(h: Held) -> S.Value:
  S.Good{atom(h)}

def held(h: Held) -> {W.scalar(slot(h)) == value(h) : S.Value}:
  match h:
    case Natural{n}: {==}
    case AllOnes{}: {==}
