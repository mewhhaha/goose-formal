import Base
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Wasm.bend as W

# Rules that move a proof of a long body from one part to the next.
def run(code: W.Code, f: W.Flow, m: Nat, l: Nat, u: Nat) -> W.Flow: W.limited_in(code,f,m,l,u)

# Replace what runs before a tail by something with the same path.
def next(+tail: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, +l: Nat, +u: Nat, ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.limited_in(tail,f,m,l,u)) == F.path(W.limited_in(tail,g,m,l,u)) : W.Flow}:
  +a = F.path(W.limited_in(tail,f,m,l,u))
  +b = F.path(W.limited_in(tail,g,m,l,u))
  %Equal.sym(W.Flow,b,F.path(W.limited_in(tail,F.path(g),m,l,u)),F.through_limit(tail,g,m,u,l)) : {a == _ : W.Flow}
  %ok : {a == F.path(W.limited_in(tail,_,m,l,u)) : W.Flow}
  F.through_limit(tail,f,m,u,l)

def leaving(+f: W.Flow, +g: W.Flow, ok: {F.path(f) == F.path(g) : W.Flow}) -> {F.path(W.leave(f)) == F.path(W.leave(g)) : W.Flow}:
  +a = F.path(W.leave(f))
  %Equal.sym(W.Flow,F.path(W.leave(g)),F.path(W.leave(F.path(g))),F.leaving(g)) : {a == _ : W.Flow}
  F.leave(f,F.path(g),ok)

# The same for a nested block and the code after it.
def within(+tail: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, +l: Nat, +u: Nat, ok: {F.path(f) == F.path(g) : W.Flow}) ->
  {F.path(W.limited_in(tail,W.leave(f),m,l,u)) == F.path(W.limited_in(tail,W.leave(g),m,l,u)) : W.Flow}:
  next(tail,W.leave(f),W.leave(g),m,l,u,leaving(f,g,ok))

def enter(+body: W.Code, +tail: W.Code, +ls: W.Locals, +st: W.State, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(W.Block{body,tail},W.Run{ls,W.EmptyStack{},st},m,l,u)) ==
    F.path(W.limited_in(tail,W.leave(W.limited_in(body,W.Run{ls,W.EmptyStack{},st},m,l,u)),m,l,u)) : W.Flow}:
  {==}

def close(+tail: W.Code, +ls: W.Locals, +st: W.State, +m: Nat, +l: Nat, +u: Nat) ->
  {F.path(W.limited_in(tail,W.leave(W.limited_in(W.End{},W.Run{ls,W.EmptyStack{},st},m,l,u)),m,l,u)) ==
    F.path(W.limited_in(tail,W.Run{ls,W.EmptyStack{},st},m,l,u)) : W.Flow}:
  {==}
