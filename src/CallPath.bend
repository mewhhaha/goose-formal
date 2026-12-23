import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./ScalarCall.bend as A
import ./SelectedFlow.bend as P

# A continuation may have to leave one or more labels before the
# selected return is observed. Preserve that selection at each step.
def continue(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {P.path(W.exec(code,f,m)) == P.path(W.exec(code,g,m)) : W.Flow}:
  +a = P.path(W.exec(code,f,m))
  +b = P.path(W.exec(code,g,m))
  +c = P.path(W.exec(code,P.path(g),m))
  Equal.trans(W.Flow,a,c,b,P.exec(code,f,m,P.path(g),ok),Equal.sym(W.Flow,b,c,P.through(code,g,m)))

def block(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {P.path(W.exec(code,W.leave(f),m)) == P.path(W.exec(code,W.leave(g),m)) : W.Flow}:
  +a = P.path(W.leave(f))
  +b = P.path(W.leave(g))
  +c = P.path(W.leave(P.path(g)))
  continue(code,W.leave(f),W.leave(g),m,Equal.trans(W.Flow,a,c,b,
    P.leave(f,P.path(g),ok),Equal.sym(W.Flow,b,c,P.leaving(g))))

def branch(+b: Bool, +yes: W.Flow, +f: W.Flow, +g: W.Flow, ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {P.path(W.Fork{b,yes,f}) == P.path(W.Fork{b,yes,g}) : W.Flow}:
  match b:
    case True{}: {==}
    case False{}: ok

def observe(+f: W.Flow, +g: W.Flow, ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {W.observe(f) == W.observe(g) : S.Value}:
  +a = W.observe(f)
  +b = W.observe(g)
  +c = W.observe(P.path(g))
  Equal.trans(S.Value,a,c,b,P.result(f,P.path(g),ok),Equal.sym(S.Value,b,c,P.observe(g)))

def result(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {W.observe(W.exec(code,W.leave(f),m)) == W.observe(W.exec(code,W.leave(g),m)) : S.Value}:
  observe(W.exec(code,W.leave(f),m),W.exec(code,W.leave(g),m),block(code,f,g,m,ok))

def call(+tail: W.Code, +f: W.Flow, +ls: W.Locals, +s: W.Stack, +m: Nat, +v: S.Atom,
         ok: {A.project(f) == S.Good{v} : S.Value}) ->
  {P.path(W.exec(tail,W.restore(s,W.resume(f,ls)),m)) == P.path(W.exec(tail,A.push(v,ls,s),m)) : W.Flow}:
  P.exec(tail,W.restore(s,W.resume(f,ls)),m,A.push(v,ls,s),A.call(f,ls,s,v,ok))

# The same step under a caller-specific bound on loop iterations.
def block_at(+code: W.Code, +f: W.Flow, +g: W.Flow, +m: Nat, +limit: Nat, ok: {P.path(f) == P.path(g) : W.Flow}) ->
  {P.path(W.limited(code,W.leave(f),m,limit)) == P.path(W.limited(code,W.leave(g),m,limit)) : W.Flow}:
  +a = P.path(W.leave(f))
  +b = P.path(W.leave(g))
  +c = P.path(W.leave(P.path(g)))
  +x = P.path(W.limited(code,W.leave(f),m,limit))
  +y = P.path(W.limited(code,W.leave(g),m,limit))
  +z = P.path(W.limited(code,b,m,limit))
  same = Equal.trans(W.Flow,a,c,b,P.leave(f,P.path(g),ok),Equal.sym(W.Flow,b,c,P.leaving(g)))
  Equal.trans(W.Flow,x,z,y,P.exec_at(code,W.leave(f),m,limit,b,same),
    Equal.sym(W.Flow,y,z,P.exec_at(code,W.leave(g),m,limit,b,{==})))
