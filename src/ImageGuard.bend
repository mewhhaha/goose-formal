import Base
import ./Goose.bend as G
import ./ImageCallFrame.bend as A
import ./ImageCalls.bend as I
import ./ImageGraph.bend as H
import ./ImageTypeCache.bend as K
import ./ImageTypeCapture.bend as Scope
import ./ImageTypeExpr.bend as E
import ./ImageTypeFrame.bend as F
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as V
import ./Semantics.bend as S
import ./SizeDecision.bend as J
import ./SizeGraph.bend as L

# cc_image_type behind the check that a caller inserts in front of it.
# The caller supplies the condition with its own slot numbers.
def guarded(pre: G.Expr) -> G.Expr:
  G.If{pre,A.program(),G.Abort{}}

def ranked(a: Bool,b: Bool) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b))

def both(+a: Bool,+b: Bool) -> {ranked(a,b) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def contract(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  E.either(E.guard(i,ys),ranked(L.allowed(xs,ys,i),H.allowed(xs,ys,i)))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {contract(xs,ys,i) == S.bit(V.allowed(xs,ys,i)) : S.Value}:
  +a = L.allowed(xs,ys,i)
  +b = H.allowed(xs,ys,i)
  +v = S.bit(V.allowed(xs,ys,i))
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),K.guard(i,ys)) :
    {E.either(_,ranked(a,b)) == v : S.Value}
  %Equal.sym(S.Value,ranked(a,b),S.bit(Bool.and(a,b)),both(a,b)) :
    {E.either(S.bit(X.outside(i,ys)),_) == v : S.Value}
  J.either(X.outside(i,ys),Bool.and(a,b))

def prepare(+code: G.Expr,+pre: G.Expr,+body: G.Expr,+env: G.Env,
            need: {G.needs_expansion(code,True{}) == True{} : Bool},
            child: {G.needs_expansion(body,True{}) == True{} : Bool},
            expand: {G.expand(pre,env) == pre : G.Expr},
            same: {code == G.If{pre,body,G.Abort{}} : G.Expr}) ->
  {G.prepare(code,env) == G.If{pre,G.prepare(body,env),G.Abort{}} : G.Expr}:
  %Equal.sym(Bool,G.needs_expansion(code,True{}),True{},need) :
    {Bool.pick(G.Expr,_,G.expand(code,env),code) == G.If{pre,G.prepare(body,env),G.Abort{}} : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(body,True{}),True{},child) :
    {G.expand(code,env) == G.If{pre,Bool.pick(G.Expr,_,G.expand(body,env),body),G.Abort{}} : G.Expr}
  %Equal.sym(G.Expr,code,G.If{pre,body,G.Abort{}},same) :
    {G.expand(_,env) == G.If{pre,G.expand(body,env),G.Abort{}} : G.Expr}
  %expand : {G.expand(G.If{pre,body,G.Abort{}},env) == G.If{_,G.expand(body,env),G.Abort{}} : G.Expr}
  {==}

# Open the checked call with its program and value opaque.
def opened(+code: G.Expr,+env: G.Env,+r: S.Value,ok: {G.eval(code,env,S.Exact{}) == r : S.Value}) ->
  {G.execute(G.prepare(code,env),env,S.Exact{}) == r : S.Value}:
  ok

def admit(+pre: G.Expr,+body: G.Expr,+env: G.Env,+a: Bool,+r: S.Value,
          check: {G.execute(pre,env,S.Exact{}) == S.bit(a) : S.Value},ok: {a == True{} : Bool},
          done: {G.execute(body,env,S.Exact{}) == r : S.Value}) ->
  {G.execute(G.If{pre,body,G.Abort{}},env,S.Exact{}) == r : S.Value}:
  +w = G.execute(body,env,S.Exact{})
  %Equal.sym(S.Value,G.execute(pre,env,S.Exact{}),S.bit(a),check) : {S.choose(_,w,S.Fault{}) == r : S.Value}
  %Equal.sym(Bool,a,True{},ok) : {S.choose(S.bit(_),w,S.Fault{}) == r : S.Value}
  done

def evaluate(+pre: G.Expr,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
             need: {G.needs_expansion(guarded(pre),True{}) == True{} : Bool},
             expand: {G.expand(pre,F.input(xs,ys,i,env)) == pre : G.Expr},
             check: {G.execute(pre,F.input(xs,ys,i,env),S.Exact{}) == contract(xs,ys,i) : S.Value},
             +ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {G.eval(guarded(pre),F.input(xs,ys,i,env),S.Exact{}) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  Scope.evaluate(guarded(pre),F.input(xs,ys,i,env),S.Exact{},
    G.If{pre,G.prepare(A.program(),F.input(xs,ys,i,env)),G.Abort{}},X.result(S.Exact{},xs,ys,i),
    prepare(guarded(pre),pre,A.program(),F.input(xs,ys,i,env),need,{==},expand,{==}),
    admit(pre,G.prepare(A.program(),F.input(xs,ys,i,env)),F.input(xs,ys,i,env),V.allowed(xs,ys,i),
      X.result(S.Exact{},xs,ys,i),
      Equal.trans(S.Value,G.execute(pre,F.input(xs,ys,i,env),S.Exact{}),contract(xs,ys,i),S.bit(V.allowed(xs,ys,i)),
        check,allowed(xs,ys,i)),ok,
      opened(A.program(),F.input(xs,ys,i,env),X.result(S.Exact{},xs,ys,i),I.exact(xs,ys,i,env,ok))))
