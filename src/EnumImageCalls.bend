import Base
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./ImageTypeCache.bend as K
import ./ImageTypeFrame.bend as F
import ./ImageTypeTotal.bend as V
import ./ImageCallFrame.bend as A
import ./ImageCalls.bend as I
import ./ImageGraph.bend as H
import ./SizeGraph.bend as L
import ./SizeDecision.bend as J
import ./Token.bend as Token
import ./Goose.bend as G
import ./Contracts.bend as Contracts
import ./Requires.bend as Q
import ./Capture.bend as C
import ./EnumImageSource.bend as Z
import ./EnumImageTotal.bend as T
import ./ImageTypeCapture.bend as Scope

def tree() -> G.Expr:
  Contracts.enforce(C.tree(),Q.rules())

def precondition(rs: Contracts.Rules) -> G.Expr:
  match rs:
    case Contracts.CheckCall{target,pre,rest}: pre
    case _: G.Abort{}

def guarded() -> G.Expr:
  G.If{precondition(Q.rules()),A.program(),G.Abort{}}

def build(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.prepare(tree(),C.inputs(xs,ys,id)) == Z.caller(G.prepare(guarded(),F.input(xs,ys,S.bits64(id),C.inputs(xs,ys,id)))) : G.Expr}:
  Z.prepared(tree(),guarded(),C.inputs(xs,ys,id),F.input(xs,ys,S.bits64(id),C.inputs(xs,ys,id)),{==},{==},{==},{==},{==},{==})

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.execute(precondition(Q.rules()),F.input(xs,ys,i,env),S.Exact{}) == S.bit(V.allowed(xs,ys,i)) : S.Value}:
  +a = L.allowed(xs,ys,i)
  +b = H.allowed(xs,ys,i)
  +v = S.bit(V.allowed(xs,ys,i))
  %Equal.sym(S.Value,E.guard(i,ys),S.bit(X.outside(i,ys)),K.guard(i,ys)) :
    {E.either(_,T.ranked(a,b)) == v : S.Value}
  %Equal.sym(S.Value,T.ranked(a,b),S.bit(Bool.and(a,b)),T.both(a,b)) :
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

def outcome(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) -> S.Value:
  S.choose(S.bit(V.allowed(xs,ys,i)),G.eval(A.program(),F.input(xs,ys,i,env),S.Exact{}),S.Fault{})

def evaluate(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env) ->
  {G.eval(guarded(),F.input(xs,ys,i,env),S.Exact{}) == outcome(xs,ys,i,env) : S.Value}:
  +e = F.input(xs,ys,i,env)
  +p = precondition(Q.rules())
  +b : G.Expr = G.If{p,G.prepare(A.program(),e),G.Abort{}}
  Scope.evaluate(guarded(),e,S.Exact{},b,outcome(xs,ys,i,env),
    prepare(guarded(),p,A.program(),e,{==},{==},{==},{==}),
    (%allowed(xs,ys,i,env) : {G.execute(b,e,S.Exact{}) == S.choose(_,G.eval(A.program(),e,S.Exact{}),S.Fault{}) : S.Value} {==}))

def reached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
            +ok: {V.allowed(xs,ys,i) == True{} : Bool}) ->
  {outcome(xs,ys,i,env) == X.result(S.Exact{},xs,ys,i) : S.Value}:
  %Equal.sym(Bool,V.allowed(xs,ys,i),True{},ok) :
    {S.choose(S.bit(_),G.eval(A.program(),F.input(xs,ys,i,env),S.Exact{}),S.Fault{}) == X.result(S.Exact{},xs,ys,i) : S.Value}
  I.exact(xs,ys,i,env,ok)

def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: T.Allowed(xs,ys,id)) ->
  {Z.apply(xs,ys,S.bits64(id),outcome(xs,ys,S.bits64(id),C.inputs(xs,ys,id))) == Z.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +env = C.inputs(xs,ys,id)
  +yes = outcome(xs,ys,i,env)
  +no = X.value(xs,X.Flagged{False{},ys})
  +r = X.result(S.Exact{},xs,ys,i)
  +condition = E.eq(E.kind(ys,i),9n)
  T.branch({S.choose(condition,yes,no) == S.choose(condition,r,no) : S.Value},xs,ys,id,ok,
    skip => (%Equal.sym(S.Value,condition,S.bit(False{}),skip) :
      {S.choose(_,yes,no) == S.choose(_,r,no) : S.Value} {==}),
    hit => valid => (%Equal.sym(S.Value,condition,S.bit(True{}),hit) :
      {S.choose(_,yes,no) == S.choose(_,r,no) : S.Value} reached(xs,ys,i,env,valid)))

def enforced(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: T.Allowed(xs,ys,id)) ->
  {G.eval(tree(),C.inputs(xs,ys,id),S.Exact{}) == Z.result(S.Exact{},xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  +env = C.inputs(xs,ys,id)
  Z.observe(xs,ys,id,S.Exact{},tree(),guarded(),F.input(xs,ys,i,env),outcome(xs,ys,i,env),Z.result(S.Exact{},xs,ys,i),
    build(xs,ys,id),{==},evaluate(xs,ys,i,env),selected(xs,ys,id,ok))

def calls(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: T.Allowed(xs,ys,id)) ->
  {G.eval(Contracts.enforce(C.tree(),Q.rules()),C.inputs(xs,ys,id),S.Exact{}) ==
   G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = Z.result(S.Exact{},xs,ys,S.bits64(id))
  +goal = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  Equal.trans(S.Value,G.eval(tree(),C.inputs(xs,ys,id),S.Exact{}),v,goal,enforced(xs,ys,id,ok),
    Equal.sym(S.Value,goal,v,Z.source(xs,ys,id,S.Exact{})))
