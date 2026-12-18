import Base
import ./ImageTypeCapture.bend as Scope
import ./Semantics.bend as S
import ./ImageTypeRule.bend as X
import ./ImageTypeExpr.bend as E
import ./ImageTypeFrame.bend as F
import ./ImageTypeSource.bend as Y
import ./Token.bend as Token
import ./Goose.bend as G
import ./BINDINGS.bend as N
import ./Contracts.bend as Contracts
import ./Capture.bend as C
import ./Model.bend as M

# An invalid signed key takes the false return without a type read.
# Only an enum delegates to the image query. Its complete result,
# including any changed rows or failure, is returned unchanged.
def result(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  +no = X.value(xs,X.Flagged{False{},ys})
  S.choose(E.eq(E.kind(ys,i),9n),X.result(p,xs,ys,i),no)

def apply(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,child: S.Value) -> S.Value:
  S.choose(E.eq(E.kind(ys,i),9n),child,X.value(xs,X.Flagged{False{},ys}))

def model(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == apply(xs,ys,S.bits64(i),N.model(xs,ys,i)) : S.Value}:
  {==}

def classified(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {M.run(xs,ys,i) == result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  +j = S.bits64(i)
  +out = result(S.Exact{},xs,ys,j)
  %Equal.sym(S.Value,M.run(xs,ys,i),apply(xs,ys,j,N.model(xs,ys,i)),model(xs,ys,i)) :
    {_ == out : S.Value}
  %Equal.sym(S.Value,N.model(xs,ys,i),X.result(S.Exact{},xs,ys,j),Y.model(xs,ys,i)) :
    {apply(xs,ys,j,_) == out : S.Value}
  {==}

def inner(code: G.Expr) -> G.Expr:
  G.Let{5n,G.Name{1n},code}

def outer(code: G.Expr) -> G.Expr:
  G.Let{4n,G.Name{0n},inner(code)}

def frame(f: G.Expr) -> G.Expr:
  G.Block{G.Return{G.If{G.Binary{S.Eq{},G.Call{1n,G.Let{2n,G.Name{0n},G.Let{3n,G.Name{1n},C.body1()}}},
    G.Constant{1n,9n}},G.Call{2n,f},G.Pair{G.Boolean{False{}},G.Name{0n}}}}}

def caller(code: G.Expr) -> G.Expr:
  frame(outer(code))

def execute(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+p: S.Policy,+body: G.Expr) ->
  {G.execute(caller(body),C.inputs(xs,ys,id),p) ==
   apply(xs,ys,S.bits64(id),G.execute(body,F.input(xs,ys,S.bits64(id),C.inputs(xs,ys,id)),p)) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def bind(+env: G.Env,+body: G.Expr,+target: G.Expr,
         need: {G.needs_expansion(body,False{}) == True{} : Bool},
         same: {G.expand(body,G.extend_scope(4n,G.Name{0n},env)) == inner(target) : G.Expr}) ->
  {G.expand(G.Let{4n,G.Name{0n},body},env) == outer(target) : G.Expr}:
  +scope = G.extend_scope(4n,G.Name{0n},env)
  %Equal.sym(Bool,G.needs_expansion(body,False{}),True{},need) :
    {G.Let{4n,G.Name{0n},Bool.pick(G.Expr,_,G.expand(body,scope),G.expand(body,env))} == outer(target) : G.Expr}
  %Equal.sym(G.Expr,G.expand(body,scope),inner(target),same) :
    {G.Let{4n,G.Name{0n},_} == outer(target) : G.Expr}
  {==}

def key(+code: G.Expr,+env: G.Env,need: {G.needs_expansion(code,False{}) == True{} : Bool}) ->
  {G.expand(inner(code),env) == inner(G.expand(code,G.extend_scope(5n,G.Name{1n},env))) : G.Expr}:
  +target = G.expand(code,G.extend_scope(5n,G.Name{1n},env))
  %Equal.sym(Bool,G.needs_expansion(code,False{}),True{},need) :
    {G.Let{5n,G.Name{1n},Bool.pick(G.Expr,_,target,G.expand(code,env))} == inner(target) : G.Expr}
  {==}

def expanded(+code: G.Expr,+env: G.Env,+child: G.Env,
             first: {G.needs_expansion(inner(code),False{}) == True{} : Bool},
             last: {G.needs_expansion(code,False{}) == True{} : Bool},
             args: {G.extend_scope(5n,G.Name{1n},G.extend_scope(4n,G.Name{0n},env)) == child : G.Env}) ->
  {G.expand(caller(code),env) == caller(G.expand(code,child)) : G.Expr}:
  +e = G.extend_scope(4n,G.Name{0n},env)
  +end = G.extend_scope(5n,G.Name{1n},e)
  +v = G.expand(code,end)
  %args : {G.expand(caller(code),env) == caller(G.expand(code,_)) : G.Expr}
  %Equal.sym(G.Expr,G.expand(outer(code),env),outer(v),bind(env,inner(code),v,first,key(code,e,last))) :
    {frame(_) == caller(v) : G.Expr}
  {==}

def prepared(+tree: G.Expr,+code: G.Expr,+env: G.Env,+child: G.Env,
             need: {G.needs_expansion(tree,True{}) == True{} : Bool},
             other: {G.needs_expansion(code,True{}) == True{} : Bool},
             same: {tree == caller(code) : G.Expr},
             first: {G.needs_expansion(inner(code),False{}) == True{} : Bool},
             last: {G.needs_expansion(code,False{}) == True{} : Bool},
             args: {G.extend_scope(5n,G.Name{1n},G.extend_scope(4n,G.Name{0n},env)) == child : G.Env}) ->
  {G.prepare(tree,env) == caller(G.prepare(code,child)) : G.Expr}:
  %Equal.sym(Bool,G.needs_expansion(tree,True{}),True{},need) :
    {Bool.pick(G.Expr,_,G.expand(tree,env),tree) == caller(G.prepare(code,child)) : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(code,True{}),True{},other) :
    {G.expand(tree,env) == caller(Bool.pick(G.Expr,_,G.expand(code,child),code)) : G.Expr}
  %Equal.sym(G.Expr,tree,caller(code),same) : {G.expand(_,env) == caller(G.expand(code,child)) : G.Expr}
  expanded(code,env,child,first,last,args)

def prepare(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.prepare(C.tree(),C.inputs(xs,ys,id)) == caller(G.prepare(N.classify(),F.input(xs,ys,S.bits64(id),C.inputs(xs,ys,id)))) : G.Expr}:
  prepared(C.tree(),N.classify(),C.inputs(xs,ys,id),F.input(xs,ys,S.bits64(id),C.inputs(xs,ys,id)),{==},{==},{==},{==},{==},{==})

def observe(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+p: S.Policy,
            +tree: G.Expr,+code: G.Expr,+child: G.Env,+v: S.Value,+r: S.Value,
            bind: {G.prepare(tree,C.inputs(xs,ys,id)) == caller(G.prepare(code,child)) : G.Expr},
            args: {child == F.input(xs,ys,S.bits64(id),C.inputs(xs,ys,id)) : G.Env},
            finish: {G.eval(code,child,p) == v : S.Value},same: {apply(xs,ys,S.bits64(id),v) == r : S.Value}) ->
  {G.eval(tree,C.inputs(xs,ys,id),p) == r : S.Value}:
  +i = S.bits64(id)
  +env = C.inputs(xs,ys,id)
  +body = G.prepare(code,child)
  +a = G.execute(caller(body),env,p)
  %same : {G.eval(tree,env,p) == _ : S.Value}
  Scope.evaluate(tree,env,p,caller(body),apply(xs,ys,i,v),bind,
    (%finish : {a == apply(xs,ys,i,_) : S.Value}
     %Equal.sym(G.Env,child,F.input(xs,ys,i,env),args) :
       {a == apply(xs,ys,i,G.execute(body,_,p)) : S.Value}
     execute(xs,ys,id,p,body)))

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  observe(xs,ys,id,p,C.tree(),N.classify(),F.input(xs,ys,i,C.inputs(xs,ys,id)),X.result(p,xs,ys,i),result(p,xs,ys,i),
    prepare(xs,ys,id),{==},Y.source(p,xs,ys,i,C.inputs(xs,ys,id)),{==})

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = result(S.Exact{},xs,ys,S.bits64(id))
  +goal = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  Equal.trans(S.Value,M.run(xs,ys,id),v,goal,classified(xs,ys,id),
    Equal.sym(S.Value,goal,v,source(xs,ys,id,S.Exact{})))
