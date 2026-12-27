import Base
import ./Goose.bend as G
import ./Semantics.bend as S

# The local either failed on both sides or became this arbitrary atom.
def bound(f: @+v:S.Value -> S.Value,g: @+v:S.Value -> S.Value,
          next: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value},
          v: S.Value) -> {S.bind(v,f) == S.bind(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{a}: next(a)

def local(f: @+v:S.Value -> S.Value,g: @+v:S.Value -> S.Value,
          next: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value},
          +a:S.Value,+b:S.Value,ok:{a == b : S.Value}) -> {S.bind(a,f) == S.bind(b,g) : S.Value}:
  %ok : {S.bind(a,f) == S.bind(_,g) : S.Value}
  bound(f,g,next,a)

def choice(+test:S.Value,+a:S.Value,+b:S.Value,+c:S.Value,+d:S.Value,
           yes:{a == c : S.Value},no:{b == d : S.Value}) ->
  {S.choose(test,a,b) == S.choose(test,c,d) : S.Value}:
  %yes : {S.choose(test,a,b) == S.choose(test,_,d) : S.Value}
  %no : {S.choose(test,a,b) == S.choose(test,a,_) : S.Value}
  {==}

# Move a dictionary lookup into its own premise. Evaluating a long chain
# of these self-bindings in one conversion can exhaust the kernel budget.
def alias(+slot: Nat,+env: G.Env,+rest: G.Expr,+atom: S.Atom,+model: S.Value,
          found: {G.lookup(env,slot) == S.Good{atom} : S.Value},
          ok: {model == G.execute(rest,G.Bind{slot,S.Good{atom},env},S.Exact{}) : S.Value}) ->
  {model == G.execute(G.Let{slot,G.Name{slot},rest},env,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,G.lookup(env,slot),S.Good{atom},found) :
    {model == S.bind(_,+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) : S.Value}
  ok

def branch(+env: G.Env,+condition: G.Expr,+yes: G.Expr,+no: G.Expr,
           +test:S.Value,+a:S.Value,+b:S.Value,check: {test == G.execute(condition,env,S.Exact{}) : S.Value},
           left:{a == G.execute(yes,env,S.Exact{}) : S.Value},right:{b == G.execute(no,env,S.Exact{}) : S.Value}) ->
  {S.choose(test,a,b) == G.execute(G.If{condition,yes,no},env,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,test,G.execute(condition,env,S.Exact{}),check) :
    {S.choose(_,a,b) == G.execute(G.If{condition,yes,no},env,S.Exact{}) : S.Value}
  choice(G.execute(condition,env,S.Exact{}),a,b,G.execute(yes,env,S.Exact{}),G.execute(no,env,S.Exact{}),left,right)

def assign(+env: G.Env,+slot: Nat,+term: G.Expr,+rest: G.Expr,
           f: @+v:S.Value -> S.Value,+x: S.Value,
           mode: {G.replaces(slot,term) == False{} : Bool},
           value: {x == G.execute(term,env,S.Exact{}) : S.Value},
           next: @+a:S.Atom -> {f(S.Good{a}) == G.execute(rest,G.Bind{slot,S.Good{a},env},S.Exact{}) : S.Value}) ->
  {S.bind(x,f) == G.execute(G.Let{slot,term,rest},env,S.Exact{}) : S.Value}:
  +initial = G.execute(term,env,S.Exact{})
  %Equal.sym(Bool,G.replaces(slot,term),False{},mode) :
    {S.bind(x,f) == S.stage(_,initial,+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{})) : S.Value}
  local(f,+v => G.execute(rest,G.Bind{slot,v,env},S.Exact{}),next,x,initial,value)

# The recursive counter is evaluated in the refreshed scope. Its value
# is strict and may fail even when there is no fuel for another iteration.
def tick(+env: G.Env,+key: Nat,+end: Nat,+initial: G.Expr,+body: G.Expr,
         run: @+v:S.Value -> S.Value,+x:S.Value,+bound:S.Atom,
         mode:{G.replaces(key,initial) == False{} : Bool},
         init:{x == G.execute(initial,env,S.Exact{}) : S.Value},
         later:@+a:S.Atom -> {G.lookup(G.Bind{key,S.Good{a},env},end) == S.Good{bound} : S.Value},
         none:{run(S.Fault{}) == S.Fault{} : S.Value},
         next:@+a:S.Atom -> {run(S.Good{a}) ==
           G.execute(body,G.Bind{end,S.Good{bound},G.Bind{key,S.Good{a},env}},S.Exact{}) : S.Value}) ->
  {run(x) == G.execute(G.Let{key,initial,G.Let{end,G.Name{end},body}},env,S.Exact{}) : S.Value}:
  match x:
    case S.Fault{}:
      +tail : G.Expr = G.Let{end,G.Name{end},body}
      %Equal.sym(Bool,G.replaces(key,initial),False{},mode) :
        {run(S.Fault{}) == S.stage(_,G.execute(initial,env,S.Exact{}),+v => G.execute(tail,G.Bind{key,v,env},S.Exact{})) : S.Value}
      %init : {run(S.Fault{}) == S.bind(_,+v => G.execute(tail,G.Bind{key,v,env},S.Exact{})) : S.Value}
      none
    case S.Good{+a}:
      +tail : G.Expr = G.Let{end,G.Name{end},body}
      %Equal.sym(Bool,G.replaces(key,initial),False{},mode) :
        {run(S.Good{a}) == S.stage(_,G.execute(initial,env,S.Exact{}),+v => G.execute(tail,G.Bind{key,v,env},S.Exact{})) : S.Value}
      %init : {run(S.Good{a}) == S.bind(_,+v => G.execute(tail,G.Bind{key,v,env},S.Exact{})) : S.Value}
      alias(end,G.Bind{key,S.Good{a},env},body,bound,run(S.Good{a}),later(a),next(a))

# A nested loop instead starts at a literal zero or one and receives
# a strict, computed end. The inner-loop proof includes the fresh scope.
def nested(+env: G.Env,+key: Nat,+end: Nat,+first: Nat,+expr: G.Expr,+body: G.Expr,
           +x:S.Value,+model:S.Value,
           mode:{G.replaces(end,expr) == False{} : Bool},
           init:{x == G.execute(expr,G.Bind{key,S.word(first),env},S.Exact{}) : S.Value},
           ready:{model == S.bind(x,+v => G.execute(body,G.Bind{end,v,G.Bind{key,S.word(first),env}},S.Exact{})) : S.Value}) ->
  {model == G.execute(G.Let{key,G.Integer{first},G.Let{end,expr,G.Expanded{body}}},env,S.Exact{}) : S.Value}:
  +inner : G.Env = G.Bind{key,S.word(first),env}
  %Equal.sym(Bool,G.replaces(end,expr),False{},mode) :
    {model == S.stage(_,G.execute(expr,inner,S.Exact{}),+v => G.execute(G.Expanded{body},G.Bind{end,v,inner},S.Exact{})) : S.Value}
  %init : {model == S.bind(_,+v => G.execute(G.Expanded{body},G.Bind{end,v,inner},S.Exact{})) : S.Value}
  ready

# Keep the value of every new binder abstract while proving the size
# of the next loop. All four bounds come from the original arguments,
# so none of these binders can hide a length needed by the continuation.
def prepare(+x:G.Expr,+env:G.Env) -> G.Expr:
  G.unfold(16n,False{},x,env)

def program(+code:G.Expr,+raw:G.Expr,+env:G.Env,+inputs:G.Env,+after:G.Expr,
            same:{raw == code : G.Expr},given:{inputs == env : G.Env},
            any:{G.needs_expansion(code,True{}) == True{} : Bool},
            body:{prepare(code,env) == after : G.Expr}) ->
  {G.prepare(raw,inputs) == after : G.Expr}:
  %Equal.sym(G.Expr,raw,code,same) : {G.prepare(_,inputs) == after : G.Expr}
  %Equal.sym(G.Env,inputs,env,given) : {G.prepare(code,_) == after : G.Expr}
  %Equal.sym(Bool,G.needs_expansion(code,True{}),True{},any) :
    {Bool.pick(G.Expr,_,prepare(code,env),code) == after : G.Expr}
  body

def wrapped(+x:G.Expr,+env:G.Env,+y:G.Expr,inside:{prepare(x,env) == y : G.Expr}) ->
  {prepare(G.Block{x},env) == G.Block{y} : G.Expr}:
  %Equal.sym(G.Expr,prepare(x,env),y,inside) : {G.Block{_} == G.Block{y} : G.Expr}
  {==}

def either(+x:G.Expr,+y:G.Expr,+z:G.Expr,+env:G.Env,+a:G.Expr,+b:G.Expr,+c:G.Expr,
           first:{prepare(x,env) == a : G.Expr},second:{prepare(y,env) == b : G.Expr},
           third:{prepare(z,env) == c : G.Expr}) ->
  {prepare(G.If{x,y,z},env) == G.If{a,b,c} : G.Expr}:
  %Equal.sym(G.Expr,prepare(x,env),a,first) : {G.If{_,prepare(y,env),prepare(z,env)} == G.If{a,b,c} : G.Expr}
  %Equal.sym(G.Expr,prepare(y,env),b,second) : {G.If{a,_,prepare(z,env)} == G.If{a,b,c} : G.Expr}
  %Equal.sym(G.Expr,prepare(z,env),c,third) : {G.If{a,b,_} == G.If{a,b,c} : G.Expr}
  {==}

def across(+slot:Nat,+x:G.Expr,+env:G.Env,+y:G.Expr,inside:{prepare(x,env) == y : G.Expr}) ->
  {prepare(G.Across{slot,x},env) == G.Expanded{G.descend(S.visits(G.lookup(env,slot)),0n,y)} : G.Expr}:
  +fuel = S.visits(G.lookup(env,slot))
  %Equal.sym(G.Expr,prepare(x,env),y,inside) :
    {G.Expanded{G.descend(fuel,0n,_)} == G.Expanded{G.descend(fuel,0n,y)} : G.Expr}
  {==}

def limited(+last:Nat,+depth:Nat,+x:G.Expr,+env:G.Env,+y:G.Expr,inside:{prepare(x,env) == y : G.Expr}) ->
  {prepare(G.Limited{last,depth,x},env) ==
   G.Expanded{G.descend(S.allowed(last,G.lookup(env,Nat.sub(depth,1n))),0n,y)} : G.Expr}:
  +fuel = S.allowed(last,G.lookup(env,Nat.sub(depth,1n)))
  %Equal.sym(G.Expr,prepare(x,env),y,inside) :
    {G.Expanded{G.descend(fuel,0n,_)} == G.Expanded{G.descend(fuel,0n,y)} : G.Expr}
  {==}

# Delayed sizing may either extend the scope or retain it. The next
# loop needs only the same three arguments. Keep that invariant at
# every local binding, including the loop's parameter aliases.
def Scope(+x:G.Expr,+y:G.Expr,+u:S.Value,+v:S.Value,+w:S.Value) -> Type:
  @+e:G.Env -> @+a:{G.lookup(e,0n) == u : S.Value} ->
  @+b:{G.lookup(e,1n) == v : S.Value} -> @+c:{G.lookup(e,2n) == w : S.Value} ->
  {prepare(x,e) == y : G.Expr}

def select(+flag:Bool,+x:G.Expr,+y:G.Expr,+e:G.Env,+other:G.Env,+u:S.Value,+v:S.Value,+w:S.Value,
           a:{G.lookup(e,0n) == u : S.Value},b:{G.lookup(e,1n) == v : S.Value},c:{G.lookup(e,2n) == w : S.Value},
           d:{G.lookup(other,0n) == u : S.Value},f:{G.lookup(other,1n) == v : S.Value},g:{G.lookup(other,2n) == w : S.Value},
           next:Scope(x,y,u,v,w)) ->
  {Bool.pick(G.Expr,flag,prepare(x,other),prepare(x,e)) == y : G.Expr}:
  match flag:
    case True{}: next(other,d,f,g)
    case False{}: next(e,a,b,c)

def scoped(+slot:Nat,+x:G.Expr,+rest:G.Expr,+env:G.Env,+y:G.Expr,+after:G.Expr,+u:S.Value,+v:S.Value,+w:S.Value,
           a:{G.lookup(env,0n) == u : S.Value},b:{G.lookup(env,1n) == v : S.Value},c:{G.lookup(env,2n) == w : S.Value},
           d:{G.lookup(G.extend_scope(slot,y,env),0n) == u : S.Value},
           f:{G.lookup(G.extend_scope(slot,y,env),1n) == v : S.Value},
           g:{G.lookup(G.extend_scope(slot,y,env),2n) == w : S.Value},
           first:{prepare(x,env) == y : G.Expr},then:Scope(rest,after,u,v,w)) ->
  {prepare(G.Let{slot,x,rest},env) == G.Let{slot,y,after} : G.Expr}:
  +which = G.needs_expansion(rest,False{})
  +new = G.extend_scope(slot,y,env)
  %Equal.sym(G.Expr,prepare(x,env),y,first) :
    {G.Let{slot,_,Bool.pick(G.Expr,which,prepare(rest,G.extend_scope(slot,_,env)),prepare(rest,env))} ==
     G.Let{slot,y,after} : G.Expr}
  %Equal.sym(G.Expr,Bool.pick(G.Expr,which,prepare(rest,new),prepare(rest,env)),after,
    select(which,rest,after,env,new,u,v,w,a,b,c,d,f,g,then)) :
    {G.Let{slot,y,_} == G.Let{slot,y,after} : G.Expr}
  {==}

def sized(+slot:Nat,+x:G.Expr,+env:G.Env,+y:G.Expr,+v:S.Value,
          key:{G.lookup(env,slot) == v : S.Value},inside:{prepare(x,env) == y : G.Expr}) ->
  {prepare(G.Across{slot,x},env) == G.Expanded{G.descend(S.visits(v),0n,y)} : G.Expr}:
  %key : {prepare(G.Across{slot,x},env) == G.Expanded{G.descend(S.visits(_),0n,y)} : G.Expr}
  across(slot,x,env,y,inside)

def counted(+last:Nat,+depth:Nat,+x:G.Expr,+env:G.Env,+y:G.Expr,+v:S.Value,
            key:{G.lookup(env,Nat.sub(depth,1n)) == v : S.Value},inside:{prepare(x,env) == y : G.Expr}) ->
  {prepare(G.Limited{last,depth,x},env) == G.Expanded{G.descend(S.allowed(last,v),0n,y)} : G.Expr}:
  %key : {prepare(G.Limited{last,depth,x},env) == G.Expanded{G.descend(S.allowed(last,_),0n,y)} : G.Expr}
  limited(last,depth,x,env,y,inside)

# Compare the two syntax trees before asking the kernel to expand a
# symbolic loop. The raw binder and the expanded binder are tested
# independently against the corresponding generated definitions.
def seal(+source:G.Expr,+after:G.Expr,+raw:G.Expr,+cooked:G.Expr,+env:G.Env,
         same:{source == raw : G.Expr},done:{cooked == after : G.Expr},
         inside:{prepare(raw,env) == cooked : G.Expr}) ->
  {prepare(source,env) == after : G.Expr}:
  %Equal.sym(G.Expr,source,raw,same) : {prepare(_,env) == after : G.Expr}
  %done : {prepare(raw,env) == _ : G.Expr}
  inside

# Keep execution opaque when substituting the expanded syntax tree
# and the equivalent typed arguments of the two readers.
def conclude(+v:S.Value,+root:S.Value,+tree:G.Expr,+env:G.Env,+written:G.Expr,+code:G.Expr,+scope:G.Env,
             model:{v == root : S.Value},prepared:{G.prepare(tree,env) == written : G.Expr},
             syntax:{written == code : G.Expr},args:{env == scope : G.Env},
             result:{root == G.execute(code,scope,S.Exact{}) : S.Value}) ->
  {v == G.eval(tree,env,S.Exact{}) : S.Value}:
  %Equal.sym(S.Value,v,root,model) : {_ == G.eval(tree,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,G.prepare(tree,env),written,prepared) :
    {root == G.execute(_,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,written,code,syntax) :
    {root == G.execute(_,env,S.Exact{}) : S.Value}
  %Equal.sym(G.Env,env,scope,args) :
    {root == G.execute(code,_,S.Exact{}) : S.Value}
  result
