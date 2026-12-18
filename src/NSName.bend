import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Model.bend as M
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./Names.bend as N
import ./Each.bend as E
import ./Token.bend as Token
import ./TokenWindow.bend as X
import ./Contracts.bend as Calls

def program(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(0n,S.view(data),S.put(3n,S.table(rows),S.put(4n,S.table(ys),S.blank())))

def shallow(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {M.fn18718(program(data,rows,ys),S.word(i),S.word(j)) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +x = N.text(data,a)
  +y = N.text(data,b)
  +u = N.take(data,a)
  +v = N.take(data,b)
  %N.replace(Nat.is_eq(i,j),data,a,b,M.fn743568(x,y),M.fn18601(u,v),
    E.shallow(~M.traverse4,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),x,y),
    E.shallow(~M.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),u,v)) :
    {M.fn18718(program(data,rows,ys),S.word(i),S.word(j)) == _ : S.Value}
  {==}

def frame(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, i: Nat, j: Nat, env: G.Env) -> G.Env:
  G.Bind{7n,S.word(j),G.Bind{6n,S.word(i),G.Bind{5n,program(data,rows,ys),env}}}

def run(+base: G.Env, policy: S.Policy) -> S.Value:
  G.execute(G.rank_scopes(C.body1(),base),base,policy)

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env) -> S.Value:
  +base = frame(data,rows,ys,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  scope : G.Env = G.Bind{16n,N.token(b),G.Bind{15n,N.token(a),base}}
  N.choose(Nat.is_eq(i,j),a,b,E.deep(~8n,p,N.text(data,a),N.text(data,b),base),
    E.deep(~17n,p,N.take(data,a),N.take(data,b),scope))

def opened(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env) ->
  {run(frame(data,rows,ys,i,j,env),p) == deep(p,data,rows,ys,i,j,env) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env) ->
  {run(frame(data,rows,ys,i,j,env),p) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  +base = frame(data,rows,ys,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +x = N.text(data,a)
  +y = N.text(data,b)
  +u = N.take(data,a)
  +v = N.take(data,b)
  +scope : G.Env = G.Bind{16n,N.token(b),G.Bind{15n,N.token(a),base}}
  %Equal.sym(S.Value,run(base,p),deep(p,data,rows,ys,i,j,env),opened(p,data,rows,ys,i,j,env)) :
    {_ == N.plain(Nat.is_eq(i,j),data,a,b) : S.Value}
  N.replace(Nat.is_eq(i,j),data,a,b,E.deep(~8n,p,x,y,base),E.deep(~17n,p,u,v,scope),
    E.call(~8n,~(+q => +k => +t => +e => E.proof(~8n,q,k,t,e,{==})),~(+t => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,x,y,base,N.input(data,a)),
    E.call(~17n,~(+q => +k => +t => +e => E.proof(~17n,q,k,t,e,{==})),~(+t => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,u,v,scope,
      X.argument(data,N.inside(a),N.row(a))))

def checked() -> G.Expr:
  Calls.guard(R.rules(),1n,Calls.enforce(C.body1(),R.rules()))

def compare(+env: G.Env) -> S.Value:
  G.execute(G.rank_scopes(checked(),env),env,S.Exact{})

def guarded(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env) -> S.Value:
  +base = frame(data,rows,ys,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +size = S.count(data)
  +scope : G.Env = G.Bind{16n,N.token(b),G.Bind{15n,N.token(a),base}}
  +x = S.choose(N.checks(size,a),N.text(data,a),S.Fault{})
  +y = S.choose(N.checks(size,b),N.text(data,b),S.Fault{})
  N.choose(Nat.is_eq(i,j),a,b,E.deep(~8n,p,x,y,base),E.deep(~17n,p,N.take(data,a),N.take(data,b),scope))

def guard(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env) ->
  {compare(frame(data,rows,ys,i,j,env)) ==
   S.choose(N.contract(Nat.is_eq(i,j),S.count(data),N.load(rows,i),N.load(rows,j)),
    guarded(S.Exact{},data,rows,ys,i,j,env),S.Fault{}) : S.Value}:
  {==}

def Guarded(+x: S.Value, +y: S.Value, +u: S.Value, +v: S.Value, +env: G.Env) -> Type:
  {E.deep(~8n,S.Exact{},S.choose(x,u,S.Fault{}),S.choose(y,v,S.Fault{}),env) ==
   E.deep(~8n,S.Exact{},u,v,env) : S.Value}

def pair(+x: Bool, +y: Bool, +u: S.Value, +v: S.Value, +env: G.Env,
         ok: Token.Active(N.logical(S.bit(x),S.bit(y)))) ->
  Guarded(S.bit(x),S.bit(y),u,v,env):
  match x y:
    case True{} True{}:
      {==}
    case True{} False{}:
      match ok:
    case False{} _:
      match ok:

def Both(+x: S.Value, +y: S.Value, +u: S.Value, +v: S.Value, +env: G.Env) -> Type:
  {N.logical(x,y) == S.bit(True{}) : S.Value} -> Guarded(x,y,u,v,env)

def use(+size: Nat, +a: N.Ref, +b: N.Ref, +u: S.Value, +v: S.Value, +env: G.Env,
        lhs: N.Ready(a), rhs: N.Ready(b)) ->
  Both(N.checks(size,a),N.checks(size,b),u,v,env):
  +x = N.valid(size,a)
  +y = N.valid(size,b)
  %Equal.sym(S.Value,N.checks(size,a),S.bit(x),N.one(size,a,lhs)) :
    Both(_,N.checks(size,b),u,v,env)
  %Equal.sym(S.Value,N.checks(size,b),S.bit(y),N.one(size,b,rhs)) :
    Both(S.bit(x),_,u,v,env)
  ok => pair(x,y,u,v,env,Token.yes(N.logical(S.bit(x),S.bit(y)),ok))

# Equal IDs return immediately. Only the missing-token branch calls
# token_text_ro. In that branch the entry condition entails both checks.
def branch(+eq: Bool, +size: Nat, +a: N.Ref, +b: N.Ref, +u: S.Value, +v: S.Value,
           +env: G.Env, +present: S.Value, lhs: N.Ready(a), rhs: N.Ready(b),
           ok: {N.contract(eq,size,a,b) == S.bit(True{}) : S.Value}) ->
  {N.choose(eq,a,b,E.deep(~8n,S.Exact{},S.choose(N.checks(size,a),u,S.Fault{}),
      S.choose(N.checks(size,b),v,S.Fault{}),env),present) ==
   N.choose(eq,a,b,E.deep(~8n,S.Exact{},u,v,env),present) : S.Value}:
  match eq a b:
    case True{} _ _:
      {==}
    case False{} N.At{True{},p,i,r} +other:
      use(size,N.At{True{},p,i,r},other,u,v,env,lhs,rhs)(ok)
    case False{} N.At{False{},True{},i,r} +other:
      use(size,N.At{False{},True{},i,r},other,u,v,env,lhs,rhs)(ok)
    case False{} N.At{False{},False{},i,r} N.At{True{},q,j,s}:
      use(size,N.At{False{},False{},i,r},N.At{True{},q,j,s},u,v,env,lhs,rhs)(ok)
    case False{} N.At{False{},False{},i,r} N.At{False{},True{},j,s}:
      use(size,N.At{False{},False{},i,r},N.At{False{},True{},j,s},u,v,env,lhs,rhs)(ok)
    case False{} N.At{False{},False{},i,r} N.At{False{},False{},j,s}:
      {==}

def allowed(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env,
            ok: {N.contract(Nat.is_eq(i,j),S.count(data),N.load(rows,i),N.load(rows,j)) == S.bit(True{}) : S.Value}) ->
  {guarded(S.Exact{},data,rows,ys,i,j,env) == deep(S.Exact{},data,rows,ys,i,j,env) : S.Value}:
  +base = frame(data,rows,ys,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  scope : G.Env = G.Bind{16n,N.token(b),G.Bind{15n,N.token(a),base}}
  branch(Nat.is_eq(i,j),S.count(data),a,b,N.text(data,a),N.text(data,b),base,
    E.deep(~17n,S.Exact{},N.take(data,a),N.take(data,b),scope),N.ready(rows,i),N.ready(rows,j),ok)

def condition(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {N.contract(Nat.is_eq(i,j),S.count(data),N.load(rows,i),N.load(rows,j)) ==
   S.bit(N.safe(Nat.is_eq(i,j),S.count(data),N.load(rows,i),N.load(rows,j))) : S.Value}:
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  N.condition(Nat.is_eq(i,j),S.count(data),a,b,N.ready(rows,i),N.ready(rows,j),
    N.shortcut_test(a,b,N.ready(rows,i),N.ready(rows,j)))

def protect(+safe: Bool, +answer: Bool, +cond: S.Value, +check: S.Value, +v: S.Value,
            tag: {cond == S.bit(safe) : S.Value}, active: {cond == S.bit(safe) : S.Value},
            good: {cond == S.bit(True{}) : S.Value} -> {check == v : S.Value},
            ok: {v == S.within(safe,S.bit(answer)) : S.Value}) ->
  {S.choose(cond,check,S.Fault{}) == v : S.Value}:
  match safe:
    case True{}:
      %Equal.sym(S.Value,cond,S.bit(True{}),tag) : {S.choose(_,check,S.Fault{}) == v : S.Value}
      good(active)
    case False{}:
      %Equal.sym(S.Value,cond,S.bit(False{}),tag) : {S.choose(_,check,S.Fault{}) == v : S.Value}
      Equal.sym(S.Value,v,S.Fault{},ok)

def unrolled(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env) ->
  {deep(S.Exact{},data,rows,ys,i,j,env) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  %opened(S.Exact{},data,rows,ys,i,j,env) : {_ == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}
  exact(S.Exact{},data,rows,ys,i,j,env)

def call(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +env: G.Env) ->
  {compare(frame(data,rows,ys,i,j,env)) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +eq = Nat.is_eq(i,j)
  +size = S.count(data)
  +v = deep(S.Exact{},data,rows,ys,i,j,env)
  +base = frame(data,rows,ys,i,j,env)
  +cond = N.contract(eq,size,a,b)
  +raw = guarded(S.Exact{},data,rows,ys,i,j,env)
  +plain = N.plain(eq,data,a,b)
  %Equal.sym(S.Value,compare(base),S.choose(cond,raw,S.Fault{}),guard(data,rows,ys,i,j,env)) : {_ == plain : S.Value}
  Equal.trans(S.Value,S.choose(cond,raw,S.Fault{}),v,plain,
    protect(N.safe(eq,size,a,b),N.answer(eq,data,a,b),cond,raw,v,condition(data,rows,i,j),condition(data,rows,i,j),
      ok => allowed(data,rows,ys,i,j,env,ok),
      Equal.trans(S.Value,v,plain,N.result(eq,data,a,b),unrolled(data,rows,ys,i,j,env),N.reduced(eq,data,a,b,N.ready(rows,i),N.ready(rows,j)))),
    unrolled(data,rows,ys,i,j,env))
