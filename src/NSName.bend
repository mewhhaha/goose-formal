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

# The first call whose frame binds a program and two tokens. Its body,
# its index and its first slot are read from the captured caller. Every
# lemma below is then checked against that body.
def either(a: G.Expr, b: G.Expr) -> G.Expr:
  match a:
    case G.Abort{}: b
    case found: found

def find(e: G.Expr) -> G.Expr:
  match e:
    case G.Call{i,G.Let{a,x,G.Let{b,y,G.Let{c,z,inner}}}}: G.Call{i,G.Let{a,x,G.Let{b,y,G.Let{c,z,inner}}}}
    case G.Block{x}: find(x)
    case G.Return{x}: find(x)
    case G.Binary{op,x,y}: either(find(x),find(y))
    case G.If{test,yes,no}: either(find(test),either(find(yes),find(no)))
    case G.Let{slot,x,next}: either(find(x),find(next))
    case G.Ranked{r,t,k,inner}: find(inner)
    case G.Walk{r,t,slot,test,stop,found,load,finish}: find(stop)
    case _: G.Abort{}

def frame_slot(e: G.Expr) -> Nat:
  match e:
    case G.Call{i,G.Let{a,x,next}}: a
    case _: 0n

def frame_body(e: G.Expr) -> G.Expr:
  match e:
    case G.Call{i,G.Let{a,x,G.Let{b,y,G.Let{c,z,inner}}}}: inner
    case _: G.Abort{}

def frame_index(e: G.Expr) -> Nat:
  match e:
    case G.Call{i,next}: i
    case _: 0n

def first() -> Nat:
  frame_slot(find(C.tree()))

def body() -> G.Expr:
  frame_body(find(C.tree()))

def index() -> Nat:
  frame_index(find(C.tree()))

# The text and the token table lead the record. The caller fixes the
# remaining fields, which the comparison never reads.
def program(+data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, rest: S.Atom) -> S.Value:
  S.Good{S.Field{0n,S.View{0n,S.count(data),data},S.Field{3n,S.Table{rows},rest}}}

def shallow(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat) ->
  {M.fn18718(program(data,rows,rest),S.word(i),S.word(j)) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +x = N.text(data,a)
  +y = N.text(data,b)
  +u = N.take(data,a)
  +v = N.take(data,b)
  %N.replace(Nat.is_eq(i,j),data,a,b,M.fn743568(x,y),M.fn18601(u,v),
    E.shallow(~M.traverse4,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),x,y),
    E.shallow(~M.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),u,v)) :
    {M.fn18718(program(data,rows,rest),S.word(i),S.word(j)) == _ : S.Value}
  {==}

def frame(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, rest: S.Atom, i: Nat, j: Nat, env: G.Env) -> G.Env:
  G.Bind{2n+first(),S.word(j),G.Bind{1n+first(),S.word(i),G.Bind{first(),program(data,rows,rest),env}}}

def run(+base: G.Env, policy: S.Policy) -> S.Value:
  G.execute(G.rank_scopes(body(),base),base,policy)

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env) -> S.Value:
  +base = frame(data,rows,rest,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  scope : G.Env = G.Bind{11n+first(),N.token(b),G.Bind{10n+first(),N.token(a),base}}
  N.choose(Nat.is_eq(i,j),a,b,E.deep(~(3n+first()),p,N.text(data,a),N.text(data,b),base),
    E.deep(~(12n+first()),p,N.take(data,a),N.take(data,b),scope))

def opened(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env) ->
  {run(frame(data,rows,rest,i,j,env),p) == deep(p,data,rows,rest,i,j,env) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env) ->
  {run(frame(data,rows,rest,i,j,env),p) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  +base = frame(data,rows,rest,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +x = N.text(data,a)
  +y = N.text(data,b)
  +u = N.take(data,a)
  +v = N.take(data,b)
  +scope : G.Env = G.Bind{11n+first(),N.token(b),G.Bind{10n+first(),N.token(a),base}}
  %Equal.sym(S.Value,run(base,p),deep(p,data,rows,rest,i,j,env),opened(p,data,rows,rest,i,j,env)) :
    {_ == N.plain(Nat.is_eq(i,j),data,a,b) : S.Value}
  N.replace(Nat.is_eq(i,j),data,a,b,E.deep(~(3n+first()),p,x,y,base),E.deep(~(12n+first()),p,u,v,scope),
    E.call(~(3n+first()),~(+q => +k => +t => +e => E.proof(~(3n+first()),q,k,t,e,{==})),~(+t => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,x,y,base,N.input(data,a)),
    E.call(~(12n+first()),~(+q => +k => +t => +e => E.proof(~(12n+first()),q,k,t,e,{==})),~(+t => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,u,v,scope,
      X.argument(data,N.inside(a),N.row(a))))

def checked() -> G.Expr:
  Calls.guard(R.rules(),index(),Calls.enforce(body(),R.rules()))

def compare(+env: G.Env) -> S.Value:
  G.execute(G.rank_scopes(checked(),env),env,S.Exact{})

def guarded(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env) -> S.Value:
  +base = frame(data,rows,rest,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +size = S.count(data)
  +scope : G.Env = G.Bind{11n+first(),N.token(b),G.Bind{10n+first(),N.token(a),base}}
  +x = S.choose(N.checks(size,a),N.text(data,a),S.Fault{})
  +y = S.choose(N.checks(size,b),N.text(data,b),S.Fault{})
  N.choose(Nat.is_eq(i,j),a,b,E.deep(~(3n+first()),p,x,y,base),E.deep(~(12n+first()),p,N.take(data,a),N.take(data,b),scope))

def guard(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env) ->
  {compare(frame(data,rows,rest,i,j,env)) ==
   S.choose(N.contract(Nat.is_eq(i,j),S.count(data),N.load(rows,i),N.load(rows,j)),
    guarded(S.Exact{},data,rows,rest,i,j,env),S.Fault{}) : S.Value}:
  {==}

def Guarded(+x: S.Value, +y: S.Value, +u: S.Value, +v: S.Value, +env: G.Env) -> Type:
  {E.deep(~(3n+first()),S.Exact{},S.choose(x,u,S.Fault{}),S.choose(y,v,S.Fault{}),env) ==
   E.deep(~(3n+first()),S.Exact{},u,v,env) : S.Value}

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
  {N.choose(eq,a,b,E.deep(~(3n+first()),S.Exact{},S.choose(N.checks(size,a),u,S.Fault{}),
      S.choose(N.checks(size,b),v,S.Fault{}),env),present) ==
   N.choose(eq,a,b,E.deep(~(3n+first()),S.Exact{},u,v,env),present) : S.Value}:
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

def allowed(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env,
            ok: {N.contract(Nat.is_eq(i,j),S.count(data),N.load(rows,i),N.load(rows,j)) == S.bit(True{}) : S.Value}) ->
  {guarded(S.Exact{},data,rows,rest,i,j,env) == deep(S.Exact{},data,rows,rest,i,j,env) : S.Value}:
  +base = frame(data,rows,rest,i,j,env)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  scope : G.Env = G.Bind{11n+first(),N.token(b),G.Bind{10n+first(),N.token(a),base}}
  branch(Nat.is_eq(i,j),S.count(data),a,b,N.text(data,a),N.text(data,b),base,
    E.deep(~(12n+first()),S.Exact{},N.take(data,a),N.take(data,b),scope),N.ready(rows,i),N.ready(rows,j),ok)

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

def unrolled(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env) ->
  {deep(S.Exact{},data,rows,rest,i,j,env) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  %opened(S.Exact{},data,rows,rest,i,j,env) : {_ == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}
  exact(S.Exact{},data,rows,rest,i,j,env)

def call(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +rest: S.Atom, +i: Nat, +j: Nat, +env: G.Env) ->
  {compare(frame(data,rows,rest,i,j,env)) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +eq = Nat.is_eq(i,j)
  +size = S.count(data)
  +v = deep(S.Exact{},data,rows,rest,i,j,env)
  +base = frame(data,rows,rest,i,j,env)
  +cond = N.contract(eq,size,a,b)
  +raw = guarded(S.Exact{},data,rows,rest,i,j,env)
  +plain = N.plain(eq,data,a,b)
  %Equal.sym(S.Value,compare(base),S.choose(cond,raw,S.Fault{}),guard(data,rows,rest,i,j,env)) : {_ == plain : S.Value}
  Equal.trans(S.Value,S.choose(cond,raw,S.Fault{}),v,plain,
    protect(N.safe(eq,size,a,b),N.answer(eq,data,a,b),cond,raw,v,condition(data,rows,i,j),condition(data,rows,i,j),
      ok => allowed(data,rows,rest,i,j,env,ok),
      Equal.trans(S.Value,v,plain,N.result(eq,data,a,b),unrolled(data,rows,rest,i,j,env),N.reduced(eq,data,a,b,N.ready(rows,i),N.ready(rows,j)))),
    unrolled(data,rows,rest,i,j,env))
