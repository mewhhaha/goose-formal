import Base
import ./Capture.bend as C
import ./Each.bend as E
import ./Goose.bend as G
import ./Names.bend as N
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Token.bend as T

# Checking both text ranges before comparing bytes leaves the result
# unchanged when both guards succeed.
def Guarded(+x: S.Value, +y: S.Value, +u: S.Value, +v: S.Value, +env: G.Env) -> Type:
  {E.deep(~3n,S.Exact{},S.choose(x,u,S.Fault{}),S.choose(y,v,S.Fault{}),env) ==
   E.deep(~3n,S.Exact{},u,v,env) : S.Value}

def pair(+x: Bool, +y: Bool, +u: S.Value, +v: S.Value, +env: G.Env,
         ok: T.Active(N.logical(S.bit(x),S.bit(y)))) ->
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
  ok => pair(x,y,u,v,env,T.yes(N.logical(S.bit(x),S.bit(y)),ok))

# Equal IDs return immediately. Only the missing-token branch calls
# token_text_ro. In that branch the entry condition entails both checks.
def branch(+eq: Bool, +size: Nat, +a: N.Ref, +b: N.Ref, +u: S.Value, +v: S.Value,
           +env: G.Env, +present: S.Value, lhs: N.Ready(a), rhs: N.Ready(b),
           ok: {N.contract(eq,size,a,b) == S.bit(True{}) : S.Value}) ->
  {N.choose(eq,a,b,E.deep(~3n,S.Exact{},S.choose(N.checks(size,a),u,S.Fault{}),
      S.choose(N.checks(size,b),v,S.Fault{}),env),present) ==
   N.choose(eq,a,b,E.deep(~3n,S.Exact{},u,v,env),present) : S.Value}:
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

def Safety.calls(data,rows,i,j,ok):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +base = C.inputs(data,rows,i,j)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  scope : G.Env = G.Bind{11n,N.token(b),G.Bind{10n,N.token(a),base}}
  branch(Nat.is_eq(i,j),S.count(data),a,b,N.text(data,a),N.text(data,b),base,
    E.deep(~12n,S.Exact{},N.take(data,a),N.take(data,b),scope),
    N.ready(rows,i),N.ready(rows,j),ok)
