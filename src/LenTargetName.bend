import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Contracts.bend as K
import ./Capture.bend as C
import ./Requires.bend as R
import ./Model.bend as M
import ./Each.bend as E
import ./Signed.bend as Z
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V
import ./LenTargetPath.bend as P

# The comparison of a member's token with a text, inside this function.
# It names the program 6, the token 7 and the text 8.
def model(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {M.callee1(P.program(data,rows,xs,ys,zs),S.word(id),S.view(text)) == X.same(data,rows,id,text) : S.Value}:
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,X.token(rows,id))
  X.select(data,rows,id,text,
    E.condition(a,b,M.traverse3(S.span(a),a,b,0n)),E.condition(v,b,M.traverse2(S.span(v),v,b,0n)),
    E.shallow(~M.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),a,b),
    E.shallow(~M.traverse2,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),v,b))

def scope(+r: S.Value, +i: S.Value, +t: S.Value, +env: G.Env) -> G.Env:
  G.Bind{8n,t,G.Bind{7n,i,G.Bind{6n,r,env}}}

def deep(+p: S.Policy, +base: G.Env, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) -> S.Value:
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  S.choose(T.logic(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,S.rows(rows)))),
    E.deep(~9n,p,a,b,base),S.seq(r,E.deep(~14n,p,v,b,G.Bind{13n,r,base})))

def opened(+p: S.Policy, +env: G.Env, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {G.eval(C.body1(),scope(P.program(data,rows,xs,ys,zs),S.word(id),S.view(text),env),p) == deep(p,scope(P.program(data,rows,xs,ys,zs),S.word(id),S.view(text),env),data,rows,id,text) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def source(+p: S.Policy, +env: G.Env, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +id: Nat, +text: List<&2,Nat>) ->
  {G.eval(C.body1(),scope(P.program(data,rows,xs,ys,zs),S.word(id),S.view(text),env),p) == X.same(data,rows,id,text) : S.Value}:
  +base = scope(P.program(data,rows,xs,ys,zs),S.word(id),S.view(text),env)
  +r = X.token(rows,id)
  +a = S.view(Nil{})
  +b = S.view(text)
  +v = X.take(data,r)
  +inner : G.Env = G.Bind{13n,r,base}
  %Equal.sym(S.Value,G.eval(C.body1(),base,p),deep(p,base,data,rows,id,text),opened(p,env,data,rows,xs,ys,zs,id,text)) :
    {_ == X.same(data,rows,id,text) : S.Value}
  X.select(data,rows,id,text,E.deep(~9n,p,a,b,base),E.deep(~14n,p,v,b,inner),
    E.call(~9n,~(+q => +k => +i => +e => E.proof(~9n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,a,b,base,Unit{}),
    E.call(~14n,~(+q => +k => +i => +e => E.proof(~14n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,v,b,inner,
      X.argument(data,Nat.is_lt(id,S.rows(rows)),S.row_at(rows,id))))

# The body holds no call that carries a condition of its own.
def unchecked() -> {K.enforce(C.body1(),R.rules()) == C.body1() : G.Expr}:
  {==}
