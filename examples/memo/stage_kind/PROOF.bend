import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./ImageTypeRule.bend as X
import ./LAWS.bend as L
import ./Model.bend as M
import ./RunRule.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./StageCapture.bend as F
import ./StageModel.bend as A
import ./StageRule.bend as Rule
import ./StageSource.bend as B
import ./StageTotal.bend as T

def observe(+tree: G.Expr,+body: G.Expr,+env: G.Env,+scope: G.Env,+p: S.Policy,+v: S.Value,
            same: {tree == body : G.Expr},args: {env == scope : G.Env},ok: {G.eval(body,scope,p) == v : S.Value}) ->
  {G.eval(tree,env,p) == v : S.Value}:
  %Equal.sym(G.Expr,tree,body,same) : {G.eval(_,env,p) == v : S.Value}
  %Equal.sym(G.Env,env,scope,args) : {G.eval(body,_,p) == v : S.Value}
  ok

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,id),p) == Rule.result(p,xs,ys,S.bits64(id)) : S.Value}:
  +i = S.bits64(id)
  observe(C.tree(),B.program(),C.inputs(xs,ys,id),F.input(xs,ys,i),p,Rule.result(p,xs,ys,i),{==},{==},B.result(p,xs,ys,i))

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = Rule.result(S.Exact{},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,A.exact(xs,ys,id),Equal.sym(S.Value,v,r,source(S.Exact{},xs,ys,id)))

def L.stage(xs,ys,id):
  A.exact(xs,ys,id)

def L.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  +v = Bool.pick(Rule.Reply,Nat.is_lt(i,S.rows(ys)),Rule.select(S.Exact{},xs,ys,i),Rule.Failed{})
  %out : {M.run(xs,ys,id) == Rule.value(xs,Bool.pick(Rule.Reply,_,Rule.Staged{0n,ys},v)) : S.Value}
  L.stage(xs,ys,id)

# Both cases inside the table read the same row.
def reached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,
            out: {X.outside(S.bits64(id),ys) == False{} : Bool},
            inside: {Nat.is_lt(S.bits64(id),S.rows(ys)) == True{} : Bool}) ->
  {M.run(xs,ys,id) == Rule.value(xs,Rule.select(S.Exact{},xs,ys,S.bits64(id))) : S.Value}:
  +i = S.bits64(id)
  +r = Rule.select(S.Exact{},xs,ys,i)
  %inside : {M.run(xs,ys,id) == Rule.value(xs,Bool.pick(Rule.Reply,_,r,Rule.Failed{})) : S.Value}
  %out : {M.run(xs,ys,id) == Rule.value(xs,Bool.pick(Rule.Reply,_,Rule.Staged{0n,ys},
    Bool.pick(Rule.Reply,Nat.is_lt(i,S.rows(ys)),r,Rule.Failed{}))) : S.Value}
  L.stage(xs,ys,id)

def L.other(xs,ys,id,out,inside,kind):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  %kind : {M.run(xs,ys,id) == Rule.value(xs,Bool.pick(Rule.Reply,_,
    Rule.after(S.Exact{},xs,i,R.run(S.Exact{},xs,ys,i)),Rule.imaged(X.run(S.Exact{},xs,ys,i)))) : S.Value}
  reached(xs,ys,id,out,inside)

def L.growing(xs,ys,id,out,inside,kind):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  %kind : {M.run(xs,ys,id) == Rule.value(xs,Bool.pick(Rule.Reply,_,
    Rule.after(S.Exact{},xs,i,R.run(S.Exact{},xs,ys,i)),Rule.imaged(X.run(S.Exact{},xs,ys,i)))) : S.Value}
  reached(xs,ys,id,out,inside)

def L.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  +i = S.bits64(id)
  T.observe(xs,M.run(xs,ys,id),Rule.run(S.Exact{},xs,ys,i),T.total(xs,ys,i,ok),L.stage(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

# A grow array of integers reaches every check in front of a call.
def Safety.satisfiable():
  ([],[[3n],[5n,0n,0n,0n,0n,0n,0n,0n,0n,3n]],1n,{==})
