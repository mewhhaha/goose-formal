import Base
import ./BINDINGS.bend as N
import ./SizeMeaning.bend as X
import ./FieldAgreement.bend as F
import ./LayoutSchedule.bend as J
import ./SizeFrame.bend as T
import ./SizePlan.bend as P
import ./SizeClass.bend as D
import ./QueryAgreement.bend as Q
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Capture.bend as C
import ./Model.bend as M

# Separate the two conversions at the capture boundary. The interpreter
# need not normalize the expanded body while checking the recursive call.
def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.prepare(C.tree(),C.inputs(xs,ys,i)) == G.Block{Q.tree(1n+S.rows(ys),1n+S.rows(xs))} : G.Expr}:
  {==}

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def evaluated(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +plan: S.Schedule, +body: G.Expr,
              ih: F.Call(plan,body)) ->
  {N.query(plan,input(xs,ys),S.word64(i),S.Fault{}) ==
   G.execute(G.Block{body},C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  F.use(plan,body,ih,input(xs,ys),S.word64(i),G.EmptyEnv{})

def kernel(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +plan: S.Schedule, +body: G.Expr,
           model: {M.run(xs,ys,i) == N.query(plan,input(xs,ys),S.word64(i),S.Fault{}) : S.Value},
           program: {G.prepare(C.tree(),C.inputs(xs,ys,i)) == G.Block{body} : G.Expr},
           ih: F.Call(plan,body)) ->
  {M.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +r = N.query(plan,input(xs,ys),S.word64(i),S.Fault{})
  +args = C.inputs(xs,ys,i)
  %Equal.sym(S.Value,M.run(xs,ys,i),r,model) : {_ == G.eval(C.tree(),args,S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,G.prepare(C.tree(),args),G.Block{body},program) :
    {r == G.execute(_,args,S.Exact{}) : S.Value}
  evaluated(xs,ys,i,plan,body,ih)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  kernel(xs,ys,i,S.schedule(d,n),Q.tree(d,n),{==},prepared(xs,ys,i),Q.theorem(d,n))

def denotes(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
            valid: {J.valid(s,True{}) == True{} : Bool}) ->
  {G.execute(P.code(s),C.inputs(xs,ys,i),p) == D.value(xs,D.run(s,p,xs,ys,D.At{S.bits64(i)},D.Class0{})) : S.Value}:
  X.induction(s,True{},p,xs,valid)(ys,S.bits64(i),G.EmptyEnv{})

def executed(+s: S.Schedule,+body: G.Expr,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
             program: {G.prepare(C.tree(),C.inputs(xs,ys,i)) == G.Block{body} : G.Expr},
             alias: {P.code(s) == body : G.Expr}, valid: {J.valid(s,True{}) == True{} : Bool}) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == D.value(xs,D.run(s,p,xs,ys,D.At{S.bits64(i)},D.Class0{})) : S.Value}:
  +args = C.inputs(xs,ys,i)
  +v = D.value(xs,D.run(s,p,xs,ys,D.At{S.bits64(i)},D.Class0{}))
  %Equal.sym(G.Expr,G.prepare(C.tree(),args),G.Block{body},program) : {G.execute(_,args,p) == v : S.Value}
  %alias : {G.execute(_,args,p) == v : S.Value}
  denotes(s,p,xs,ys,i,valid)

def source(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == D.result(p,xs,ys,S.bits64(i)) : S.Value}:
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  executed(S.schedule(d,n),Q.tree(d,n),p,xs,ys,i,prepared(xs,ys,i),P.source(d,n),J.schedule(d,n))

def exact(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == D.result(S.Exact{},xs,ys,S.bits64(i)) : S.Value}:
  Equal.trans(S.Value,M.run(xs,ys,i),G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),
    D.result(S.Exact{},xs,ys,S.bits64(i)),translation(xs,ys,i),source(S.Exact{},xs,ys,i))

# Project the actual source result. Stores may materialize implicit
# trailing zeros, so compare cells and the row count, not row lengths.
def observed(q: T.Probe,old: Nat,v: S.Value) -> Type:
  match v:
    case S.Fault{}: Unit
    case S.Good{S.Pair{S.Word{n},S.Field{4n,S.Table{xs},S.Field{5n,S.Table{ys},S.EmptyRecord{}}}}}:
      {T.read(q,ys) == old : Nat}
    case _: Empty

def observe(+q: T.Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+r: D.Reply,ok: T.Held(q,old,r)) ->
  observed(q,old,D.value(xs,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{c,ys}: ok

def frame(+q: T.Probe,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
          stable: {T.stable(q) == True{} : Bool}) ->
  observed(q,T.read(q,ys),M.run(xs,ys,i)):
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  +k : D.Cursor = D.At{S.bits64(i)}
  +r = D.run(s,S.Exact{},xs,ys,k,D.Class0{})
  %Equal.sym(S.Value,M.run(xs,ys,i),D.value(xs,r),exact(xs,ys,i)) :
    observed(q,T.read(q,ys),_)
  observe(q,T.read(q,ys),xs,r,T.frame(s,q,S.Exact{},xs,ys,k,D.Class0{},stable))
