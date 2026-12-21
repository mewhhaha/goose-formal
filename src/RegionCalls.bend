import Base
import ./Goose.bend as G
import ./ImageGraph.bend as O
import ./ImageTypeFrame.bend as I
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as E
import ./RegionCache.bend as C
import ./RegionCacheSource.bend as K
import ./RegionGraph.bend as H
import ./RegionImageCalls.bend as Y
import ./RegionImageSource.bend as J
import ./RegionRows.bend as F
import ./RegionRule.bend as R
import ./RegionSourceFrame.bend as A
import ./RegionVisit.bend as V
import ./RegionVisitSource.bend as W
import ./Semantics.bend as S
import ./SizeBounds.bend as B
import ./SizeClass.bend as D
import ./SizeGraph.bend as M
import ./SizeFrame.bend as P
import ./SizeTotal.bend as U

def policy(check: Bool,p: S.Policy) -> S.Policy:
  Bool.pick(S.Policy,check,S.Exact{},p)

def image(check: Bool,depth: Nat,links: Nat) -> G.Expr:
  match check:
    case False{}: J.classify(depth,links)
    case True{}: Y.checked(depth,links)

# Relate the program and policy before running either interpreter.
# This keeps conversion independent of the size of the nested bodies.
def adapt(+code: G.Expr,+p: S.Policy,+actual: G.Expr,+q: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
          program: {actual == code : G.Expr},policy: {q == p : S.Policy},
          same: {G.execute(actual,I.input(xs,ys,i,env),q) == X.result(q,xs,ys,i) : S.Value}) ->
  {G.execute(code,I.input(xs,ys,i,env),p) == X.result(p,xs,ys,i) : S.Value}:
  %program : {G.execute(_,I.input(xs,ys,i,env),p) == X.result(p,xs,ys,i) : S.Value}
  %policy : {G.execute(actual,I.input(xs,ys,i,env),_) == X.result(_,xs,ys,i) : S.Value}
  same

def searched(+check: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
             out: {X.outside(i,ys) == False{} : Bool},ok: W.Need(check,S.Query{s},1n,xs,ys,D.At{i})) ->
  {G.execute(image(check,1n+S.rows(ys),1n+S.rows(xs)),I.input(xs,ys,i,env),policy(check,p)) ==
   X.result(policy(check,p),xs,ys,i) : S.Value}:
  match check:
    case False{}:
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      adapt(image(False{},d,n),policy(False{},p),J.classify(d,n),p,xs,ys,i,env,{==},{==},J.source(p,xs,ys,i,env))
    case True{}:
      +out = out
      +d : Nat = 1n+S.rows(ys)
      +n : Nat = 1n+S.rows(xs)
      adapt(image(True{},d,n),policy(True{},p),Y.checked(d,n),S.Exact{},xs,ys,i,env,{==},{==},
        Y.source(xs,ys,i,env,out,H.named(s,1n,xs,ys,i,out,ok)))

# The memo callee's guard concerns the original key and the length of
# the returned table. All traversals preserve that length.
def fits(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +out: {X.outside(i,ys) == False{} : Bool},ok: H.Safe(S.Query{s},1n,xs,ys,D.At{i})) ->
  {B.small(i) == True{} : Bool}:
  +named = H.named(s,1n,xs,ys,i,out,ok)
  B.narrow(E.fields(xs,ys),xs,ys,i,E.ready(xs,ys,i,out,U.left(M.allowed(xs,ys,i),O.allowed(xs,ys,i),named)))

def saved(+check: Bool,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,+r: C.Reply,
          out: {X.outside(i,ys) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          ok: W.Need(check,S.Query{s},1n,xs,ys,D.At{i}),held: F.Held(P.Count{},S.rows(ys),r)) ->
  {A.saved(check,policy(check,p),i,env,C.value(xs,r)) == K.save(policy(check,p),i,C.value(xs,r)) : S.Value}:
  match check p r:
    case False{} S.Exact{} _: {==}
    case False{} S.Modulo{_} _: {==}
    case True{} _ C.Failed{}: {==}
    case True{} _ C.Width{+w,+zs}:
      +value = C.value(xs,C.Width{w,zs})
      +rest = K.prepare(S.Exact{},V.receiver(xs,zs),i)
      +width = S.cast32(S.Exact{},S.word(w))
      +goal = K.save(S.Exact{},i,value)
      bound : {Nat.is_lt(i,S.rows(zs)) == True{} : Bool} =
        %Equal.sym(Nat,S.rows(zs),S.rows(ys),held) : {Nat.is_lt(i,_) == True{} : Bool}
        inside
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},bound) :
        {K.put(i,S.choose(S.binary(S.And{},S.Exact{},S.bit(_),S.bit(B.small(i))),rest,S.Fault{}),width,S.word(w)) == goal : S.Value}
      %Equal.sym(Bool,B.small(i),True{},fits(s,xs,ys,i,out,ok)) :
        {K.put(i,S.choose(S.bit(_),rest,S.Fault{}),width,S.word(w)) == goal : S.Value}
      {==}

def retained(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  F.Held(P.Count{},S.rows(ys),A.after(s,p,xs,i,X.run(p,xs,ys,i))):
  F.after(P.Count{},S.rows(ys),s,p,xs,i,X.run(p,xs,ys,i),F.image(P.Count{},p,xs,ys,i,{==}),
    +m => +zs => +j => F.frame(s,P.Count{},p,m,xs,zs,j,0n,{==}))

def simulate(+check: Bool,+s: S.Schedule,+a: G.Expr,+b: G.Expr,+c: G.Expr,+mode: S.Policy,
             +xs: List<&2,List<&2,Nat>>,+total: Nat,
             structs: W.Walk(check,s,a,policy(check,mode),V.Structs{},xs,total),
             tuples: W.Walk(check,s,b,policy(check,mode),V.Tuples{},xs,total),
             enums: W.Walk(check,s,c,policy(check,mode),V.Enums{},xs,total)) ->
  W.Call(check,S.Query{s},G.Block{A.region(image(check,1n+total,1n+S.rows(xs)),A.prepare(check),a,b,c)},policy(check,mode),xs,total):
  +ys => +i => +env => +count => +ok =>
    +p = policy(check,mode)
    +links : Nat = 1n+S.rows(xs)
    +callee = image(check,1n+total,links)
    +scope = A.base(xs,ys,i,env)
    +r = X.run(p,xs,ys,i)
    +reply = A.after(s,p,xs,i,r)
    +miss = A.miss(check,callee,a,b,c,p,xs,ys,i,env)
    +want = C.value(xs,C.write(p,i,reply))
    +goal = C.value(xs,C.query(p,ys,i,reply))
    %Equal.sym(S.Value,G.execute(G.Block{A.region(callee,A.prepare(check),a,b,c)},W.input(V.receiver(xs,ys),S.word(i),env),p),
      K.begin(p,xs,ys,i,miss),A.aligned(check,callee,a,b,c,p,xs,ys,i,env)) : {_ == goal : S.Value}
    K.query(p,xs,ys,i,miss,reply,+out => +inside => valid => cold =>
      %count : {A.miss(check,image(check,1n+_,links),a,b,c,p,xs,ys,i,env) == want : S.Value}
      %Equal.sym(S.Value,G.execute(image(check,1n+S.rows(ys),links),I.input(xs,ys,i,scope),p),X.value(xs,r),
        searched(check,s,mode,xs,ys,i,scope,out,ok)) :
        {A.saved(check,p,i,scope,A.body(a,b,c,p,scope,i,_)) == want : S.Value}
      %Equal.sym(S.Value,A.body(a,b,c,p,scope,i,X.value(xs,r)),C.value(xs,reply),
        A.inspect(check,s,a,b,c,p,xs,total,ys,env,i,r,count,inside,A.follows(check,s,xs,ys,i,out,ok),
          F.image(P.Count{},p,xs,ys,i,{==}),{==},structs,tuples,enums)) :
        {A.saved(check,p,i,scope,_) == want : S.Value}
      %Equal.sym(S.Value,A.saved(check,p,i,scope,C.value(xs,reply)),K.save(p,i,C.value(xs,reply)),
        saved(check,s,mode,xs,ys,i,scope,reply,out,inside,ok,retained(s,p,xs,ys,i))) :
        {_ == want : S.Value}
      K.commit(p,xs,i,reply,valid))
