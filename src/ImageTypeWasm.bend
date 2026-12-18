import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeCode.bend as V
import ./ImageCode.bend as U
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./Target.bend as T
import ./ImageTypeExecution.bend as Program
import ./ImageTypeSource.bend as Source
import ./ImageTypeFrame.bend as Frame
import ./Goose.bend as G
import ./Capture.bend as Capture
import ./BINDINGS.bend as Names
import ./ImageTypeOutput.bend as O

def project(+code: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            same: {code == C.raw() : W.Code},
            args: {ls == K.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals}) ->
  {W.nested_queries(code,ls,m,T.queries(),R.initial(a),5n,S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) ==
   X.result(S.Modulo{m},xs,R.initial(a),i) : S.Value}:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +v = X.run(S.Modulo{m},xs,ys,i)
  %Equal.sym(W.Code,code,C.raw(),same) :
    {W.nested_queries(_,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     X.result(S.Modulo{m},xs,ys,i) : S.Value}
  O.active(C.raw(),C.whole(V.linked(d,n),U.linked(d,n)),ls,K.params(True{},R.owner(a,xs),i,W.BaseLocals{}),m,xs,ys,v,
    C.linked(d,n),args,Program.execute(a,xs,i,m,True{},W.BaseLocals{}))

def at(+code: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
       same: {code == C.raw() : W.Code},rows: {ys == R.initial(a) : List<&2,List<&2,Nat>>},
       args: {ls == K.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals}) ->
  {W.nested_queries(code,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   X.result(S.Modulo{m},xs,ys,i) : S.Value}:
  %Equal.sym(List<&2,List<&2,Nat>>,ys,R.initial(a),rows) :
    {W.nested_queries(code,ls,m,T.queries(),_,5n,S.put(4n,S.table(xs),S.put(5n,S.table(_),S.blank())),xs) ==
     X.result(S.Modulo{m},xs,_,i) : S.Value}
  project(code,ls,a,xs,i,m,same,args)

def program(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.nested_queries(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   X.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  at(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),a,xs,ys,S.bits64(i),m,{==},{==},{==})

def original(+tree: G.Expr,+env: G.Env,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+p: S.Policy,
             same: {tree == Names.classify() : G.Expr},args: {env == Frame.input(xs,ys,i,G.EmptyEnv{}) : G.Env}) ->
  {G.eval(tree,env,p) == X.result(p,xs,ys,i) : S.Value}:
  %Equal.sym(G.Expr,tree,Names.classify(),same) : {G.eval(_,env,p) == X.result(p,xs,ys,i) : S.Value}
  %Equal.sym(G.Env,env,Frame.input(xs,ys,i,G.EmptyEnv{}),args) :
    {G.eval(Names.classify(),_,p) == X.result(p,xs,ys,i) : S.Value}
  Source.source(p,xs,ys,i,G.EmptyEnv{})

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) ->
  {G.eval(Capture.tree(),Capture.inputs(xs,ys,i),S.Modulo{m}) == X.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}:
  original(Capture.tree(),Capture.inputs(xs,ys,i),xs,ys,S.bits64(i),S.Modulo{m},{==},{==})

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
              +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.nested_queries(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.eval(Capture.tree(),Capture.inputs(xs,ys,i),S.Modulo{m}) : S.Value}:
  +out = X.result(S.Modulo{m},xs,ys,S.bits64(i))
  +target = G.eval(Capture.tree(),Capture.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.nested_queries(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),m,T.queries(),ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    out,target,program(xs,ys,i,r,d,h,e,g,m),Equal.sym(S.Value,target,out,source(xs,ys,i,m)))
