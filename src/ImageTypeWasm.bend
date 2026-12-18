import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeCode.bend as V
import ./ImageCode.bend as U
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./ImageTypeCode.bend as C
import ./Target.bend as T
import ./ImageTypePublish.bend as Pub
import ./ImageTypeExecution.bend as Program
import ./ImageTypeSource.bend as Source
import ./ImageTypeFrame.bend as Frame
import ./Goose.bend as G
import ./Capture.bend as Capture
import ./BINDINGS.bend as Names

def observe(+r: X.Reply,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) ->
  {R.observe(Pub.end(r),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,zs}: {==}

def publish(+f: W.Flow,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            ok: {R.finish(f) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(f,5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  Equal.trans(S.Value,W.revision_result(f,5n,input),R.observe(R.finish(f),5n,input),X.value(xs,r),R.result(f,5n,input),
    (%Equal.sym(W.Flow,R.finish(f),Pub.end(r),ok) : {R.observe(_,5n,input) == X.value(xs,r) : S.Value}
      observe(r,xs,ys)))

def linked(+raw: W.Code,+body: W.Code,+entry: W.Flow,+m: Nat,+r: X.Reply,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           same: {raw == body : W.Code},ok: {R.finish(W.exec(body,entry,m)) == Pub.end(r) : W.Flow}) ->
  {W.revision_result(W.exec(raw,entry,m),5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))) == X.value(xs,r) : S.Value}:
  %Equal.sym(W.Code,raw,body,same) :
    {W.revision_result(W.exec(_,entry,m),5n,S.Good{D.record(xs,ys)}) == X.value(xs,r) : S.Value}
  publish(W.exec(body,entry,m),r,xs,ys,ok)

# Keep the raw quote, frame and table abstract until their respective
# equalities are in place. Otherwise conversion unfolds both recursive
# Wasm bodies when comparing equivalent presentations of the receiver.
def active(+code: W.Code,+body: W.Code,+ls: W.Locals,+frame: W.Locals,+m: Nat,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
           same: {W.embedded(code,T.queries(),1n+S.rows(ys),1n+S.rows(xs)) == body : W.Code},
           args: {ls == frame : W.Locals},
           ok: {R.finish(W.exec(body,R.start(frame,ys),m)) == Pub.end(r) : W.Flow}) ->
  {W.nested_queries(code,ls,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   X.value(xs,r) : S.Value}:
  %Equal.sym(W.Locals,ls,frame,args) :
    {W.nested_queries(code,_,m,T.queries(),ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     X.value(xs,r) : S.Value}
  linked(W.embedded(code,T.queries(),1n+S.rows(ys),1n+S.rows(xs)),body,R.start(frame,ys),m,r,xs,ys,same,ok)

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
  active(C.raw(),C.whole(V.linked(d,n),U.linked(d,n)),ls,K.params(True{},R.owner(a,xs),i,W.BaseLocals{}),m,xs,ys,v,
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
