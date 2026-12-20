import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./SizeClass.bend as D
import ./ImageTypeRule.bend as X
import ./GuardRule.bend as G
import ./GuardScanCode.bend as C
import ./GuardIteration.bend as B
import ./GuardScanExecution.bend as Program
import ./GuardPublish.bend as Pub
import ./Target.bend as T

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

# Tie the actual locals, scratch allowance and both bounds to the
# ordinary framed walk over the nested-query linker's exact output.
def active(+code: W.Code,+body: W.Code,+ls: W.Locals,+frame: W.Locals,+m: Nat,
           +xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+r: X.Reply,
           same: {code == body : W.Code},args: {ls == frame : W.Locals},
           budget: {W.allowance(body) == W.scratch() : Nat},
           ok: {R.finish(W.limited(body,R.start(frame,ys),m,1n+S.rows(xs))) == Pub.end(r) : W.Flow}) ->
  {W.walk_framed(code,ls,m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
    X.value(xs,r) : S.Value}:
  +input : S.Value = S.Good{D.record(xs,ys)}
  +n : Nat = 1n+S.rows(xs)
  %Equal.sym(W.Locals,ls,frame,args) :
    {W.walk_framed(code,_,m,ys,5n,input,xs) == X.value(xs,r) : S.Value}
  %Equal.sym(W.Code,code,body,same) :
    {W.walk_framed(_,frame,m,ys,5n,input,xs) == X.value(xs,r) : S.Value}
  %Equal.sym(Nat,W.allowance(body),W.scratch(),budget) :
    {W.revision_result(W.limited_in(body,R.start(frame,ys),m,n,_),5n,input) == X.value(xs,r) : S.Value}
  publish(W.limited(body,R.start(frame,ys),m,n),r,xs,ys,ok)

def project(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            same: {raw == C.raw() : W.Code},args: {ls == K.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,T.queries(),1n+S.rows(R.initial(a)),1n+S.rows(xs)),ls,m,R.initial(a),5n,
     S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) ==
   G.result(S.Modulo{m},xs,R.initial(a),i) : S.Value}:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +r = G.run(S.Modulo{m},xs,ys,i)
  %Equal.sym(W.Code,raw,C.raw(),same) :
    {W.walk_framed(W.embedded(_,T.queries(),d,n),ls,m,ys,5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     G.result(S.Modulo{m},xs,ys,i) : S.Value}
  active(W.embedded(C.raw(),T.queries(),d,n),C.whole(C.size(d,n)),ls,
    K.params(True{},R.owner(a,xs),i,W.BaseLocals{}),m,xs,ys,r,C.linked(d,n),args,C.budget(d,n),
    Program.execute(a,xs,i,m,True{},W.BaseLocals{},B.loop(a,xs,i,m)))

# Relate the header projection to the actual table before substituting
# addresses. This keeps the linker and the size schedule abstract during
# conversion of the two input locals.
def at(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
       same: {raw == C.raw() : W.Code}, rows: {ys == R.initial(a) : List<&2,List<&2,Nat>>},
       args: {ls == K.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,T.queries(),1n+S.rows(ys),1n+S.rows(xs)),ls,m,ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.result(S.Modulo{m},xs,ys,i) : S.Value}:
  %Equal.sym(List<&2,List<&2,Nat>>,ys,R.initial(a),rows) :
    {W.walk_framed(W.embedded(raw,T.queries(),1n+S.rows(_),1n+S.rows(xs)),ls,m,_,5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(_),S.blank())),xs) ==
     G.result(S.Modulo{m},xs,_,i) : S.Value}
  project(raw,ls,a,xs,i,m,same,args)

def program(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.walk_framed(W.embedded(T.code(),T.queries(),1n+S.rows(ys),1n+S.rows(xs)),
      T.inputs(xs,ys,i,r,d,h,e,g),m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   G.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  at(T.code(),T.inputs(xs,ys,i,r,d,h,e,g),a,xs,ys,S.bits64(i),m,{==},{==},{==})
