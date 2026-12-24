import Base
import ./CallCode.bend as K
import ./CallExecution.bend as Calls
import ./Capture.bend as Capture
import ./Goose.bend as G
import ./GuardIteration.bend as Loop
import ./GuardScanCode.bend as C
import ./GuardScanExecution.bend as Scan
import ./PROOF.bend as Source
import ./RunMachine.bend as Self
import ./RunMachineCode.bend as M
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./SizeCode.bend as V
import ./SizeReturn.bend as R
import ./StageCode.bend as B
import ./StageExecution.bend as Run
import ./StageMachine.bend as N
import ./StageOutput.bend as Output
import ./StageRule.bend as Rule
import ./Target.bend as Target
import ./Wasm.bend as W

# The element of the selected row starts the guarded scan. A false
# reply is followed by the size query on the rows that it returned.
def grow(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+both: Bool,+image: W.Code) ->
  {R.finish(N.grown(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),image,
     W.resume(M.child(M.whole(C.whole(C.size(1n+S.rows(R.initial(a)),1n+S.rows(xs)))),
       R.owner(a,xs),i,R.initial(a),m,1n+S.rows(xs)),
       N.ready(both,R.owner(a,xs),i,S.cell(S.row_at(R.initial(a),i),0n))),m,1n+S.rows(xs))) ==
   N.end(Rule.after(S.Modulo{m},xs,i,U.run(S.Modulo{m},xs,R.initial(a),i))) : W.Flow}:
  +j = S.cell(S.row_at(R.initial(a),i),1n)
  +scan = C.whole(C.size(1n+S.rows(R.initial(a)),1n+S.rows(xs)))
  Run.grow(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),image,
    M.child(M.whole(scan),R.owner(a,xs),i,R.initial(a),m,1n+S.rows(xs)),
    a,xs,i,S.cell(S.row_at(R.initial(a),i),0n),both,m,
    Self.nested(scan,a,xs,R.initial(a),i,m,{==},Scan.execute(a,xs,R.initial(a),j,m,False{},W.BaseLocals{},{==},Loop.loop(a,xs,j,m))),
    +zs => +k => length => Calls.size(a,xs,zs,k,m,False{},W.BaseLocals{},length))

# The two array modes differ in their locals. The image query uses the
# same schedule as both of them.
def project(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            same: {raw == Target.code() : W.Code},args: {ls == M.params(R.owner(a,xs),i) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,Target.queries(),1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    ls,m,R.initial(a),5n,S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) ==
   Rule.result(S.Modulo{m},xs,R.initial(a),i) : S.Value}:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +r = Rule.run(S.Modulo{m},xs,ys,i)
  +scan = C.whole(C.size(d,n))
  +image = K.image(d,n)
  %Equal.sym(W.Code,raw,Target.code(),same) :
    {W.walk_framed(W.embedded(_,Target.queries(),d,n),ls,m,ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == Rule.result(S.Modulo{m},xs,ys,i) : S.Value}
  Output.active(W.embedded(Target.code(),Target.queries(),d,n),B.whole(M.whole(scan),V.linked(d,n),image),ls,
    M.params(R.owner(a,xs),i),m,xs,ys,r,B.linked(d,n),args,B.budget(d,n),
    Run.execute(M.whole(scan),V.linked(d,n),image,a,xs,i,m,
      grow(a,xs,i,m,False{},image),grow(a,xs,i,m,True{},image),Calls.image(a,xs,i,m,False{},W.BaseLocals{})))

# Compare the input frame before unfolding the linked code and schedule.
def at(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
       same: {raw == Target.code() : W.Code},rows: {ys == R.initial(a) : List<&2,List<&2,Nat>>},
       args: {ls == M.params(R.owner(a,xs),i) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),ls,m,ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == Rule.result(S.Modulo{m},xs,ys,i) : S.Value}:
  %Equal.sym(List<&2,List<&2,Nat>>,ys,R.initial(a),rows) :
    {W.walk_framed(W.embedded(raw,Target.queries(),1n+S.rows(_),1n+S.rows(xs)),ls,m,_,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(_),S.blank())),xs) == Rule.result(S.Modulo{m},xs,_,i) : S.Value}
  project(raw,ls,a,xs,i,m,same,args)

def program(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +r: Nat,+d: Nat,+h: Nat,+e: Nat,+g: Nat,+m: Nat) ->
  {W.walk_framed(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),
    Target.inputs(xs,ys,i,r,d,h,e,g),m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
   Rule.result(S.Modulo{m},xs,ys,S.bits64(i)) : S.Value}:
  +a : R.ABI = R.Header{r,d,h,e,g,ys}
  at(Target.code(),Target.inputs(xs,ys,i,r,d,h,e,g),a,xs,ys,S.bits64(i),m,{==},{==},{==})

def Target.execution(xs,ys,i,r,d,h,e,g,m):
  +xs = xs
  +ys = ys
  +i = i
  +r = r
  +d = d
  +h = h
  +e = e
  +g = g
  +m = m
  +reply = Rule.result(S.Modulo{m},xs,ys,S.bits64(i))
  +actual = G.eval(Capture.tree(),Capture.inputs(xs,ys,i),S.Modulo{m})
  Equal.trans(S.Value,W.walk_framed(W.embedded(Target.code(),Target.queries(),1n+S.rows(ys),1n+S.rows(xs)),
    Target.inputs(xs,ys,i,r,d,h,e,g),m,ys,5n,S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs),
    reply,actual,program(xs,ys,i,r,d,h,e,g,m),Equal.sym(S.Value,actual,reply,Source.source(S.Modulo{m},xs,ys,i)))
