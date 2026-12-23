import Base
import ./Capture.bend as Capture
import ./Goose.bend as G
import ./GuardIteration.bend as Loop
import ./GuardScanCode.bend as C
import ./GuardScanExecution.bend as Scan
import ./PROOF.bend as Source
import ./RunMachine.bend as Self
import ./RunMachineCode.bend as M
import ./Semantics.bend as S
import ./SizeCode.bend as V
import ./SizeReturn.bend as R
import ./StageCode.bend as B
import ./StageExecution.bend as Run
import ./StageOutput.bend as Output
import ./StageRule.bend as Rule
import ./Target.bend as Target
import ./Wasm.bend as W

# The element of the selected row starts the guarded scan. The size
# query after a false reply and the image query use the same schedule.
def project(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            same: {raw == Target.code() : W.Code},args: {ls == M.params(R.owner(a,xs),i) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,Target.queries(),1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    ls,m,R.initial(a),5n,S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) ==
   Rule.result(S.Modulo{m},xs,R.initial(a),i) : S.Value}:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +r = Rule.run(S.Modulo{m},xs,ys,i)
  +j = S.cell(S.row_at(ys,i),1n)
  +scan = C.whole(C.size(d,n))
  +image = B.image(d,n)
  %Equal.sym(W.Code,raw,Target.code(),same) :
    {W.walk_framed(W.embedded(_,Target.queries(),d,n),ls,m,ys,5n,
      S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) == Rule.result(S.Modulo{m},xs,ys,i) : S.Value}
  Output.active(W.embedded(Target.code(),Target.queries(),d,n),B.whole(M.whole(scan),V.linked(d,n),image),ls,
    M.params(R.owner(a,xs),i),m,xs,ys,r,B.linked(d,n),args,B.budget(d,n),
    Run.execute(M.whole(scan),image,a,xs,i,m,
      Self.nested(scan,a,xs,i,m,Scan.execute(a,xs,j,m,False{},W.BaseLocals{},Loop.loop(a,xs,j,m))),
      Run.image(a,xs,i,m,False{},W.BaseLocals{})))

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
