import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeProbe.bend as K
import ./RunRule.bend as G
import ./RunMachineCode.bend as M
import ./RunMachine.bend as Execute
import ./GuardScanCode.bend as C
import ./GuardIteration.bend as B
import ./GuardScanExecution.bend as Program
import ./Target.bend as T
import ./GuardScanOutput.bend as O

def project(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            same: {raw == T.code() : W.Code},args: {ls == K.params(True{},R.owner(a,xs),i,W.BaseLocals{}) : W.Locals}) ->
  {W.walk_framed(W.embedded(raw,T.queries(),1n+S.rows(R.initial(a)),1n+S.rows(xs)),ls,m,R.initial(a),5n,
     S.put(4n,S.table(xs),S.put(5n,S.table(R.initial(a)),S.blank())),xs) ==
   G.result(S.Modulo{m},xs,R.initial(a),i) : S.Value}:
  +ys = R.initial(a)
  +d : Nat = 1n+S.rows(ys)
  +n : Nat = 1n+S.rows(xs)
  +r = G.run(S.Modulo{m},xs,ys,i)
  +j = S.cell(S.row_at(ys,i),1n)
  +child = C.whole(C.size(d,n))
  %Equal.sym(W.Code,raw,T.code(),same) :
    {W.walk_framed(W.embedded(_,T.queries(),d,n),ls,m,ys,5n,
       S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank())),xs) ==
     G.result(S.Modulo{m},xs,ys,i) : S.Value}
  O.active(W.embedded(T.code(),T.queries(),d,n),M.whole(child),ls,
    K.params(True{},R.owner(a,xs),i,W.BaseLocals{}),m,xs,ys,r,M.linked(d,n),args,M.budget(d,n),
    Execute.execute(child,a,xs,ys,i,m,{==},Program.execute(a,xs,ys,j,m,False{},W.BaseLocals{},{==},B.loop(a,xs,j,m))))

# Relate the header projection to the actual table before substituting
# addresses. This keeps the linker and the size schedule abstract during
# conversion of the two input locals.
def at(+raw: W.Code,+ls: W.Locals,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
       same: {raw == T.code() : W.Code}, rows: {ys == R.initial(a) : List<&2,List<&2,Nat>>},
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
