import Base
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Goose.bend as G
import ./MarkTail.bend as K
import ./MarkTailMachine.bend as M
import ./MarkTailSource.bend as P
import ./Model.bend as Model
import ./Requires.bend as E
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# The recursion as the whole captured function.
def model(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat) ->
  {Model.query0(n,P.record(xs,ys),S.word(j)) == K.value(xs,K.search(n,xs,ys,j)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +next = K.cell(xs,K.cell(ys,j,0n),1n)
      P.turn(False{},S.Exact{},xs,ys,j,+v => Model.query0(k,P.record(xs,ys),v),K.search(k,xs,ys,next),
        model(k,xs,ys,next),P.kept(k,xs,ys,next))

def effect(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == K.value(xs,K.result(xs,ys,i)) : S.Value}:
  model(1n+S.rows(ys),xs,ys,i)

def entered(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(Bool.pick(G.Expr,checked,Q.enforce(C.tree(),E.rules()),C.tree()),C.inputs(xs,ys,i),p) ==
   K.value(xs,P.asked(1n+S.rows(ys),False{},xs,ys,i)) : S.Value}:
  match checked:
    case True{}: P.calls(1n+S.rows(ys),1n+S.rows(xs),True{},xs,ys,i,G.EmptyEnv{},p)
    case False{}: P.calls(1n+S.rows(ys),1n+S.rows(xs),False{},xs,ys,i,G.EmptyEnv{},p)

def source(+checked: Bool, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(Bool.pick(G.Expr,checked,Q.enforce(C.tree(),E.rules()),C.tree()),C.inputs(xs,ys,i),p) ==
   K.value(xs,K.result(xs,ys,i)) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  %P.free(n,xs,ys,i) : {G.eval(Bool.pick(G.Expr,checked,Q.enforce(C.tree(),E.rules()),C.tree()),C.inputs(xs,ys,i),p) == K.value(xs,_) : S.Value}
  entered(checked,xs,ys,i,p)

def machine(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat) ->
  {W.recursive(T.code(),T.inputs(xs,ys,i,r,d,h,e,a),m,T.recursion(),ys,1n,S.Good{K.owner(xs,ys)},xs) ==
   K.value(xs,K.result(xs,ys,i)) : S.Value}:
  +n : Nat = 1n+S.rows(ys)
  +k : Nat = 1n+S.rows(xs)
  +flow = W.exec(W.descend(n,k,T.recursion(),T.code()),M.start(True{},M.owner(xs,ys,r,d,h,e,a),ys,i),m)
  +input : S.Value = S.Good{K.owner(xs,ys)}
  +reply = K.result(xs,ys,i)
  %M.outcome(reply,xs,ys) : {W.revision_result(flow,1n,input) == _ : S.Value}
  %M.deep(n,True{},k,xs,ys,ys,r,d,h,e,a,i,m,{==}) : {W.revision_result(flow,1n,input) == M.observe(_,1n,input) : S.Value}
  M.shown(flow,1n,input)
