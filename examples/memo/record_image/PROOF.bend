import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./FrameOwner.bend as M
import ./RecordImage.bend as X
import ./RecordImageEntry.bend as E
import ./RecordImageModel.bend as P
import ./RecordImageSafety.bend as F
import ./RecordImageSource.bend as O
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Refine.bend as Q
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S

def L.follows(xs,ys,id,f):
  P.run(xs,ys,id,f)

def L.refuses(xs,ys,id,f,plain):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +i = S.bits64(id)
  +k : M.Rule = M.Plain{S.Exact{}}
  Equal.trans(S.Value,Model.run(xs,ys,id,f),X.run(k,xs,ys,i,f),M.no(xs,ys),
    P.run(xs,ys,id,f),F.passing(S.rows(ys),k,xs,ys,i,f,plain))

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+f: Bool) ->
  {Model.run(xs,ys,id,f) == G.eval(C.tree(),C.inputs(xs,ys,id,f),S.Exact{}) : S.Value}:
  +i = S.bits64(id)
  +p : S.Policy = S.Exact{}
  Equal.trans(S.Value,Model.run(xs,ys,id,f),X.run(M.Plain{p},xs,ys,i,f),G.eval(C.tree(),C.inputs(xs,ys,id,f),p),
    P.run(xs,ys,id,f),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,id,f),p),X.run(M.Plain{p},xs,ys,i,f),O.unchecked(p,xs,ys,id,f)))

def Safety.total(xs,ys,id,f,ok):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +i = S.bits64(id)
  +ready : {F.ready(1n+S.rows(ys),xs,ys,i) == True{} : Bool} = E.entry(xs,ys,i,f,ok)
  Q.value_result(Model.run(xs,ys,id,f),
    %Equal.sym(S.Value,Model.run(xs,ys,id,f),X.run(M.Plain{S.Exact{}},xs,ys,i,f),P.run(xs,ys,id,f)) : Q.Defined(_)
    F.total(xs,S.rows(ys),X.run(M.Plain{S.Exact{}},xs,ys,i,f),X.run(M.Checked{},xs,ys,i,f),F.walk(1n+S.rows(ys),xs,ys,i,f,ready)))

def Safety.calls(xs,ys,id,f,ok):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +i = S.bits64(id)
  +p : M.Rule = M.Plain{S.Exact{}}
  +q : M.Rule = M.Checked{}
  +ready : {F.ready(1n+S.rows(ys),xs,ys,i) == True{} : Bool} = E.entry(xs,ys,i,f,ok)
  +kept = G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,ys,id,f),S.Exact{})
  +plain = G.eval(C.tree(),C.inputs(xs,ys,id,f),S.Exact{})
  Equal.trans(S.Value,kept,X.run(q,xs,ys,i,f),plain,O.guarded(xs,ys,id,f),
    Equal.trans(S.Value,X.run(q,xs,ys,i,f),X.run(p,xs,ys,i,f),plain,F.agreed(xs,S.rows(ys),X.run(p,xs,ys,i,f),X.run(q,xs,ys,i,f),F.walk(1n+S.rows(ys),xs,ys,i,f,ready)),
      Equal.sym(S.Value,plain,X.run(p,xs,ys,i,f),O.unchecked(S.Exact{},xs,ys,id,f))))

def Safety.satisfiable():
  ([],[],0n,False{},{==})
