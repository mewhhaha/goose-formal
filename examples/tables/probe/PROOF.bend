import Base
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Complement.bend as Twice
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Links.bend as L
import ./Model.bend as Model
import ./ProbeResult.bend as D
import ./ProbeSource.bend as U
import ./ProbeTable.bend as T
import ./Refine.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat) ->
  {Model.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  U.translation(xs,ys,id)

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +d: Nat, +j: Nat,
           inside: Z.Below(d,S.rows(xs)), all: D.Every(xs,ys,S.bits64(id),d,j)) ->
  {Model.run(xs,ys,id) == S.word(j) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  %D.enough(n,d,j,A.weaken(d,S.rows(xs),inside)) : {Model.run(xs,ys,id) == _ : S.Value}
  %all(n,S.Exact{}) : {Model.run(xs,ys,id) == _ : S.Value}
  %U.source(xs,ys,id,S.Exact{}) : {Model.run(xs,ys,id) == _ : S.Value}
  translation(xs,ys,id)

def answer(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat,
           solution: D.Answer(xs,ys,S.bits64(id))) ->
  Laws.FirstSlot(xs,ys,S.bits64(id),Model.run(xs,ys,id)):
  (+m,size,+d,+j,limit,bound,path,all,other) = solution
  L.twice({S.rows(xs) == 1n+m : Nat},Laws.FirstSlot(xs,ys,S.bits64(id),Model.run(xs,ys,id)),
    R.duplicate(Nat,S.rows(xs),1n+m,size),a => b =>
    L.twice(Z.Below(d,1n+m),Laws.FirstSlot(xs,ys,S.bits64(id),Model.run(xs,ys,id)),
      Twice.twice(d,1n+m,limit),u => v =>
      (m,d,j,a,u,bound,path,result(xs,ys,id,d,j,
        %Equal.sym(Nat,S.rows(xs),1n+m,b) : Z.Below(d,_)
        v,all),other)))

def Laws.first(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  answer(xs,ys,id,D.answer(xs,ys,S.bits64(id),T.shape(xs,S.rows(ys),ok)))

def total(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, id: Nat, v: S.Value,
          evidence: Laws.FirstSlot(xs,ys,id,v)) -> (&answer:S.Atom -> {v == S.Good{answer} : S.Value}):
  (m,d,j,size,limit,bound,path,eq,other) = evidence
  (S.Word{j},eq)

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  total(xs,ys,S.bits64(id),Model.run(xs,ys,id),Laws.first(xs,ys,id,ok))

def Safety.satisfiable():
  ([[0n]],[],0n,{==})
