import Base
import ./Goose.bend as G
import ./Capture.bend as C
import ./Semantics.bend as S
import ./Model.bend as M
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./GuardRule.bend as R
import ./GuardModel.bend as B
import ./GuardSource.bend as P
import ./GuardTotal.bend as A
import ./LAWS.bend as L
import ./Safety.bend as Safety

def translation(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat) ->
  {M.run(xs,ys,id) == G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{}) : S.Value}:
  +v = G.eval(C.tree(),C.inputs(xs,ys,id),S.Exact{})
  +r = R.result(S.Exact{},xs,ys,S.bits64(id))
  Equal.trans(S.Value,M.run(xs,ys,id),r,v,B.exact(xs,ys,id),
    Equal.sym(S.Value,v,r,P.source(S.Exact{},xs,ys,id)))

def L.guarded(xs,ys,id):
  B.exact(xs,ys,id)

def L.outside(xs,ys,id,out):
  +xs = xs
  +ys = ys
  +id = id
  %Equal.sym(S.Value,M.run(xs,ys,id),R.result(S.Exact{},xs,ys,S.bits64(id)),L.guarded(xs,ys,id)) :
    {_ == X.value(xs,X.Flagged{False{},ys}) : S.Value}
  %A.skip(S.Exact{},xs,ys,S.bits64(id),out) :
    {R.result(S.Exact{},xs,ys,S.bits64(id)) == X.value(xs,_) : S.Value}
  {==}

def selected(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,+c: Maybe<&2,D.Class>,
             inside: {X.outside(S.bits64(id),ys) == False{} : Bool},
             valid: {Bool.and(Nat.is_lt(S.bits64(id),S.rows(ys)),D.valid_key(S.Exact{},S.bits64(id))) == True{} : Bool},
             test: {R.lookup(ys,S.bits64(id)) == c : Maybe<&2,D.Class>}) ->
  {M.run(xs,ys,id) == X.value(xs,X.select(ys,c,R.miss(xs,ys,S.bits64(id),S.Exact{},S.row_at(ys,S.bits64(id))))) : S.Value}:
  +i = S.bits64(id)
  +miss = R.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))
  +end = X.value(xs,X.select(ys,c,miss))
  +r = X.select(ys,R.lookup(ys,i),miss)
  +key = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  %Equal.sym(S.Value,M.run(xs,ys,id),R.result(S.Exact{},xs,ys,i),L.guarded(xs,ys,id)) : {_ == end : S.Value}
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {X.value(xs,Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,key,r,X.Failed{}))) == end : S.Value}
  %Equal.sym(Bool,key,True{},valid) : {X.value(xs,Bool.pick(X.Reply,_,r,X.Failed{})) == end : S.Value}
  %Equal.sym(Maybe<&2,D.Class>,R.lookup(ys,i),c,test) : {X.value(xs,X.select(ys,_,miss)) == end : S.Value}
  {==}

def L.cached(xs,ys,id,c,inside,valid,hit):
  selected(xs,ys,id,Some{c},inside,valid,hit)

def L.published(xs,ys,id,zs,b,inside,valid,miss,tag,guard,done):
  +xs = xs
  +ys = ys
  +id = id
  +zs = zs
  +b = b
  +valid = valid
  +guard = guard
  +i = S.bits64(id)
  +v = M.run(xs,ys,id)
  +key = U.left(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i),valid)
  +row = T.inside(xs,ys,i,D.Class1{},zs,guard,key)
  +reply = X.classify(xs,ys,i,S.Exact{})
  +r : X.Reply = X.Flagged{b,R.changed(zs,i,b)}
  %row : {v == X.value(xs,Bool.pick(X.Reply,_,r,X.Failed{})) : S.Value}
  %done : {v == X.value(xs,R.write(zs,i,_)) : S.Value}
  %guard : {v == X.value(xs,R.after(xs,i,_)) : S.Value}
  %tag : {v == X.value(xs,Bool.pick(X.Reply,_,R.after(xs,i,reply),R.write(ys,i,Some{False{}}))) : S.Value}
  selected(xs,ys,id,None{},inside,valid,miss)

def L.succeeds(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.observe(xs,M.run(xs,ys,id),R.run(S.Exact{},xs,ys,S.bits64(id)),
    A.total(xs,ys,id,ok),L.guarded(xs,ys,id))

def Safety.total(xs,ys,id,ok):
  +xs = xs
  +ys = ys
  +id = id
  T.answer(xs,M.run(xs,ys,id),L.succeeds(xs,ys,id,ok))

def Safety.satisfiable():
  ([],[[3n]],0n,{==})
