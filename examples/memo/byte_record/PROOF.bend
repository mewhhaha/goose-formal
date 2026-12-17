import Base
import ./ByteAgreement.bend as A
import ./ByteBound.bend as B
import ./ByteClass.bend as D
import ./ByteSafety.bend as V
import ./ByteSource.bend as T
import ./ByteTests.bend as X
import ./Capture.bend as C
import ./FieldMemo.bend as F
import ./Goose.bend as G
import ./LAWS.bend as L
import ./MemoLookup.bend as H
import ./Model.bend as Model
import ./Refine.bend as Q
import ./Requires.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +id: Nat, +f: Bool) ->
  {Model.run(xs,ys,id,f) == G.eval(C.tree(),C.inputs(xs,ys,id,f),S.Exact{}) : S.Value}:
  A.translation(xs,ys,id,f)

def evaluate(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +test: Bool,
             ok: {B.allowed(xs,ys,i) == S.bit(True{}) : S.Value}) ->
  {T.eval(xs,ys,i,f,test,S.Exact{}) == D.result(xs,ys,i,f) : S.Value}:
  Equal.trans(S.Value,T.eval(xs,ys,i,f,test,S.Exact{}),X.source(xs,ys,i,f,test,S.Exact{}),
    D.result(xs,ys,i,f),T.reduce(test,S.Exact{},xs,ys,i,f),V.exact(xs,ys,i,f,test,ok))

def L.classifies(xs,ys,id,f,ok):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +i = S.bits64(id)
  Equal.trans(S.Value,Model.run(xs,ys,id,f),T.eval(xs,ys,i,f,False{},S.Exact{}),
    D.result(xs,ys,i,f),translation(xs,ys,id,f),evaluate(xs,ys,i,f,False{},ok))

def Safety.total(xs,ys,id,f,ok):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +ok : {G.eval(R.entry(),C.inputs(xs,ys,id,f),S.Exact{}) == S.bit(True{}) : S.Value} = ok
  +out = D.result(xs,ys,S.bits64(id),f)
  Q.value_result(Model.run(xs,ys,id,f),
    %Equal.sym(S.Value,Model.run(xs,ys,id,f),out,L.classifies(xs,ys,id,f,ok)) : Q.Defined(_)
    V.total(xs,ys,S.bits64(id),f,ok))

def Safety.calls(xs,ys,id,f,ok):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +i = S.bits64(id)
  +ok : {B.allowed(xs,ys,i) == S.bit(True{}) : S.Value} = ok
  +out = D.result(xs,ys,i,f)
  Equal.trans(S.Value,T.eval(xs,ys,i,f,True{},S.Exact{}),out,T.eval(xs,ys,i,f,False{},S.Exact{}),
    evaluate(xs,ys,i,f,True{},ok),
    Equal.sym(S.Value,T.eval(xs,ys,i,f,False{},S.Exact{}),out,evaluate(xs,ys,i,f,False{},ok)))

def Safety.satisfiable():
  ([],[],0n,False{},{==})

def stored(+v: Bool,+rec: S.Atom,root: S.Value,no: S.Value,rest: S.Value) ->
  {X.branch(S.Good{rec},S.bit(False{}),H.stored(True{},v),root,no,rest) == S.Good{S.Pair{S.Bit{v},rec}} : S.Value}:
  match v:
    case True{}: {==}
    case False{}: {==}

def use_cache(+skip: Bool,+hit: Bool,+v: Bool,+rec: S.Atom,
              root: S.Value, no: S.Value, rest: S.Value,
              a: {skip == False{} : Bool}, b: {hit == True{} : Bool}) ->
  {X.branch(S.Good{rec},S.bit(skip),H.stored(hit,v),root,no,rest) ==
   S.Good{S.Pair{S.Bit{v},rec}} : S.Value}:
  %Equal.sym(Bool,skip,False{},a) :
    {X.branch(S.Good{rec},S.bit(_),H.stored(hit,v),root,no,rest) == S.Good{S.Pair{S.Bit{v},rec}} : S.Value}
  %Equal.sym(Bool,hit,True{},b) :
    {X.branch(S.Good{rec},S.bit(False{}),H.stored(_,v),root,no,rest) == S.Good{S.Pair{S.Bit{v},rec}} : S.Value}
  stored(v,rec,root,no,rest)

def L.cached(xs,ys,id,f,active,inside,safe,hit):
  +xs = xs
  +ys = ys
  +id = id
  +f = f
  +i = S.bits64(id)
  +goal : S.Value = S.Good{D.keep(xs,ys,D.saved(D.cell(ys,i,23n)))}
  +rec : S.Value = S.Good{D.record(xs,ys)}
  +value = T.eval(xs,ys,i,f,False{},S.Exact{})
  +yes = F.source(xs,ys,i,f,True{},False{},S.Exact{})
  +no = F.source(xs,ys,i,f,False{},False{},S.Exact{})
  +tail = X.rest(xs,ys,i,yes,no)
  +root = X.root(xs,ys,i,False{})
  %Equal.sym(S.Value,Model.run(xs,ys,id,f),value,translation(xs,ys,id,f)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,value,X.source(xs,ys,i,f,False{},S.Exact{}),T.reduce(False{},S.Exact{},xs,ys,i,f)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,X.ignore(ys,i),S.bit(D.skip(ys,i)),B.ignore(ys,i)) :
    {X.branch(rec,_,X.known(ys,i,False{},S.Exact{}),root,no,tail) == goal : S.Value}
  %Equal.sym(S.Value,X.known(ys,i,False{},S.Exact{}),B.contents(ys,i),B.memory(ys,i,False{},inside,safe)) :
    {X.branch(rec,S.bit(D.skip(ys,i)),_,root,no,tail) == goal : S.Value}
  use_cache(D.skip(ys,i),L.key(i,ys),D.saved(D.cell(ys,i,23n)),D.record(xs,ys),root,no,tail,active,hit)
