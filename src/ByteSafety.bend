import Base
import ./ByteBound.bend as A
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./FieldMemo.bend as F
import ./MemoLookup.bend as H
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Sentinel.bend as N

def decide(+skip: Bool,+hit: Bool,+value: Bool,+root: Bool,+rec: S.Atom,+no: S.Value,+tail: S.Value) ->
  {T.branch(S.Good{rec},S.bit(skip),H.stored(hit,value),S.bit(root),no,tail) ==
   S.choose(S.bit(skip),S.Good{S.Pair{S.Bit{False{}},rec}},
     S.choose(S.bit(hit),S.Good{S.Pair{S.Bit{value},rec}},S.choose(S.bit(root),no,tail))) : S.Value}:
  match skip hit value:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} False{} _: {==}

def run(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +test: Bool,
        ready: A.Ready(xs,ys,i)) ->
  {T.source(xs,ys,i,f,test,S.Exact{}) == D.result(xs,ys,i,f) : S.Value}:
  (inside,safe,ok,path) = ready
  +inside : {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} = inside
  +safe : {S.safe(S.Plus{},63n,i,1n) == True{} : Bool} = safe
  +out = D.result(xs,ys,i,f)
  +yes : S.Value = S.Good{D.write(xs,ys,i,f,True{})}
  +no : S.Value = S.Good{D.write(xs,ys,i,f,False{})}
  +found = D.scan(1n+S.rows(xs),xs,ys,D.cell(ys,i,4n),yes,no)
  +tail = T.rest(xs,ys,i,yes,no)
  +rec = D.record(xs,ys)
  +old = D.cell(ys,i,23n)
  +hit = D.hit(old,S.sum(64n,i,1n))
  %Equal.sym(S.Value,F.source(xs,ys,i,f,True{},test,S.Exact{}),yes,F.exact(xs,ys,i,f,True{},test,inside,safe)) :
    {T.expression(xs,ys,i,test,S.Exact{},_,F.source(xs,ys,i,f,False{},test,S.Exact{})) == out : S.Value}
  %Equal.sym(S.Value,F.source(xs,ys,i,f,False{},test,S.Exact{}),no,F.exact(xs,ys,i,f,False{},test,inside,safe)) :
    {T.expression(xs,ys,i,test,S.Exact{},yes,_) == out : S.Value}
  %Equal.sym(S.Value,T.ignore(ys,i),S.bit(D.skip(ys,i)),A.ignore(ys,i)) :
    {T.branch(S.Good{rec},_,T.known(ys,i,test,S.Exact{}),T.root(xs,ys,i,test),no,tail) == out : S.Value}
  %Equal.sym(S.Value,T.known(ys,i,test,S.Exact{}),A.contents(ys,i),A.memory(ys,i,test,inside,safe)) :
    {T.branch(S.Good{rec},S.bit(D.skip(ys,i)),_,T.root(xs,ys,i,test),no,tail) == out : S.Value}
  %Equal.sym(S.Value,T.root(xs,ys,i,test),S.bit(D.root(xs,ys,i)),A.root(xs,ys,i,test,inside,ok)) :
    {T.branch(S.Good{rec},S.bit(D.skip(ys,i)),A.contents(ys,i),_,no,tail) == out : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {T.branch(S.Good{rec},S.bit(D.skip(ys,i)),A.contents(ys,i),S.bit(D.root(xs,ys,i)),no,S.within(_,found)) ==
     out : S.Value}
  decide(D.skip(ys,i),hit,D.saved(old),D.root(xs,ys,i),rec,no,found)

def advance(+ys: List<&2,List<&2,Nat>>,+i: Nat, early: {D.early(i) == True{} : Bool}) ->
  {D.skip(ys,i) == True{} : Bool}:
  %Equal.sym(Bool,D.early(i),True{},early) :
    {Bool.or(_,Bool.or(Bool.not(D.valid(ys,i)),Nat.is_ne(D.cell(ys,i,0n),8n))) == True{} : Bool}
  {==}

def original(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool,
             skip: {D.skip(ys,i) == True{} : Bool}) ->
  {D.result(xs,ys,i,f) == S.Good{D.keep(xs,ys,False{})} : S.Value}:
  +old = D.cell(ys,i,23n)
  %Equal.sym(Bool,D.skip(ys,i),True{},skip) :
    {S.choose(S.bit(_),S.Good{D.keep(xs,ys,False{})},
      S.choose(S.bit(D.hit(old,S.sum(64n,i,1n))),S.Good{D.keep(xs,ys,D.saved(old))},D.miss(xs,ys,i,f))) ==
     S.Good{D.keep(xs,ys,False{})} : S.Value}
  {==}

def early(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +test: Bool,
          first: {D.early(i) == True{} : Bool}) ->
  {T.source(xs,ys,i,f,test,S.Exact{}) == D.result(xs,ys,i,f) : S.Value}:
  +skip : {D.skip(ys,i) == True{} : Bool} = advance(ys,i,first)
  +yes = F.source(xs,ys,i,f,True{},test,S.Exact{})
  +no = F.source(xs,ys,i,f,False{},test,S.Exact{})
  %Equal.sym(S.Value,T.ignore(ys,i),S.bit(True{}),Equal.trans(S.Value,T.ignore(ys,i),S.bit(D.skip(ys,i)),
    S.bit(True{}),A.ignore(ys,i),%skip : {S.bit(D.skip(ys,i)) == S.bit(_) : S.Value} {==})) :
    {T.branch(S.Good{D.record(xs,ys)},_,T.known(ys,i,test,S.Exact{}),T.root(xs,ys,i,test),
       no,T.rest(xs,ys,i,yes,no)) == D.result(xs,ys,i,f) : S.Value}
  Equal.sym(S.Value,D.result(xs,ys,i,f),S.Good{D.keep(xs,ys,False{})},original(xs,ys,i,f,skip))

def exact(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool, +test: Bool,
          ok: {A.allowed(xs,ys,i) == S.bit(True{}) : S.Value}) ->
  {T.source(xs,ys,i,f,test,S.Exact{}) == D.result(xs,ys,i,f) : S.Value}:
  A.admit({T.source(xs,ys,i,f,test,S.Exact{}) == D.result(xs,ys,i,f) : S.Value},xs,ys,i,ok,
    first => early(xs,ys,i,f,test,first),ready => run(xs,ys,i,f,test,ready))

def defined(+b: Bool,+x: S.Atom,+y: S.Value, proof: R.Defined(y)) ->
  R.Defined(S.choose(S.bit(b),S.Good{x},y)):
  match b:
    case True{}: Unit{}
    case False{}: proof

def choose(+yes: S.Atom,+no: S.Atom,+end: S.Value,+tail: S.Value,
           proof: N.Together(end,tail,S.Good{yes},S.Good{no})) -> R.Defined(tail):
  (j,b,neg,eq,out) = proof
  %Equal.sym(S.Value,tail,S.choose(S.bit(b),S.Good{yes},S.Good{no}),out) : R.Defined(_)
  defined(b,yes,S.Good{no},Unit{})

def full(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool,
         ready: A.Ready(xs,ys,i)) -> R.Defined(D.result(xs,ys,i,f)):
  (inside,safe,ok,path) = ready
  +first = D.cell(ys,i,4n)
  +old = D.cell(ys,i,23n)
  +yes = D.write(xs,ys,i,f,True{})
  +no = D.write(xs,ys,i,f,False{})
  +n = S.rows(xs)
  +tail = D.scan(1n+n,xs,ys,first,S.Good{yes},S.Good{no})
  +end = S.follow(1n+n,xs,6n,True{},S.Always{},first)
  defined(D.skip(ys,i),D.keep(xs,ys,False{}),S.choose(S.bit(D.hit(old,S.sum(64n,i,1n))),
    S.Good{D.keep(xs,ys,D.saved(old))},D.miss(xs,ys,i,f)),
    defined(D.hit(old,S.sum(64n,i,1n)),D.keep(xs,ys,D.saved(old)),D.miss(xs,ys,i,f),
      defined(D.root(xs,ys,i),no,tail,
        choose(yes,no,end,tail,N.finite(~D.field,1n+n,xs,ys,6n,True{},Nil{},first,S.Good{yes},S.Good{no},path)))))

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +f: Bool,
          ok: {A.allowed(xs,ys,i) == S.bit(True{}) : S.Value}) -> R.Defined(D.result(xs,ys,i,f)):
  +value = D.result(xs,ys,i,f)
  +init : S.Value = S.Good{D.keep(xs,ys,False{})}
  A.admit(R.Defined(value),xs,ys,i,ok,
    first => %Equal.sym(S.Value,value,init,original(xs,ys,i,f,advance(ys,i,first))) : R.Defined(_) Unit{},
    ready => full(xs,ys,i,f,ready))
