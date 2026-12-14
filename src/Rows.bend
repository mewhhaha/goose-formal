import Base
import ./Semantics.bend as S
import ./Lookup.bend as U
import ./Query.bend as Q

# Each leaf can use a different table, index and explicit bounds check.
# A Link reads an index from the first row and compares a field from
# the selected second row. Short-circuiting controls both loads.
type Tree is Data:
  Test{order: Cmp, checks: Nat, test: Q.Test}
  Link{order: Cmp, checks: Nat, data: List<&2,List<&2,Nat>>, index: Nat, key: Nat, value: Nat, second: Nat}
  Join{conj: Bool, left: Tree, right: Tree}

def both(a: Tree, b: Tree) -> Tree:
  Join{True{},a,b}

def either(a: Tree, b: Tree) -> Tree:
  Join{False{},a,b}

def given(b: Bool) -> Tree:
  Test{LT{},0n,Q.Given{b}}

def source(t: Tree, +p: S.Policy) -> S.Value:
  match t:
    case Test{order,n,test}:
      Q.source(test,Cmp.is_lt(order),p)
    case Link{order,n,data,i,key,value,m}:
      index = S.within(Cmp.is_lt(order),S.word(i))
      S.binary(S.Eq{},p,U.read(data,index,key),S.word(value))
    case Join{conj,a,b}:
      S.binary(Bool.pick(S.Op,conj,S.And{},S.Or{}),p,source(a,p),source(b,p))

def gate(hit: Bool, result: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  match hit:
    case True{}:
      result
    case False{}:
      None{}

def outcome(t: Tree) -> Maybe<&2,Bool>:
  match t:
    case Test{order,n,test}:
      Q.outcome(test,Cmp.is_lt(order))
    case Link{order,n,+data,+i,key,value,m}:
      test : Q.Test = Q.EqualTo{U.field(data,i,key),value}
      gate(Cmp.is_lt(order),Q.outcome(test,U.inside(data,i)))
    case Join{conj,a,b}:
      Q.join(conj,outcome(a),outcome(b))

def link_source(+hit: Bool, +data: List<&2,List<&2,Nat>>, +i: Nat, +key: Nat, +x: Nat, +p: S.Policy) ->
  {S.binary(S.Eq{},p,U.read(data,S.within(hit,S.word(i)),key),S.word(x)) ==
   Q.wrapped(gate(hit,Q.outcome(Q.EqualTo{U.field(data,i,key),x},U.inside(data,i)))) : S.Value}:
  match hit:
    case False{}:
      {==}
    case True{}:
      Q.normalized(Q.EqualTo{U.field(data,i,key),x},U.inside(data,i),p)

def normalized(t: Tree, +p: S.Policy) ->
  {source(t,p) == Q.wrapped(outcome(t)) : S.Value}:
  match t:
    case Test{order,n,test}:
      Q.normalized(test,Cmp.is_lt(order),p)
    case Link{order,n,data,i,key,value,m}:
      link_source(Cmp.is_lt(order),data,i,key,value,p)
    case Join{+conj,+a,+b}:
      +op = Bool.pick(S.Op,conj,S.And{},S.Or{})
      +x = Q.wrapped(outcome(a))
      +y = Q.wrapped(outcome(b))
      +goal = Q.wrapped(Q.join(conj,outcome(a),outcome(b)))
      %Equal.sym(S.Value,source(a,p),x,normalized(a,p)) :
        {S.binary(op,p,_,source(b,p)) == goal : S.Value}
      %Equal.sym(S.Value,source(b,p),y,normalized(b,p)) :
        {S.binary(op,p,x,_) == goal : S.Value}
      Q.normal(conj,outcome(a),outcome(b),p)

def answer(b: Maybe<&2,Bool>) -> {S.predicate(Q.wrapped(b)) == b : Maybe<&2,Bool>}:
  match b:
    case None{}:
      {==}
    case Some{x}:
      {==}

def predicate(+t: Tree) -> {S.predicate(source(t,S.Exact{})) == outcome(t) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,source(t,S.Exact{}),Q.wrapped(outcome(t)),normalized(t,S.Exact{})) :
    {S.predicate(_) == outcome(t) : Maybe<&2,Bool>}
  answer(outcome(t))

def branch(conj: Bool, +next: S.Value, +k: Q.Rest) -> Q.Rest:
  Bool.pick(Q.Rest,conj,Q.ContinueWith{next,Q.resume(S.bit(False{}),k)},
    Q.ContinueWith{Q.resume(S.bit(True{}),k),next})

def machine(t: Tree, +k: Q.Rest) -> S.Value:
  match t:
    case Test{order,n,test}:
      Q.control(test,order,n,k)
    case Link{order,n,+data,+i,key,value,m}:
      test : Q.Test = Q.EqualTo{U.field(data,i,key),value}
      Q.load(n,order,Q.control(test,Nat.cmp(i,S.rows(data)),m,k))
    case Join{conj,a,b}:
      machine(a,branch(conj,machine(b,k),k))

def failed(+hit: Bool, +b: Maybe<&2,Bool>, +k: Q.Rest) ->
  {S.within(hit,Q.resume(Q.wrapped(b),k)) == Q.resume(Q.wrapped(gate(hit,b)),k) : S.Value}:
  match hit:
    case False{}:
      Q.stopped(k)
    case True{}:
      {==}

def linked(+order: Cmp, +n: Nat, +test: Q.Test, +index: Cmp, +m: Nat, +k: Q.Rest) ->
  {Q.load(n,order,Q.control(test,index,m,k)) ==
   Q.resume(Q.wrapped(gate(Cmp.is_lt(order),Q.outcome(test,Cmp.is_lt(index)))),k) : S.Value}:
  +x = Q.control(test,index,m,k)
  +y = Q.outcome(test,Cmp.is_lt(index))
  +hit = Cmp.is_lt(order)
  +goal = Q.resume(Q.wrapped(gate(hit,y)),k)
  %Equal.sym(S.Value,Q.load(n,order,x),S.within(hit,x),U.checked(n,order,x)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,x,Q.resume(Q.wrapped(y),k),Q.evaluated(test,index,m,k)) :
    {S.within(hit,_) == goal : S.Value}
  failed(hit,y,k)

def evaluated(t: Tree, +k: Q.Rest) ->
  {machine(t,k) == Q.resume(Q.wrapped(outcome(t)),k) : S.Value}:
  match t:
    case Test{order,n,test}:
      Q.evaluated(test,order,n,k)
    case Link{order,n,+data,+i,key,value,m}:
      linked(order,n,Q.EqualTo{U.field(data,i,key),value},Nat.cmp(i,S.rows(data)),m,k)
    case Join{+conj,+a,+b}:
      +goal = Q.resume(Q.wrapped(Q.join(conj,outcome(a),outcome(b))),k)
      +y = Q.resume(Q.wrapped(outcome(b)),k)
      +next = branch(conj,y,k)
      %Equal.sym(S.Value,machine(b,k),y,evaluated(b,k)) :
        {machine(a,branch(conj,_,k)) == goal : S.Value}
      Equal.trans(S.Value,machine(a,next),Q.resume(Q.wrapped(outcome(a)),next),goal,
        evaluated(a,next),Q.distribute(conj,outcome(a),outcome(b),k))

def compiled(+t: Tree, +p: S.Policy) ->
  {machine(t,Q.Finish{}) == source(t,p) : S.Value}:
  %Equal.sym(S.Value,source(t,p),Q.wrapped(outcome(t)),normalized(t,p)) :
    {machine(t,Q.Finish{}) == _ : S.Value}
  evaluated(t,Q.Finish{})
