import Base
import ./Bounds.bend as A
import ./ByteScan.bend as X
import ./Each.bend as E
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Sequence.bend as Q

# Two complete views denote equal bytes precisely when both lengths
# and every visited pair agree. The empty case performs no reads.
def scan(xs: List<&2,Nat>, ys: List<&2,Nat>, i: Nat, n: Nat) -> S.Value:
  X.scan(n,S.view(xs),S.view(ys),i)

def compared(+x: Nat, +y: Nat, +rest: Bool) ->
  {S.choose(S.bit(Nat.is_ne(x,y)),S.bit(False{}),S.bit(rest)) ==
   S.bit(Bool.and(Nat.is_eq(x,y),rest)) : S.Value}:
  +b = Nat.is_eq(x,y)
  Equal.trans(S.Value,S.choose(S.bit(Bool.not(b)),S.bit(False{}),S.bit(rest)),
    S.choose(S.bit(b),S.bit(rest),S.bit(False{})),S.bit(Bool.and(b,rest)),
    Q.reverse(b,S.bit(rest),S.bit(False{})),Q.proceed(b,rest))

def advance(+xs: List<&2,Nat>, +ys: List<&2,Nat>, +i: Nat,
            +x: Nat, +a: List<&2,Nat>, +y: Nat, +b: List<&2,Nat>,
            left: {S.apply(~S.index,S.view(xs),S.word(i)) == S.word(x) : S.Value} & Q.After(1n+i,xs,a),
            right: {S.apply(~S.index,S.view(ys),S.word(i)) == S.word(y) : S.Value} & Q.After(1n+i,ys,b),
            next: Q.After(1n+i,xs,a) -> Q.After(1n+i,ys,b) ->
              {scan(xs,ys,1n+i,S.count(a)) == S.bit(Q.equal(a,b)) : S.Value}) ->
  {scan(xs,ys,i,1n+S.count(a)) == S.bit(Q.equal(x <> a,y <> b)) : S.Value}:
  (p,u) = left
  (q,v) = right
  +first = S.apply(~S.index,S.view(xs),S.word(i))
  +second = S.apply(~S.index,S.view(ys),S.word(i))
  +tail = scan(xs,ys,1n+i,S.count(a))
  +answer = S.bit(Q.equal(x <> a,y <> b))
  %Equal.sym(S.Value,first,S.word(x),p) :
    {S.bind(_,+c => S.choose(S.binary(S.Ne{},S.Exact{},c,second),S.bit(False{}),tail)) == answer : S.Value}
  %Equal.sym(S.Value,second,S.word(y),q) :
    {S.choose(S.binary(S.Ne{},S.Exact{},S.word(x),_),S.bit(False{}),tail) == answer : S.Value}
  %Equal.sym(S.Value,tail,S.bit(Q.equal(a,b)),next(u,v)) :
    {S.choose(S.bit(Nat.is_ne(x,y)),S.bit(False{}),_) == answer : S.Value}
  compared(x,y,Q.equal(a,b))

def walk(a: List<&2,Nat>, b: List<&2,Nat>, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +i: Nat,
         eq: A.Truth(Nat.is_eq(S.count(a),S.count(b))), left: Q.After(i,xs,a), right: Q.After(i,ys,b)) ->
  {scan(xs,ys,i,S.count(a)) == S.bit(Q.equal(a,b)) : S.Value}:
  match a b:
    case Nil{} Nil{}:
      {==}
    case Nil{} y <> t:
      match eq:
    case x <> r Nil{}:
      match eq:
    case +x <> +r +y <> +t:
      advance(xs,ys,i,x,r,y,t,Q.read(i,xs,x,r,left),Q.read(i,ys,y,t,right),
        u => v => walk(r,t,xs,ys,1n+i,eq,u,v))

def exact(+xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {S.choose(S.bit(Nat.is_ne(S.count(xs),S.count(ys))),S.bit(False{}),scan(xs,ys,0n,S.count(xs))) == S.bit(Q.equal(xs,ys)) : S.Value}:
  +b = Nat.is_eq(S.count(xs),S.count(ys))
  +body = scan(xs,ys,0n,S.count(xs))
  Equal.trans(S.Value,S.choose(S.bit(Bool.not(b)),S.bit(False{}),body),
    S.choose(S.bit(b),body,S.bit(False{})),S.bit(Q.equal(xs,ys)),
    Q.reverse(b,body,S.bit(False{})),
    Q.dispatch(b,Q.equal(xs,ys),body,p => Q.length(xs,ys,p),
               e => walk(xs,ys,xs,ys,0n,e,{==},{==})))

def literal(+p: S.Policy, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +env: G.Env) ->
  {E.deep(~1n,p,S.view(xs),S.view(ys),env) == S.bit(Q.equal(xs,ys)) : S.Value}:
  +x = S.view(xs)
  +y = S.view(ys)
  Equal.trans(S.Value,E.deep(~1n,p,x,y,env),E.plain(x,y),S.bit(Q.equal(xs,ys)),
    E.call(~1n,~(+q => +k => +i => +e => E.proof(~1n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +data => +v => +e => ({==},{==},{==})),p,x,y,env,Unit{}),
    exact(xs,ys))

# The same comparison after a record in slot zero.
def second(+p: S.Policy, +xs: List<&2,Nat>, +ys: List<&2,Nat>, +env: G.Env) ->
  {E.deep(~2n,p,S.view(xs),S.view(ys),env) == S.bit(Q.equal(xs,ys)) : S.Value}:
  +x = S.view(xs)
  +y = S.view(ys)
  Equal.trans(S.Value,E.deep(~2n,p,x,y,env),E.plain(x,y),S.bit(Q.equal(xs,ys)),
    E.call(~2n,~(+q => +k => +i => +e => E.proof(~2n,q,k,i,e,{==})),~(+j => +z => ({==},{==})),
      ~(+q => +lo => +n => +data => +v => +e => ({==},{==},{==})),p,x,y,env,Unit{}),
    exact(xs,ys))
