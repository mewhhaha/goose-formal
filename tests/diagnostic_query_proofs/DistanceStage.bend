import Base
import ./Semantics.bend as S
import ./Model.bend as M
import ./DistanceRotate.bend as D

# Keep the ambient arguments abstract while exposing a single row.
def caller(+xs:List<&2,Nat>,+ys:List<&2,Nat>,limit:Nat,diff:S.Value) -> List<&2,S.Value>:
  [S.view(xs),S.view(ys),S.word64(limit),S.word(S.count(xs)),S.word(S.count(ys)),diff,S.word(1n+S.count(xs))]

def invoke(fuel:Nat,+env:List<&2,S.Value>,a:S.Value,b:S.Value,c:S.Value,i:S.Value) -> S.Value:
  M.loop0_0(fuel,D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),a,b,c,i,D.at(6n,env))

def proceed(+fuel:Nat,+env:List<&2,S.Value>,+c:S.Value,+key:S.Value,+rotated:S.Value) -> S.Value:
  S.bind(rotated,+r => S.bind(S.first(r),+a => S.bind(S.second(r),+b => invoke(fuel,env,a,b,c,key))))

def next(v:S.Value) -> S.Value:
  S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n))

def exchange(+fuel:Nat,+env:List<&2,S.Value>,a:S.Value,b:S.Value,+c:S.Value,+i:Nat,
             best:S.Value,ca:S.Value,prior:S.Value,pair:S.Value,count:Nat,bound:S.Value) -> S.Value:
  +rotated = M.loop0_2(count,D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),D.at(4n,env),D.at(5n,env),
                      a,b,c,S.word(i),D.at(6n,env),best,ca,prior,pair,S.word(0n),bound)
  proceed(fuel,env,c,next(S.word(i)),rotated)

def choose(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+i:Nat,+ca:S.Value,+prior:S.Value,answer:S.Value) -> S.Value:
  S.bind(answer,+pair => S.bind(S.first(pair),+c => S.bind(S.second(pair),+best =>
    S.choose(S.binary(S.SignedGt{},S.Exact{},best,D.at(2n,env)),next(D.at(2n,env)),
      exchange(fuel,env,a,b,c,i,best,ca,prior,pair,S.allowed(64n,D.at(2n,env)),next(D.at(4n,env)))))))

def start(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,c:S.Value,+i:Nat,+ca:S.Value,+prior:S.Value,bound:S.Value) -> S.Value:
  +answer = M.loop0_1(S.visits(D.at(1n,env)),D.at(0n,env),D.at(1n,env),D.at(2n,env),D.at(3n,env),
                      D.at(4n,env),D.at(5n,env),a,b,c,S.word(i),D.at(6n,env),S.word(i),ca,prior,S.word(1n),bound)
  choose(fuel,env,a,b,i,ca,prior,answer)

def open_row(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,c:S.Value,+i:Nat,+ca:S.Value,+prior:S.Value) -> S.Value:
  S.bind(c,+row => S.bind(ca,+x => S.bind(prior,+y => start(fuel,env,a,b,row,i,x,y,next(D.at(4n,env))))))

def read(+env:List<&2,S.Value>,+i:Nat,n:Nat) -> S.Value:
  M.fn89451(S.apply(~S.index,D.at(0n,env),S.calculate(S.Minus{},False{},S.Exact{},S.word(i),S.word(n))))

def old(+env:List<&2,S.Value>,+i:Nat) -> S.Value:
  S.choose(S.binary(S.SignedGt{},S.Exact{},S.word(i),S.word(1n)),read(env,i,2n),S.word(0n))

def write(c:S.Value,i:Nat) -> S.Value:
  S.apply(~S.revise,c,S.apply(~S.pair,S.word(0n),S.apply(~S.pair,S.word(0n),S.word(i))))

def one(+fuel:Nat,+env:List<&2,S.Value>,a:S.Value,b:S.Value,c:S.Value,+i:Nat) -> S.Value:
  open_row(fuel,env,a,b,write(c,i),i,read(env,i,1n),old(env,i))

def tests(fuel:Nat,+env:List<&2,S.Value>,a:S.Value,+b:S.Value,c:S.Value,+i:Nat,test:S.Value) -> S.Value:
  S.choose(test,one(fuel,env,a,b,c,i),S.apply(~S.column,b,S.apply(~S.pair,D.at(4n,env),S.word(0n))))

def opened(+fuel:Nat,+env:List<&2,S.Value>,+a:S.Value,+b:S.Value,+c:S.Value,+i:Nat) ->
  {invoke(1n+fuel,env,a,b,c,S.word(i)) ==
   tests(fuel,env,a,b,c,i,S.binary(S.SignedLt{},S.Exact{},S.word(i),D.at(6n,env))) : S.Value}:
  {==}
