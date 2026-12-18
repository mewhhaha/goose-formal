import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./LAWS.bend as L
import ./RowRange.bend as D
import ./RowWalk.bend as Walk

def frame(r: S.Value, x: S.Value, v: S.Value) -> G.Env:
  Walk.push(v,G.Bind{1n,x,G.Bind{0n,r,G.EmptyEnv{}}})

def body(r: S.Value, x: S.Value, v: S.Value, tail: S.Value) -> S.Value:
  +e = frame(r,x,v)
  S.choose(G.execute(Walk.code(0n),e,S.Exact{}),
    S.choose(G.execute(Walk.code(1n),e,S.Exact{}),G.execute(Walk.code(2n),e,S.Exact{}),tail),
    G.execute(Walk.code(4n),e,S.Exact{}))

def one(+n: Nat, +e: G.Env, +v: S.Value, +p: S.Policy) ->
  {Walk.eval(1n+n,e,v,p) == body(G.lookup(e,0n),G.lookup(e,1n),v,
   S.bind(S.calculate(S.Plus{},False{},p,v,S.word(1n)),+a => Walk.eval(n,Walk.push(v,e),a,p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

# The next index is meaningful only on successful addition.
def advance(+i: Nat, +p: S.Policy, f: @+v:S.Value -> S.Value) ->
  {S.bind(D.increment(p,i),f) == S.seq(D.increment(p,i),f(S.word(D.next(i)))) : S.Value}:
  match p:
    case S.Exact{}: Walk.strict(S.safe(S.Plus{},63n,i,1n),D.next(i),f)
    case S.Modulo{m}: {==}

def Step() -> Type:
  @+xs:List<&2,List<&2,Nat>> -> @+limit:Nat -> @+x:Nat -> @+i:Nat -> @+rest:S.Value ->
  {body(L.owner(xs,limit),S.word(x),S.word(i),rest) == D.enter(L.signed(),i,L.end(xs,limit),xs,L.find(x),rest) : S.Value}

def forward(~step: Step(), n: Nat, +p: S.Policy, +xs: List<&2,List<&2,Nat>>, +limit: Nat,
            +x: Nat, +i: Nat, +e: G.Env, +owner: {G.lookup(e,0n) == L.owner(xs,limit) : S.Value},
            +key: {G.lookup(e,1n) == S.word(x) : S.Value}) ->
  {Walk.eval(n,e,S.word(i),p) == D.run(n,p,L.signed(),i,L.end(xs,limit),xs,L.find(x)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +v = S.word(i)
      +r = G.lookup(e,0n)
      +w = G.lookup(e,1n)
      +q = L.find(x)
      +env = Walk.push(v,e)
      +j = D.next(i)
      +inc = D.increment(p,i)
      +more = Walk.eval(k,env,S.word(j),p)
      +tail = D.run(k,p,L.signed(),j,L.end(xs,limit),xs,q)
      +rest = S.seq(inc,tail)
      +out = D.enter(L.signed(),i,L.end(xs,limit),xs,q,rest)
      %Equal.sym(S.Value,Walk.eval(1n+k,e,v,p),body(r,w,v,S.bind(inc,+a => Walk.eval(k,env,a,p))),one(k,e,v,p)) :
        {_ == out : S.Value}
      %Equal.sym(S.Value,S.bind(inc,+a => Walk.eval(k,env,a,p)),S.seq(inc,more),
        advance(i,p,+a => Walk.eval(k,env,a,p))) : {body(r,w,v,_) == out : S.Value}
      %Equal.sym(S.Value,more,tail,forward(~step,k,p,xs,limit,x,j,env,owner,key)) :
        {body(r,w,v,S.seq(inc,_)) == out : S.Value}
      %Equal.sym(S.Value,r,L.owner(xs,limit),owner) : {body(_,w,v,rest) == out : S.Value}
      %Equal.sym(S.Value,w,S.word(x),key) : {body(L.owner(xs,limit),_,v,rest) == out : S.Value}
      step(xs,limit,x,i,rest)

def model(+k: Nat, +e: G.Env, +v: S.Value) ->
  {body(G.lookup(e,0n),G.lookup(e,1n),v,
    S.bind(S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),
      +a => L.scan(k,Walk.push(v,e),a))) == L.scan(1n+k,e,v) : S.Value}:
  +env = frame(G.lookup(e,0n),G.lookup(e,1n),v)
  +test = G.execute(Walk.code(0n),env,S.Exact{})
  +read = G.execute(Walk.binding(Walk.code(1n)),env,S.Exact{})
  +stop = Walk.inner(Walk.code(1n),env)
  +hit = Walk.inner(Walk.code(2n),env)
  +rest = S.bind(S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),+a => L.scan(k,Walk.push(v,e),a))
  +miss = G.execute(Walk.code(4n),env,S.Exact{})
  %Walk.share(read,stop,hit,rest) : {S.choose(test,S.choose(S.seq(read,stop),S.seq(read,hit),rest),miss) ==
     S.choose(test,_,miss) : S.Value} {==}

def translate(n: Nat, +e: G.Env, +v: S.Value) ->
  {Walk.eval(n,e,v,S.Exact{}) == L.scan(n,e,v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +inc = S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n))
      +env = Walk.push(v,e)
      +r = G.lookup(e,0n)
      +w = G.lookup(e,1n)
      +a = Walk.eval(k,env,inc,S.Exact{})
      +b = L.scan(k,env,inc)
      %Equal.sym(S.Value,Walk.eval(1n+k,e,v,S.Exact{}),body(r,w,v,S.seq(inc,a)),one(k,e,v,S.Exact{})) :
        {_ == L.scan(1n+k,e,v) : S.Value}
      %Equal.sym(S.Value,a,b,translate(k,env,inc)) :
        {body(r,w,v,S.seq(inc,_)) == L.scan(1n+k,e,v) : S.Value}
      model(k,e,v)
