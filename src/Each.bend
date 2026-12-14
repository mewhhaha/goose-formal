import Base
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Sequence.bend as Q

# A comparison traversal, independent of the slot numbers assigned to a
# particular callee. Each specialized body is checked by reduction.
def compare(~slot: Nat) -> G.Expr:
  G.If{G.Binary{S.Ne{},G.Name{2n+slot},G.Index{G.Name{1n+slot},G.Name{3n+slot}}},
         G.Block{G.Return{G.Boolean{False{}}}},
         G.Pair{G.Integer{0n},G.Endpoint{G.Integer{1n},G.Name{3n+slot}}}}

def copies(~slot: Nat, n: Nat) -> G.Expr:
  G.copies(n,2n+slot,3n+slot,G.Let{2n+slot,G.Index{G.Name{slot},G.Name{3n+slot}},compare(~slot)},G.Return{G.Boolean{True{}}})

def step(+left: S.Value, +right: S.Value, +i: Nat, +rest: S.Value,
         f: @+a:S.Value -> @+b:S.Value -> S.Value,
         ih: {f(S.word(0n),S.word(1n+i)) == rest : S.Value}) ->
  {S.resume(S.bind(left,+x => S.choose(S.binary(S.Ne{},S.Exact{},x,right),
       S.bit(False{}),S.Good{S.Pair{S.Word{0n},S.Word{1n+i}}})),f) ==
   S.bind(left,+x => S.choose(S.binary(S.Ne{},S.Exact{},x,right),S.bit(False{}),rest)) : S.Value}:
  match left:
    case S.Fault{}:
      {==}
    case S.Good{x}:
      Q.branch(S.binary(S.Ne{},S.Exact{},S.Good{x},right),False{},S.Word{0n},i,rest,f,ih)

def scan(n: Nat, +a: S.Value, +b: S.Value, +i: Nat) -> S.Value:
  match n:
    case 0n:
      S.bit(True{})
    case 1n+k:
      S.bind(S.apply(~S.index,a,S.word(i)),+x =>
        S.choose(S.binary(S.Ne{},S.Exact{},x,S.apply(~S.index,b,S.word(i))),
          S.bit(False{}),scan(k,a,b,1n+i)))

def execute(~slot: Nat, p: S.Policy, n: Nat, i: Nat, env: G.Env) -> S.Value:
  G.execute(copies(~slot,n),G.Bind{3n+slot,S.word(i),env},p)

def local(~slot: Nat, i: Nat, env: G.Env) -> G.Env:
  G.Bind{2n+slot,S.word(0n),G.Bind{3n+slot,S.word(i),env}}

def pass(+a: S.Value, +b: S.Value, +i: Nat, next: S.Value) -> S.Value:
  S.bind(S.apply(~S.index,a,S.word(i)),+x =>
    S.choose(S.binary(S.Ne{},S.Exact{},x,S.apply(~S.index,b,S.word(i))),S.bit(False{}),next))

def One(~slot: Nat, +p: S.Policy, +k: Nat, +i: Nat, +env: G.Env) -> Type:
  {execute(~slot,p,1n+k,i,env) ==
   pass(G.lookup(env,slot),G.lookup(env,1n+slot),i,execute(~slot,p,k,1n+i,local(~slot,i,env))) : S.Value}

def Values(~slot: Nat, +i: Nat, +env: G.Env) -> Type:
  {G.lookup(local(~slot,i,env),slot) == G.lookup(env,slot) : S.Value} &
  {G.lookup(local(~slot,i,env),1n+slot) == G.lookup(env,1n+slot) : S.Value}

def rename(+a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value, +k: Nat, +i: Nat, +value: S.Value,
           same: {a == x : S.Value} & {b == y : S.Value},
           proof: {value == scan(k,a,b,i) : S.Value}) -> {value == scan(k,x,y,i) : S.Value}:
  (p,q) = same
  %p : {value == scan(k,_,y,i) : S.Value}
  %q : {value == scan(k,a,_,i) : S.Value}
  proof

def translate(~slot: Nat,
              ~once: @+p:S.Policy -> @+k:Nat -> @+i:Nat -> @+env:G.Env -> One(~slot,p,k,i,env),
              ~keep: @+i:Nat -> @+env:G.Env -> Values(~slot,i,env),
              +p: S.Policy, n: Nat, +i: Nat, +env: G.Env) ->
  {execute(~slot,p,n,i,env) == scan(n,G.lookup(env,slot),G.lookup(env,1n+slot),i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      +k = k
      +next = local(~slot,i,env)
      +a = G.lookup(env,slot)
      +b = G.lookup(env,1n+slot)
      %Equal.sym(S.Value,execute(~slot,p,1n+k,i,env),pass(a,b,i,execute(~slot,p,k,1n+i,next)),once(p,k,i,env)) :
        {_ == scan(1n+k,a,b,i) : S.Value}
      %rename(G.lookup(next,slot),G.lookup(next,1n+slot),a,b,k,1n+i,execute(~slot,p,k,1n+i,next),
              keep(i,env),translate(~slot,~once,~keep,p,k,1n+i,next)) :
        {pass(a,b,i,execute(~slot,p,k,1n+i,next)) == pass(a,b,i,_) : S.Value}
      {==}

def frame(~slot: Nat, a: S.Value, b: S.Value, env: G.Env) -> G.Env:
  G.Bind{1n+slot,b,G.Bind{slot,a,env}}

def condition(+a: S.Value, +b: S.Value, rest: S.Value) -> S.Value:
  S.seq(a,S.seq(b,S.choose(S.binary(S.Ne{},S.Exact{},S.length(a),S.length(b)),S.bit(False{}),rest)))

def plain(+a: S.Value, +b: S.Value) -> S.Value:
  condition(a,b,scan(S.span(a),a,b,0n))

def deep(~slot: Nat, +p: S.Policy, +a: S.Value, +b: S.Value, env: G.Env) -> S.Value:
  expr = G.iteration(a,slot,2n+slot,3n+slot,2n+slot,compare(~slot),G.Return{G.Boolean{True{}}})
  condition(a,b,G.execute(expr,frame(~slot,a,b,env),p))

def Start(~slot: Nat, +p: S.Policy, +lo: Nat, +n: Nat, +data: List<&2,Nat>, +b: S.Value, +env: G.Env) -> Type:
  +a : S.Value = S.Good{S.View{lo,n,data}}
  +scope = frame(~slot,a,b,env)
  {deep(~slot,p,a,b,env) ==
   condition(a,b,S.choose(S.bit(Nat.is_eq(n,n)),execute(~slot,p,n,0n,scope),S.Fault{})) : S.Value} &
  {G.lookup(scope,slot) == a : S.Value} & {G.lookup(scope,1n+slot) == b : S.Value}

def enter(~slot: Nat, +p: S.Policy, +lo: Nat, +n: Nat, +data: List<&2,Nat>, +b: S.Value, +env: G.Env,
          start: Start(~slot,p,lo,n,data,b,env),
          proof: @+scope:G.Env -> {execute(~slot,p,n,0n,scope) ==
                scan(n,G.lookup(scope,slot),G.lookup(scope,1n+slot),0n) : S.Value}) ->
  {deep(~slot,p,S.Good{S.View{lo,n,data}},b,env) == plain(S.Good{S.View{lo,n,data}},b) : S.Value}:
  (opened,lookups) = start
  +a : S.Value = S.Good{S.View{lo,n,data}}
  +scope = frame(~slot,a,b,env)
  +loop = execute(~slot,p,n,0n,scope)
  %Equal.sym(S.Value,deep(~slot,p,a,b,env),condition(a,b,S.choose(S.bit(Nat.is_eq(n,n)),loop,S.Fault{})),opened) :
    {_ == plain(a,b) : S.Value}
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) :
    {condition(a,b,S.choose(S.bit(_),loop,S.Fault{})) == plain(a,b) : S.Value}
  %rename(G.lookup(scope,slot),G.lookup(scope,1n+slot),a,b,n,0n,loop,lookups,proof(scope)) :
    {condition(a,b,loop) == condition(a,b,_) : S.Value}
  {==}

# Only the first value controls the unfolding budget. A fault before
# entry stays strict and no proof of the second argument is needed.
def Input(v: S.Value) -> Type:
  match v:
    case S.Good{S.View{at,n,data}}:
      Unit
    case S.Fault{}:
      Unit
    case _:
      Empty

def call(~slot: Nat,
         ~once: @+p:S.Policy -> @+k:Nat -> @+i:Nat -> @+env:G.Env -> One(~slot,p,k,i,env),
         ~keep: @+i:Nat -> @+env:G.Env -> Values(~slot,i,env),
         ~start: @+p:S.Policy -> @+lo:Nat -> @+n:Nat -> @+xs:List<&2,Nat> -> @+b:S.Value -> @+env:G.Env ->
           Start(~slot,p,lo,n,xs,b,env),
         +p: S.Policy, +a: S.Value, +b: S.Value, +env: G.Env, input: Input(a)) ->
  {deep(~slot,p,a,b,env) == plain(a,b) : S.Value}:
  match a:
    case S.Good{S.View{+lo,+n,+xs}}:
      enter(~slot,p,lo,n,xs,b,env,start(p,lo,n,xs,b,env),
        +scope => translate(~slot,~once,~keep,p,n,0n,scope))
    case S.Fault{}:
      {==}
    case S.Good{S.Pair{x,y}}:
      match input:
    case S.Good{S.Bit{b}}:
      match input:
    case S.Good{S.Word{x}}:
      match input:
    case S.Good{S.Limit{s,n}}:
      match input:
    case S.Good{S.Power{n}}:
      match input:
    case S.Good{S.Flags{bits}}:
      match input:
    case S.Good{S.Int{w,n}}:
      match input:
    case S.Good{S.Float{w,n}}:
      match input:
    case S.Good{S.Buffer{xs,ys}}:
      match input:
    case S.Good{S.Table{rows}}:
      match input:
    case S.Good{S.Row{cells}}:
      match input:
    case S.Good{S.EmptyRecord{}}:
      match input:
    case S.Good{S.Field{i,x,xs}}:
      match input:

def opened(~slot: Nat, +p: S.Policy, +k: Nat, +i: Nat, +env: G.Env) -> S.Value:
  +a = G.lookup(env,slot)
  +b = G.lookup(env,1n+slot)
  +left = S.apply(~S.index,a,S.word(i))
  +right = S.apply(~S.index,b,S.word(i))
  S.resume(S.bind(left,+x => S.choose(S.binary(S.Ne{},p,x,right),
       S.bit(False{}),S.Good{S.Pair{S.Word{0n},S.Word{1n+i}}})),
    +value => +pos => G.execute(copies(~slot,k),
      G.Bind{3n+slot,pos,G.Bind{2n+slot,value,G.Bind{3n+slot,S.word(i),env}}},p))

def proof(~slot: Nat, +p: S.Policy, +k: Nat, +i: Nat, +env: G.Env,
          opened_once: {execute(~slot,p,1n+k,i,env) == opened(~slot,p,k,i,env) : S.Value}) ->
  One(~slot,p,k,i,env):
  match p:
    case S.Exact{}:
      +a = G.lookup(env,slot)
      +b = G.lookup(env,1n+slot)
      +next = execute(~slot,S.Exact{},k,1n+i,local(~slot,i,env))
      %Equal.sym(S.Value,execute(~slot,S.Exact{},1n+k,i,env),opened(~slot,S.Exact{},k,i,env),opened_once) :
        {_ == pass(a,b,i,next) : S.Value}
      step(S.apply(~S.index,a,S.word(i)),S.apply(~S.index,b,S.word(i)),i,next,
        +value => +pos => G.execute(copies(~slot,k),
          G.Bind{3n+slot,pos,G.Bind{2n+slot,value,G.Bind{3n+slot,S.word(i),env}}},S.Exact{}),{==})
    case S.Modulo{+m}:
      +a = G.lookup(env,slot)
      +b = G.lookup(env,1n+slot)
      +next = execute(~slot,S.Modulo{m},k,1n+i,local(~slot,i,env))
      %Equal.sym(S.Value,execute(~slot,S.Modulo{m},1n+k,i,env),opened(~slot,S.Modulo{m},k,i,env),opened_once) :
        {_ == pass(a,b,i,next) : S.Value}
      step(S.apply(~S.index,a,S.word(i)),S.apply(~S.index,b,S.word(i)),i,next,
        +value => +pos => G.execute(copies(~slot,k),
          G.Bind{3n+slot,pos,G.Bind{2n+slot,value,G.Bind{3n+slot,S.word(i),env}}},S.Modulo{m}),{==})

def result(~walk: Nat -> @+a:S.Value -> @+b:S.Value -> @+i:Nat -> S.Value,
           ~base: @+a:S.Value -> @+b:S.Value -> @+i:Nat ->
              {walk(0n,a,b,i) == S.bit(True{}) : S.Value},
           ~one: @+n:Nat -> @+a:S.Value -> @+b:S.Value -> @+i:Nat ->
              {walk(1n+n,a,b,i) == pass(a,b,i,walk(n,a,b,1n+i)) : S.Value},
           n: Nat, +a: S.Value, +b: S.Value, +i: Nat) ->
  {walk(n,a,b,i) == scan(n,a,b,i) : S.Value}:
  match n:
    case 0n:
      base(a,b,i)
    case 1n+ +k:
      %result(~walk,~base,~one,k,a,b,1n+i) : {walk(1n+k,a,b,i) == pass(a,b,i,_) : S.Value}
      one(k,a,b,i)

def shallow(~walk: Nat -> @+a:S.Value -> @+b:S.Value -> @+i:Nat -> S.Value,
           ~base: @+a:S.Value -> @+b:S.Value -> @+i:Nat ->
              {walk(0n,a,b,i) == S.bit(True{}) : S.Value},
           ~one: @+n:Nat -> @+a:S.Value -> @+b:S.Value -> @+i:Nat ->
              {walk(1n+n,a,b,i) == pass(a,b,i,walk(n,a,b,1n+i)) : S.Value},
           +a: S.Value, +b: S.Value) ->
  {condition(a,b,walk(S.span(a),a,b,0n)) == plain(a,b) : S.Value}:
  %result(~walk,~base,~one,S.span(a),a,b,0n) :
    {condition(a,b,walk(S.span(a),a,b,0n)) == condition(a,b,_) : S.Value}
  {==}
