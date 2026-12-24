import Base
import ./CacheProgram.bend as P
import ./CacheRound.bend as C
import ./CacheSource.bend as A
import ./CacheSteps.bend as U
import ./Capture.bend as Q
import ./Goose.bend as G
import ./Guard.bend as Guard
import ./HashWords.bend as H
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z

def start(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy,+rest: G.Expr) ->
  {G.execute(P.before(5n,P.body(Q.body2()),rest),G.Bind{6n,A.state(a,b,c,d,e),env},p) ==
   G.execute(rest,P.middle(6n,a,b,c,d,e,G.Bind{6n,A.state(a,b,c,d,e),env}),p) : S.Value}:
  {==}

def stop(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,env: G.Env,p: S.Policy) ->
  {G.execute(P.after(5n,P.body(Q.body2())),P.middle(6n,a,b,c,d,e,env),p) ==
    S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  {==}

def suffix() -> G.Expr:
  P.after(5n,P.body(Q.body2()))

def check(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy) ->
  {G.execute(P.before(5n,P.body(Q.body2()),suffix()),G.Bind{6n,A.state(a,b,c,d,e),env},p) ==
   S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  +input : G.Env = G.Bind{6n,A.state(a,b,c,d,e),env}
  Equal.trans(S.Value,G.execute(P.before(5n,P.body(Q.body2()),suffix()),input,p),
    G.execute(suffix(),P.middle(6n,a,b,c,d,e,input),p),S.Good{C.state(C.round(a,b,c,d),e)},
    start(a,b,c,d,e,env,p,suffix()),stop(a,b,c,d,e,input,p))

def run_round(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,+env: G.Env,+p: S.Policy) ->
  {G.execute(Q.body2(),G.Bind{6n,A.state(a,b,c,d,e),env},p) ==
    S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  P.executed(Q.body2(),G.Bind{6n,A.state(a,b,c,d,e),env},p,P.before(5n,P.body(Q.body2()),suffix()),
    S.Good{C.state(C.round(a,b,c,d),e)},{==},check(a,b,c,d,e,env,p))

def word() -> G.Expr:
  P.word(3n,4n,5n,6n,2n,Q.body2())

def called(h: H.State,+t: H.Item,+env: G.Env,+p: S.Policy) ->
  {G.execute(word(),G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}},p) ==
    S.Good{H.atom(H.absorb(h,t))} : S.Value}:
  H.absorbed(h,t,env,p,Q.body2(),+a => +b => +c => +d => +k => +scope => run_round(a,b,c,d,U.words(k),scope,p))

# The shared control flow leaves the two table checks and the called
# function open. Both the captured source and the model reduce to it.
def fetch(inside: Bool,x: Nat) -> S.Value:
  S.within(inside,S.word(x))

def outside(lo: Cmp,hi: Cmp) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(lo)),S.bit(Cmp.is_ge(hi)))

def model_call(+v: S.Value,+s: S.Value,+x: S.Value) -> S.Value:
  Model.callee0(s,x)

def source_env(first: List<&2,List<&2,Nat>>,second: List<&2,List<&2,Nat>>) -> G.Env:
  G.Bind{0n,S.put(18n,S.table(first),S.put(19n,S.table(second),S.blank())),G.EmptyEnv{}}

def left_env(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,i: Nat,v: S.Value) -> G.Env:
  G.Bind{2n,S.word(i),G.Bind{1n,v,source_env(first,second)}}

def left_call(+code: G.Expr,+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,+i: Nat,+p: S.Policy,
    v: S.Value,+s: S.Value,+x: S.Value) -> S.Value:
  S.seq(s,S.seq(x,G.execute(code,G.Bind{4n,x,G.Bind{3n,s,left_env(first,second,i,v)}},p)))

def right_call(+code: G.Expr,+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,+i: Nat,+p: S.Policy,
    +h: S.Value,v: S.Value,+s: S.Value,+x: S.Value) -> S.Value:
  S.seq(s,S.seq(x,G.execute(code,G.Bind{4n,x,G.Bind{3n,s,G.Bind{1n,v,left_env(first,second,i,h)}}},p)))

def model_value(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat) -> S.Value:
  S.choose(outside(Z.compare(i,0n),Z.compare(i,S.rows(first))),
    H.store(Model.callee0(S.member(H.parent(H.Hash{a,b,c,d,k}),0n),H.value(L.marker())),H.parent(H.Hash{a,b,c,d,k})),
    H.pair(model_call,model_call,H.Hash{a,b,c,d,k},
      fetch(Nat.is_lt(i,S.rows(first)),S.cell(S.row_at(first,i),0n)),
      fetch(Nat.is_lt(i,S.rows(second)),S.cell(S.row_at(second,i),0n))))

def model_shape(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat) ->
  {Model.run(first,second,a,b,c,d,k,i) == model_value(first,second,a,b,c,d,k,i) : S.Value}:
  {==}


# Both source calls contain the same captured word. Keeping it opaque
# checks the caller without running the rounds again.
def shell(+code: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.Or{},G.Binary{S.SignedLt{},G.Name{2n},G.Integer{0n}},
      G.Binary{S.SignedGe{},G.Name{2n},G.Length{G.Member{0n,18n}}}},
    G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},
      G.Let{4n,G.Magnitude{[0n,0n,0n,0n,0n,0n,0n,0n,122n]},code}}}},
    G.Let{1n,G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},
        G.Let{4n,G.Reinterpret{64n,G.Column{G.Member{0n,18n},G.Pair{G.Name{2n},G.Integer{0n}}}},code}}}},
      G.Update{1n,0n,G.Call{1n,G.Let{3n,G.Member{1n,0n},
        G.Let{4n,G.Reinterpret{64n,G.Column{G.Member{0n,19n},G.Pair{G.Name{2n},G.Integer{0n}}}},code}}}}}}}

def invoke(+code: G.Expr,+env: G.Env,+p: S.Policy,+split: G.Expr,+v: S.Value,
    quote: {split == G.prepare(code,env) : G.Expr},proof: {G.execute(split,env,p) == v : S.Value}) ->
  {G.eval(code,env,p) == v : S.Value}:
  %quote : {G.execute(_,env,p) == v : S.Value}
  proof

def source_value(+code: G.Expr,+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,+p: S.Policy) -> S.Value:
  S.choose(outside(Z.compare(i,0n),Z.compare(i,S.rows(first))),
    H.store(left_call(code,first,second,i,p,H.parent(H.Hash{a,b,c,d,k}),
      S.member(H.parent(H.Hash{a,b,c,d,k}),0n),H.value(L.marker())),H.parent(H.Hash{a,b,c,d,k})),
    H.pair(+v => +s => +x => left_call(code,first,second,i,p,v,s,x),
      +v => +s => +x => right_call(code,first,second,i,p,H.parent(H.Hash{a,b,c,d,k}),v,s,x),H.Hash{a,b,c,d,k},
      fetch(Nat.is_lt(i,S.rows(first)),S.cell(S.row_at(first,i),0n)),
      fetch(Nat.is_lt(i,S.rows(second)),S.cell(S.row_at(second,i),0n))))

def caller(+code: G.Expr,+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,+p: S.Policy) ->
  {G.execute(shell(code),Q.inputs(first,second,a,b,c,d,k,i),p) == source_value(code,first,second,a,b,c,d,k,i,p) : S.Value}:
  {==}

def Holds(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{False{}}}: Empty
    case _: Unit

def admitted(+v: S.Value,ok: {v == S.bit(True{}) : S.Value}) -> Holds(v):
  %Equal.sym(S.Value,v,S.bit(True{}),ok) : Holds(_)
  Unit{}

# A faulting table read reaches the callee and stops the whole caller.
def Strict(f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value) -> Type:
  @+v:S.Value -> @+a:S.Atom -> {f(v,S.Good{a},S.Fault{}) == S.Fault{} : S.Value}

def outcome(+gone: Bool,also: Bool,+h: H.State,+x: Nat,+y: Nat) -> S.Value:
  S.within(Bool.or(gone,also),H.parent(Bool.pick(H.State,gone,H.absorb(h,L.marker()),
    H.absorb(H.absorb(h,H.Cell{x}),H.Cell{y}))))

def interrupted(-f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,
    -g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,left: H.Calls(f),stop: Strict(g),
    +h: H.State,+x: Nat) ->
  {H.pair(f,g,h,S.word(x),S.Fault{}) == S.Fault{} : S.Value}:
  +after = H.absorb(h,H.Cell{x})
  %Equal.sym(S.Value,H.store(f(H.parent(h),S.member(H.parent(h),0n),S.word(x)),H.parent(h)),
      H.parent(after),H.turn(f,left,h,H.Cell{x})) :
    {S.bind(_,+v => H.store(g(v,S.member(v,0n),S.Fault{}),v)) == S.Fault{} : S.Value}
  %Equal.sym(S.Value,g(H.parent(after),S.Good{H.atom(after)},S.Fault{}),S.Fault{},stop(H.parent(after),H.atom(after))) :
    {H.store(_,H.parent(after)) == S.Fault{} : S.Value}
  {==}

def loaded(inside: Bool,also: Bool,-f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,
    -g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,left: H.Calls(f),right: H.Calls(g),stop: Strict(g),
    +h: H.State,+x: Nat,+y: Nat,covered: Guard.Covered(inside,GT{},LT{})) ->
  {H.pair(f,g,h,fetch(inside,x),fetch(also,y)) == outcome(False{},also,h,x,y) : S.Value}:
  match inside also:
    case True{} True{}: H.both(f,g,left,right,h,H.Cell{x},H.Cell{y})
    case True{} False{}: interrupted(f,g,left,stop,h,x)
    case False{} _:
      match covered:

def positive(inside: Bool,covered: Guard.Covered(inside,EQ{},LT{})) -> Guard.Covered(inside,GT{},LT{}):
  match inside:
    case True{}: Unit{}
    case False{}: covered

# This holds for every input. The entry condition only excludes the
# faulting read of the second table.
def finish(lo: Cmp,hi: Cmp,+inside: Bool,+also: Bool,-f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,
    -g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,left: H.Calls(f),right: H.Calls(g),stop: Strict(g),
    +h: H.State,+x: Nat,+y: Nat,covered: Guard.Covered(inside,lo,hi)) ->
  {S.choose(outside(lo,hi),H.store(f(H.parent(h),S.member(H.parent(h),0n),H.value(L.marker())),H.parent(h)),
      H.pair(f,g,h,fetch(inside,x),fetch(also,y))) ==
    outcome(Bool.or(Cmp.is_lt(lo),Cmp.is_ge(hi)),also,h,x,y) : S.Value}:
  match lo hi:
    case LT{} _: H.turn(f,left,h,L.marker())
    case EQ{} LT{}: loaded(inside,also,f,g,left,right,stop,h,x,y,positive(inside,covered))
    case GT{} LT{}: loaded(inside,also,f,g,left,right,stop,h,x,y,covered)
    case EQ{} EQ{}: H.turn(f,left,h,L.marker())
    case GT{} EQ{}: H.turn(f,left,h,L.marker())
    case EQ{} GT{}: H.turn(f,left,h,L.marker())
    case GT{} GT{}: H.turn(f,left,h,L.marker())

def model_calls() -> H.Calls(model_call):
  +v => h => +t => H.called(h,t)

def required(low: Bool,high: Bool,inside: Bool) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(low),S.binary(S.Or{},S.Exact{},S.bit(high),S.bit(inside)))

def accepted(low: Bool,high: Bool,also: Bool,+h: H.State,+x: Nat,+y: Nat,legal: Holds(required(low,high,also))) ->
  {outcome(Bool.or(low,high),also,h,x,y) == H.parent(Bool.pick(H.State,Bool.or(low,high),H.absorb(h,L.marker()),
    H.absorb(H.absorb(h,H.Cell{x}),H.Cell{y}))) : S.Value}:
  match low high also:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}:
      match legal:

# What the caller needs to know about its captured callee.
def Runs(+code: G.Expr,+p: S.Policy) -> Type:
  @h:H.State -> @+t:H.Item -> @+env:G.Env ->
    {G.execute(code,G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}},p) ==
      S.Good{H.atom(H.absorb(h,t))} : S.Value}

# The arguments are evaluated before the callee is entered.
def entered(h: H.State,t: H.Item,+env: G.Env,+p: S.Policy,+code: G.Expr,run: Runs(code,p)) ->
  {S.seq(S.Good{H.atom(h)},S.seq(H.value(t),
      G.execute(code,G.Bind{4n,H.value(t),G.Bind{3n,S.Good{H.atom(h)},env}},p))) ==
    S.Good{H.atom(H.absorb(h,t))} : S.Value}:
  match t:
    case H.Marker{+bits}: run(h,H.Marker{bits},env)
    case H.Ones{}: run(h,H.Ones{},env)
    case H.Cell{+x}: run(h,H.Cell{x},env)

def left_calls(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,+i: Nat,+p: S.Policy,
    +code: G.Expr,run: Runs(code,p)) ->
  H.Calls(+v => +s => +x => left_call(code,first,second,i,p,v,s,x)):
  +v => h => +t => entered(h,t,left_env(first,second,i,v),p,code,run)

def right_calls(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,+i: Nat,+p: S.Policy,+start: S.Value,
    +code: G.Expr,run: Runs(code,p)) ->
  H.Calls(+v => +s => +x => right_call(code,first,second,i,p,start,v,s,x)):
  +v => h => +t => entered(h,t,G.Bind{1n,v,left_env(first,second,i,start)},p,code,run)

def result(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,+h: H.State,+i: Nat) -> S.Value:
  outcome(L.missing(i,S.rows(first)),Nat.is_lt(i,S.rows(second)),h,
    S.cell(S.row_at(first,i),0n),S.cell(S.row_at(second,i),0n))

def modelled(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat) ->
  {Model.run(first,second,a,b,c,d,k,i) == result(first,second,H.Hash{a,b,c,d,k},i) : S.Value}:
  %Equal.sym(S.Value,Model.run(first,second,a,b,c,d,k,i),
    model_value(first,second,a,b,c,d,k,i),model_shape(first,second,a,b,c,d,k,i)) :
      {_ == result(first,second,H.Hash{a,b,c,d,k},i) : S.Value}
  finish(Z.compare(i,0n),Z.compare(i,S.rows(first)),Nat.is_lt(i,S.rows(first)),Nat.is_lt(i,S.rows(second)),
    model_call,model_call,model_calls(),model_calls(),+v => +s => {==},H.Hash{a,b,c,d,k},
    S.cell(S.row_at(first,i),0n),S.cell(S.row_at(second,i),0n),Guard.covered(i,S.rows(first)))

# The caller is proved for any code with the behavior of the word.
def calling(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,+p: S.Policy,+code: G.Expr,left: Runs(code,p),right: Runs(code,p)) ->
  {G.execute(shell(code),Q.inputs(first,second,a,b,c,d,k,i),p) == result(first,second,H.Hash{a,b,c,d,k},i) : S.Value}:
  +h : H.State = H.Hash{a,b,c,d,k}
  %Equal.sym(S.Value,G.execute(shell(code),Q.inputs(first,second,a,b,c,d,k,i),p),
    source_value(code,first,second,a,b,c,d,k,i,p),caller(code,first,second,a,b,c,d,k,i,p)) :
      {_ == result(first,second,h,i) : S.Value}
  finish(Z.compare(i,0n),Z.compare(i,S.rows(first)),Nat.is_lt(i,S.rows(first)),Nat.is_lt(i,S.rows(second)),
    +v => +s => +x => left_call(code,first,second,i,p,v,s,x),
    +v => +s => +x => right_call(code,first,second,i,p,H.parent(h),v,s,x),
    left_calls(first,second,i,p,code,left),right_calls(first,second,i,p,H.parent(h),code,right),+v => +s => {==},h,
    S.cell(S.row_at(first,i),0n),S.cell(S.row_at(second,i),0n),Guard.covered(i,S.rows(first)))

# The source follows the same result under either arithmetic policy.
def source(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat,+p: S.Policy) ->
  {G.eval(Q.tree(),Q.inputs(first,second,a,b,c,d,k,i),p) == result(first,second,H.Hash{a,b,c,d,k},i) : S.Value}:
  invoke(Q.tree(),Q.inputs(first,second,a,b,c,d,k,i),p,shell(word()),result(first,second,H.Hash{a,b,c,d,k},i),{==},
    calling(first,second,a,b,c,d,k,i,p,word(),+h => +t => +env => called(h,t,env,p),+h => +t => +env => called(h,t,env,p)))

# The initial state stays opaque here, so its lanes are not compared.
def permitted(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,+h: H.State,+i: Nat,
    legal: Holds(required(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(first))),Nat.is_lt(i,S.rows(second))))) ->
  {result(first,second,h,i) == H.parent(L.hashed(first,second,h,i)) : S.Value}:
  accepted(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(first))),Nat.is_lt(i,S.rows(second)),h,
    S.cell(S.row_at(first,i),0n),S.cell(S.row_at(second,i),0n),legal)

def L.hash_type(first,second,a,b,c,d,count,i,allowed):
  +h : H.State = H.Hash{a,b,c,d,count}
  Equal.trans(S.Value,Model.run(first,second,a,b,c,d,count,i),result(first,second,h,i),
    H.parent(L.hashed(first,second,h,i)),modelled(first,second,a,b,c,d,count,i),
    permitted(first,second,h,i,
      admitted(G.eval(Requires.entry(),Q.inputs(first,second,a,b,c,d,count,i),S.Exact{}),allowed)))

def translation(+first: List<&2,List<&2,Nat>>,+second: List<&2,List<&2,Nat>>,
    +a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+i: Nat) ->
  {Model.run(first,second,a,b,c,d,k,i) == G.eval(Q.tree(),Q.inputs(first,second,a,b,c,d,k,i),S.Exact{}) : S.Value}:
  +out = result(first,second,H.Hash{a,b,c,d,k},i)
  +code = G.eval(Q.tree(),Q.inputs(first,second,a,b,c,d,k,i),S.Exact{})
  Equal.trans(S.Value,Model.run(first,second,a,b,c,d,k,i),out,code,modelled(first,second,a,b,c,d,k,i),
    Equal.sym(S.Value,code,out,source(first,second,a,b,c,d,k,i,S.Exact{})))

def Safety.total(first,second,a,b,c,d,count,i,allowed):
  +h : H.State = L.hashed(first,second,H.Hash{a,b,c,d,count},i)
  (S.Field{0n,H.atom(h),S.EmptyRecord{}},L.hash_type(first,second,a,b,c,d,count,i,allowed))

def Safety.satisfiable():
  ([[7n]],([[9n]],(1n,(2n,(3n,(4n,(5n,(0n,{==}))))))))
