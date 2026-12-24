import Base
import ./Bits.bend as B
import ./CacheProgram.bend as P
import ./CacheRound.bend as C
import ./CacheSource.bend as A
import ./CacheSteps.bend as U
import ./Goose.bend as G
import ./Model.bend as Model
import ./Semantics.bend as S

# A word absorbed by the 128-bit hash. A large marker constant stays
# in bits, while a table supplies an ordinary word. Hash.seeded proves
# that XOR with the bits is XOR with the number they represent. The
# signed literal -1 is its own marker, a word with every bit set.
type Item is Data:
  Marker{bits: List<&2,Bool>}
  Ones{}
  Cell{value: Nat}

def value(t: Item) -> S.Value:
  match t:
    case Marker{bits}: S.Good{S.Flags{bits}}
    case Ones{}: S.boundary(True{},0n)
    case Cell{x}: S.word(x)

def mix(x: Nat,t: Item) -> Nat:
  match t:
    case Marker{bits}: S.seeded(64n,bits,x)
    case Ones{}: B.xor_negative(x,0n)
    case Cell{y}: B.exclusive(64n,x,y)

# Four lanes and the number of words absorbed so far.
type State is Data:
  Hash{a: Nat, b: Nat, c: Nat, d: Nat, count: Nat}

def after(lanes: C.Lanes,k: Nat,t: Item) -> State:
  match lanes:
    case C.Four{a,b,c,d}: Hash{mix(a,t),b,c,d,S.sum(64n,k,1n)}

def absorb(h: State,+t: Item) -> State:
  match h:
    case Hash{a,b,c,d,k}: after(C.round(a,b,c,mix(d,t)),k,t)

def atom(h: State) -> S.Atom:
  match h:
    case Hash{a,b,c,d,k}: C.state(C.Four{a,b,c,d},U.words(k))

# The caller owns the hash as one field of its own state.
def parent(h: State) -> S.Value:
  S.put(0n,S.Good{atom(h)},S.blank())

def finish(+x: S.Value,+v: S.Value,+p: S.Policy) -> S.Value:
  S.bind(S.update(S.binary(S.BitXor{64n},p,S.member(x,0n),v),x,0n),
    +y => S.update(S.binary(S.WrapAdd{64n},p,S.member(y,4n),S.word(1n)),y,4n))

def closed(lanes: C.Lanes,+k: Nat,+t: Item,+p: S.Policy) ->
  {finish(S.Good{C.state(lanes,U.words(k))},value(t),p) == S.Good{atom(after(lanes,k,t))} : S.Value}:
  match lanes t:
    case C.Four{a,b,c,d} Marker{bits}: {==}
    case C.Four{a,b,c,d} Ones{}: {==}
    case C.Four{a,b,c,d} Cell{x}: {==}

# The round has already run. Its last XOR and the word count follow.
def post(+x: S.Value,+lanes: C.Lanes,+k: Nat,+t: Item,+p: S.Policy,
    ok: {x == S.Good{C.state(lanes,U.words(k))} : S.Value}) ->
  {S.chain(x,+y => finish(y,value(t),p)) == S.Good{atom(after(lanes,k,t))} : S.Value}:
  %Equal.sym(S.Value,x,S.Good{C.state(lanes,U.words(k))},ok) :
    {S.chain(_,+y => finish(y,value(t),p)) == S.Good{atom(after(lanes,k,t))} : S.Value}
  closed(lanes,k,t,p)

# Keep the mixed lane opaque in the round. Unfolding both copies of a
# long lane expression to compare two names for it exhausts the kernel.
def renamed(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+t: Item,+z: Nat,same: {mix(d,t) == z : Nat}) ->
  {after(C.round(a,b,c,z),k,t) == absorb(Hash{a,b,c,d,k},t) : State}:
  %same : {after(C.round(a,b,c,_),k,t) == after(C.round(a,b,c,mix(d,t)),k,t) : State}
  {==}

def model(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+t: Item,+z: Nat,same: {mix(d,t) == z : Nat}) ->
  {S.chain(Model.staged0(A.state(a,b,c,z,U.words(k))),+y => finish(y,value(t),S.Exact{})) ==
   S.Good{atom(absorb(Hash{a,b,c,d,k},t))} : S.Value}:
  %renamed(a,b,c,d,k,t,z,same) :
    {S.chain(Model.staged0(A.state(a,b,c,z,U.words(k))),+y => finish(y,value(t),S.Exact{})) == S.Good{atom(_)} : S.Value}
  post(Model.staged0(A.state(a,b,c,z,U.words(k))),C.round(a,b,c,z),k,t,S.Exact{},
    U.stages(a,b,c,z,U.words(k)))

# Unfold the model on opaque values. Its round is not evaluated until
# the lemma above replaces it with the four resulting lanes.
def unfold(+a: S.Atom,+w: S.Atom) ->
  {Model.callee0(S.Good{a},S.Good{w}) ==
   S.bind(S.update(S.binary(S.BitXor{64n},S.Exact{},S.member(S.Good{a},3n),S.Good{w}),S.Good{a},3n),
     +q => S.chain(Model.staged0(q),+y => finish(y,S.Good{w},S.Exact{}))) : S.Value}:
  {==}

def resumed(+start: S.Value,+w: S.Atom,+b: S.Atom,mixed: {start == S.Good{b} : S.Value}) ->
  {S.bind(start,+q => S.chain(Model.staged0(q),+y => finish(y,S.Good{w},S.Exact{}))) ==
   S.chain(Model.staged0(S.Good{b}),+y => finish(y,S.Good{w},S.Exact{})) : S.Value}:
  %Equal.sym(S.Value,start,S.Good{b},mixed) :
    {S.bind(_,+q => S.chain(Model.staged0(q),+y => finish(y,S.Good{w},S.Exact{}))) ==
     S.chain(Model.staged0(S.Good{b}),+y => finish(y,S.Good{w},S.Exact{})) : S.Value}
  {==}

def opened(+x: S.Value,+v: S.Value,+a: S.Atom,+w: S.Atom,+b: S.Atom,
    left: {x == S.Good{a} : S.Value},right: {v == S.Good{w} : S.Value},
    mixed: {S.update(S.binary(S.BitXor{64n},S.Exact{},S.member(S.Good{a},3n),S.Good{w}),S.Good{a},3n) == S.Good{b} : S.Value}) ->
  {Model.callee0(x,v) == S.chain(Model.staged0(S.Good{b}),+y => finish(y,v,S.Exact{})) : S.Value}:
  %Equal.sym(S.Value,x,S.Good{a},left) :
    {Model.callee0(_,v) == S.chain(Model.staged0(S.Good{b}),+y => finish(y,v,S.Exact{})) : S.Value}
  %Equal.sym(S.Value,v,S.Good{w},right) :
    {Model.callee0(S.Good{a},_) == S.chain(Model.staged0(S.Good{b}),+y => finish(y,_,S.Exact{})) : S.Value}
  +start = S.update(S.binary(S.BitXor{64n},S.Exact{},S.member(S.Good{a},3n),S.Good{w}),S.Good{a},3n)
  Equal.trans(S.Value,Model.callee0(S.Good{a},S.Good{w}),
    S.bind(start,+q => S.chain(Model.staged0(q),+y => finish(y,S.Good{w},S.Exact{}))),
    S.chain(Model.staged0(S.Good{b}),+y => finish(y,S.Good{w},S.Exact{})),unfold(a,w),resumed(start,w,b,mixed))

def begin(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+t: Item,+w: S.Atom,+z: Nat,
    seen: {value(t) == S.Good{w} : S.Value},same: {mix(d,t) == z : Nat},
    mixed: {S.update(S.binary(S.BitXor{64n},S.Exact{},S.member(S.Good{atom(Hash{a,b,c,d,k})},3n),S.Good{w}),
      S.Good{atom(Hash{a,b,c,d,k})},3n) == A.state(a,b,c,z,U.words(k)) : S.Value}) ->
  {Model.callee0(S.Good{atom(Hash{a,b,c,d,k})},value(t)) == S.Good{atom(absorb(Hash{a,b,c,d,k},t))} : S.Value}:
  Equal.trans(S.Value,Model.callee0(S.Good{atom(Hash{a,b,c,d,k})},value(t)),
    S.chain(Model.staged0(A.state(a,b,c,z,U.words(k))),+y => finish(y,value(t),S.Exact{})),
    S.Good{atom(absorb(Hash{a,b,c,d,k},t))},
    opened(S.Good{atom(Hash{a,b,c,d,k})},value(t),atom(Hash{a,b,c,d,k}),w,C.state(C.Four{a,b,c,z},U.words(k)),
      {==},seen,mixed),model(a,b,c,d,k,t,z,same))

def called(h: State,+t: Item) ->
  {Model.callee0(S.Good{atom(h)},value(t)) == S.Good{atom(absorb(h,t))} : S.Value}:
  match h t:
    case Hash{+a,+b,+c,+d,+k} Marker{+bits}:
      begin(a,b,c,d,k,Marker{bits},S.Flags{bits},S.seeded(64n,bits,d),{==},{==},{==})
    case Hash{+a,+b,+c,+d,+k} Ones{}:
      begin(a,b,c,d,k,Ones{},S.Limit{True{},0n},B.xor_negative(d,0n),{==},{==},{==})
    case Hash{+a,+b,+c,+d,+k} Cell{+x}:
      begin(a,b,c,d,k,Cell{x},S.Word{x},B.exclusive(64n,d,x),{==},{==},{==})

# The captured word after its first XOR. Its callee starts from q.
def remaining(+a: S.Atom,+w: S.Atom,+env: G.Env,+p: S.Policy,+code: G.Expr,+q: S.Value) -> S.Value:
  S.chain(S.bind(q,+r => G.execute(code,G.Bind{6n,r,G.Bind{3n,q,G.Bind{5n,S.Good{w},
    G.Bind{4n,S.Good{w},G.Bind{3n,S.Good{a},env}}}}},p)),+y => finish(y,S.Good{w},p))

def entered(+a: S.Atom,+w: S.Atom,+env: G.Env,+p: S.Policy,+code: G.Expr) ->
  {G.execute(P.word(3n,4n,5n,6n,2n,code),G.Bind{4n,S.Good{w},G.Bind{3n,S.Good{a},env}},p) ==
   S.bind(S.update(S.binary(S.BitXor{64n},p,S.member(S.Good{a},3n),S.Good{w}),S.Good{a},3n),
     +q => remaining(a,w,env,p,code,q)) : S.Value}:
  {==}

def continued(+start: S.Value,+a: S.Atom,+w: S.Atom,+b: S.Atom,+env: G.Env,+p: S.Policy,+code: G.Expr,
    mixed: {start == S.Good{b} : S.Value}) ->
  {S.bind(start,+q => remaining(a,w,env,p,code,q)) == remaining(a,w,env,p,code,S.Good{b}) : S.Value}:
  %Equal.sym(S.Value,start,S.Good{b},mixed) :
    {S.bind(_,+q => remaining(a,w,env,p,code,q)) == remaining(a,w,env,p,code,S.Good{b}) : S.Value}
  {==}

def closing(+x: S.Value,+lanes: C.Lanes,+k: Nat,+t: Item,+w: S.Atom,+p: S.Policy,seen: {value(t) == S.Good{w} : S.Value},
    ok: {x == S.Good{C.state(lanes,U.words(k))} : S.Value}) ->
  {S.chain(x,+y => finish(y,S.Good{w},p)) == S.Good{atom(after(lanes,k,t))} : S.Value}:
  %seen : {S.chain(x,+y => finish(y,_,p)) == S.Good{atom(after(lanes,k,t))} : S.Value}
  post(x,lanes,k,t,p,ok)

def Rounds(+code: G.Expr,+p: S.Policy) -> Type:
  @+a:Nat -> @+b:Nat -> @+c:Nat -> @+d:Nat -> @+k:Nat -> @+env:G.Env ->
    {G.execute(code,G.Bind{6n,A.state(a,b,c,d,U.words(k)),env},p) ==
      S.Good{C.state(C.round(a,b,c,d),U.words(k))} : S.Value}

def step(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+t: Item,+w: S.Atom,+z: Nat,+env: G.Env,+p: S.Policy,+code: G.Expr,
    +seen: {value(t) == S.Good{w} : S.Value},same: {mix(d,t) == z : Nat},
    mixed: {S.update(S.binary(S.BitXor{64n},p,S.member(S.Good{atom(Hash{a,b,c,d,k})},3n),S.Good{w}),
      S.Good{atom(Hash{a,b,c,d,k})},3n) == S.Good{C.state(C.Four{a,b,c,z},U.words(k))} : S.Value},
    round: Rounds(code,p)) ->
  {G.execute(P.word(3n,4n,5n,6n,2n,code),G.Bind{4n,value(t),G.Bind{3n,S.Good{atom(Hash{a,b,c,d,k})},env}},p) ==
    S.Good{atom(absorb(Hash{a,b,c,d,k},t))} : S.Value}:
  +old = atom(Hash{a,b,c,d,k})
  +new = C.state(C.Four{a,b,c,z},U.words(k))
  +first = G.execute(P.word(3n,4n,5n,6n,2n,code),G.Bind{4n,S.Good{w},G.Bind{3n,S.Good{old},env}},p)
  +start = S.update(S.binary(S.BitXor{64n},p,S.member(S.Good{old},3n),S.Good{w}),S.Good{old},3n)
  +scope : G.Env = G.Bind{3n,S.Good{new},G.Bind{5n,S.Good{w},G.Bind{4n,S.Good{w},G.Bind{3n,S.Good{old},env}}}}
  +body = G.execute(code,G.Bind{6n,S.Good{new},scope},p)
  +last : S.Value = S.Good{atom(after(C.round(a,b,c,z),k,t))}
  %Equal.sym(S.Value,value(t),S.Good{w},seen) :
    {G.execute(P.word(3n,4n,5n,6n,2n,code),G.Bind{4n,_,G.Bind{3n,S.Good{old},env}},p) ==
      S.Good{atom(absorb(Hash{a,b,c,d,k},t))} : S.Value}
  %renamed(a,b,c,d,k,t,z,same) : {first == S.Good{atom(_)} : S.Value}
  Equal.trans(S.Value,first,remaining(old,w,env,p,code,S.Good{new}),last,
    Equal.trans(S.Value,first,S.bind(start,+q => remaining(old,w,env,p,code,q)),remaining(old,w,env,p,code,S.Good{new}),
      entered(old,w,env,p,code),continued(start,old,w,new,env,p,code,mixed)),
    closing(body,C.round(a,b,c,z),k,t,w,p,seen,round(a,b,c,z,k,scope)))

# A caller proves its captured round, then reuses this closed summary
# for each call.
def absorbed(h: State,t: Item,+env: G.Env,+p: S.Policy,+code: G.Expr,round: Rounds(code,p)) ->
  {G.execute(P.word(3n,4n,5n,6n,2n,code),G.Bind{4n,value(t),G.Bind{3n,S.Good{atom(h)},env}},p) ==
    S.Good{atom(absorb(h,t))} : S.Value}:
  match h t:
    case Hash{+a,+b,+c,+d,+k} Marker{+bits}:
      step(a,b,c,d,k,Marker{bits},S.Flags{bits},S.seeded(64n,bits,d),env,p,code,{==},{==},{==},round)
    case Hash{+a,+b,+c,+d,+k} Ones{}:
      step(a,b,c,d,k,Ones{},S.Limit{True{},0n},B.xor_negative(d,0n),env,p,code,{==},{==},{==},round)
    case Hash{+a,+b,+c,+d,+k} Cell{+x}:
      step(a,b,c,d,k,Cell{x},S.Word{x},B.exclusive(64n,d,x),env,p,code,{==},{==},{==},round)

def Calls(f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value) -> Type:
  @+v:S.Value -> @h:State -> @+t:Item ->
    {f(v,S.Good{atom(h)},value(t)) == S.Good{atom(absorb(h,t))} : S.Value}

def store(x: S.Value,parent: S.Value) -> S.Value:
  S.update(x,parent,0n)

# One child call and the replacement of the embedded state.
def turn(-f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,ok: Calls(f),+h: State,+t: Item) ->
  {store(f(parent(h),S.member(parent(h),0n),value(t)),parent(h)) == parent(absorb(h,t)) : S.Value}:
  %Equal.sym(S.Value,f(parent(h),S.member(parent(h),0n),value(t)),S.Good{atom(absorb(h,t))},ok(parent(h),h,t)) :
    {store(_,parent(h)) == parent(absorb(h,t)) : S.Value}
  {==}

def pair(f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,
    g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,+h: State,+x: S.Value,+y: S.Value) -> S.Value:
  S.bind(store(f(parent(h),S.member(parent(h),0n),x),parent(h)),+v => store(g(v,S.member(v,0n),y),v))

def both(-f: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,
    -g: @+v:S.Value -> @+s:S.Value -> @+x:S.Value -> S.Value,left: Calls(f),right: Calls(g),
    +h: State,+t: Item,+u: Item) ->
  {pair(f,g,h,value(t),value(u)) == parent(absorb(absorb(h,t),u)) : S.Value}:
  %Equal.sym(S.Value,store(f(parent(h),S.member(parent(h),0n),value(t)),parent(h)),parent(absorb(h,t)),turn(f,left,h,t)) :
    {S.bind(_,+v => store(g(v,S.member(v,0n),value(u)),v)) == parent(absorb(absorb(h,t),u)) : S.Value}
  turn(g,right,absorb(h,t),u)
