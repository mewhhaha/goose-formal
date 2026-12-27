import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C

def Rows() -> Data:
  List<&2,List<&2,Nat>>

# Locate the outermost bounded loop, before entering the inlined receiver.
def loop(expr: G.Expr) -> G.Expr:
  match expr:
    case G.Block{x}: loop(x)
    case G.If{_,_,rest}: loop(rest)
    case G.Let{_,_,rest}: loop(rest)
    case G.LimitedRows{0n,4n,body}: body
    case _: G.Abort{}

def body() -> G.Expr:
  loop(C.tree())

# The same guard and continuation must appear in both arms of the
# conditional assignment. The copy is local 5 and the cursor is local 4.
def field(i: Nat,k: Nat) -> G.Expr:
  G.Column{G.Member{0n,4n},G.Pair{G.Widen32{G.Name{i}},G.Integer{k}}}

def symbol(k: Nat) -> G.Expr:
  G.Column{G.Member{0n,11n},G.Pair{G.Widen32{field(5n,11n)},G.Integer{k}}}

def positive(x: G.Expr) -> G.Expr:
  G.Binary{S.SignedGe32{},x,G.Integer{0n}}

def and(a: G.Expr,b: G.Expr) -> G.Expr:
  G.Binary{S.And{},a,b}

def kind(n: Nat,k: Nat) -> G.Expr:
  G.Binary{S.Eq{},G.Widen32{field(5n,2n)},G.Constant{n,k}}

def guard() -> G.Expr:
  +builtin : G.Expr = G.Binary{S.BitAnd{64n},symbol(5n),G.Constant{3n,64n}}
  and(and(and(and(and(positive(G.Name{5n}),kind(2n,20n)),positive(field(5n,11n))),
    G.Binary{S.Ne{},builtin,G.Integer{0n}}),G.Binary{S.Eq{},symbol(9n),G.Integer{24n}}),
    positive(field(5n,4n)))

def rebind(rest: G.Expr) -> G.Expr:
  G.Let{0n,G.Name{0n},G.Let{1n,G.Name{1n},G.Let{2n,G.Name{2n},G.Let{3n,G.Name{3n},
    G.Let{4n,G.Name{4n},rest}}}}}

def advance(rest: G.Expr) -> G.Expr:
  G.Let{4n,field(4n,6n),rebind(rest)}

def step(yes: G.Expr,rest: G.Expr) -> G.Expr:
  +check : G.Expr = G.If{guard(),yes,advance(rest)}
  G.If{positive(G.Name{4n}),G.Let{5n,G.Name{4n},
    G.If{kind(1n,37n),G.Let{5n,field(5n,7n),check},check}},
    G.Return{G.Boundary{True{},0n}}}

# The inlined helpers start at the call's first argument and then the
# receiver's symbol. A failed receiver test also advances from st.
def receiver(rest: G.Expr) -> G.Expr:
  +unwrap : G.Expr = G.Call{1n,G.Let{6n,G.Name{0n},G.Let{7n,G.Widen32{field(5n,4n)},C.body1()}}}
  +name : G.Expr = G.Binary{S.Eq{},G.Widen32{G.Column{G.Member{0n,4n},
    G.Pair{G.Name{9n},G.Integer{2n}}}},G.Constant{6n,17n}}
  +sym : G.Expr = G.Widen32{G.Column{G.Member{0n,4n},G.Pair{G.Name{9n},G.Integer{11n}}}}
  +local : G.Expr = G.Call{2n,G.Let{10n,G.Name{0n},G.Let{11n,G.Name{1n},G.Let{12n,sym,C.body2()}}}}
  G.Let{9n,unwrap,G.If{and(and(G.Binary{S.SignedGe{},G.Name{9n},G.Integer{0n}},name),local),
    G.Abort{},advance(rest)}}

def shape(+rest: G.Expr) ->
  {G.plug(body(),0n,rest) == step(receiver(rest),rest) : G.Expr}:
  {==}

# Read the selected call's row and symbol. Keep S.Value so an invalid
# read faults exactly when short-circuit evaluation reaches that test.
def cell(xs: Rows(),i: S.Value,k: Nat) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.widen32(i),S.word(k)))

def ge(x: S.Value,p: S.Policy) -> S.Value:
  S.binary(S.SignedGe32{},p,x,S.word(0n))

def eq(x: S.Value,k: Nat,p: S.Policy) -> S.Value:
  S.binary(S.Eq{},p,S.widen32(x),S.word(k))

def both(a: S.Value,b: S.Value,p: S.Policy) -> S.Value:
  S.binary(S.And{},p,a,b)

def test(+xs: Rows(),+ys: Rows(),+c: S.Value,+p: S.Policy) -> S.Value:
  +sym = cell(xs,c,11n)
  +flags = S.binary(S.BitAnd{64n},p,cell(ys,sym,5n),S.word(64n))
  both(both(both(both(both(ge(c,p),eq(cell(xs,c,2n),20n,p),p),ge(sym,p),p),
    S.binary(S.Ne{},p,flags,S.word(0n)),p),S.binary(S.Eq{},p,cell(ys,sym,9n),S.word(24n)),p),
    ge(cell(xs,c,4n),p),p)

def scope(xs: Rows(),ts: Rows(),ys: Rows(),st: Nat,e: G.Env) -> G.Env:
  G.Bind{4n,S.word(st),G.Bind{0n,S.put(4n,S.table(xs),S.put(5n,S.table(ts),S.put(11n,S.table(ys),S.blank()))),e}}

# For any statement (including a negative cursor), either the new call
# is tested, or the statement itself. Only the original st sources next.
# Both continuations are arbitrary and see the actual bindings.
def decide(+xs: Rows(),ys: Rows(),st: Nat,+c: S.Value,env: G.Env,+p: S.Policy,
           yes: G.Expr,rest: G.Expr) -> S.Value:
  +e : G.Env = G.Bind{5n,c,env}
  S.choose(test(xs,ys,c,p),G.execute(yes,e,p),
    S.bind(cell(xs,S.word(st),6n),+n => G.execute(rebind(rest),G.Bind{4n,n,e},p)))

def rule(+xs: Rows(),+ts: Rows(),+ys: Rows(),+st: Nat,env: G.Env,+p: S.Policy,+yes: G.Expr,+rest: G.Expr) -> S.Value:
  +s = S.word(st)
  +e = scope(xs,ts,ys,st,env)
  S.choose(ge(s,p),S.choose(eq(cell(xs,s,2n),37n,p),
    S.bind(cell(xs,s,7n),+c => decide(xs,ys,st,c,G.Bind{5n,s,e},p,yes,rest)),
    decide(xs,ys,st,s,e,p,yes,rest)),S.boundary(True{},0n))

def reading(+xs: Rows(),+ts: Rows(),+ys: Rows(),+st: Nat,+env: G.Env,+p: S.Policy,+yes: G.Expr,+rest: G.Expr) ->
  {G.execute(step(yes,rest),scope(xs,ts,ys,st,env),p) == rule(xs,ts,ys,st,env,p,yes,rest) : S.Value}:
  {==}

# Expand the receiver walk before substituting the outer continuation.
# Only the number of node rows affects this expansion. PushStart.prepared
# compares it to preparation in the full input environment.
def visit(xs: Rows()) -> G.Expr:
  G.expand(body(),C.inputs(xs,[],[],[],0n,0n))

def candidate(xs: Rows(),rest: G.Expr) -> G.Expr:
  G.plug(G.expand(receiver(G.Recur{}),C.inputs(xs,[],[],[],0n,0n)),0n,rest)

def expanded(+xs: Rows(),+rest: G.Expr) ->
  {G.plug(visit(xs),0n,rest) == step(candidate(xs,rest),rest) : G.Expr}:
  {==}

def actual(+xs: Rows(),+ts: Rows(),+ys: Rows(),+st: Nat,+env: G.Env,+p: S.Policy,+rest: G.Expr) ->
  {G.execute(G.plug(visit(xs),0n,rest),scope(xs,ts,ys,st,env),p) ==
   rule(xs,ts,ys,st,env,p,candidate(xs,rest),rest) : S.Value}:
  %Equal.sym(G.Expr,G.plug(visit(xs),0n,rest),step(candidate(xs,rest),rest),expanded(xs,rest)) :
    {G.execute(_,scope(xs,ts,ys,st,env),p) == rule(xs,ts,ys,st,env,p,candidate(xs,rest),rest) : S.Value}
  reading(xs,ts,ys,st,env,p,candidate(xs,rest),rest)
