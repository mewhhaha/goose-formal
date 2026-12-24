import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./FrameRule.bend as R
import ./Goose.bend as G
import ./LayoutSchedule.bend as L
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./TailRule.bend as U

# The captured body with its callees, its four field loops and the query of
# the last field as parameters. The equality with the captured root below
# checks every slot.
def region(image: G.Expr,run: G.Expr,root: G.Expr,tail: G.Expr,width: G.Expr,prepare: G.Expr,
           last: G.Expr,a: G.Expr,b: G.Expr,c: G.Expr,d: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Or{}, G.Binary{S.SignedLt{}, G.Name{1n}, G.Integer{0n}}, G.Binary{S.SignedGe{}, G.Name{1n}, G.Length{G.Member{0n, 5n}}}}, G.Block{G.Return{G.Pair{G.Integer{0n}, G.Name{0n}}}},
    G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{24n}}}, G.Cast32{G.Name{1n}}}, G.Binary{S.Ne{}, G.Binary{S.BitAnd{32n}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{25n}}}, G.Power{21n}}, G.Integer{0n}}}, G.Block{G.Return{G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{26n}}}, G.Name{0n}}}},
    G.Let{2n, G.Integer{0n},
    G.Let{172n, G.Share{G.Let{41n, G.Share{G.Call{1n, G.Let{3n, G.Name{0n}, G.Let{4n, G.Name{1n}, image}}}}, G.Let{0n, G.Second{G.Name{41n}}, G.If{G.First{G.Name{41n}}, G.Pair{G.Integer{24n}, G.Name{0n}}, G.Let{58n, G.Share{G.Call{9n, G.Let{42n, G.Name{0n}, G.Let{43n, G.Name{1n}, run}}}}, G.Let{0n, G.Second{G.Name{58n}}, G.If{G.First{G.Name{58n}}, G.Pair{G.Integer{32n}, G.Name{0n}}, G.Block{G.Let{59n, G.Let{59n, G.Name{1n}, G.Second{G.Pair{G.Index{G.Member{0n, 5n}, G.Name{59n}}, G.Name{59n}}}},
    G.Let{171n, G.Share{G.If{G.Call{5n, G.Let{23n, G.Name{0n}, G.Let{24n, G.Name{1n}, root}}}, G.Block{G.Let{60n, G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{66n, G.Share{a},
    G.Let{0n, G.Second{G.Name{66n}},
    G.Let{2n, G.First{G.Name{66n}},
    G.Pair{G.Name{2n}, G.Name{0n}}}}}}}, G.Let{145n, G.Share{G.Call{12n, G.Let{67n, G.Name{0n}, G.Let{68n, G.Name{1n}, tail}}}}, G.Let{0n, G.Second{G.Name{145n}}, G.If{G.First{G.Name{145n}}, G.Let{146n, G.Share{G.Pair{G.Integer{8n}, G.Name{0n}}}, G.Let{0n, G.Second{G.Name{146n}}, G.Let{147n, G.Share{G.Call{0n, G.Let{0n, G.Name{0n}, G.Let{1n, G.Widen32{G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{16n}}}, G.Integer{10n}}}}, last}}}}, G.Let{0n, G.Second{G.Name{147n}}, G.Pair{G.Compute{S.Plus{}, False{}, G.First{G.Name{146n}}, G.First{G.Name{147n}}}, G.Name{0n}}}}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{0n}}}, G.Constant{4n, 8n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Block{G.Let{2n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{7n}}},
    G.Let{148n, G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{155n, G.Share{b},
    G.Let{0n, G.Second{G.Name{155n}},
    G.Let{2n, G.First{G.Name{155n}},
    G.Pair{G.Name{2n}, G.Name{0n}}}}}}}}, G.If{G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{0n}}}, G.Constant{18n, 13n}}, G.Block{G.Let{156n, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{4n}}},
    G.Let{161n, G.Share{c},
    G.Let{0n, G.Second{G.Name{161n}},
    G.Let{2n, G.First{G.Name{161n}},
    G.Pair{G.Name{2n}, G.Name{0n}}}}}}}, G.If{G.Binary{S.And{}, G.Binary{S.Eq{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{0n}}}, G.Constant{5n, 9n}}, G.Binary{S.SignedGe{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{3n}}}, G.Integer{0n}}}, G.Block{G.Let{162n, G.Integer{0n},
    G.Let{163n, G.Column{G.Member{0n, 4n}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{3n}}}, G.Integer{4n}}},
    G.Let{167n, G.Share{d},
    G.Let{0n, G.Second{G.Name{167n}},
    G.Let{162n, G.First{G.Name{167n}},
    G.Let{2n, G.Compute{S.Plus{}, False{}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{11n}}}, G.Name{162n}},
    G.Let{170n, G.Share{G.Let{169n, G.Share{G.Let{168n, G.Share{G.Call{15n, G.Let{102n, G.Name{0n}, G.Let{103n, G.Name{1n}, width}}}}, G.Let{0n, G.Second{G.Name{168n}}, G.Pair{G.Binary{S.SignedGt{}, G.First{G.Name{168n}}, G.Integer{0n}}, G.Name{0n}}}}}, G.Let{0n, G.Second{G.Name{169n}}, G.If{G.First{G.Name{169n}}, G.Pair{G.Compute{S.Plus{}, False{}, G.Name{2n}, G.Integer{8n}}, G.Name{0n}}, G.Pair{G.Name{2n}, G.Name{0n}}}}}},
    G.Let{0n, G.Second{G.Name{170n}},
    G.Let{2n, G.First{G.Name{170n}},
    G.Pair{G.Name{2n}, G.Name{0n}}}}}}}}}}}}, G.Pair{G.Column{G.Member{0n, 5n}, G.Pair{G.Name{59n}, G.Integer{7n}}}, G.Name{0n}}}}}}}}}},
    G.Let{0n, G.Second{G.Name{171n}},
    G.Let{2n, G.First{G.Name{171n}},
    G.Pair{G.Name{2n}, G.Name{0n}}}}}}}}}}}}}},
    G.Let{0n, G.Second{G.Name{172n}},
    G.Let{2n, G.First{G.Name{172n}},
    G.Let{0n, G.Call{7n, G.Let{31n, G.Name{0n}, G.Let{32n, G.Name{1n}, prepare}}},
    G.Let{0n, G.Update{0n, 5n, G.Revise{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Pair{G.Integer{26n}, G.Name{2n}}}}},
    G.Let{0n, G.Update{0n, 5n, G.Revise{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Pair{G.Integer{25n}, G.Binary{S.BitOr{32n}, G.Column{G.Member{0n, 5n}, G.Pair{G.Name{1n}, G.Integer{25n}}}, G.Power{21n}}}}}},
    G.Return{G.Pair{G.Name{2n}, G.Name{0n}}}}}}}}}}}}

# The model and the source of the function share one proof. The source runs
# with or without the checks of its nested calls. Its trees are resolved
# with the number of types and of nodes that the call started with.
type Mode is Data:
  Model{}
  Source{check: U.Mode, types: Nat, nodes: Nat}

def way(m: Mode) -> U.Mode:
  match m:
    case Model{}: U.Plain{S.Exact{}}
    case Source{c,_,_}: c

def policy(m: Mode) -> S.Policy:
  U.policy(way(m))

# The body of a nested call as the source runs it. A walk in a callee is
# unrolled together with the loops of the caller.
def callee(check: U.Mode,types: Nat,+nodes: Nat,+k: Nat,+e: G.Expr) -> G.Expr:
  G.plug(G.resolve(Bool.pick(G.Expr,U.strict(check),K.guard(Q.rules(),k,K.enforce(e,Q.rules())),e),1n+types,1n+nodes),1n+nodes,G.Abort{})

def frame(check: U.Mode) -> G.Expr:
  +body = C.region0(C.fold0a(),C.fold0b(),C.fold0c(),C.fold0d())
  Bool.pick(G.Expr,U.strict(check),K.enforce(body,Q.rules()),body)

def size(g: R.Group) -> Nat:
  match g:
    case R.Payloads{}: 162n
    case _: 2n

def cursor(g: R.Group) -> Nat:
  match g:
    case R.Owner{}: 60n
    case R.Record{}: 148n
    case R.Items{}: 156n
    case R.Payloads{}: 163n

def state(g: R.Group) -> Nat:
  match g:
    case R.Owner{}: 65n
    case R.Record{}: 154n
    case R.Items{}: 160n
    case R.Payloads{}: 166n

def gate(g: R.Group) -> G.Expr:
  match g:
    case R.Owner{}: C.gate0a()
    case R.Record{}: C.gate0b()
    case R.Items{}: C.gate0c()
    case R.Payloads{}: C.gate0d()

def step(g: R.Group,links: Nat,child: G.Expr) -> G.Expr:
  match g:
    case R.Owner{}: G.plug(C.step0a(),links,child)
    case R.Record{}: G.plug(C.step0b(),links,child)
    case R.Items{}: G.plug(C.step0c(),links,child)
    case R.Payloads{}: G.plug(C.step0d(),links,child)

def loop(+g: R.Group,n: Nat,links: Nat,child: G.Expr) -> G.Expr:
  G.fold(n,0n,cursor(g),size(g),state(g),gate(g),step(g,links,child))

def visit(+g: R.Group,child: G.Expr,rest: G.Expr) -> G.Expr:
  +t = state(g)
  G.If{gate(g),G.Let{t,step(g,0n,child),G.Let{cursor(g),G.Second{G.Name{t}},
    G.Let{size(g),G.First{G.First{G.Name{t}}},G.Let{0n,G.Second{G.First{G.Name{t}}},rest}}}},
    G.Pair{G.Name{size(g)},G.Name{0n}}}

def body(+check: U.Mode,+types: Nat,+nodes: Nat,last: G.Expr,a: G.Expr,b: G.Expr,c: G.Expr,d: G.Expr) -> G.Expr:
  region(callee(check,types,nodes,1n,C.body1()),callee(check,types,nodes,9n,C.body9()),callee(check,types,nodes,5n,C.body5()),
    callee(check,types,nodes,12n,C.body12()),callee(check,types,nodes,15n,C.body15()),callee(check,types,nodes,7n,C.body7()),
    last,a,b,c,d)

# The program of one node of the schedule. A query uses its first child
# once more for the last field of a relative tail.
def expand(+check: U.Mode,+types: Nat,+nodes: Nat,s: S.Schedule,+g: R.Group) -> G.Expr:
  match s:
    case S.Query{S.Visit{+sub,+rest}}:
      G.Block{body(check,types,nodes,expand(check,types,nodes,sub,R.Owner{}),
        expand(check,types,nodes,S.Visit{sub,rest},R.Owner{}),expand(check,types,nodes,S.Visit{sub,rest},R.Record{}),
        expand(check,types,nodes,S.Visit{sub,rest},R.Items{}),expand(check,types,nodes,S.Visit{sub,rest},R.Payloads{}))}
    case S.Visit{sub,rest}: visit(g,expand(check,types,nodes,sub,R.Owner{}),expand(check,types,nodes,rest,g))
    case _: G.Abort{}

def unroll(+g: R.Group,+n: Nat,+links: Nat,+child: G.Expr) ->
  {visit(g,child,loop(g,n,links,child)) == loop(g,1n+n,links,child) : G.Expr}:
  match g:
    case R.Owner{}: {==}
    case R.Record{}: {==}
    case R.Items{}: {==}
    case R.Payloads{}: {==}

def loops(+check: U.Mode,+types: Nat,+nodes: Nat,+g: R.Group,+n: Nat,+links: Nat,+sub: S.Schedule,+child: G.Expr,
          +same: {expand(check,types,nodes,sub,R.Owner{}) == child : G.Expr}) ->
  {expand(check,types,nodes,S.passes(n,sub),g) == loop(g,n,links,child) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +head = expand(check,types,nodes,sub,R.Owner{})
      +rest = expand(check,types,nodes,S.passes(n,sub),g)
      +goal = loop(g,1n+n,links,child)
      %Equal.sym(G.Expr,head,child,same) : {visit(g,_,rest) == goal : G.Expr}
      %Equal.sym(G.Expr,rest,loop(g,n,links,child),loops(check,types,nodes,g,n,links,sub,child,same)) :
        {visit(g,child,_) == goal : G.Expr}
      unroll(g,n,links,child)

def plug(+check: U.Mode,+types: Nat,+nodes: Nat,+child: G.Expr) ->
  {G.plug(G.resolve(frame(check),1n+types,1n+nodes),1n+nodes,child) ==
   body(check,types,nodes,child,loop(R.Owner{},1n+nodes,1n+nodes,child),loop(R.Record{},1n+nodes,1n+nodes,child),
     loop(R.Items{},1n+nodes,1n+nodes,child),loop(R.Payloads{},1n+nodes,1n+nodes,child)) : G.Expr}:
  match check:
    case U.Checked{}: {==}
    case U.Plain{_}: {==}

def tree(+check: U.Mode,+types: Nat,+nodes: Nat,n: Nat) -> G.Expr:
  G.descend(n,1n+nodes,G.resolve(frame(check),1n+types,1n+nodes))

def rejoin(+check: U.Mode,+types: Nat,+nodes: Nat,n: Nat) ->
  {expand(check,types,nodes,S.schedule(n,1n+nodes),R.Owner{}) == tree(check,types,nodes,n) : G.Expr}:
  match n:
    case 0n: {==}
    case 1n++n:
      +links : Nat = 1n+nodes
      +sub = S.schedule(n,links)
      +child = tree(check,types,nodes,n)
      +same = rejoin(check,types,nodes,n)
      +e = expand(check,types,nodes,sub,R.Owner{})
      +a = expand(check,types,nodes,S.passes(links,sub),R.Owner{})
      +b = expand(check,types,nodes,S.passes(links,sub),R.Record{})
      +c = expand(check,types,nodes,S.passes(links,sub),R.Items{})
      +d = expand(check,types,nodes,S.passes(links,sub),R.Payloads{})
      +u = loop(R.Owner{},links,links,child)
      +v = loop(R.Record{},links,links,child)
      +w = loop(R.Items{},links,links,child)
      +x = loop(R.Payloads{},links,links,child)
      +goal : G.Expr = G.Block{body(check,types,nodes,e,a,b,c,d)}
      %Equal.sym(G.Expr,G.plug(G.resolve(frame(check),1n+types,links),links,child),body(check,types,nodes,child,u,v,w,x),
        plug(check,types,nodes,child)) : {goal == G.Block{_} : G.Expr}
      %same : {goal == G.Block{body(check,types,nodes,_,u,v,w,x)} : G.Expr}
      %loops(check,types,nodes,R.Owner{},links,links,sub,child,same) : {goal == G.Block{body(check,types,nodes,e,_,v,w,x)} : G.Expr}
      %loops(check,types,nodes,R.Record{},links,links,sub,child,same) : {goal == G.Block{body(check,types,nodes,e,a,_,w,x)} : G.Expr}
      %loops(check,types,nodes,R.Items{},links,links,sub,child,same) : {goal == G.Block{body(check,types,nodes,e,a,b,_,x)} : G.Expr}
      %loops(check,types,nodes,R.Payloads{},links,links,sub,child,same) : {goal == G.Block{body(check,types,nodes,e,a,b,c,_)} : G.Expr}
      {==}
