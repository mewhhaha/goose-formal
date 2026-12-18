import Base
import ./Goose.bend as G
import ./Model.bend as M
import ./Semantics.bend as S
import ./Capture.bend as C

# The field scan and the direct child arm share the type budget.
# Keep the ambient environment arbitrary through both inductions.
def Query() -> Type:
  @+r: S.Value -> @+key: S.Value -> @+env: G.Env -> S.Value

def Path() -> Type:
  @+env: G.Env -> S.Value

def lower(+d: Nat, +links: Nat) -> Query():
  +r => +key => +env => M.search0(S.schedule(d,1n+links),r,key)

def upper(+p: S.Policy,+code: G.Expr) -> Query():
  +r => +key => +env =>
    S.seq(r,S.seq(key,G.execute(code,G.Bind{1n,key,G.Bind{0n,r,env}},p)))

def Call(+p: S.Policy,+d: Nat,+links: Nat, +code: G.Expr) -> Data:
  {lower(d,links) == upper(p,code) : Query()}

def read() -> G.Expr:
  G.Index{G.Member{0n,4n},G.Name{3n}}

def loop(n: Nat, child: G.Expr) -> G.Expr:
  call : G.Expr = G.Call{0n,G.Let{0n,G.Name{0n},G.Let{1n,G.Widen32{G.Member{4n,10n}},child}}}
  pad : G.Expr = G.Binary{S.BitAnd{64n},G.Member{4n,1n},G.NamedPower{8n,19n}}
  hit : G.Expr = G.Binary{S.And{},G.Binary{S.Eq{},pad,G.Integer{0n}},call}
  G.walk(n,3n,G.Binary{S.SignedGe{},G.Name{3n},G.Integer{0n}},
    G.Let{4n,read(),hit},G.Let{4n,read(),G.Block{G.Return{G.Boolean{True{}}}}},
    G.Let{4n,read(),G.Widen32{G.Member{4n,6n}}},G.Return{G.Boolean{False{}}})

def scan(+n: Nat, +d: Nat, +links: Nat) -> Path():
  +env => M.search0(S.passes(n,S.schedule(d,1n+links)),G.lookup(env,0n),G.lookup(env,3n))

def walk(+p: S.Policy,+n: Nat, +code: G.Expr) -> Path():
  +env => G.execute(loop(n,code),env,p)

def turn(child: Query(), next: Path()) -> Path():
  +e =>
    +r = G.lookup(e,0n)
    +i = G.lookup(e,3n)
    +v = S.apply(~S.index,S.member(r,4n),i)
    pad = S.binary(S.BitAnd{64n},S.Exact{},S.member(v,1n),S.power(19n))
    active = S.binary(S.Eq{},S.Exact{},pad,S.word(0n))
    hit = S.binary(S.And{},S.Exact{},active,child(r,S.widen32(S.member(v,10n)),G.Bind{4n,v,e}))
    +advance = S.seq(v,S.widen32(S.member(v,6n)))
    S.choose(S.binary(S.SignedGe{},S.Exact{},i,S.word(0n)),
      S.choose(S.seq(v,hit),S.seq(v,S.bit(True{})),S.seq(advance,next(G.Bind{3n,advance,e}))),
      S.bit(False{}))

def one(+n: Nat, +d: Nat, +links: Nat) ->
  {scan(1n+n,d,links) == turn(lower(d,links),scan(n,d,links)) : Path()}:
  {==}

def link(p: S.Policy,+n: Nat, +code: G.Expr) ->
  {walk(p,1n+n,code) == turn(upper(p,code),walk(p,n,code)) : Path()}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def fields(+p: S.Policy,n: Nat, +d: Nat, +links: Nat, +code: G.Expr, +ih: Call(p,d,links,code)) ->
  {scan(n,d,links) == walk(p,n,code) : Path()}:
  match n:
    case 0n: {==}
    case 1n+n:
      +n = n
      %Equal.sym(Path(),walk(p,1n+n,code),turn(upper(p,code),walk(p,n,code)),link(p,n,code)) :
        {scan(1n+n,d,links) == _ : Path()}
      %ih : {scan(1n+n,d,links) == turn(_,walk(p,n,code)) : Path()}
      %fields(p,n,d,links,code,ih) : {scan(1n+n,d,links) == turn(lower(d,links),_) : Path()}
      one(n,d,links)

def body(tree: G.Expr) -> G.Expr:
  match tree:
    case G.Block{G.Ranked{_,_,_,x}}: x
    case _: G.Abort{}

def emitted(d: Nat,+links: Nat) -> G.Expr:
  G.descend(d,links,body(C.tree()))

def extend(child: Query(), path: Path()) -> Query():
  +r => +key => +env =>
    +row = S.apply(~S.index,S.member(r,5n),key)
    +e : G.Env = G.Bind{2n,row,G.Bind{1n,key,G.Bind{0n,r,env}}}
    M.begin0(r,key,+x => +y => child(x,y,e),
      +i => path(G.Bind{3n,i,G.Bind{3n,S.boundary(True{},0n),e}}))

def begin(+d: Nat, +links: Nat) ->
  {lower(1n+d,links) == extend(lower(d,links),scan(links,d,links)) : Query()}:
  {==}

def region(p: S.Policy,+links: Nat,+child: G.Expr) ->
  {upper(p,G.Block{G.plug(body(C.tree()),links,child)}) == extend(upper(p,child),walk(p,links,child)) : Query()}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{_}: {==}

def theorem(+p: S.Policy,depth: Nat,+links: Nat) -> Call(p,depth,links,emitted(depth,links)):
  match depth:
    case 0n: {==}
    case 1n+d:
      +d = d
      +child = emitted(d,links)
      +ih = theorem(p,d,links)
      %Equal.sym(Query(),upper(p,emitted(1n+d,links)),extend(upper(p,child),walk(p,links,child)),region(p,links,child)) :
        {lower(1n+d,links) == _ : Query()}
      %ih : {lower(1n+d,links) == extend(_,walk(p,links,child)) : Query()}
      %fields(p,links,d,links,child,ih) : {lower(1n+d,links) == extend(lower(d,links),_) : Query()}
      begin(d,links)

def owner(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.put(4n,S.table(xs),S.put(5n,S.table(ys),S.blank()))

def agree(+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.search0(S.schedule(1n+S.rows(ys),1n+(1n+S.rows(xs))),owner(xs,ys),S.word(i)) ==
   G.eval(C.tree(),C.inputs(xs,ys,i),p) : S.Value}:
  +r = owner(xs,ys)
  +d = S.visits(S.member(r,5n))
  +n = S.visits(S.member(r,4n))
  %theorem(p,d,n) :
    {lower(d,n,r,S.word(i),G.EmptyEnv{}) == _(r,S.word(i),G.EmptyEnv{}) : S.Value}
  {==}

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {M.run(xs,ys,i) == S.predicate(G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})) : Maybe<&2,Bool>}:
  %agree(S.Exact{},xs,ys,i) : {M.run(xs,ys,i) == S.predicate(_) : Maybe<&2,Bool>}
  {==}
