import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./Semantics.bend as S

# The field scan and the direct child arm share the type budget.
# Keep the ambient environment arbitrary through both inductions.
def Query() -> Type:
  @+r: S.Value -> @+key: S.Value -> @+env: G.Env -> S.Value

def Path() -> Type:
  @+env: G.Env -> S.Value

def lower(+d: Nat, +links: Nat) -> Query():
  +r => +key => +env => N.search(S.schedule(d,1n+links),r,key)

def upper(+p: S.Policy,+code: G.Expr) -> Query():
  +r => +key => +env =>
    S.seq(r,S.seq(key,G.execute(code,G.Bind{N.image_id(),key,G.Bind{N.image_owner(),r,env}},p)))

def Call(+p: S.Policy,+d: Nat,+links: Nat, +code: G.Expr) -> Data:
  {lower(d,links) == upper(p,code) : Query()}

def read() -> G.Expr:
  G.Index{G.Member{N.image_owner(),4n},G.Name{N.image_cursor()}}

def loop(n: Nat, child: G.Expr) -> G.Expr:
  call : G.Expr = G.Call{N.image_index(),G.Let{N.image_owner(),G.Name{N.image_owner()},G.Let{N.image_id(),G.Widen32{G.Member{N.image_row(),10n}},child}}}
  pad : G.Expr = G.Binary{S.BitAnd{64n},G.Member{N.image_row(),1n},G.NamedPower{N.pad_index(),19n}}
  hit : G.Expr = G.Binary{S.And{},G.Binary{S.Eq{},pad,G.Integer{0n}},call}
  G.walk(n,N.image_cursor(),G.Binary{S.SignedGe{},G.Name{N.image_cursor()},G.Integer{0n}},
    G.Let{N.image_row(),read(),hit},G.Let{N.image_row(),read(),G.Block{G.Return{G.Boolean{True{}}}}},
    G.Let{N.image_row(),read(),G.Widen32{G.Member{N.image_row(),6n}}},G.Return{G.Boolean{False{}}})

def scan(+n: Nat, +d: Nat, +links: Nat) -> Path():
  +env => N.search(S.passes(n,S.schedule(d,1n+links)),G.lookup(env,N.image_owner()),G.lookup(env,N.image_cursor()))

def walk(+p: S.Policy,+n: Nat, +code: G.Expr) -> Path():
  +env => G.execute(loop(n,code),env,p)

def turn(child: Query(), next: Path()) -> Path():
  +e =>
    +r = G.lookup(e,N.image_owner())
    +i = G.lookup(e,N.image_cursor())
    +v = S.apply(~S.index,S.member(r,4n),i)
    pad = S.binary(S.BitAnd{64n},S.Exact{},S.member(v,1n),S.power(19n))
    active = S.binary(S.Eq{},S.Exact{},pad,S.word(0n))
    hit = S.binary(S.And{},S.Exact{},active,child(r,S.widen32(S.member(v,10n)),G.Bind{N.image_row(),v,e}))
    +advance = S.seq(v,S.widen32(S.member(v,6n)))
    S.choose(S.binary(S.SignedGe{},S.Exact{},i,S.word(0n)),
      S.choose(S.seq(v,hit),S.seq(v,S.bit(True{})),S.seq(advance,next(G.Bind{N.image_cursor(),advance,e}))),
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

# Retain the checked owner and both budgets when the body is reused.
def ranked() ->
  {N.image() == G.Block{G.Ranked{N.image_owner(),5n,4n,body(N.image())}} : G.Expr}:
  {==}

def emitted(d: Nat,+links: Nat) -> G.Expr:
  G.descend(d,links,body(N.image()))

def extend(child: Query(), path: Path()) -> Query():
  +r => +key => +env =>
    +row = S.apply(~S.index,S.member(r,5n),key)
    +e : G.Env = G.Bind{N.image_type(),row,G.Bind{N.image_id(),key,G.Bind{N.image_owner(),r,env}}}
    N.begin(r,key,+x => +y => child(x,y,e),
      +i => path(G.Bind{N.image_cursor(),i,G.Bind{N.image_cursor(),S.boundary(True{},0n),e}}))

def begin(+d: Nat, +links: Nat) ->
  {lower(1n+d,links) == extend(lower(d,links),scan(links,d,links)) : Query()}:
  {==}

def region(p: S.Policy,+links: Nat,+child: G.Expr) ->
  {upper(p,G.Block{G.plug(body(N.image()),links,child)}) == extend(upper(p,child),walk(p,links,child)) : Query()}:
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
