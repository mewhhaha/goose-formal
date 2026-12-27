import Base
import ./BINDINGS.bend as N
import ./FieldAgreement.bend as F
import ./QueryAgreement.bend as Q
import ./Goose.bend as G
import ./Semantics.bend as S
import ./Model.bend as M
import ./Capture.bend as C
import ./FlatScanEntry.bend as E
import ./TailRule.bend as K

# The call in this caller uses all type rows for the query depth and
# all link rows for each field traversal, including the final exit.
def budget(+r: S.Value) -> S.Schedule:
  S.schedule(S.visits(S.member(r,5n)),S.visits(S.member(r,4n)))

def call(+r: S.Value,+i: S.Value) ->
  {M.callee1(r,i) == N.query(budget(r),r,i,S.Fault{}) : S.Value}:
  {==}

def sized(+xs: K.Rows(),+ys: K.Rows()) ->
  {budget(E.record(xs,ys)) == S.schedule(1n+S.rows(ys),1n+S.rows(xs)) : S.Schedule}:
  {==}

def use(+r: S.Value,+i: S.Value,+env: G.Env,+plan: S.Schedule,+child: G.Expr,
        size: {budget(r) == plan : S.Schedule},projection: F.Call(plan,child)) ->
  {M.callee1(r,i) == F.answer(child,r,i,env) : S.Value}:
  +goal = F.answer(child,r,i,env)
  %Equal.sym(S.Value,M.callee1(r,i),N.query(budget(r),r,i,S.Fault{}),call(r,i)) : {_ == goal : S.Value}
  %Equal.sym(S.Schedule,budget(r),plan,size) : {N.query(_,r,i,S.Fault{}) == goal : S.Value}
  F.use(plan,child,projection,r,i,env)

def generated(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+env: G.Env) ->
  {M.callee1(E.record(xs,ys),S.word64(id)) ==
   F.answer(Q.tree(1n+S.rows(ys),1n+S.rows(xs)),E.record(xs,ys),S.word64(id),env) : S.Value}:
  +depth : Nat = 1n+S.rows(ys)
  +links : Nat = 1n+S.rows(xs)
  use(E.record(xs,ys),S.word64(id),env,S.schedule(depth,links),Q.tree(depth,links),sized(xs,ys),Q.theorem(depth,links))

def part(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{_,_,G.Let{5n,_,G.If{_,_,G.Let{6n,_,G.Let{29n,_,G.Let{28n,G.Share{x},_}}}}}}}: x
    case _: G.Abort{}

def site(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) -> G.Expr:
  part(G.prepare(C.tree(),C.inputs(xs,ys,id)))

def conditional(child: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Eq{},G.Column{G.Member{0n,5n},G.Pair{G.Name{1n},G.Integer{0n}}},G.Constant{0n,8n}},
    G.Let{27n,G.Share{G.Call{2n,G.Let{7n,G.Name{0n},G.Let{8n,G.Name{1n},G.Block{child}}}}},
      G.Let{0n,G.Second{G.Name{27n}},G.Pair{G.Binary{S.Eq{},G.First{G.Name{27n}},G.Integer{1n}},G.Name{0n}}}},
    G.Pair{G.Boolean{False{}},G.Name{0n}}}

def prepared(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {site(xs,ys,id) == conditional(Q.tree(1n+S.rows(ys),1n+S.rows(xs))) : G.Expr}:
  {==}

def base(+xs: K.Rows(),+ys: K.Rows(),id: Nat) -> G.Env:
  G.Bind{29n,E.record(xs,ys),G.Bind{6n,S.bit(False{}),G.Bind{5n,S.word(0n),C.inputs(xs,ys,id)}}}

def choose(+r: S.Value,+i: S.Value,v: S.Value) -> S.Value:
  S.choose(S.binary(S.Eq{},S.Exact{},E.field(r,5n,i,0n),S.word(8n)),
    S.chain(v,+pair => S.bind(S.second(pair),+s =>
      S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},S.first(pair),S.word(1n)),s))),
    S.apply(~S.pair,S.bit(False{}),r))

def evaluate(+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+child: G.Expr,
             ok: {M.callee1(E.record(xs,ys),S.word64(id)) ==
                   F.answer(child,E.record(xs,ys),S.word64(id),base(xs,ys,id)) : S.Value}) ->
  {E.size(E.record(xs,ys),S.word64(id)) == G.execute(conditional(child),base(xs,ys,id),S.Exact{}) : S.Value}:
  +r = E.record(xs,ys)
  +i = S.word64(id)
  +env = base(xs,ys,id)
  %Equal.sym(S.Value,M.callee1(r,i),F.answer(child,r,i,env),ok) :
    {choose(r,i,_) == G.execute(conditional(child),env,S.Exact{}) : S.Value}
  {==}

def agreement(+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  {E.size(E.record(xs,ys),S.word64(id)) == G.execute(site(xs,ys,id),base(xs,ys,id),S.Exact{}) : S.Value}:
  +body = Q.tree(1n+S.rows(ys),1n+S.rows(xs))
  %Equal.sym(G.Expr,site(xs,ys,id),conditional(body),prepared(xs,ys,id)) :
    {E.size(E.record(xs,ys),S.word64(id)) == G.execute(_,base(xs,ys,id),S.Exact{}) : S.Value}
  evaluate(xs,ys,id,body,generated(xs,ys,id,base(xs,ys,id)))
