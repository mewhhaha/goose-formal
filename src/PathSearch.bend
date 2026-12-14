import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Query.bend as Q
import ./TypeQuery.bend as K
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Lookup.bend as D

# Reify the comparisons of a decision tree. A proposed proof must
# convert both to the exact Wasm execution and to the captured Goose
# operation. Defaults below only make the search functions total.
def word(value: S.Value) -> Nat:
  match value:
    case S.Good{S.Word{n}}:
      n
    case _:
      0n

def number(e: G.Expr, env: G.Env) -> Nat:
  word(G.eval(e,env,S.Exact{}))

def column(e: G.Expr, row: List<&2,Nat>) -> Nat:
  match e:
    case G.Column{t,G.Pair{i,G.Integer{k}}}:
      S.cell(row,k)
    case _:
      0n

def zeros(width: Nat, +mask: Nat) -> Nat:
  match width:
    case 0n:
      0n
    case 1n+w:
      Bool.pick(Nat,B.odd(mask),0n,1n+zeros(w,B.half(mask)))

def bit(+mask: G.Expr, env: G.Env, +width: Nat, value: Nat) -> Q.Test:
  match mask:
    case G.NamedPower{s,n}:
      Q.HighBit{value,n}
    case G.Power{n}:
      Q.HighBit{value,n}
    case _:
      +k = zeros(width,number(mask,env))
      Q.BitAt{value,k,Nat.sub(width,1n+k)}

def leaf(+e: G.Expr, +env: G.Env, row: List<&2,Nat>) -> Q.Test:
  match e:
    case G.Binary{S.SignedLt{},G.Column{t,G.Pair{i,G.Integer{k}}},G.Integer{0n}}:
      Q.Negative{S.cell(row,k)}
    case G.Binary{S.SignedGe{},G.Column{t,G.Pair{i,G.Integer{k}}},G.Integer{0n}}:
      Q.Nonnegative{S.cell(row,k)}
    case G.Binary{S.Eq{},G.Column{t,G.Pair{i,G.Integer{k}}},x}:
      Q.EqualTo{S.cell(row,k),number(x,env)}
    case G.Binary{S.Ne{},G.Column{t,G.Pair{i,G.Integer{k}}},x}:
      Q.Differs{S.cell(row,k),number(x,env)}
    case G.Binary{S.Eq{},G.Binary{S.BitAnd{w},G.Column{t,G.Pair{i,G.Integer{k}}},mask},G.Integer{0n}}:
      Q.Clear{S.cell(row,k),w,number(mask,env)}
    case G.Binary{S.Ne{},G.Binary{S.BitAnd{w},G.Column{t,G.Pair{i,G.Integer{k}}},mask},G.Integer{0n}}:
      bit(mask,env,w,S.cell(row,k))
    case _:
      Q.Given{Q.flag(G.eval(e,env,S.Exact{}))}

def tests(+e: G.Expr, +env: G.Env, +row: List<&2,Nat>) -> Q.Test:
  match e:
    case G.Block{x}:
      tests(x,env,row)
    case G.Return{x}:
      tests(x,env,row)
    case G.Call{n,x}:
      tests(x,env,row)
    case G.Let{i,x,body}:
      tests(body,G.Bind{i,G.eval(x,env,S.Exact{}),env},row)
    case G.Binary{S.Or{},x,y}:
      Q.Either{tests(x,env,row),tests(y,env,row)}
    case G.Binary{S.And{},x,y}:
      Q.Both{tests(x,env,row),tests(y,env,row)}
    case _:
      leaf(e,env,row)

# Recognize tests of a helper's return value and subsequent reads of
# the same row. The explicit binding preserves strict evaluation.
def rule(+e: G.Expr, +env: G.Env, +row: List<&2,Nat>) -> K.Rule:
  match e:
    case G.Block{x}:
      rule(x,env,row)
    case G.Return{x}:
      rule(x,env,row)
    case G.Let{i,G.Column{t,a},body}:
      K.Bound{rule(body,env,row)}
    case G.Let{i,G.Call{n,x},body}:
      K.Bound{rule(body,env,row)}
    case G.Binary{S.Eq{},G.Name{i},x}:
      K.KindIs{number(x,env)}
    case G.Binary{S.Eq{},G.Call{n,body},x}:
      K.KindIs{number(x,env)}
    case G.Binary{S.Or{},x,y}:
      K.EitherOf{rule(x,env,row),rule(y,env,row)}
    case G.Binary{S.And{},x,y}:
      K.BothOf{rule(x,env,row),rule(y,env,row)}
    case _:
      K.Read{tests(e,env,row)}

def unwrap(+e: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}:
      unwrap(x)
    case G.Return{x}:
      unwrap(x)
    case _:
      e

def condition(+e: G.Expr) -> G.Expr:
  match e:
    case G.If{c,y,n}:
      c
    case G.Not{x}:
      x
    case _:
      e

def yes(e: G.Expr) -> G.Expr:
  match e:
    case G.If{c,y,n}:
      unwrap(y)
    case _:
      G.Abort{}

def no(e: G.Expr) -> G.Expr:
  match e:
    case G.If{c,y,n}:
      unwrap(n)
    case _:
      G.Abort{}

def threshold(e: G.Expr, env: G.Env) -> Nat:
  match e:
    case G.Binary{S.SignedLt{},index,n}:
      number(n,env)
    case _:
      0n

# A conditional lowered to eqz and br_if inverts the last test. All
# previous short-circuit tests branch to a shared result or fall through.
def branch(+t: Q.Test, +yes: S.Value, +no: S.Value, +p: S.Policy) ->
  {Q.control(t,LT{},0n,Q.Inverted{no,yes}) == S.choose(Q.source(t,True{},p),yes,no) : S.Value}:
  Equal.trans(S.Value,Q.control(t,LT{},0n,Q.Inverted{no,yes}),
    Q.resume(Q.source(t,True{},p),Q.Inverted{no,yes}),S.choose(Q.source(t,True{},p),yes,no),
    Q.resumed(t,LT{},0n,Q.Inverted{no,yes},p),Q.uninvert(Q.source(t,True{},p),yes,no))

def paths(+t: Q.Test, +y: Q.Test, +n: Q.Test, +p: S.Policy) ->
  {Q.control(t,LT{},0n,Q.Inverted{Q.control(n,LT{},0n,Q.Finish{}),Q.control(y,LT{},0n,Q.Finish{})}) ==
   S.choose(Q.source(t,True{},p),Q.source(y,True{},p),Q.source(n,True{},p)) : S.Value}:
  %Q.compiled(y,LT{},0n,p) :
    {Q.control(t,LT{},0n,Q.Inverted{Q.control(n,LT{},0n,Q.Finish{}),Q.control(y,LT{},0n,Q.Finish{})}) ==
     S.choose(Q.source(t,True{},p),_,Q.source(n,True{},p)) : S.Value}
  %Q.compiled(n,LT{},0n,p) :
    {Q.control(t,LT{},0n,Q.Inverted{Q.control(n,LT{},0n,Q.Finish{}),Q.control(y,LT{},0n,Q.Finish{})}) ==
     S.choose(Q.source(t,True{},p),Q.control(y,LT{},0n,Q.Finish{}),_) : S.Value}
  branch(t,Q.control(y,LT{},0n,Q.Finish{}),Q.control(n,LT{},0n,Q.Finish{}),p)

def cutoff(+cut: Cmp, +actual: S.Value, +source: S.Value, ok: {actual == source : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(cut)),actual,S.bit(False{})) ==
    S.choose(S.bit(Cmp.is_lt(cut)),S.bit(False{}),source) : S.Value}:
  match cut:
    case LT{}:
      {==}
    case EQ{}:
      ok
    case GT{}:
      ok

# br_if can use the complementary comparison directly instead of
# negating the source predicate. Only the branch condition changes.
def direct(+negative: Bool, +limit: Cmp, +missing: S.Value, +found: S.Value, +source: S.Value,
  ok: {K.branches(negative,Cmp.is_ge(limit),missing,found) == source : S.Value}) ->
  {S.choose(S.bit(negative),missing,S.choose(S.bit(Cmp.is_lt(limit)),found,missing)) == source : S.Value}:
  %Z.reverse(limit) :
    {S.choose(S.bit(negative),missing,S.choose(S.bit(_),found,missing)) == source : S.Value}
  ok

def fallback(+negative: Bool, +past: Bool, +missing: S.Value, +found: S.Value, +body: S.Value,
  ok: {found == body : S.Value}) ->
  {K.branches(negative,past,missing,found) ==
    S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),missing,body) : S.Value}:
  match negative past:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      ok

def local(+negative: Bool, +past: Bool, +missing: S.Value, +order: Cmp, +checks: Nat, +value: Nat,
  +rule: K.Rule, +p: S.Policy,
  strict: {S.Fault{} == K.eval(rule,S.Fault{},Cmp.is_lt(order),p) : S.Value}) ->
  {K.branches(negative,past,missing,Q.load(checks,order,Q.control(K.fill(rule,value),order,0n,Q.Finish{}))) ==
   S.choose(S.choose(S.bit(negative),S.bit(True{}),S.bit(past)),missing,
     K.eval(rule,S.within(Cmp.is_lt(order),S.word(value)),Cmp.is_lt(order),p)) : S.Value}:
  fallback(negative,past,missing,Q.load(checks,order,Q.control(K.fill(rule,value),order,0n,Q.Finish{})),
    K.eval(rule,S.within(Cmp.is_lt(order),S.word(value)),Cmp.is_lt(order),p),
    K.access(checks,order,0n,value,rule,Q.Finish{},p,strict))

# Move a single bounds check in front of a predicate on a local row
# or scalar. Even an unused binding must succeed before the body runs.
def slot(e: G.Expr) -> Nat:
  match e:
    case G.Let{i,x,tail}:
      i
    case _:
      0n

def initial(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{i,x,tail}:
      x
    case _:
      G.Abort{}

def remaining(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{i,x,tail}:
      tail
    case _:
      G.Abort{}

def bound(+hit: Bool, +v: S.Atom, +slot: Nat, +tail: G.Expr, +env: G.Env, +t: Q.Test, +p: S.Policy,
          read: {Q.source(t,True{},p) == G.eval(tail,G.Bind{slot,S.Good{v},env},p) : S.Value}) ->
  {S.within(hit,Q.control(t,LT{},0n,Q.Finish{})) ==
   S.bind(S.within(hit,S.Good{v}),+x => G.eval(tail,G.Bind{slot,x,env},p)) : S.Value}:
  match hit:
    case False{}:
      {==}
    case True{}:
      %read : {Q.control(t,LT{},0n,Q.Finish{}) == _ : S.Value}
      Q.compiled(t,LT{},0n,p)

def loaded(+order: Cmp, +checks: Nat, +v: S.Atom, +slot: Nat, +tail: G.Expr, +env: G.Env, +t: Q.Test, +p: S.Policy,
           read: {Q.source(t,True{},p) == G.eval(tail,G.Bind{slot,S.Good{v},env},p) : S.Value}) ->
  {Q.load(checks,order,Q.control(t,LT{},0n,Q.Finish{})) ==
   S.bind(S.within(Cmp.is_lt(order),S.Good{v}),+x => G.eval(tail,G.Bind{slot,x,env},p)) : S.Value}:
  +body = Q.control(t,LT{},0n,Q.Finish{})
  +hit = Cmp.is_lt(order)
  %Equal.sym(S.Value,Q.load(checks,order,body),S.within(hit,body),D.checked(checks,order,body)) :
    {_ == S.bind(S.within(hit,S.Good{v}),+x => G.eval(tail,G.Bind{slot,x,env},p)) : S.Value}
  bound(hit,v,slot,tail,env,t,p,read)
