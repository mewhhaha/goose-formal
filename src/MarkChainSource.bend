import Base
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Requires.bend as E
import ./Goose.bend as G
import ./MarkChain.bend as K
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TableRoles.bend as R

def owner(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{R.owner(xs,ys)}

def turn(+sign: Cmp, call: S.Value, no: S.Value, f: @+p:S.Value -> S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),S.chain(call,+v => S.bind(S.second(v),+p =>
    S.choose(S.first(v),S.apply(~S.pair,S.bit(False{}),p),f(p)))),no)

def branch(+sign: Cmp, +b: Bool, +hit: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>,
           +no: S.Value, f: @+p:S.Value -> S.Value) ->
  {turn(sign,S.within(b,S.Good{K.answer(hit,xs,zs)}),no,f) ==
   K.visit(sign,b,hit,S.Good{K.answer(False{},xs,zs)},no,f(owner(xs,zs))) : S.Value}:
  match sign b hit:
    case LT{} _ _: {==}
    case EQ{} False{} _: {==}
    case GT{} False{} _: {==}
    case EQ{} True{} False{}: {==}
    case EQ{} True{} True{}: {==}
    case GT{} True{} False{}: {==}
    case GT{} True{} True{}: {==}

def follow(+a: Bool, +next: Nat, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.within(a,S.word(next)),f) == S.within(a,f(S.word(next))) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def link(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {Model.walk(n,owner(xs,ys),S.word(i),S.word(j)) == K.search(n,xs,ys,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +sign = Z.compare(j,0n)
      +a = Nat.is_lt(j,S.rows(xs))
      +b = Nat.is_lt(j,S.rows(ys))
      +next = R.value(xs,j,1n)
      +zs = K.marked(ys,j)
      +hit = Nat.is_eq(R.value(ys,j,1n),1n)
      +yes : S.Value = S.Good{K.answer(False{},xs,zs)}
      +no : S.Value = S.Good{K.answer(True{},xs,ys)}
      %link(k,xs,zs,i,next) :
        {Model.walk(1n+k,owner(xs,ys),S.word(i),S.word(j)) == K.visit(sign,b,hit,yes,no,S.within(a,_)) : S.Value}
      %follow(a,next,+v => Model.walk(k,owner(xs,zs),S.word(i),v)) :
        {Model.walk(1n+k,owner(xs,ys),S.word(i),S.word(j)) == K.visit(sign,b,hit,yes,no,_) : S.Value}
      %branch(sign,b,hit,xs,zs,no,+p => S.bind(S.apply(~S.column,S.member(p,0n),S.apply(~S.pair,S.word(j),S.word(1n))),
          +v => Model.walk(k,p,S.word(i),v))) :
        {Model.walk(1n+k,owner(xs,ys),S.word(i),S.word(j)) == _ : S.Value}
      %K.mark(xs,ys,j,S.Exact{}) :
        {Model.walk(1n+k,owner(xs,ys),S.word(i),S.word(j)) == turn(sign,_,no,
          +p => S.bind(S.apply(~S.column,S.member(p,0n),S.apply(~S.pair,S.word(j),S.word(1n))),
          +v => Model.walk(k,p,S.word(i),v))) : S.Value}
      {==}

def effect(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == K.result(xs,ys,i) : S.Value}:
  link(1n+S.rows(xs),xs,ys,i,i)

# The captured loop keeps its cursor and receiver in one pair. Read
# its five parts from the projection, then follow the same rounds.
def part(t: G.Expr, k: Nat) -> G.Expr:
  match t:
    case G.Block{G.Let{slot,initial,G.Walk{r,t,s,test,stop,found,step,finish}}}:
      match k:
        case 0n: test
        case 1n: stop
        case 2n: found
        case 3n: step
        case _: finish
    case _: G.Abort{}

def tree(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,Q.enforce(C.tree(),E.rules()),C.tree())

def loop(n: Nat, +checked: Bool) -> G.Expr:
  G.walk(n,9n,part(tree(checked),0n),part(tree(checked),1n),part(tree(checked),2n),part(tree(checked),3n),part(tree(checked),4n))

def state(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, j: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{j},R.owner(xs,ys)}}

def advance(+j: Nat, +p: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.column,S.member(p,0n),S.apply(~S.pair,S.word(j),S.word(1n))),p)

# The source evaluates its condition once to choose a branch and once
# more inside it. Every copy must be the same completed call.
def round(+sign: Cmp, +call: S.Value, no: S.Value, +j: Nat, f: @+v:S.Value -> S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(sign)),S.choose(S.first(call),
    S.chain(call,+v => S.bind(S.second(v),+p => S.apply(~S.pair,S.bit(False{}),p))),
    S.bind(S.chain(call,+v => S.bind(S.second(v),+p => advance(j,p))),f)),no)

def taken(+sign: Cmp, +b: Bool, +hit: Bool, +xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +j: Nat,
          +no: S.Value, f: @+v:S.Value -> S.Value) ->
  {round(sign,S.within(b,S.Good{K.answer(hit,xs,zs)}),no,j,f) ==
   K.visit(sign,b,hit,S.Good{K.answer(False{},xs,zs)},no,S.bind(advance(j,owner(xs,zs)),f)) : S.Value}:
  match sign b hit:
    case LT{} _ _: {==}
    case EQ{} False{} _: {==}
    case GT{} False{} _: {==}
    case EQ{} True{} False{}: {==}
    case EQ{} True{} True{}: {==}
    case GT{} True{} False{}: {==}
    case GT{} True{} True{}: {==}

def carried(+a: Bool, +next: Nat, +o: S.Atom, f: @+v:S.Value -> S.Value) ->
  {S.bind(S.apply(~S.pair,S.within(a,S.word(next)),S.Good{o}),f) ==
   S.within(a,f(S.Good{S.Pair{S.Word{next},o}})) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

# One visit of the captured loop is one such round, with or without
# the entry checks.
def unfold(+k: Nat, +checked: Bool, +env: G.Env, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: S.Policy) ->
  {G.execute(loop(1n+k,checked),G.Bind{9n,state(xs,ys,j),env},p) ==
   round(Z.compare(j,0n),S.within(Nat.is_lt(j,S.rows(ys)),S.Good{K.answer(Nat.is_eq(R.value(ys,j,1n),1n),xs,K.marked(ys,j))}),
     S.Good{K.answer(True{},xs,ys)},j,
     +v => G.execute(loop(k,checked),G.Bind{9n,v,G.Bind{9n,state(xs,ys,j),env}},p)) : S.Value}:
  match checked:
    case False{}:
      %K.mark(xs,ys,j,p) :
        {G.execute(loop(1n+k,False{}),G.Bind{9n,state(xs,ys,j),env},p) ==
         round(Z.compare(j,0n),_,S.Good{K.answer(True{},xs,ys)},j,
           +v => G.execute(loop(k,False{}),G.Bind{9n,v,G.Bind{9n,state(xs,ys,j),env}},p)) : S.Value}
      {==}
    case True{}:
      %K.checked(xs,ys,j,p) :
        {G.execute(loop(1n+k,True{}),G.Bind{9n,state(xs,ys,j),env},p) ==
         round(Z.compare(j,0n),_,S.Good{K.answer(True{},xs,ys)},j,
           +v => G.execute(loop(k,True{}),G.Bind{9n,v,G.Bind{9n,state(xs,ys,j),env}},p)) : S.Value}
      {==}

# Both the original loop and the one with an entry check on each call
# take the rounds above, so they agree on every input.
def walk(n: Nat, +checked: Bool, +env: G.Env, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: S.Policy) ->
  {G.execute(loop(n,checked),G.Bind{9n,state(xs,ys,j),env},p) == K.search(n,xs,ys,j) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +sign = Z.compare(j,0n)
      +a = Nat.is_lt(j,S.rows(xs))
      +b = Nat.is_lt(j,S.rows(ys))
      +next = R.value(xs,j,1n)
      +zs = K.marked(ys,j)
      +hit = Nat.is_eq(R.value(ys,j,1n),1n)
      +yes : S.Value = S.Good{K.answer(False{},xs,zs)}
      +no : S.Value = S.Good{K.answer(True{},xs,ys)}
      +scope : G.Env = G.Bind{9n,state(xs,ys,j),env}
      +here = G.execute(loop(1n+k,checked),scope,p)
      %walk(k,checked,scope,xs,zs,next,p) :
        {here == K.visit(sign,b,hit,yes,no,S.within(a,_)) : S.Value}
      %carried(a,next,R.owner(xs,zs),+v => G.execute(loop(k,checked),G.Bind{9n,v,scope},p)) :
        {here == K.visit(sign,b,hit,yes,no,_) : S.Value}
      %taken(sign,b,hit,xs,zs,j,no,+v => G.execute(loop(k,checked),G.Bind{9n,v,scope},p)) :
        {here == _ : S.Value}
      unfold(k,checked,env,xs,ys,j,p)

def source(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,ys,i),p) == K.result(xs,ys,i) : S.Value}:
  walk(1n+S.rows(xs),False{},C.inputs(xs,ys,i),xs,ys,i,p)

def translation(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {Model.run(xs,ys,i) == G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.run(xs,ys,i),K.result(xs,ys,i),G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),
    effect(xs,ys,i),Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}),K.result(xs,ys,i),
      source(xs,ys,i,S.Exact{})))

def calls(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) ->
  {G.eval(Q.enforce(C.tree(),E.rules()),C.inputs(xs,ys,i),S.Exact{}) ==
   G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{}) : S.Value}:
  +kept = G.eval(Q.enforce(C.tree(),E.rules()),C.inputs(xs,ys,i),S.Exact{})
  +plain = G.eval(C.tree(),C.inputs(xs,ys,i),S.Exact{})
  Equal.trans(S.Value,kept,K.result(xs,ys,i),plain,
    walk(1n+S.rows(xs),True{},C.inputs(xs,ys,i),xs,ys,i,S.Exact{}),
    Equal.sym(S.Value,plain,K.result(xs,ys,i),source(xs,ys,i,S.Exact{})))
