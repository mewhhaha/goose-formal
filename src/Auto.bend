import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Guard.bend as H
import ./Query.bend as Q

# A candidate proof splits paths at Boolean operations. It still has
# to reproduce the exact model by conversion, including every fault.
type Test is Data:
  Known{value: Bool}
  Flip{test: Test}
  Both{left: Test, right: Test}
  Either{left: Test, right: Test}
  Select{test: Test, yes: Test, no: Test}

def test_with(+e: G.Expr, +env: G.Env, +mode: H.Mode) -> Test:
  match e:
    case G.Block{x}:
      test_with(x,env,mode)
    case G.Return{x}:
      test_with(x,env,mode)
    case G.Let{i,x,body}:
      test_with(body,G.Bind{i,H.guess(mode,x,env),env},mode)
    case G.Call{index,frame}:
      test_with(frame,env,mode)
    case G.Not{x}:
      Flip{test_with(x,env,mode)}
    case G.Binary{S.And{},a,b}:
      Both{test_with(a,env,mode),test_with(b,env,mode)}
    case G.Binary{S.Or{},a,b}:
      Either{test_with(a,env,mode),test_with(b,env,mode)}
    case G.If{c,y,n}:
      Select{test_with(c,env,mode),test_with(y,env,mode),test_with(n,env,mode)}
    case _:
      Known{Q.flag(H.guess(mode,e,env))}

def test(e: G.Expr, env: G.Env) -> Test:
  test_with(e,env,H.Plain{})

def code(t: Test) -> S.Value:
  match t:
    case Known{v}:
      S.bit(v)
    case Flip{x}:
      S.invert(code(x))
    case Both{a,b}:
      S.binary(S.And{},S.Exact{},code(a),code(b))
    case Either{a,b}:
      S.binary(S.Or{},S.Exact{},code(a),code(b))
    case Select{c,y,n}:
      S.choose(code(c),code(y),code(n))

def decide(t: Test) -> Bool:
  match t:
    case Known{v}:
      v
    case Flip{x}:
      Bool.not(decide(x))
    case Both{a,b}:
      Bool.and(decide(a),decide(b))
    case Either{a,b}:
      Bool.or(decide(a),decide(b))
    case Select{c,y,n}:
      Bool.pick(Bool,decide(c),decide(y),decide(n))

def pick(+c: Bool, +y: Bool, +n: Bool) ->
  {S.choose(S.bit(c),S.bit(y),S.bit(n)) == S.bit(Bool.pick(Bool,c,y,n)) : S.Value}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def sound(t: Test) -> {code(t) == S.bit(decide(t)) : S.Value}:
  match t:
    case Known{v}:
      {==}
    case Flip{+x}:
      %Equal.sym(S.Value,code(x),S.bit(decide(x)),sound(x)) :
        {S.invert(_) == S.bit(Bool.not(decide(x))) : S.Value}
      {==}
    case Both{+a,+b}:
      %Equal.sym(S.Value,code(a),S.bit(decide(a)),sound(a)) :
        {S.binary(S.And{},S.Exact{},_,code(b)) == S.bit(decide(Both{a,b})) : S.Value}
      %Equal.sym(S.Value,code(b),S.bit(decide(b)),sound(b)) :
        {S.binary(S.And{},S.Exact{},S.bit(decide(a)),_) == S.bit(decide(Both{a,b})) : S.Value}
      Q.conjunction(decide(a),decide(b))
    case Either{+a,+b}:
      %Equal.sym(S.Value,code(a),S.bit(decide(a)),sound(a)) :
        {S.binary(S.Or{},S.Exact{},_,code(b)) == S.bit(decide(Either{a,b})) : S.Value}
      %Equal.sym(S.Value,code(b),S.bit(decide(b)),sound(b)) :
        {S.binary(S.Or{},S.Exact{},S.bit(decide(a)),_) == S.bit(decide(Either{a,b})) : S.Value}
      Q.disjunction(decide(a),decide(b))
    case Select{+c,+y,+n}:
      %Equal.sym(S.Value,code(c),S.bit(decide(c)),sound(c)) :
        {S.choose(_,code(y),code(n)) == S.bit(decide(Select{c,y,n})) : S.Value}
      %Equal.sym(S.Value,code(y),S.bit(decide(y)),sound(y)) :
        {S.choose(S.bit(decide(c)),_,code(n)) == S.bit(decide(Select{c,y,n})) : S.Value}
      %Equal.sym(S.Value,code(n),S.bit(decide(n)),sound(n)) :
        {S.choose(S.bit(decide(c)),S.bit(decide(y)),_) == S.bit(decide(Select{c,y,n})) : S.Value}
      pick(decide(c),decide(y),decide(n))

def bit(+t: Test) -> {S.predicate(code(t)) == Some{decide(t)} : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,code(t),S.bit(decide(t)),sound(t)) :
    {S.predicate(_) == Some{decide(t)} : Maybe<&2,Bool>}
  {==}

def predicate(+t: Test) ->
  (&answer:Bool -> {S.predicate(code(t)) == Some{answer} : Maybe<&2,Bool>}):
  (decide(t),bit(t))

# Like the Boolean search, a default leaf is just a guess. A fallible
# computation cannot convert to the successful leaf required by result.
type Tree is Data:
  Answer{value: S.Atom}
  Branch{condition: Test, yes: Tree, no: Tree}

def atom(v: S.Value) -> S.Atom:
  match v:
    case S.Good{a}:
      a
    case S.Fault{}:
      S.Word{0n}

def tree_with(+e: G.Expr, +env: G.Env, +mode: H.Mode) -> Tree:
  match e:
    case G.Block{x}:
      tree_with(x,env,mode)
    case G.Return{x}:
      tree_with(x,env,mode)
    case G.Let{i,x,body}:
      tree_with(body,G.Bind{i,H.guess(mode,x,env),env},mode)
    case G.Call{index,frame}:
      tree_with(frame,env,mode)
    case G.If{c,y,n}:
      Branch{test_with(c,env,mode),tree_with(y,env,mode),tree_with(n,env,mode)}
    case _:
      Answer{atom(H.guess(mode,e,env))}

def tree(e: G.Expr, env: G.Env) -> Tree:
  tree_with(e,env,H.Plain{})

def execute(t: Tree) -> S.Value:
  match t:
    case Answer{v}:
      S.Good{v}
    case Branch{c,y,n}:
      S.choose(code(c),execute(y),execute(n))

def answer(t: Tree) -> S.Atom:
  match t:
    case Answer{v}:
      v
    case Branch{c,y,n}:
      Bool.pick(S.Atom,decide(c),answer(y),answer(n))

def branch(+c: Bool, +y: S.Atom, +n: S.Atom) ->
  {S.choose(S.bit(c),S.Good{y},S.Good{n}) == S.Good{Bool.pick(S.Atom,c,y,n)} : S.Value}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def complete(t: Tree) -> {execute(t) == S.Good{answer(t)} : S.Value}:
  match t:
    case Answer{v}:
      {==}
    case Branch{+c,+y,+n}:
      %Equal.sym(S.Value,code(c),S.bit(decide(c)),sound(c)) :
        {S.choose(_,execute(y),execute(n)) == S.Good{answer(Branch{c,y,n})} : S.Value}
      %Equal.sym(S.Value,execute(y),S.Good{answer(y)},complete(y)) :
        {S.choose(S.bit(decide(c)),_,execute(n)) == S.Good{answer(Branch{c,y,n})} : S.Value}
      %Equal.sym(S.Value,execute(n),S.Good{answer(n)},complete(n)) :
        {S.choose(S.bit(decide(c)),S.Good{answer(y)},_) == S.Good{answer(Branch{c,y,n})} : S.Value}
      branch(decide(c),answer(y),answer(n))

def result(+t: Tree) -> (&v:S.Atom -> {execute(t) == S.Good{v} : S.Value}):
  (answer(t),complete(t))
