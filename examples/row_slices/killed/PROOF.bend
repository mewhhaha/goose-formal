import Base
import ./Capture.bend as C
import ./Edges.bend as E
import ./Goose.bend as G
import ./LAWS.bend as Laws
import ./Links.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SliceChain.bend as H

# The body of a traversal, read from the checked terms themselves.
def body(tree: G.Expr) -> G.Expr:
  match tree:
    case G.Block{e}:
      body(e)
    case G.Let{slot,initial,G.Across{source,e}}:
      e
    case _:
      G.Abort{}

def loop(n: Nat) -> G.Expr:
  G.descend(n,0n,body(C.tree()))

def rule(n: Nat) -> G.Expr:
  G.descend(n,0n,body(Requires.entry()))

# One trip over an open cursor. The row is read once, before its test.
def visited(+n: Nat, +env: G.Env, +p: S.Policy, +row: S.Value) -> S.Value:
  +scope : G.Env = G.Bind{4n,row,env}
  S.seq(row,S.choose(S.binary(S.Eq{},S.Exact{},S.member(row,0n),G.lookup(env,2n)),S.bit(True{}),
    S.seq(S.member(row,1n),G.execute(loop(n),G.Bind{3n,S.member(row,1n),scope},p))))

def trip(+n: Nat, +env: G.Env, +i: S.Value, p: S.Policy) ->
  {G.execute(loop(1n+n),G.Bind{3n,i,env},p) ==
   S.choose(S.binary(S.SignedGe{},S.Exact{},i,S.word(0n)),
     visited(n,G.Bind{3n,i,env},p,S.apply(~S.index,G.lookup(env,0n),i)),S.bit(False{})) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def translate(n: Nat, +env: G.Env, +i: S.Value, +p: S.Policy) ->
  {G.execute(loop(n),G.Bind{3n,i,env},p) ==
   Model.walk(n,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,2n),i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +row = S.apply(~S.index,G.lookup(env,0n),i)
      +next = S.member(row,1n)
      %translate(k,G.Bind{4n,row,G.Bind{3n,i,env}},next,p) :
        {G.execute(loop(1n+k),G.Bind{3n,i,env},p) ==
         S.choose(S.binary(S.SignedGe{},S.Exact{},i,S.word(0n)),
           S.seq(row,S.choose(S.binary(S.Eq{},S.Exact{},S.member(row,0n),G.lookup(env,2n)),S.bit(True{}),
             S.seq(next,_))),S.bit(False{})) : S.Value}
      trip(k,env,i,p)

def source(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: S.Policy) ->
  {G.eval(C.tree(),C.inputs(xs,a,b),p) ==
   Model.walk(1n+S.rows(xs),S.table(xs),S.word(a),S.word(b),S.word(a)) : S.Value}:
  translate(1n+S.rows(xs),C.inputs(xs,a,b),S.word(a),p)

def translation(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) ->
  {Model.run(xs,a,b) == S.predicate(G.eval(C.tree(),C.inputs(xs,a,b),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,a,b),S.Exact{}),
     Model.walk(1n+S.rows(xs),S.table(xs),S.word(a),S.word(b),S.word(a)),source(xs,a,b,S.Exact{})) :
    {Model.run(xs,a,b) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

# With numbers for the slice and the cursor, a trip only depends on
# three tests.
def opened(+n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +active: Bool, inside: Bool, +row: List<&2,Nat>) ->
  {S.choose(S.bit(active),S.bind(S.within(inside,S.Good{S.Row{row}}),
     +r => S.choose(S.binary(S.Eq{},S.Exact{},S.member(r,0n),S.word(b)),S.bit(True{}),
       S.bind(S.member(r,1n),+j => Model.walk(n,S.table(xs),S.word(a),S.word(b),j)))),S.bit(False{})) ==
   H.step(active,inside,Nat.is_eq(S.cell(row,0n),b),
     Model.walk(n,S.table(xs),S.word(a),S.word(b),S.word(S.cell(row,1n)))) : S.Value}:
  match inside:
    case True{}:
      {==}
    case False{}:
      {==}

def model(n: Nat, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +i: Nat) ->
  {Model.walk(n,S.table(xs),S.word(a),S.word(b),S.word(i)) == H.search(n,xs,1n,False{},0n,b,i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +row = S.row_at(xs,i)
      %model(k,xs,a,b,S.cell(row,1n)) :
        {Model.walk(1n+k,S.table(xs),S.word(a),S.word(b),S.word(i)) ==
         H.step(Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),Nat.is_eq(S.cell(row,0n),b),_) : S.Value}
      opened(k,xs,a,b,Cmp.is_ge(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),row)

# The entry condition is the chain of links from the first row.
def loaded(+n: Nat, +xs: List<&2,List<&2,Nat>>, +env: G.Env, +active: Bool, inside: Bool, +x: Nat) ->
  {S.choose(S.bit(active),S.choose(S.bit(inside),
     S.seq(S.within(inside,S.word(x)),G.execute(rule(n),G.Bind{3n,S.within(inside,S.word(x)),env},S.Exact{})),
       S.bit(False{})),S.bit(True{})) ==
   H.test(active,inside,G.execute(rule(n),G.Bind{3n,S.word(x),env},S.Exact{})) : S.Value}:
  match inside:
    case True{}:
      {==}
    case False{}:
      {==}

def later(+again: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) -> G.Env:
  match again:
    case Nil{}:
      C.inputs(xs,a,b)
    case i <> more:
      G.Bind{3n,S.word(i),later(more,xs,a,b)}

def table(past: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat) ->
  {G.lookup(later(past,xs,a,b),0n) == S.table(xs) : S.Value}:
  match past:
    case Nil{}:
      {==}
    case i <> more:
      table(more,xs,a,b)

def follow(+n: Nat, +t: S.Value, +env: G.Env, +i: Nat) -> S.Value:
  +x = S.apply(~S.column,t,S.apply(~S.pair,S.word(i),S.word(1n)))
  S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(i),S.word(0n)),
    S.choose(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(t)),
      S.seq(x,G.execute(rule(n),G.Bind{3n,x,env},S.Exact{})),S.bit(False{})),S.bit(True{}))

def round(+n: Nat, +env: G.Env, +i: Nat) ->
  {G.execute(rule(1n+n),G.Bind{3n,S.word(i),env},S.Exact{}) ==
   follow(n,G.lookup(env,0n),G.Bind{3n,S.word(i),env},i) : S.Value}:
  {==}

def condition(n: Nat, +past: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +i: Nat) ->
  {G.execute(rule(n),later(i <> past,xs,a,b),S.Exact{}) == H.chain(n,xs,1n,False{},i) : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+ +k:
      +env = later(i <> past,xs,a,b)
      +x = S.cell(S.row_at(xs,i),1n)
      +active = Cmp.is_ge(Z.compare(i,0n))
      +inside = Nat.is_lt(i,S.rows(xs))
      %condition(k,i <> past,xs,a,b,x) :
        {G.execute(rule(1n+k),env,S.Exact{}) == H.test(active,inside,_) : S.Value}
      %loaded(k,xs,env,active,inside,x) : {G.execute(rule(1n+k),env,S.Exact{}) == _ : S.Value}
      %table(past,xs,a,b) : {G.execute(rule(1n+k),env,S.Exact{}) == follow(k,_,env,i) : S.Value}
      round(k,later(past,xs,a,b),i)

def answer(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
           ok: H.Answer(xs,1n,False{},0n,b,a,H.search(1n+S.rows(xs),xs,1n,False{},0n,b,a))) ->
  (&ids:List<&2,Nat> -> L.Path(ids,xs,1n,False{},a) &
    {Model.run(xs,a,b) == Some{H.matched(ids,xs,0n,b)} : Maybe<&2,Bool>}):
  (+ids,path,eq) = ok
  +n : Nat = 1n+S.rows(xs)
  +v = Model.walk(n,S.table(xs),S.word(a),S.word(b),S.word(a))
  +w = H.search(n,xs,1n,False{},0n,b,a)
  (ids,(path,
    %Equal.sym(S.Value,v,w,model(n,xs,a,b,a)) :
      {S.predicate(_) == Some{H.matched(ids,xs,0n,b)} : Maybe<&2,Bool>}
    %Equal.sym(S.Value,w,S.bit(H.matched(ids,xs,0n,b)),eq) :
      {S.predicate(_) == Some{H.matched(ids,xs,0n,b)} : Maybe<&2,Bool>}
    {==}))

def Laws.killed(xs,a,b,ok):
  +xs = xs
  +a = a
  +b = b
  +n : Nat = 1n+S.rows(xs)
  answer(xs,a,b,H.complete(n,xs,1n,False{},0n,b,a,
    %condition(n,Nil{},xs,a,b,a) : {_ == S.bit(True{}) : S.Value}
    ok))

def total(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat,
          answer: (&ids:List<&2,Nat> -> L.Path(ids,xs,1n,False{},a) &
            {Model.run(xs,a,b) == Some{H.matched(ids,xs,0n,b)} : Maybe<&2,Bool>})) ->
  (&v:Bool -> {Model.run(xs,a,b) == Some{v} : Maybe<&2,Bool>}):
  (ids,path,eq) = answer
  (H.matched(ids,xs,0n,b),eq)

def Safety.total(xs,a,b,ok):
  +xs = xs
  +a = a
  +b = b
  total(xs,a,b,Laws.killed(xs,a,b,ok))

# Row one links to row zero, whose link is negative.
def nonempty(+x: Nat, eq: {Z.high(63n,x) == True{} : Bool}) ->
  (&xs:List<&2,List<&2,Nat>> -> &a:Nat -> &b:Nat ->
    {G.eval(Requires.entry(),C.inputs(xs,a,b),S.Exact{}) == S.bit(True{}) : S.Value}):
  ([[0n,x],[1n,0n]],(1n,(0n,
    %Equal.sym(Bool,Z.high(63n,x),True{},eq) :
      {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},x,0n))),
        S.choose(S.bit(Nat.is_lt(x,2n)),
          S.seq(S.within(Nat.is_lt(x,2n),S.word(S.cell(S.row_at([[0n,x],[1n,0n]],x),1n))),S.Fault{}),
          S.bit(False{})),S.bit(True{})) == S.bit(True{}) : S.Value}
    {==})))

def Safety.satisfiable():
  nonempty(Z.weight(63n),E.min_sign(63n))
