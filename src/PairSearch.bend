import Base
import ./ArraySearch.bend as A
import ./Goose.bend as G
import ./RowMatch.bend as F
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Wasm.bend as W

# Both identifiers must match the same row.
def key(x: Nat, y: Nat) -> F.Query:
  F.Find{0n,x,F.Equals{1n,y},F.Present{},S.Bit{False{}}}

def test() -> G.Expr:
  G.Let{4n,G.Index{G.Member{0n,0n},G.Name{3n}},G.Binary{S.And{},
    G.Binary{S.Eq{},G.Member{4n,0n},G.Name{1n}},
    G.Binary{S.Eq{},G.Member{4n,1n},G.Name{2n}}}}

def walk(n: Nat, e: G.Env, v: S.Value, p: S.Policy) -> S.Value:
  G.execute(G.walk(n,3n,G.Binary{S.Lt{},G.Name{3n},G.Length{G.Member{0n,0n}}},test(),G.Boolean{True{}},
    G.Compute{S.Plus{},False{},G.Name{3n},G.Integer{1n}},G.Boolean{False{}}),G.Bind{3n,v,e},p)

def entry(r: S.Value, i: Nat) -> S.Value:
  S.apply(~S.index,S.member(r,0n),S.word(i))

def same(+row: S.Value,x: S.Value,y: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.member(row,0n),x),
    S.binary(S.Eq{},S.Exact{},S.member(row,1n),y))

def turn(+r: S.Value,x: S.Value,y: S.Value,+i: Nat,tail: S.Value) -> S.Value:
  +got = entry(r,i)
  S.choose(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.member(r,0n))),
    S.choose(S.seq(got,same(got,x,y)),S.bit(True{}),tail),S.bit(False{}))

def turned(+n: Nat, +e: G.Env, +i: Nat, p: S.Policy) ->
  {walk(1n+n,e,S.word(i),p) == turn(G.lookup(e,0n),G.lookup(e,1n),G.lookup(e,2n),i,
     S.bind(D.increment(p,i),+a => walk(n,G.Bind{3n,S.word(i),e},a,p))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

def both(a: Bool,+b: Bool) ->
  {S.bit(Bool.and(a,b)) == S.choose(S.bit(a),S.bit(b),S.bit(False{})) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def tested(inside: Bool,+row: List<&2,Nat>,+x: Nat,+y: Nat,+tail: S.Value) ->
  {S.choose(S.seq(S.within(inside,S.Good{S.Row{row}}),
      same(S.within(inside,S.Good{S.Row{row}}),S.word(x),S.word(y))),S.bit(True{}),tail) ==
   S.within(inside,F.decide(key(x,y),row,tail)) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      %both(Nat.is_eq(S.cell(row,0n),x),Nat.is_eq(S.cell(row,1n),y)) :
        {S.choose(_,S.bit(True{}),tail) == F.decide(key(x,y),row,tail) : S.Value}
      {==}

def visited(+xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat, +i: Nat, +tail: S.Value) ->
  {turn(A.owner(xs),S.word(x),S.word(y),i,tail) == D.enter(False{},i,S.rows(xs),xs,key(x,y),tail) : S.Value}:
  %tested(Nat.is_lt(i,S.rows(xs)),S.row_at(xs,i),x,y,tail) :
    {turn(A.owner(xs),S.word(x),S.word(y),i,tail) ==
     S.choose(S.bit(Cmp.is_lt(Nat.cmp(i,S.rows(xs)))),_,S.bit(False{})) : S.Value}
  {==}

# Naming the current row makes a failed index a fault before either comparison.
def bound(got: S.Value,+x: S.Value,+y: S.Value,+tail: S.Value) ->
  {S.choose(S.seq(got,same(got,x,y)),S.bit(True{}),tail) ==
   S.bind(got,+row => S.choose(same(row,x,y),S.bit(True{}),tail)) : S.Value}:
  match got:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def named(+r: S.Value,+x: S.Value,+y: S.Value,+i: Nat,+tail: S.Value) ->
  {turn(r,x,y,i,tail) == S.choose(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.member(r,0n))),
     S.bind(entry(r,i),+row => S.choose(same(row,x,y),S.bit(True{}),tail)),S.bit(False{})) : S.Value}:
  %bound(entry(r,i),x,y,tail) : {turn(r,x,y,i,tail) ==
    S.choose(S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.member(r,0n))),_,S.bit(False{})) : S.Value}
  {==}

def walked(n: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>, +x: Nat,+y: Nat,+i: Nat,+e: G.Env,
           +array: {G.lookup(e,0n) == A.owner(xs) : S.Value},
           +first: {G.lookup(e,1n) == S.word(x) : S.Value},
           +second: {G.lookup(e,2n) == S.word(y) : S.Value}) ->
  {walk(n,e,S.word(i),p) == D.run(n,p,False{},i,S.rows(xs),xs,key(x,y)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +v = S.word(i)
      +env : G.Env = G.Bind{3n,v,e}
      +j = D.next(i)
      +inc = D.increment(p,i)
      +more = walk(k,env,S.word(j),p)
      +tail = D.run(k,p,False{},j,S.rows(xs),xs,key(x,y))
      +out = D.enter(False{},i,S.rows(xs),xs,key(x,y),S.seq(inc,tail))
      +r = G.lookup(e,0n)
      +a = G.lookup(e,1n)
      +b = G.lookup(e,2n)
      %Equal.sym(S.Value,walk(1n+k,e,v,p),turn(r,a,b,i,S.bind(inc,+z => walk(k,env,z,p))),turned(k,e,i,p)) :
        {_ == out : S.Value}
      %Equal.sym(S.Value,S.bind(inc,+z => walk(k,env,z,p)),S.seq(inc,more),A.advance(i,p,+z => walk(k,env,z,p))) :
        {turn(r,a,b,i,_) == out : S.Value}
      %Equal.sym(S.Value,more,tail,walked(k,p,xs,x,y,j,env,array,first,second)) :
        {turn(r,a,b,i,S.seq(inc,_)) == out : S.Value}
      %Equal.sym(S.Value,r,A.owner(xs),array) : {turn(_,a,b,i,S.seq(inc,tail)) == out : S.Value}
      %Equal.sym(S.Value,a,S.word(x),first) : {turn(A.owner(xs),_,b,i,S.seq(inc,tail)) == out : S.Value}
      %Equal.sym(S.Value,b,S.word(y),second) : {turn(A.owner(xs),S.word(x),_,i,S.seq(inc,tail)) == out : S.Value}
      visited(xs,x,y,i,S.seq(inc,tail))

# The first loop lies beyond both stack guards and the two signed tests.
def first(body: W.Code, next: W.Code) -> W.Code:
  match body:
    case W.End{}: next
    case body: body

def loop_of(code: W.Code) -> W.Code:
  match code:
    case W.Step{_,next}: loop_of(next)
    case W.Call{_,_,_,next}: loop_of(next)
    case W.If64{_,_,next}: loop_of(next)
    case W.IfVoid{_,next}: loop_of(next)
    case W.Loop{body,_}: body
    case W.Block{body,next}: first(loop_of(body),loop_of(next))
    case _: W.End{}

def hit_at(xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat, y: Nat) -> Bool:
  +row = S.row_at(xs,i)
  Bool.and(Nat.is_eq(S.cell(row,0n),x),Nat.is_eq(S.cell(row,1n),y))

def view(+xs: List<&2,List<&2,Nat>>, x: Nat, y: Nat, +i: Nat) -> W.Visit:
  A.outcome(Nat.cmp(i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),hit_at(xs,i,x,y),D.next(i))

# The compiled loop advances at the first mismatch. A matching pair
# branches over the append and out of the search.
def missed(order: Cmp, +inside: Bool, a: Bool, b: Bool, +next: Nat) ->
  {Bool.pick(W.Visit,Cmp.is_ge(order),W.Past{},
    Bool.pick(W.Visit,inside,Bool.pick(W.Visit,inside,Bool.pick(W.Visit,Bool.not(a),W.Onward{W.Long{next}},
       Bool.pick(W.Visit,Bool.not(b),W.Onward{W.Long{next}},W.Found{})),W.Stray{}),W.Stray{})) ==
    A.outcome(order,inside,Bool.and(a,b),next) : W.Visit}:
  match order inside a b:
    case LT{} True{} True{} True{}: {==}
    case LT{} True{} True{} False{}: {==}
    case LT{} True{} False{} _: {==}
    case LT{} False{} _ _: {==}
    case EQ{} _ _ _: {==}
    case GT{} _ _ _: {==}

def found(hit: Bool, +rest: S.Value) -> S.Value:
  S.choose(S.bit(hit),S.Good{S.Bit{True{}}},rest)

def entered(order: Cmp, inside: Bool, hit: Bool, +rest: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),S.within(inside,found(hit,rest)),S.Good{S.Bit{False{}}})

def visit(+n: Nat, +turn: W.Code, +cursor: Nat, +scope: W.Locals, +state: W.State, +m: Nat, order: Cmp, inside: Bool, hit: Bool,
          +next: Nat, +rest: S.Value, same: {W.search_list(n,turn,cursor,W.Long{next},scope,state,m) == rest : S.Value}) ->
  {A.later(n,turn,cursor,scope,state,m,A.outcome(order,inside,hit,next)) == entered(order,inside,hit,rest) : S.Value}:
  match order inside hit:
    case LT{} True{} True{}: {==}
    case LT{} True{} False{}: same
    case LT{} False{} _: {==}
    case EQ{} _ _: {==}
    case GT{} _ _: {==}

# Every visit from row i on follows the view above.
def Visits(n: Nat, +turn: W.Code, +cursor: Nat, +scope: W.Locals, +state: W.State, +m: Nat,
           +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat, +i: Nat) -> Type:
  match n:
    case 0n: Unit
    case 1n+k:
      {W.visit_list(turn,cursor,W.Long{i},scope,state,m) == view(xs,x,y,i) : W.Visit} &
      Visits(k,turn,cursor,scope,state,m,xs,x,y,D.next(i))

# The compiled search for any loop body whose visits are known.
def searched(n: Nat, +turn: W.Code, +cursor: Nat, +scope: W.Locals, +state: W.State, +m: Nat,
             +xs: List<&2,List<&2,Nat>>, +x: Nat, +y: Nat, +i: Nat, known: Visits(n,turn,cursor,scope,state,m,xs,x,y,i)) ->
  {W.search_list(n,turn,cursor,W.Long{i},scope,state,m) ==
   D.run(n,S.Modulo{m},False{},i,S.rows(xs),xs,key(x,y)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      (step,more) = known
      +rest = D.run(k,S.Modulo{m},False{},D.next(i),S.rows(xs),xs,key(x,y))
      %Equal.sym(W.Visit,W.visit_list(turn,cursor,W.Long{i},scope,state,m),view(xs,x,y,i),step) :
        {A.later(k,turn,cursor,scope,state,m,_) ==
         entered(Nat.cmp(i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),hit_at(xs,i,x,y),rest) : S.Value}
      visit(k,turn,cursor,scope,state,m,Nat.cmp(i,S.rows(xs)),Nat.is_lt(i,S.rows(xs)),
        hit_at(xs,i,x,y),D.next(i),rest,searched(k,turn,cursor,scope,state,m,xs,x,y,D.next(i),more))
