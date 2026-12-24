import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./GuardCaller.bend as C
import ./GuardFrame.bend as A
import ./GuardRule.bend as R
import ./ImageRule.bend as I
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizePlan.bend as P

def state(j: Nat) -> S.Value:
  S.Good{S.Pair{S.Word{j},S.Pair{S.Bit{False{}},S.Pair{S.Bit{False{}},S.Bit{True{}}}}}}

def Walk(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+env: G.Env ->
  @owner: {G.lookup(env,N.slot(0n)) == P.input(xs,ys) : S.Value} -> @key: {G.lookup(env,N.slot(1n)) == S.word(i) : S.Value} ->
    {G.execute(A.fields(1n+S.rows(xs)),G.Bind{N.slot(36n),state(j),env},p) ==
     C.value(R.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{})) : S.Value}

def scope(env: G.Env,j: S.Value) -> G.Env:
  G.Bind{N.slot(33n),S.bit(True{}),G.Bind{N.slot(32n),S.bit(False{}),G.Bind{N.slot(31n),S.bit(False{}),G.Bind{N.slot(30n),j,env}}}}

def enter(p: S.Policy,tree: G.Expr,+env: G.Env,+j: S.Value) -> S.Value:
  +init = S.apply(~S.pair,j,S.Good{S.Pair{S.Bit{False{}},S.Pair{S.Bit{False{}},S.Bit{True{}}}}})
  S.seq(j,S.seq(init,G.execute(tree,G.Bind{N.slot(36n),init,scope(env,j)},p)))

def first(+xs: List<&2,List<&2,Nat>>,d: S.Value) -> S.Value:
  S.apply(~S.column,S.table(xs),S.apply(~S.pair,d,S.word(4n)))

# The loop's code and its answer stay opaque here: a step that compares them
# with the code in place would run the whole loop.
def opened(+p: S.Policy,+tree: G.Expr,+env: G.Env,+j: Nat,+answer: Maybe<&2,Bool>,
           ran: {G.execute(tree,G.Bind{N.slot(36n),state(j),scope(env,S.word(j))},p) == C.value(answer) : S.Value}) ->
  {enter(p,tree,env,S.choose(S.bit(True{}),S.within(True{},S.word(j)),S.Fault{})) ==
    C.value(I.pick(True{},I.pick(True{},answer,None{}),None{})) : S.Value}:
  ran

def head(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
         +live: Bool,+inside: Bool,+j: Nat,owner: {G.lookup(env,N.slot(0n)) == P.input(xs,ys) : S.Value},
         key: {G.lookup(env,N.slot(1n)) == S.word(i) : S.Value},walk: Walk(p,xs,i)) ->
  {enter(p,A.fields(1n+S.rows(xs)),env,S.choose(S.bit(live),S.within(inside,S.word(j)),S.Fault{})) ==
    C.value(I.pick(live,I.pick(inside,R.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{}),None{}),None{})) : S.Value}:
  match live inside:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      opened(p,A.fields(1n+S.rows(xs)),env,j,R.walk(1n+S.rows(xs),xs,ys,i,S.link(True{},j),False{},False{}),
        walk(ys,j,scope(env,S.word(j)),owner,key))

def row(+xs: List<&2,List<&2,Nat>>,+d: Nat,+live: Bool) ->
  {first(xs,S.within(live,S.word(d))) == S.choose(S.bit(live),
    S.within(Nat.is_lt(d,S.rows(xs)),S.word(S.cell(S.row_at(xs,d),4n))),S.Fault{}) : S.Value}:
  match live:
    case True{}: {==}
    case False{}: {==}

def load(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  first(xs,S.within(Nat.is_lt(i,S.rows(ys)),S.word(S.cell(S.row_at(ys,i),3n))))

def setup(+check: Bool,+mode: S.Policy,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,+zs: List<&2,List<&2,Nat>>,+tree: G.Expr,+pair: S.Value) ->
  {A.start(tree,p,A.base(check,mode,xs,ys,i,outer))(pair,P.input(xs,zs)) ==
   enter(p,tree,G.Bind{N.slot(0n),P.input(xs,zs),G.Bind{N.slot(28n),pair,A.base(check,mode,xs,ys,i,outer)}},load(xs,zs,i)) : S.Value}:
  {==}

def chosen(+p: S.Policy,+tree: G.Expr,+env: G.Env,+answer: Maybe<&2,Bool>,+goal: Maybe<&2,Bool>,+from: S.Value,+to: S.Value,
           same: {from == to : S.Value},reply: {answer == goal : Maybe<&2,Bool>},
           ran: {enter(p,tree,env,to) == C.value(answer) : S.Value}) -> {enter(p,tree,env,from) == C.value(goal) : S.Value}:
  %Equal.sym(S.Value,from,to,same) : {enter(p,tree,env,_) == C.value(goal) : S.Value}
  %reply : {enter(p,tree,env,to) == C.value(_) : S.Value}
  ran

# The first step of the scan reads the type and its declaration.
def loaded(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) ->
  {load(xs,zs,i) == S.choose(S.bit(Nat.is_lt(i,S.rows(zs))),S.within(Nat.is_lt(S.cell(S.row_at(zs,i),3n),S.rows(xs)),
    S.word(S.cell(S.row_at(xs,S.cell(S.row_at(zs,i),3n)),4n))),S.Fault{}) : S.Value}:
  row(xs,S.cell(S.row_at(zs,i),3n),Nat.is_lt(i,S.rows(zs)))

def replied(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat) ->
  {I.pick(Nat.is_lt(i,S.rows(zs)),I.pick(Nat.is_lt(S.cell(S.row_at(zs,i),3n),S.rows(xs)),
     R.walk(1n+S.rows(xs),xs,zs,i,S.link(True{},S.cell(S.row_at(xs,S.cell(S.row_at(zs,i),3n)),4n)),False{},False{}),None{}),None{}) ==
   R.scan(xs,zs,i) : Maybe<&2,Bool>}:
  {==}

def scan(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+env: G.Env,
         owner: {G.lookup(env,N.slot(0n)) == P.input(xs,zs) : S.Value},
         key: {G.lookup(env,N.slot(1n)) == S.word(i) : S.Value},walk: Walk(p,xs,i)) ->
  {enter(p,A.fields(1n+S.rows(xs)),env,load(xs,zs,i)) == C.value(R.scan(xs,zs,i)) : S.Value}:
  +live = Nat.is_lt(i,S.rows(zs))
  +d = S.cell(S.row_at(zs,i),3n)
  +j = S.cell(S.row_at(xs,d),4n)
  +inside = Nat.is_lt(d,S.rows(xs))
  chosen(p,A.fields(1n+S.rows(xs)),env,
    I.pick(live,I.pick(inside,R.walk(1n+S.rows(xs),xs,zs,i,S.link(True{},j),False{},False{}),None{}),None{}),R.scan(xs,zs,i),
    load(xs,zs,i),S.choose(S.bit(live),S.within(inside,S.word(j)),S.Fault{}),
    loaded(xs,zs,i),replied(xs,zs,i),head(p,xs,zs,i,env,live,inside,j,owner,key,walk))

def start(+check: Bool,+mode: S.Policy,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+outer: G.Env,walk: Walk(p,xs,i)) ->
  C.Good(xs,i,A.start(A.fields(1n+S.rows(xs)),p,A.base(check,mode,xs,ys,i,outer))):
  +zs =>
    +r = P.input(xs,zs)
    +pair : S.Value = S.Good{S.Pair{S.Bit{True{}},D.record(xs,zs)}}
    +env : G.Env = G.Bind{N.slot(0n),r,G.Bind{N.slot(28n),pair,A.base(check,mode,xs,ys,i,outer)}}
    +tree = A.fields(1n+S.rows(xs))
    Equal.trans(S.Value,A.start(tree,p,A.base(check,mode,xs,ys,i,outer))(pair,r),
      enter(p,tree,env,load(xs,zs,i)),C.value(R.scan(xs,zs,i)),
      setup(check,mode,p,xs,ys,i,outer,zs,tree,pair),scan(p,xs,zs,i,env,{==},{==},walk))
