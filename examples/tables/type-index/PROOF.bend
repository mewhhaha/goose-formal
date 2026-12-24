import Base
import ./Capture.bend as C
import ./Contracts.bend as Q
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./TypeIndex.bend as I
import ./TypeSyncChains.bend as R
import ./TypeSyncSource.bend as Y
import ./TypeSyncTotal.bend as T

def model_sizes(n: Nat, +r: S.Value, +v1: S.Value, +x: S.Value) -> {Model.repeat0(n,r,v1,x) == I.sizes(n,S.Exact{},S.member(r,5n),x) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      I.step(S.binary(S.SignedLt{},S.Exact{},x,S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),S.length(S.member(r,5n)))),
        S.binary(S.ShiftLeft{64n},S.Exact{},x,S.word(1n)),x,+x => Model.repeat0(n,r,v1,x),+x => I.sizes(n,S.Exact{},S.member(r,5n),x),
        +a => model_sizes(n,r,v1,S.Good{a}))

def model_relinks(n: Nat, +r: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +i: S.Value, +limit: S.Value) ->
  {Model.repeat1(n,r,v1,v2,v3,i,limit) == I.relinks(False{},n,S.Exact{},r,i,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      +j = I.next(S.Exact{},i)
      I.step(S.binary(S.SignedLt{},S.Exact{},i,limit),I.link(False{},S.Exact{},r,i),r,
        +r => S.bind(j, +i => Model.repeat1(n,r,v1,v2,v3,i,limit)),+r => S.bind(j, +i => I.relinks(False{},n,S.Exact{},r,i,limit)),
        +a => I.bound(j,+i => Model.repeat1(n,S.Good{a},v1,v2,v3,i,limit),+i => I.relinks(False{},n,S.Exact{},S.Good{a},i,limit),
          model_relinks(n,S.Good{a},v1,v2,v3,j,limit)))

def model_adds(n: Nat, +r: S.Value, +v1: S.Value) -> {Model.repeat2(n,r,v1) == I.adds(False{},n,S.Exact{},r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      I.step(S.binary(S.SignedLt{},S.Exact{},S.member(r,18n),S.length(S.member(r,5n))),I.added(False{},S.Exact{},r),r,
        +r => Model.repeat2(n,r,v1),+r => I.adds(False{},n,S.Exact{},r),+a => model_adds(n,S.Good{a},v1))

def model_filling(+n: Nat, +r: S.Value, +v1: S.Value, +size: S.Value) ->
  {S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
     S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)))) == I.filling(False{},n,S.Exact{},r,size) : S.Value}:
  I.chained(I.cleared(r),
    +r => S.chain(I.refilled(r,size), +r => S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit))),
    +r => S.chain(I.refilled(r,size), +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},n,S.Exact{},r,S.word(0n),limit))),
    +a => I.chained(I.refilled(S.Good{a},size),
      +r => S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)),
      +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},n,S.Exact{},r,S.word(0n),limit)),
      +b => I.bound(S.member(S.Good{b},18n),+limit => Model.repeat1(n,S.Good{b},v1,S.word(1024n),size,S.word(0n),limit),
        +limit => I.relinks(False{},n,S.Exact{},S.Good{b},S.word(0n),limit),
        model_relinks(n,S.Good{b},v1,S.word(1024n),size,S.word(0n),S.member(S.Good{b},18n)))))

def model_rebuild(+n: Nat, +r: S.Value, +v1: S.Value) -> S.Value:
  S.bind(Model.repeat0(n,r,v1,S.word(1024n)), +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
    S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)))))

def model_rebuilt(+n: Nat, +r: S.Value, +v1: S.Value) -> {model_rebuild(n,r,v1) == I.rebuilt(False{},n,S.Exact{},r) : S.Value}:
  +size = I.sizes(n,S.Exact{},S.member(r,5n),S.word(1024n))
  %Equal.sym(S.Value,Model.repeat0(n,r,v1,S.word(1024n)),size,model_sizes(n,r,v1,S.word(1024n))) :
    {S.bind(_, +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
       S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit))))) == I.rebuilt(False{},n,S.Exact{},r) : S.Value}
  I.bound(size,
    +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
       S.bind(S.member(r,18n), +limit => Model.repeat1(n,r,v1,S.word(1024n),size,S.word(0n),limit)))),
    +size => I.filling(False{},n,S.Exact{},r,size),model_filling(n,r,v1,size))

# The model repeats every loop at most once more than there are types.
def model_whole(+r: S.Value) -> {Model.fn23169(r) == I.whole(False{},S.Exact{},r) : S.Value}:
  +n = S.visits(S.member(r,5n))
  +some = S.binary(S.SignedLt{},S.Exact{},S.length(S.member(r,16n)),S.length(S.member(r,5n)))
  +same = S.binary(S.Eq{},S.Exact{},S.member(r,18n),S.length(S.member(r,5n)))
  %model_rebuilt(n,r,r) : {Model.fn23169(r) ==
    S.seq(r,S.seq(r,S.choose(same,r,S.chain(S.choose(some,_,r), +r => I.adds(False{},n,S.Exact{},r))))) : S.Value}
  %I.chained(S.choose(some,model_rebuild(n,r,r),r),+s => Model.repeat2(n,s,r),+s => I.adds(False{},n,S.Exact{},s),+a => model_adds(n,S.Good{a},r)) :
    {Model.fn23169(r) == S.seq(r,S.seq(r,S.choose(same,r,_))) : S.Value}
  {==}

def modelled(+types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat) ->
  {Model.run(types,buckets,links,count) == I.whole(False{},S.Exact{},I.input(types,buckets,links,count)) : S.Value}:
  model_whole(I.input(types,buckets,links,count))

# The captured program with or without the checks of its calls.
def program(guard: Bool) -> G.Expr:
  match guard:
    case False{}: C.tree()
    case True{}: Q.enforce(C.tree(),Requires.rules())

def captured(guard: Bool, +r: S.Atom, +policy: S.Policy) ->
  {G.eval(program(guard),G.Bind{0n,S.Good{r},G.EmptyEnv{}},policy) == I.whole(guard,policy,S.Good{r}) : S.Value}:
  match guard:
    case False{}: Y.captured(G.EmptyEnv{},0n,False{},r,policy)
    case True{}: Y.captured(G.EmptyEnv{},0n,True{},r,policy)

def record(+types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat) -> S.Atom:
  I.record(types,S.Table{buckets},S.Table{links},S.Word{count})

# Replace the arguments as a whole. Evaluating the loops for a concrete
# record would expand their numerals.
def source(+guard: Bool, +types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat, +policy: S.Policy) ->
  {G.eval(program(guard),C.inputs(types,buckets,links,count),policy) == I.whole(guard,policy,I.input(types,buckets,links,count)) : S.Value}:
  +r : S.Value = S.Good{record(types,buckets,links,count)}
  +env : G.Env = G.Bind{0n,r,G.EmptyEnv{}}
  +given : {env == C.inputs(types,buckets,links,count) : G.Env} = {==}
  +input : {r == I.input(types,buckets,links,count) : S.Value} = {==}
  %given : {G.eval(program(guard),_,policy) == I.whole(guard,policy,I.input(types,buckets,links,count)) : S.Value}
  %input : {G.eval(program(guard),env,policy) == I.whole(guard,policy,_) : S.Value}
  captured(guard,record(types,buckets,links,count),policy)

# The same for a tree that the program reduces to.
def sourced(+guard: Bool, +tree: G.Expr, same: {program(guard) == tree : G.Expr}, +types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat, +policy: S.Policy) ->
  {G.eval(tree,C.inputs(types,buckets,links,count),policy) == I.whole(guard,policy,I.input(types,buckets,links,count)) : S.Value}:
  %same : {G.eval(_,C.inputs(types,buckets,links,count),policy) == I.whole(guard,policy,I.input(types,buckets,links,count)) : S.Value}
  source(guard,types,buckets,links,count,policy)

def translation(+types: List<&2,List<&2,Nat>>, +buckets: List<&2,List<&2,Nat>>, +links: List<&2,List<&2,Nat>>, +count: Nat) ->
  {Model.run(types,buckets,links,count) == G.eval(C.tree(),C.inputs(types,buckets,links,count),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.run(types,buckets,links,count),I.whole(False{},S.Exact{},I.input(types,buckets,links,count)),
    G.eval(C.tree(),C.inputs(types,buckets,links,count),S.Exact{}),modelled(types,buckets,links,count),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(types,buckets,links,count),S.Exact{}),I.whole(False{},S.Exact{},I.input(types,buckets,links,count)),
      sourced(False{},C.tree(),{==},types,buckets,links,count,S.Exact{})))

def L.type_index_sync(types,buckets,links,count,allowed):
  +types = types
  +buckets = buckets
  +links = links
  +count = count
  T.result(Model.run(types,buckets,links,count),types,buckets,links,count,modelled(types,buckets,links,count),allowed)

def L.type_index_chains(types,buckets,links,count,allowed,tidy,after,ran):
  +types = types
  +buckets = buckets
  +links = links
  +count = count
  R.chains(Model.run(types,buckets,links,count),types,buckets,links,count,modelled(types,buckets,links,count),allowed,tidy,after,ran)

def L.type_index_capacity(types,buckets,links,count,allowed,new,few,after,ran):
  +types = types
  +buckets = buckets
  +links = links
  +count = count
  R.space(Model.run(types,buckets,links,count),types,buckets,links,count,modelled(types,buckets,links,count),allowed,new,few,after,ran)

def Safety.total(types,buckets,links,count,allowed):
  +types = types
  +buckets = buckets
  +links = links
  +count = count
  T.answer(Model.run(types,buckets,links,count),types,buckets,links,count,modelled(types,buckets,links,count),allowed)

def Safety.satisfiable():
  ([],([],([],(0n,{==}))))

# Every call of type_link meets its condition.
def Safety.calls(types,buckets,links,count,allowed):
  +types = types
  +buckets = buckets
  +links = links
  +count = count
  +allowed = allowed
  %Equal.sym(S.Value,G.eval(Q.enforce(C.tree(),Requires.rules()),C.inputs(types,buckets,links,count),S.Exact{}),I.whole(True{},S.Exact{},I.input(types,buckets,links,count)),
      sourced(True{},Q.enforce(C.tree(),Requires.rules()),{==},types,buckets,links,count,S.Exact{})) :
    {_ == G.eval(C.tree(),C.inputs(types,buckets,links,count),S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(types,buckets,links,count),S.Exact{}),I.whole(False{},S.Exact{},I.input(types,buckets,links,count)),
      sourced(False{},C.tree(),{==},types,buckets,links,count,S.Exact{})) :
    {I.whole(True{},S.Exact{},I.input(types,buckets,links,count)) == _ : S.Value}
  T.guarded(types,buckets,links,count,allowed)
