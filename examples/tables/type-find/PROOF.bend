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
import ./TypeSyncSource.bend as Y
import ./Bits.bend as B
import ./Bucket.bend as K
import ./Mix.bend as X
import ./TypeFind.bend as F
import ./TypeHash.bend as Hash
import ./TypeSync.bend as TS

def model_sizes(n: Nat, +r: S.Value, +v1: S.Value, +x: S.Value) -> {Model.repeat0in2(n,r,v1,x) == I.sizes(n,S.Exact{},S.member(r,5n),x) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      I.step(S.binary(S.SignedLt{},S.Exact{},x,S.binary(S.SignedMul{False{}},S.Exact{},S.word(2n),S.length(S.member(r,5n)))),
        S.binary(S.ShiftLeft{64n},S.Exact{},x,S.word(1n)),x,+x => Model.repeat0in2(n,r,v1,x),+x => I.sizes(n,S.Exact{},S.member(r,5n),x),
        +a => model_sizes(n,r,v1,S.Good{a}))

def model_relinks(n: Nat, +r: S.Value, +v1: S.Value, +v2: S.Value, +v3: S.Value, +i: S.Value, +limit: S.Value) ->
  {Model.repeat1in2(n,r,v1,v2,v3,i,limit) == I.relinks(False{},n,S.Exact{},r,i,limit) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      +j = I.next(S.Exact{},i)
      I.step(S.binary(S.SignedLt{},S.Exact{},i,limit),I.link(False{},S.Exact{},r,i),r,
        +r => S.bind(j, +i => Model.repeat1in2(n,r,v1,v2,v3,i,limit)),+r => S.bind(j, +i => I.relinks(False{},n,S.Exact{},r,i,limit)),
        +a => I.bound(j,+i => Model.repeat1in2(n,S.Good{a},v1,v2,v3,i,limit),+i => I.relinks(False{},n,S.Exact{},S.Good{a},i,limit),
          model_relinks(n,S.Good{a},v1,v2,v3,j,limit)))

def model_adds(n: Nat, +r: S.Value, +v1: S.Value) -> {Model.repeat2in2(n,r,v1) == I.adds(False{},n,S.Exact{},r) : S.Value}:
  match n:
    case 0n: {==}
    case 1n++n:
      I.step(S.binary(S.SignedLt{},S.Exact{},S.member(r,18n),S.length(S.member(r,5n))),I.added(False{},S.Exact{},r),r,
        +r => Model.repeat2in2(n,r,v1),+r => I.adds(False{},n,S.Exact{},r),+a => model_adds(n,S.Good{a},v1))

def model_filling(+n: Nat, +r: S.Value, +v1: S.Value, +size: S.Value) ->
  {S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
     S.bind(S.member(r,18n), +limit => Model.repeat1in2(n,r,v1,S.word(1024n),size,S.word(0n),limit)))) == I.filling(False{},n,S.Exact{},r,size) : S.Value}:
  I.chained(I.cleared(r),
    +r => S.chain(I.refilled(r,size), +r => S.bind(S.member(r,18n), +limit => Model.repeat1in2(n,r,v1,S.word(1024n),size,S.word(0n),limit))),
    +r => S.chain(I.refilled(r,size), +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},n,S.Exact{},r,S.word(0n),limit))),
    +a => I.chained(I.refilled(S.Good{a},size),
      +r => S.bind(S.member(r,18n), +limit => Model.repeat1in2(n,r,v1,S.word(1024n),size,S.word(0n),limit)),
      +r => S.bind(S.member(r,18n), +limit => I.relinks(False{},n,S.Exact{},r,S.word(0n),limit)),
      +b => I.bound(S.member(S.Good{b},18n),+limit => Model.repeat1in2(n,S.Good{b},v1,S.word(1024n),size,S.word(0n),limit),
        +limit => I.relinks(False{},n,S.Exact{},S.Good{b},S.word(0n),limit),
        model_relinks(n,S.Good{b},v1,S.word(1024n),size,S.word(0n),S.member(S.Good{b},18n)))))

def model_rebuild(+n: Nat, +r: S.Value, +v1: S.Value) -> S.Value:
  S.bind(Model.repeat0in2(n,r,v1,S.word(1024n)), +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
    S.bind(S.member(r,18n), +limit => Model.repeat1in2(n,r,v1,S.word(1024n),size,S.word(0n),limit)))))

def model_rebuilt(+n: Nat, +r: S.Value, +v1: S.Value) -> {model_rebuild(n,r,v1) == I.rebuilt(False{},n,S.Exact{},r) : S.Value}:
  +size = I.sizes(n,S.Exact{},S.member(r,5n),S.word(1024n))
  %Equal.sym(S.Value,Model.repeat0in2(n,r,v1,S.word(1024n)),size,model_sizes(n,r,v1,S.word(1024n))) :
    {S.bind(_, +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
       S.bind(S.member(r,18n), +limit => Model.repeat1in2(n,r,v1,S.word(1024n),size,S.word(0n),limit))))) == I.rebuilt(False{},n,S.Exact{},r) : S.Value}
  I.bound(size,
    +size => S.chain(I.cleared(r), +r => S.chain(I.refilled(r,size), +r =>
       S.bind(S.member(r,18n), +limit => Model.repeat1in2(n,r,v1,S.word(1024n),size,S.word(0n),limit)))),
    +size => I.filling(False{},n,S.Exact{},r,size),model_filling(n,r,v1,size))

# The model repeats every loop at most once more than there are types.
def model_whole(+r: S.Value) -> {Model.fn23169(r) == I.whole(False{},S.Exact{},r) : S.Value}:
  +n = S.visits(S.member(r,5n))
  +some = S.binary(S.SignedLt{},S.Exact{},S.length(S.member(r,16n)),S.length(S.member(r,5n)))
  +same = S.binary(S.Eq{},S.Exact{},S.member(r,18n),S.length(S.member(r,5n)))
  %model_rebuilt(n,r,r) : {Model.fn23169(r) ==
    S.seq(r,S.seq(r,S.choose(same,r,S.chain(S.choose(some,_,r), +r => I.adds(False{},n,S.Exact{},r))))) : S.Value}
  %I.chained(S.choose(some,model_rebuild(n,r,r),r),+s => Model.repeat2in2(n,s,r),+s => I.adds(False{},n,S.Exact{},s),+a => model_adds(n,S.Good{a},r)) :
    {Model.fn23169(r) == S.seq(r,S.seq(r,S.choose(same,r,_))) : S.Value}
  {==}

def hash(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) -> S.Value:
  Model.fn22889(S.word(k),S.word(e),S.word(c),S.word(f),S.word(d))

def modelled(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) ->
  {Model.run(t,a,b,n,k,e,c,f,d) == F.finding(False{},S.Exact{},hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),I.input(t,a,b,n)) : S.Value}:
  %model_whole(I.input(t,a,b,n)) : {Model.run(t,a,b,n,k,e,c,f,d) == S.chain(_, +s => F.answer(S.Exact{},hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),s)) : S.Value}
  {==}

# The captured program with or without the checks of its calls.
def program(guard: Bool) -> G.Expr:
  match guard:
    case False{}: C.tree()
    case True{}: Q.enforce(C.tree(),Requires.rules())

# The entry around an update p.
def around(+p: G.Expr) -> G.Expr:
  G.Block{G.Let{0n,G.Call{1n,G.Let{0n,G.Name{0n},p}},
    G.Return{G.Pair{G.Column{G.Member{0n,16n},G.Pair{G.Binary{S.BitAnd{64n},
      G.Call{4n,G.Let{17n,G.Name{1n},G.Let{18n,G.Name{2n},G.Let{19n,G.Name{3n},G.Let{20n,G.Name{4n},G.Let{21n,G.Name{5n},C.body4()}}}}}},
      G.Compute{S.Minus{},False{},G.Length{G.Member{0n,16n}},G.Integer{1n}}},G.Integer{0n}}},G.Name{0n}}}}}

def scope(+r: S.Value, +k: S.Atom, +e: S.Atom, +c: S.Atom, +f: S.Atom, +d: S.Atom) -> G.Env:
  G.Bind{5n,S.Good{d},G.Bind{4n,S.Good{f},G.Bind{3n,S.Good{c},G.Bind{2n,S.Good{e},G.Bind{1n,S.Good{k},G.Bind{0n,r,G.EmptyEnv{}}}}}}}

def key(+policy: S.Policy, +k: S.Atom, +e: S.Atom, +c: S.Atom, +f: S.Atom, +d: S.Atom) -> S.Value:
  I.identity(policy,S.Good{k},S.Good{e},S.Good{c},S.Good{f},S.Good{d})

def opened(+p: G.Expr, +r: S.Value, +k: S.Atom, +e: S.Atom, +c: S.Atom, +f: S.Atom, +d: S.Atom, +policy: S.Policy) ->
  {S.chain(G.execute(G.unfold(16n,False{},G.Let{0n,G.Name{0n},p},scope(r,k,e,c,f,d)),scope(r,k,e,c,f,d),policy),
     +s => F.answer(policy,key(policy,k,e,c,f,d),s)) == G.execute(G.expand(around(p),scope(r,k,e,c,f,d)),scope(r,k,e,c,f,d),policy) : S.Value}:
  {==}

def same_code(guard: Bool) -> {around(Y.checked(1n,guard)) == program(guard) : G.Expr}:
  match guard:
    case False{}: {==}
    case True{}: {==}

def expands(guard: Bool) -> {True{} == G.needs_expansion(around(Y.checked(1n,guard)),True{}) : Bool}:
  match guard:
    case False{}: {==}
    case True{}: {==}

def expanded(+x: G.Expr, +env: G.Env, +policy: S.Policy, many: {True{} == G.needs_expansion(x,True{}) : Bool}) ->
  {G.execute(G.expand(x,env),env,policy) == G.eval(x,env,policy) : S.Value}:
  %many : {G.execute(G.expand(x,env),env,policy) == G.execute(Bool.pick(G.Expr,_,G.expand(x,env),x),env,policy) : S.Value}
  {==}

def ran(+guard: Bool, +r: S.Atom, +k: S.Atom, +e: S.Atom, +c: S.Atom, +f: S.Atom, +d: S.Atom, +policy: S.Policy) ->
  {F.finding(guard,policy,key(policy,k,e,c,f,d),S.Good{r}) == G.eval(program(guard),scope(S.Good{r},k,e,c,f,d),policy) : S.Value}:
  +env = scope(S.Good{r},k,e,c,f,d)
  %same_code(guard) : {F.finding(guard,policy,key(policy,k,e,c,f,d),S.Good{r}) == G.eval(_,env,policy) : S.Value}
  %expanded(around(Y.checked(1n,guard)),env,policy,expands(guard)) : {F.finding(guard,policy,key(policy,k,e,c,f,d),S.Good{r}) == _ : S.Value}
  %opened(Y.checked(1n,guard),S.Good{r},k,e,c,f,d,policy) : {F.finding(guard,policy,key(policy,k,e,c,f,d),S.Good{r}) == _ : S.Value}
  %Y.entered_by(env,1n,guard,r,policy,{==}) : {S.chain(_, +s => F.answer(policy,key(policy,k,e,c,f,d),s)) ==
    S.chain(G.execute(G.unfold(16n,False{},Y.entry(1n,guard),env),env,policy), +s => F.answer(policy,key(policy,k,e,c,f,d),s)) : S.Value}
  {==}

def hashed(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) ->
  {hash(k,e,c,f,d) == S.word(B.half(X.fold([k,e,c,f,Hash.last(Nat.is_eq(k,5n),d,0n)],64n,B.value(K.prime()),29n,B.value(K.seed())))) : S.Value}:
  %Hash.sound(k,e,c,f,d,0n) : {hash(k,e,c,f,d) == _ : S.Value}
  {==}


def L.type_find(t,a,b,n,k,e,c,f,d,allowed):
  +t = t
  +a = a
  +b = b
  +n = n
  +k = k
  +e = e
  +c = c
  +f = f
  +d = d
  F.result(False{},Model.run(t,a,b,n,k,e,c,f,d),hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),
    B.half(X.fold([S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),Hash.last(Nat.is_eq(S.bits64(k),5n),S.bits64(d),0n)],
      64n,B.value(K.prime()),29n,B.value(K.seed()))),
    t,a,b,n,modelled(t,a,b,n,k,e,c,f,d),hashed(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),allowed)

def same_key(+k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) ->
  {key(S.Exact{},S.Word{k},S.Word{e},S.Word{c},S.Word{f},S.Word{d}) == hash(k,e,c,f,d) : S.Value}:
  {==}

def record(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat) -> S.Atom:
  I.record(t,S.Table{a},S.Table{b},S.Word{n})

def sourced(+guard: Bool, +tree: G.Expr, same: {program(guard) == tree : G.Expr}, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat, +policy: S.Policy) ->
  {F.finding(guard,policy,key(policy,S.Word{S.bits64(k)},S.Word{S.bits64(e)},S.Word{S.bits64(c)},S.Word{S.bits64(f)},S.Word{S.bits64(d)}),I.input(t,a,b,n)) == G.eval(tree,C.inputs(t,a,b,n,k,e,c,f,d),policy) : S.Value}:
  %same : {F.finding(guard,policy,key(policy,S.Word{S.bits64(k)},S.Word{S.bits64(e)},S.Word{S.bits64(c)},S.Word{S.bits64(f)},S.Word{S.bits64(d)}),I.input(t,a,b,n)) == G.eval(_,C.inputs(t,a,b,n,k,e,c,f,d),policy) : S.Value}
  ran(guard,record(t,a,b,n),S.Word{S.bits64(k)},S.Word{S.bits64(e)},S.Word{S.bits64(c)},S.Word{S.bits64(f)},S.Word{S.bits64(d)},policy)

def exact(+guard: Bool, +tree: G.Expr, same: {program(guard) == tree : G.Expr}, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) ->
  {F.finding(guard,S.Exact{},hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),I.input(t,a,b,n)) == G.eval(tree,C.inputs(t,a,b,n,k,e,c,f,d),S.Exact{}) : S.Value}:
  %same_key(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)) :
    {F.finding(guard,S.Exact{},_,I.input(t,a,b,n)) == G.eval(tree,C.inputs(t,a,b,n,k,e,c,f,d),S.Exact{}) : S.Value}
  sourced(guard,tree,same,t,a,b,n,k,e,c,f,d,S.Exact{})

def translation(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +k: Nat, +e: Nat, +c: Nat, +f: Nat, +d: Nat) ->
  {Model.run(t,a,b,n,k,e,c,f,d) == G.eval(C.tree(),C.inputs(t,a,b,n,k,e,c,f,d),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.run(t,a,b,n,k,e,c,f,d),F.finding(False{},S.Exact{},hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),I.input(t,a,b,n)),
    G.eval(C.tree(),C.inputs(t,a,b,n,k,e,c,f,d),S.Exact{}),modelled(t,a,b,n,k,e,c,f,d),exact(False{},C.tree(),{==},t,a,b,n,k,e,c,f,d))

def Safety.total(t,a,b,n,k,e,c,f,d,allowed):
  +t = t
  +a = a
  +b = b
  +n = n
  +k = k
  +e = e
  +c = c
  +f = f
  +d = d
  +h = B.half(X.fold([S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),Hash.last(Nat.is_eq(S.bits64(k),5n),S.bits64(d),0n)],
    64n,B.value(K.prime()),29n,B.value(K.seed())))
  F.answered(Model.run(t,a,b,n,k,e,c,f,d),hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),h,t,a,b,n,modelled(t,a,b,n,k,e,c,f,d),hashed(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),allowed)

def Safety.satisfiable():
  ([],([[0n,0n]],([],(0n,(0n,(0n,(0n,(0n,(0n,{==})))))))))

# The call of the update meets its condition, and so do its own calls.
def Safety.calls(t,a,b,n,k,e,c,f,d,allowed):
  +t = t
  +a = a
  +b = b
  +n = n
  +k = k
  +e = e
  +c = c
  +f = f
  +d = d
  +allowed = allowed
  +h = B.half(X.fold([S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),Hash.last(Nat.is_eq(S.bits64(k),5n),S.bits64(d),0n)],
    64n,B.value(K.prime()),29n,B.value(K.seed())))
  +tree = Q.enforce(C.tree(),Requires.rules())
  %exact(True{},tree,{==},t,a,b,n,k,e,c,f,d) : {_ == G.eval(C.tree(),C.inputs(t,a,b,n,k,e,c,f,d),S.Exact{}) : S.Value}
  %exact(False{},C.tree(),{==},t,a,b,n,k,e,c,f,d) : {F.finding(True{},S.Exact{},hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),I.input(t,a,b,n)) == _ : S.Value}
  F.agreed(hash(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),h,t,a,b,n,hashed(S.bits64(k),S.bits64(e),S.bits64(c),S.bits64(f),S.bits64(d)),allowed)
