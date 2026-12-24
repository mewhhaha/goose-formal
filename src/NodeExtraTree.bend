import Base
import ./Capture.bend as C
import ./Goose.bend as G
import ./NodeExtraModel.bend as M
import ./NodeExtraSource.bend as X
import ./ProbeWalk.bend as W
import ./Refine.bend as R
import ./Semantics.bend as S

# The value of a term whose loops are sized in its own environment.
def value(+k: Nat, +scoped: Bool, +e: G.Expr, +env: G.Env) -> S.Value:
  G.execute(G.unfold(1n+k,scoped,e,env),env,S.Exact{})

def loop(n: Nat) -> G.Expr:
  G.walk(n,12n,G.Boolean{True{}},
    G.Let{13n,G.Column{G.Member{6n,6n},G.Pair{G.Name{12n},G.Integer{0n}}},
      G.Binary{S.Or{},G.Binary{S.Eq{},G.Name{13n},G.Integer{0n}},
        G.Binary{S.Eq{},G.Widen32{G.Column{G.Member{6n,8n},G.Pair{
          G.Widen32{G.Compute32{S.Minus{},G.Name{13n},G.Integer{1n}}},G.Integer{0n}}}},G.Name{7n}}}},
    G.Block{G.Return{G.Name{12n}}},
    G.Binary{S.BitAnd{64n},G.Compute{S.Plus{},False{},G.Name{12n},G.Integer{1n}},G.Name{8n}},G.Abort{})

def walked(n: Nat, +env: G.Env, +v: S.Value) ->
  {G.execute(loop(n),G.Bind{12n,v,env},S.Exact{}) == W.walk(n,G.lookup(env,6n),G.lookup(env,7n),G.lookup(env,8n),v,S.Exact{}) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +m = G.lookup(env,8n)
      %walked(k,G.Bind{12n,v,env},W.step(m,v,S.Exact{})) :
        {G.execute(loop(1n+k),G.Bind{12n,v,env},S.Exact{}) == W.round(G.lookup(env,6n),G.lookup(env,7n),m,v,S.Exact{},_) : S.Value}
      {==}

def body(checked: Bool) -> G.Expr:
  match checked:
    case False{}: C.body1()
    case True{}: G.If{G.OpenTable{6n,6n,6n,8n},C.body1(),G.Abort{}}

def call(+checked: Bool, +key: G.Expr) -> G.Expr:
  G.Call{1n,G.Let{6n,G.Name{0n},G.Let{7n,key,body(checked)}}}

def frame(+env: G.Env, +key: S.Value) -> G.Env:
  G.Bind{7n,key,G.Bind{6n,G.lookup(env,0n),env}}

def found(+n: Nat, +env: G.Env, +key: S.Value) ->
  {G.execute(loop(n),G.Bind{12n,M.hash(key,M.mask(G.lookup(env,0n))),G.Bind{8n,M.mask(G.lookup(env,0n)),frame(env,key)}},S.Exact{}) ==
   W.walk(n,G.lookup(env,0n),key,M.mask(G.lookup(env,0n)),M.hash(key,M.mask(G.lookup(env,0n))),S.Exact{}) : S.Value}:
  walked(n,G.Bind{8n,M.mask(G.lookup(env,0n)),frame(env,key)},M.hash(key,M.mask(G.lookup(env,0n))))

# A key that has no loop of its own.
def named_key(which: Bool) -> G.Expr:
  match which:
    case True{}: G.Name{1n}
    case False{}: G.Widen32{G.Member{4n,0n}}

def given(which: Bool, +env: G.Env) -> S.Value:
  match which:
    case True{}: G.lookup(env,1n)
    case False{}: S.widen32(S.member(G.lookup(env,4n),0n))

def probed(scoped: Bool, +k: Nat, checked: Bool, which: Bool, +env: G.Env) ->
  {value(k,scoped,call(checked,named_key(which)),env) == M.probe(checked,G.lookup(env,0n),given(which,env)) : S.Value}:
  match scoped checked which:
    case False{} False{} True{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = G.lookup(env,1n)
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,False{},call(False{},named_key(True{})),env) == S.seq(r,S.seq(key,S.seq(m,S.seq(M.hash(key,m),_)))) : S.Value}
      {==}
    case False{} True{} True{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = G.lookup(env,1n)
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,False{},call(True{},named_key(True{})),env) == S.seq(r,S.seq(key,M.allowed(True{},r,S.seq(m,S.seq(M.hash(key,m),_))))) : S.Value}
      {==}
    case True{} False{} True{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = G.lookup(env,1n)
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,True{},call(False{},named_key(True{})),env) == S.seq(r,S.seq(key,S.seq(m,S.seq(M.hash(key,m),_)))) : S.Value}
      {==}
    case True{} True{} True{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = G.lookup(env,1n)
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,True{},call(True{},named_key(True{})),env) == S.seq(r,S.seq(key,M.allowed(True{},r,S.seq(m,S.seq(M.hash(key,m),_))))) : S.Value}
      {==}
    case False{} False{} False{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = S.widen32(S.member(G.lookup(env,4n),0n))
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,False{},call(False{},named_key(False{})),env) == S.seq(r,S.seq(key,S.seq(m,S.seq(M.hash(key,m),_)))) : S.Value}
      {==}
    case False{} True{} False{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = S.widen32(S.member(G.lookup(env,4n),0n))
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,False{},call(True{},named_key(False{})),env) == S.seq(r,S.seq(key,M.allowed(True{},r,S.seq(m,S.seq(M.hash(key,m),_))))) : S.Value}
      {==}
    case True{} False{} False{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = S.widen32(S.member(G.lookup(env,4n),0n))
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,True{},call(False{},named_key(False{})),env) == S.seq(r,S.seq(key,S.seq(m,S.seq(M.hash(key,m),_)))) : S.Value}
      {==}
    case True{} True{} False{}:
      +r = G.lookup(env,0n)
      +m = M.mask(r)
      +key = S.widen32(S.member(G.lookup(env,4n),0n))
      %found(S.visits(S.member(r,6n)),env,key) : {value(k,True{},call(True{},named_key(False{})),env) == S.seq(r,S.seq(key,M.allowed(True{},r,S.seq(m,S.seq(M.hash(key,m),_))))) : S.Value}
      {==}

# Size the rest of a block with the value of its first binding. A sized
# value differs from the exact one only where the exact one faults.
def staged(refresh: Bool, +sized: S.Value, v: S.Value, fine: R.Refines(v,sized), -f: @+w:S.Value -> @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value,
           same: @+a:S.Atom -> {f(S.Good{a},S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.stage(refresh,v,+v => f(sized,v)) == S.stage(refresh,v,g) : S.Value}:
  match refresh v:
    case True{} S.Fault{}: {==}
    case False{} S.Fault{}: {==}
    case True{} S.Good{+a}: %fine : {f(_,S.Good{a}) == g(S.Good{a}) : S.Value} same(a)
    case False{} S.Good{+a}: %fine : {f(_,S.Good{a}) == g(S.Good{a}) : S.Value} same(a)

def bound(+refresh: Bool, +k: Nat, +scoped: Bool, +slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, -g: @+v:S.Value -> S.Value,
          same: @+a:S.Atom -> {value(k,scoped,rest,G.Bind{slot,S.Good{a},env}) == g(S.Good{a}) : S.Value}) ->
  {S.stage(refresh,G.execute(x,env,S.Exact{}),+v => G.execute(G.unfold(1n+k,scoped,rest,G.extend_scope(slot,x,env)),G.Bind{slot,v,env},S.Exact{})) ==
   S.stage(refresh,G.execute(x,env,S.Exact{}),g) : S.Value}:
  staged(refresh,G.execute(x,env,S.Modulo{0n}),G.execute(x,env,S.Exact{}),R.execute_simulation(x,env,0n),
    +w => +v => G.execute(G.unfold(1n+k,scoped,rest,G.Bind{slot,w,env}),G.Bind{slot,v,env},S.Exact{}),g,same)

def table(field: Nat) -> G.Expr:
  G.Member{0n,field}

def number(row: Nat) -> G.Expr:
  G.Cast32{G.Compute{S.Plus{},False{},G.Name{row},G.Integer{1n}}}

def store(at: G.Expr, +field: Nat, row: Nat) -> G.Expr:
  G.Share{G.Update{0n,field,G.Revise{table(field),G.Pair{at,G.Pair{G.Integer{0n},number(row)}}}}}

def gate() -> G.Expr:
  G.Binary{S.SignedLt{},G.Name{5n},G.Length{table(8n)}}

def next() -> G.Expr:
  G.Compute{S.Plus{},False{},G.Name{5n},G.Integer{1n}}

def visit(+checked: Bool) -> G.Expr:
  G.Let{0n,G.Share{G.If{G.Binary{S.SignedLt32{},G.Member{4n,0n},G.Integer{0n}},
    G.Let{0n,store(call(checked,named_key(False{})),6n,5n),G.Name{0n}},G.Name{0n}}},G.Name{0n}}

def step(+checked: Bool) -> G.Expr:
  G.Let{4n,G.Index{table(8n),G.Name{5n}},visit(checked)}

def visited(+k: Nat, checked: Bool, +env: G.Env) ->
  {value(k,True{},visit(checked),env) == M.entered(checked,G.lookup(env,0n),G.lookup(env,4n),G.lookup(env,5n)) : S.Value}:
  +r = G.lookup(env,0n)
  +row = G.lookup(env,4n)
  %probed(True{},k,checked,False{},env) : {value(k,True{},visit(checked),env) ==
    S.chain(S.choose(M.negative(row),S.chain(M.store(r,6n,_,G.lookup(env,5n)),+r => r),r),+r => r) : S.Value}
  {==}

def stepped(+k: Nat, +checked: Bool, +env: G.Env) ->
  {value(k,True{},step(checked),env) == S.bind(S.apply(~S.index,S.member(G.lookup(env,0n),8n),G.lookup(env,5n)),+row => M.entered(checked,G.lookup(env,0n),row,G.lookup(env,5n))) : S.Value}:
  bound(False{},k,True{},4n,G.Index{table(8n),G.Name{5n}},visit(checked),env,+row => M.entered(checked,G.lookup(env,0n),row,G.lookup(env,5n)),
    +a => visited(k,checked,G.Bind{4n,S.Good{a},env}))

def passed(n: Nat, +k: Nat, +checked: Bool, +env: G.Env) ->
  {value(k,True{},G.passes(n,0n,5n,gate(),step(checked),next()),env) == M.rounds(n,checked,G.lookup(env,0n),G.lookup(env,5n)) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +j:
      +r = G.lookup(env,0n)
      +i = G.lookup(env,5n)
      +rest = G.passes(j,0n,5n,gate(),step(checked),next())
      +x = G.unfold(1n+k,True{},step(checked),env)
      X.picked(M.remaining(r,i),value(k,True{},G.Let{0n,G.Share{step(checked)},G.Let{5n,next(),rest}},env),
        S.chain(S.bind(S.apply(~S.index,S.member(r,8n),i),+row => M.entered(checked,r,row,i)),+r => S.bind(M.following(i),+i => M.rounds(j,checked,r,i))),r,
        Equal.trans(S.Value,value(k,True{},G.Let{0n,G.Share{step(checked)},G.Let{5n,next(),rest}},env),
          S.chain(value(k,True{},step(checked),env),+r => S.bind(M.following(i),+i => M.rounds(j,checked,r,i))),
          S.chain(S.bind(S.apply(~S.index,S.member(r,8n),i),+row => M.entered(checked,r,row,i)),+r => S.bind(M.following(i),+i => M.rounds(j,checked,r,i))),
          bound(True{},k,True{},0n,G.Share{x},G.Let{5n,next(),rest},env,+r => S.bind(M.following(i),+i => M.rounds(j,checked,r,i)),
            +a => bound(False{},k,True{},5n,next(),rest,G.Bind{0n,S.Good{a},env},+i => M.rounds(j,checked,S.Good{a},i),
              +b => passed(j,k,checked,G.Bind{5n,S.Good{b},G.Bind{0n,S.Good{a},env}}))),
          %stepped(k,checked,env) : {S.chain(value(k,True{},step(checked),env),+r => S.bind(M.following(i),+i => M.rounds(j,checked,r,i))) ==
            S.chain(_,+r => S.bind(M.following(i),+i => M.rounds(j,checked,r,i))) : S.Value} {==}))

def zero() -> G.Expr:
  G.RowCell{G.Integer{0n},G.EmptyRow{}}

def enlarge(+field: Nat, +size: G.Expr) -> G.Expr:
  G.Share{G.If{G.Binary{S.SignedLt{},G.Length{table(field)},size},G.Update{0n,field,G.Resize{table(field),G.Pair{size,zero()}}},G.Name{0n}}}

def clear() -> G.Expr:
  G.Share{G.If{G.Binary{S.SignedLt{},G.Integer{0n},G.Length{table(6n)}},
    G.Update{0n,6n,G.Resize{G.Clear{table(6n)},G.Pair{G.Length{table(6n)},zero()}}},G.Name{0n}}}

def twice(+field: Nat) -> G.Expr:
  G.Binary{S.SignedMul{False{}},G.Length{table(field)},G.Integer{2n}}

def size() -> G.Expr:
  G.If{G.Binary{S.Eq{},G.Length{table(6n)},G.Integer{0n}},G.Block{G.Integer{32n}},G.Block{twice(6n)}}

def refill(+checked: Bool) -> G.Expr:
  G.Let{0n,G.Share{G.Let{5n,G.Integer{0n},G.Passes{0n,0n,8n,5n,gate(),step(checked),next()}}},G.Name{0n}}

def rebuild(+checked: Bool) -> G.Expr:
  G.Let{2n,size(),G.Let{0n,clear(),G.Let{0n,enlarge(6n,G.Name{2n}),refill(checked)}}}

def append() -> G.Expr:
  G.Share{G.Update{0n,8n,G.PushRow{table(8n),G.RowCell{G.Cast32{G.Name{1n}},G.RowCell{G.MaskWord{32n},G.RowCell{G.MaskWord{32n},
    G.RowCell{G.MaskWord{32n},G.RowCell{G.MaskWord{32n},G.RowCell{G.MaskWord{32n},G.RowCell{G.MaskWord{64n},G.EmptyRow{}}}}}}}}}}}

def answer(+row: Nat) -> G.Expr:
  G.Return{G.Pair{G.Name{row},G.Name{0n}}}

def record(+checked: Bool) -> G.Expr:
  G.Let{14n,G.Length{table(8n)},G.Let{0n,store(call(checked,named_key(True{})),6n,14n),G.Let{0n,append(),
    G.Let{0n,G.Share{G.Update{0n,9n,G.Compute{S.Plus{},False{},table(9n),G.Integer{1n}}}},answer(14n)}}}}

def crowded() -> G.Expr:
  G.Binary{S.SignedGe{},G.Binary{S.SignedMul{False{}},table(9n),G.Integer{2n}},G.Length{table(6n)}}

def insert(+checked: Bool) -> G.Expr:
  G.Let{0n,G.Share{G.If{crowded(),rebuild(checked),G.Name{0n}}},record(checked)}

def known(+entry: Nat, new: G.Expr) -> G.Expr:
  G.If{G.Binary{S.Ne{},G.Name{entry},G.Integer{0n}},
    G.Return{G.Pair{G.Widen32{G.Compute32{S.Minus{},G.Name{entry},G.Integer{1n}}},G.Name{0n}}},new}

def hash(+checked: Bool) -> G.Expr:
  G.If{G.Binary{S.SignedGt{},G.Length{table(6n)},G.Integer{0n}},
    G.Let{15n,G.Column{table(6n),G.Pair{call(checked,named_key(True{})),G.Integer{0n}}},known(15n,insert(checked))},
    insert(checked)}

def place() -> G.Expr:
  G.Let{16n,G.Length{table(8n)},G.Let{0n,store(G.Name{1n},7n,16n),G.Let{0n,append(),answer(16n)}}}

def widen(+test: G.Expr, +x: G.Expr, rest: G.Expr) -> G.Expr:
  G.Let{18n,G.If{test,x,G.Name{18n}},rest}

def index() -> G.Expr:
  G.If{G.Binary{S.SignedLt{},G.Name{1n},G.Length{table(7n)}},
    G.Let{17n,G.Column{table(7n),G.Pair{G.Name{1n},G.Integer{0n}}},known(17n,place())},
    G.Let{18n,G.Length{table(4n)},
      widen(G.Binary{S.SignedLe{},G.Name{18n},G.Name{1n}},G.Compute{S.Plus{},False{},G.Name{1n},G.Integer{1n}},
      widen(G.Binary{S.SignedLt{},G.Name{18n},twice(7n)},twice(7n),
      widen(G.Binary{S.SignedLt{},G.Name{18n},G.Integer{64n}},G.Integer{64n},
        G.Let{0n,enlarge(7n,G.Name{18n}),place()})))}}

# The captured program with or without the test at each search.
def tree(+checked: Bool) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedGe{},G.Name{1n},G.Integer{0n}},index(),hash(checked)}}

def captured() -> {C.tree() == tree(False{}) : G.Expr}:
  {==}

# A block with a loop is sized in the scope of each of its bindings.
def sized(+k: Nat, +slot: Nat, +x: G.Expr, +rest: G.Expr, +env: G.Env, -g: @+v:S.Value -> S.Value,
          loops: {Bool.or(False{},G.needs_expansion(rest,False{})) == True{} : Bool},
          same: @+a:S.Atom -> {value(k,False{},rest,G.Bind{slot,S.Good{a},env}) == g(S.Good{a}) : S.Value}) ->
  {value(k,False{},G.Let{slot,x,rest},env) == S.stage(G.replaces(slot,G.unfold(1n+k,False{},x,env)),value(k,False{},x,env),g) : S.Value}:
  +y = G.unfold(1n+k,False{},x,env)
  %Equal.sym(Bool,Bool.or(False{},G.needs_expansion(rest,False{})),True{},loops) :
    {G.execute(G.Let{slot,y,Bool.pick(G.Expr,_,G.unfold(1n+k,False{},rest,G.extend_scope(slot,y,env)),G.unfold(1n+k,False{},rest,env))},env,S.Exact{}) ==
     S.stage(G.replaces(slot,y),value(k,False{},x,env),g) : S.Value}
  bound(G.replaces(slot,y),k,False{},slot,y,rest,env,g,same)

def Loops(+x: G.Expr) -> Data:
  {Bool.or(False{},G.needs_expansion(x,False{})) == True{} : Bool}

def refill_loops(checked: Bool) -> Loops(refill(checked)):
  match checked:
    case False{}: {==}
    case True{}: {==}

def fill_loops(checked: Bool) -> Loops(G.Let{0n,enlarge(6n,G.Name{2n}),refill(checked)}):
  match checked:
    case False{}: {==}
    case True{}: {==}

def clear_loops(checked: Bool) -> Loops(G.Let{0n,clear(),G.Let{0n,enlarge(6n,G.Name{2n}),refill(checked)}}):
  match checked:
    case False{}: {==}
    case True{}: {==}

def refilled(+k: Nat, checked: Bool, +env: G.Env) ->
  {value(1n+k,False{},refill(checked),env) == M.refilled(checked,G.lookup(env,0n)) : S.Value}:
  match checked:
    case False{}:
      %passed(S.visits(S.member(G.lookup(env,0n),8n)),k,False{},G.Bind{5n,S.word(0n),env}) : {value(1n+k,False{},refill(False{}),env) == S.chain(_,+r => r) : S.Value}
      {==}
    case True{}:
      %passed(S.visits(S.member(G.lookup(env,0n),8n)),k,True{},G.Bind{5n,S.word(0n),env}) : {value(1n+k,False{},refill(True{}),env) == S.chain(_,+r => r) : S.Value}
      {==}

def rebuilt(+k: Nat, +checked: Bool, +env: G.Env) ->
  {value(1n+k,False{},rebuild(checked),env) == M.rebuilt(checked,G.lookup(env,0n)) : S.Value}:
  +r = G.lookup(env,0n)
  sized(1n+k,2n,size(),G.Let{0n,clear(),G.Let{0n,enlarge(6n,G.Name{2n}),refill(checked)}},env,
    +size => S.chain(M.cleared(r),+r => S.chain(M.larger(r,6n,size),+r => M.refilled(checked,r))),clear_loops(checked),
    +s => sized(1n+k,0n,clear(),G.Let{0n,enlarge(6n,G.Name{2n}),refill(checked)},G.Bind{2n,S.Good{s},env},
      +r => S.chain(M.larger(r,6n,S.Good{s}),+r => M.refilled(checked,r)),fill_loops(checked),
      +a => sized(1n+k,0n,enlarge(6n,G.Name{2n}),refill(checked),G.Bind{0n,S.Good{a},G.Bind{2n,S.Good{s},env}},
        +r => M.refilled(checked,r),refill_loops(checked),
        +b => refilled(k,checked,G.Bind{0n,S.Good{b},G.Bind{0n,S.Good{a},G.Bind{2n,S.Good{s},env}}}))))

def record_loops(checked: Bool) -> Loops(record(checked)):
  match checked:
    case False{}: {==}
    case True{}: {==}

def insert_loops(checked: Bool) -> Loops(known(15n,insert(checked))):
  match checked:
    case False{}: {==}
    case True{}: {==}

def recorded(+k: Nat, checked: Bool, +env: G.Env) ->
  {value(k,False{},record(checked),env) == M.recorded(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,1n)) : S.Value}:
  match checked:
    case False{}:
      %probed(False{},k,False{},True{},G.Bind{14n,S.length(S.member(G.lookup(env,0n),8n)),env}) :
        {value(k,False{},record(False{}),env) == S.bind(S.length(S.member(G.lookup(env,0n),8n)),+row => S.chain(M.store(G.lookup(env,0n),6n,_,row),+r =>
          S.chain(M.append(r,G.lookup(env,1n)),+r => S.chain(M.counted(r),+r => M.finished(row,r))))) : S.Value}
      {==}
    case True{}:
      %probed(False{},k,True{},True{},G.Bind{14n,S.length(S.member(G.lookup(env,0n),8n)),env}) :
        {value(k,False{},record(True{}),env) == S.bind(S.length(S.member(G.lookup(env,0n),8n)),+row => S.chain(M.store(G.lookup(env,0n),6n,_,row),+r =>
          S.chain(M.append(r,G.lookup(env,1n)),+r => S.chain(M.counted(r),+r => M.finished(row,r))))) : S.Value}
      {==}

def inserted(+k: Nat, +checked: Bool, +env: G.Env) ->
  {value(1n+k,False{},insert(checked),env) == M.inserted(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,1n)) : S.Value}:
  +r = G.lookup(env,0n)
  +id = G.lookup(env,1n)
  %rebuilt(k,checked,env) : {value(1n+k,False{},insert(checked),env) == S.chain(S.choose(M.crowded(r),_,r),+r => M.recorded(checked,r,id,id)) : S.Value}
  sized(1n+k,0n,G.Share{G.If{crowded(),rebuild(checked),G.Name{0n}}},record(checked),env,+r => M.recorded(checked,r,id,id),record_loops(checked),
    +a => recorded(1n+k,checked,G.Bind{0n,S.Good{a},env}))

def looked(+k: Nat, +checked: Bool, +env: G.Env) ->
  {value(1n+k,False{},G.Column{table(6n),G.Pair{call(checked,named_key(True{})),G.Integer{0n}}},env) ==
   S.apply(~S.column,S.member(G.lookup(env,0n),6n),S.apply(~S.pair,M.probe(checked,G.lookup(env,0n),G.lookup(env,1n)),S.word(0n))) : S.Value}:
  %probed(False{},1n+k,checked,True{},env) : {value(1n+k,False{},G.Column{table(6n),G.Pair{call(checked,named_key(True{})),G.Integer{0n}}},env) ==
    S.apply(~S.column,S.member(G.lookup(env,0n),6n),S.apply(~S.pair,_,S.word(0n))) : S.Value}
  {==}

def entry(+k: Nat, +checked: Bool, +env: G.Env, +a: S.Atom) ->
  {value(1n+k,False{},known(15n,insert(checked)),G.Bind{15n,S.Good{a},env}) ==
   M.known(S.Good{a},G.lookup(env,0n),M.inserted(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,1n))) : S.Value}:
  %inserted(k,checked,G.Bind{15n,S.Good{a},env}) : {value(1n+k,False{},known(15n,insert(checked)),G.Bind{15n,S.Good{a},env}) == M.known(S.Good{a},G.lookup(env,0n),_) : S.Value}
  {==}

def searched(+k: Nat, +checked: Bool, +env: G.Env) ->
  {value(1n+k,False{},G.Let{15n,G.Column{table(6n),G.Pair{call(checked,named_key(True{})),G.Integer{0n}}},known(15n,insert(checked))},env) ==
   S.bind(S.apply(~S.column,S.member(G.lookup(env,0n),6n),S.apply(~S.pair,M.probe(checked,G.lookup(env,0n),G.lookup(env,1n)),S.word(0n))),
     +entry => M.known(entry,G.lookup(env,0n),M.inserted(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,1n)))) : S.Value}:
  +x : G.Expr = G.Column{table(6n),G.Pair{call(checked,named_key(True{})),G.Integer{0n}}}
  %looked(k,checked,env) : {value(1n+k,False{},G.Let{15n,x,known(15n,insert(checked))},env) ==
    S.bind(_,+entry => M.known(entry,G.lookup(env,0n),M.inserted(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,1n)))) : S.Value}
  sized(1n+k,15n,x,known(15n,insert(checked)),env,+entry => M.known(entry,G.lookup(env,0n),M.inserted(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,1n))),
    insert_loops(checked),+a => entry(k,checked,env,a))

def hashed(+k: Nat, +checked: Bool, +env: G.Env) ->
  {value(1n+k,False{},hash(checked),env) == M.hashed(checked,G.lookup(env,0n),G.lookup(env,1n),G.lookup(env,1n)) : S.Value}:
  +r = G.lookup(env,0n)
  +id = G.lookup(env,1n)
  +gt = S.binary(S.SignedGt{},S.Exact{},S.length(S.member(r,6n)),S.word(0n))
  %searched(k,checked,env) : {value(1n+k,False{},hash(checked),env) == S.choose(gt,_,M.inserted(checked,r,id,id)) : S.Value}
  %inserted(k,checked,env) : {value(1n+k,False{},hash(checked),env) ==
    S.choose(gt,value(1n+k,False{},G.Let{15n,G.Column{table(6n),G.Pair{call(checked,named_key(True{})),G.Integer{0n}}},known(15n,insert(checked))},env),_) : S.Value}
  {==}

def indexed(+k: Nat, +env: G.Env) -> {value(k,False{},index(),env) == M.indexed(G.lookup(env,0n),G.lookup(env,1n)) : S.Value}:
  {==}

# Both sides stay names in this step, or the kernel unfolds them again.
def sides(+k: Nat, +yes: G.Expr, +no: G.Expr, +r: S.Value, +id: S.Value) ->
  {value(k,False{},G.Block{G.If{G.Binary{S.SignedGe{},G.Name{1n},G.Integer{0n}},yes,no}},G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}) ==
    S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),value(k,False{},yes,G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}),value(k,False{},no,G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}})) : S.Value}:
  {==}

def direct(+k: Nat, +env: G.Env, +r: S.Value, +id: S.Value, first: {G.lookup(env,0n) == r : S.Value}, second: {G.lookup(env,1n) == id : S.Value}) ->
  {value(k,False{},index(),env) == M.indexed(r,id) : S.Value}:
  %first : {value(k,False{},index(),env) == M.indexed(_,id) : S.Value}
  %second : {value(k,False{},index(),env) == M.indexed(G.lookup(env,0n),_) : S.Value}
  indexed(k,env)

def other(+k: Nat, +checked: Bool, +env: G.Env, +r: S.Value, +id: S.Value, first: {G.lookup(env,0n) == r : S.Value}, second: {G.lookup(env,1n) == id : S.Value}) ->
  {value(1n+k,False{},hash(checked),env) == M.hashed(checked,r,id,id) : S.Value}:
  %first : {value(1n+k,False{},hash(checked),env) == M.hashed(checked,_,id,id) : S.Value}
  %second : {value(1n+k,False{},hash(checked),env) == M.hashed(checked,G.lookup(env,0n),_,_) : S.Value}
  hashed(k,checked,env)

def shape(+checked: Bool) -> {G.Block{G.If{G.Binary{S.SignedGe{},G.Name{1n},G.Integer{0n}},index(),hash(checked)}} == tree(checked) : G.Expr}:
  {==}

# The captured program computes what the shared program computes.
def evaluated(+k: Nat, +checked: Bool, +r: S.Value, +id: S.Value) ->
  {value(1n+k,False{},tree(checked),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}) == S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),M.indexed(r,id),M.hashed(checked,r,id,id)) : S.Value}:
  %shape(checked) : {value(1n+k,False{},_,G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}) == S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),M.indexed(r,id),M.hashed(checked,r,id,id)) : S.Value}
  %direct(1n+k,G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}},r,id,{==},{==}) :
    {value(1n+k,False{},G.Block{G.If{G.Binary{S.SignedGe{},G.Name{1n},G.Integer{0n}},index(),hash(checked)}},G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}) == S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),_,M.hashed(checked,r,id,id)) : S.Value}
  %other(k,checked,G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}},r,id,{==},{==}) :
    {value(1n+k,False{},G.Block{G.If{G.Binary{S.SignedGe{},G.Name{1n},G.Integer{0n}},index(),hash(checked)}},G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}) == S.choose(S.binary(S.SignedGe{},S.Exact{},id,S.word(0n)),value(1n+k,False{},index(),G.Bind{1n,id,G.Bind{0n,r,G.EmptyEnv{}}}),_) : S.Value}
  sides(1n+k,index(),hash(checked),r,id)
