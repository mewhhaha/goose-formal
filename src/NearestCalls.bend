import Base
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Goose.bend as G
import ./LoopAgreement.bend as Agreement
import ./Nearest.bend as N
import ./Requires.bend as R
import ./Semantics.bend as S

# The exact same entry walk occurs at the outer boundary and inside
# the call. The latter uses slots 3..5, with a different lexical tail.
def round() -> G.Expr:
  G.If{G.Binary{S.And{},G.Binary{S.SignedGt{},G.Name{5n},G.Integer{0n}},
    G.Binary{S.And{},G.Binary{S.Lt{},G.Name{5n},G.Length{G.Member{3n,9n}}},
      G.Binary{S.And{},G.Not{G.Binary{S.Ne{},G.Column{G.Member{3n,9n},G.Pair{G.Name{5n},G.Integer{27n}}},G.Integer{0n}}},
        G.Binary{S.Ne{},G.Column{G.Member{3n,9n},G.Pair{G.Name{5n},G.Integer{33n}}},G.Member{3n,45n}}}}},
    G.If{G.Boolean{True{}},G.Let{3n,G.Name{3n},G.Let{4n,G.Name{4n},
      G.Let{5n,G.Column{G.Member{3n,9n},G.Pair{G.Name{5n},G.Integer{1n}}},G.Recur{}}}},G.Boolean{False{}}},
    G.Binary{S.Or{},G.Not{G.Binary{S.SignedGt{},G.Name{5n},G.Integer{0n}}},G.Binary{S.Lt{},G.Name{5n},G.Length{G.Member{3n,9n}}}}}

def names(xs: N.Rows(), e: Nat, frame: Nat, i: S.Value, old: G.Env) -> G.Env:
  G.Bind{5n,i,G.Bind{4n,S.word(frame),G.Bind{3n,N.record(xs,e),old}}}

def entry(t: Nat, xs: N.Rows(), e: Nat, frame: Nat, i: S.Value, old: G.Env) -> S.Value:
  G.execute(G.descend(t,0n,round()),names(xs,e,frame,i,old),S.Exact{})

def decide(+xs: N.Rows(), +e: Nat, +i: Nat, +live: Bool, +valid: Bool, tail: S.Value) -> S.Value:
  +row = S.row_at(xs,i)
  +rec = S.binary(S.Ne{},S.Exact{},S.within(valid,S.word(S.cell(row,27n))),S.word(0n))
  +stale = S.binary(S.Ne{},S.Exact{},S.within(valid,S.word(S.cell(row,33n))),S.word(e))
  +test = S.choose(S.bit(live),S.choose(S.bit(valid),
    S.binary(S.And{},S.Exact{},S.invert(rec),stale),S.bit(False{})),S.bit(False{}))
  S.choose(test,S.seq(S.within(valid,S.word(N.parent(xs,i))),tail),
    S.choose(S.bit(Bool.not(live)),S.bit(True{}),S.bit(valid)))

def move(+n: Nat, +xs: N.Rows(), +e: Nat, +frame: Nat, +i: Nat, +left: G.Env, +right: G.Env,
         +live: Bool, +valid: Bool,
         next: {entry(n,xs,e,frame,S.word(N.parent(xs,i)),left) == N.entry(n,xs,e,frame,S.word(N.parent(xs,i)),right) : S.Value}) ->
  {decide(xs,e,i,live,valid,entry(n,xs,e,frame,S.within(valid,S.word(N.parent(xs,i))),left)) ==
   decide(xs,e,i,live,valid,N.entry(n,xs,e,frame,S.within(valid,S.word(N.parent(xs,i))),right)) : S.Value}:
  match valid:
    case False{}: {==}
    case True{}:
      %next : {decide(xs,e,i,live,True{},entry(n,xs,e,frame,S.word(N.parent(xs,i)),left)) == decide(xs,e,i,live,True{},_) : S.Value}
      {==}

def same(+t: Nat, +xs: N.Rows(), +e: Nat, +frame: Nat, +i: Nat, +left: G.Env, +right: G.Env) ->
  {entry(t,xs,e,frame,S.word(i),left) == N.entry(t,xs,e,frame,S.word(i),right) : S.Value}:
  match t:
    case 0n: {==}
    case 1n++n:
      +a = names(xs,e,frame,S.word(i),left)
      +b = N.names(xs,e,frame,S.word(i),right)
      move(n,xs,e,frame,i,a,b,N.positive(i),N.here(xs,i),same(n,xs,e,frame,N.parent(xs,i),a,b))

def bound(xs: N.Rows(), e: Nat, i: Nat, slot: S.Value, old: G.Env) -> G.Env:
  G.Bind{4n,S.word(i),G.Bind{3n,N.record(xs,e),G.Bind{2n,slot,old}}}

def flag(t: Nat, +xs: N.Rows(), e: Nat, +i: Nat, env: G.Env) -> S.Value:
  entry(t,xs,e,i,S.word(i),env)

def guarded(test: S.Value, body: S.Value) -> S.Value:
  S.choose(test,body,S.Fault{})

def invoke(t: Nat, body: G.Expr, mark: Bool, +xs: N.Rows(), +e: Nat, +i: Nat, +slot: S.Value, old: G.Env) -> S.Value:
  +env = bound(xs,e,i,slot,old)
  +value = G.execute(body,env,S.Exact{})
  Bool.pick(S.Value,mark,guarded(flag(t,xs,e,i,env),value),value)

def path(+xs: N.Rows(), +e: Nat, +i: Nat, +slot: S.Value, v: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},N.column(xs,slot,27n),S.word(0n)),
    S.apply(~S.pair,S.word(i),N.record(xs,e)),
    S.choose(S.binary(S.Eq{},S.Exact{},N.column(xs,slot,33n),S.word(e)),
      S.apply(~S.pair,N.column(xs,slot,34n),N.record(xs,e)),
      S.chain(v,+p => S.chain(S.second(p),+r => S.apply(~S.pair,S.first(p),r)))))

def continued(t: Nat, body: G.Expr, mark: Bool, +xs: N.Rows(), +e: Nat, +i: Nat, +old: G.Env, v: S.Value) -> S.Value:
  S.chain(v,+slot => path(xs,e,i,slot,invoke(t,body,mark,xs,e,i,slot,old)))

def Allowed(t: Nat, +xs: N.Rows(), e: Nat, +i: Nat, old: G.Env) -> Data:
  {N.entry(t,xs,e,i,S.word(i),old) == S.bit(True{}) : S.Value}

def checked(+t: Nat, +body: G.Expr, +xs: N.Rows(), +e: Nat, +i: Nat, +old: G.Env, +v: S.Value, ok: Allowed(t,xs,e,i,old)) ->
  {continued(t,body,True{},xs,e,i,old,v) == continued(t,body,False{},xs,e,i,old,v) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}:
      +slot : S.Value = S.Good{a}
      +env = bound(xs,e,i,slot,old)
      +value = G.execute(body,env,S.Exact{})
      +pre = flag(t,xs,e,i,env)
      %Equal.sym(S.Value,pre,S.bit(True{}),Equal.trans(S.Value,pre,N.entry(t,xs,e,i,S.word(i),old),
         S.bit(True{}),same(t,xs,e,i,i,env,old),ok)) :
        {path(xs,e,i,slot,guarded(_,value)) == path(xs,e,i,slot,value) : S.Value}
      {==}

# The caller runs the same tests whether the helper is guarded or not.
# Keep the prepared helper and the guard's loop count abstract until
# each checked invocation has been related to its unguarded counterpart.
def caller(body: G.Expr) -> G.Expr:
  G.Block{G.If{G.Binary{S.SignedLe{},G.Name{1n},G.Integer{0n}},
    G.Block{G.Return{G.Pair{G.Integer{0n},G.Name{0n}}}},
    G.Block{G.Let{2n,G.Share{G.Let{2n,G.Name{1n},
      G.Second{G.Pair{G.Index{G.Member{0n,9n},G.Name{2n}},G.Name{2n}}}}},
      G.If{G.Binary{S.Ne{},G.Column{G.Member{0n,9n},G.Pair{G.Name{2n},G.Integer{27n}}},G.Integer{0n}},
        G.Block{G.Return{G.Pair{G.Name{1n},G.Name{0n}}}},
        G.Block{G.If{G.Binary{S.Eq{},G.Column{G.Member{0n,9n},G.Pair{G.Name{2n},G.Integer{33n}}},G.Member{0n,45n}},
          G.Block{G.Return{G.Pair{G.Column{G.Member{0n,9n},G.Pair{G.Name{2n},G.Integer{34n}}},G.Name{0n}}}},
          G.Block{G.Let{13n,G.Share{G.Call{1n,G.Let{3n,G.Name{0n},G.Let{4n,G.Name{1n},body}}}},
            G.Let{0n,G.Share{G.Second{G.Name{13n}}},G.Return{G.Pair{G.First{G.Name{13n}},G.Name{0n}}}}}}}}}}}}}

def pre(t: Nat) -> G.Expr:
  G.Let{3n,G.Name{3n},G.Let{4n,G.Name{4n},G.Let{5n,G.Name{4n},
    G.Expanded{G.descend(t,0n,round())}}}}

def dispatch(+t: Nat, +body: G.Expr, +xs: N.Rows(), +e: Nat, +frame: Nat,
             ok: Allowed(t,xs,e,S.bits64(frame),C.inputs(xs,e,frame))) ->
  {G.execute(caller(G.If{pre(t),body,G.Abort{}}),C.inputs(xs,e,frame),S.Exact{}) ==
   G.execute(caller(body),C.inputs(xs,e,frame),S.Exact{}) : S.Value}:
  +old = C.inputs(xs,e,frame)
  +i = S.bits64(frame)
  +test = S.binary(S.SignedLe{},S.Exact{},S.word(i),S.word(0n))
  +hit = S.apply(~S.pair,S.word(0n),N.record(xs,e))
  +v = S.second(S.apply(~S.pair,S.apply(~S.index,S.table(xs),S.word(i)),S.word(i)))
  %checked(t,body,xs,e,i,old,v,ok) :
    {S.choose(test,hit,continued(t,body,True{},xs,e,i,old,v)) == S.choose(test,hit,_) : S.Value}
  {==}

def body(xs: N.Rows(), e: Nat) -> G.Expr:
  G.prepare(C.body1(),G.Bind{3n,N.record(xs,e),G.EmptyEnv{}})

def compare(+guarded: G.Expr, +free: G.Expr, +t: Nat, +body: G.Expr, +xs: N.Rows(), +e: Nat, +frame: Nat,
            marked: {G.prepare(guarded,C.inputs(xs,e,frame)) == caller(G.If{pre(t),body,G.Abort{}}) : G.Expr},
            plain: {G.prepare(free,C.inputs(xs,e,frame)) == caller(body) : G.Expr},
            ok: Allowed(t,xs,e,S.bits64(frame),C.inputs(xs,e,frame))) ->
  {G.eval(guarded,C.inputs(xs,e,frame),S.Exact{}) == G.eval(free,C.inputs(xs,e,frame),S.Exact{}) : S.Value}:
  %Equal.sym(G.Expr,G.prepare(guarded,C.inputs(xs,e,frame)),caller(G.If{pre(t),body,G.Abort{}}),marked) :
    {G.execute(_,C.inputs(xs,e,frame),S.Exact{}) == G.eval(free,C.inputs(xs,e,frame),S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,G.prepare(free,C.inputs(xs,e,frame)),caller(body),plain) :
    {G.execute(caller(G.If{pre(t),body,G.Abort{}}),C.inputs(xs,e,frame),S.Exact{}) == G.execute(_,C.inputs(xs,e,frame),S.Exact{}) : S.Value}
  dispatch(t,body,xs,e,frame,ok)

def safe(+xs: N.Rows(), +e: Nat, +frame: Nat,
         ok: {G.eval(R.entry(),C.inputs(xs,e,frame),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(K.enforce(C.tree(),R.rules()),C.inputs(xs,e,frame),S.Exact{}) == G.eval(C.tree(),C.inputs(xs,e,frame),S.Exact{}) : S.Value}:
  compare(K.enforce(C.tree(),R.rules()),C.tree(),1n+S.rows(xs),body(xs,e),xs,e,frame,
    Agreement.guarded_expanded(xs,e,frame),Agreement.same_expanded(xs,e,frame),ok)
