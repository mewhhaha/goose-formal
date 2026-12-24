import Base
import ./Allocation.bend as A
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Emission.bend as N
import ./EmissionRoom.bend as Room
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./EventMachine.bend as M
import ./Goose.bend as G
import ./Immediate.bend as U
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Parts.bend as P
import ./Requires.bend as Requires
import ./RowPush.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# The captured caller, with or without the callees' conditions tested.
def tree(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,K.enforce(C.tree(),Requires.rules()),C.tree())

# The captured tree as it is run. This form is the same for every input,
# so one small input gives it, and its parts are closed terms.
def root(t: Bool) -> G.Expr:
  G.prepare(tree(t),C.inputs(False{},False{},Nil{},False{},Nil{},Nil{},0n,False{}))

# The statements after the early return.
def statements(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{test,yes,no}}: no
    case _: G.Abort{}

# What follows the first n statements.
def after(n: Nat, t: Bool) -> G.Expr:
  N.remaining(n,statements(root(t)))

# The two calls that return a table or a pair.
def call_of(e: G.Expr) -> G.Expr:
  match e:
    case G.Let{i,G.Share{G.Update{1n,0n,call}},rest}: call
    case G.Let{i,G.Share{call},rest}: call
    case _: G.Abort{}

def recorder(t: Bool) -> G.Expr:
  call_of(after(0n,t))

def saver(t: Bool) -> G.Expr:
  call_of(after(2n,t))

# The body of cg_save after its new local.
def inner(e: G.Expr) -> G.Expr:
  match e:
    case G.Call{i,frame}: inner(frame)
    case G.Let{28n,x,rest}: rest
    case G.Let{i,x,rest}: inner(rest)
    case G.If{pre,yes,no}: inner(yes)
    case G.Block{x}: inner(x)
    case _: G.Abort{}

# Put other terms at the places of the calls and of what follows. A
# lemma about the result holds for any such terms and never runs them.
def open_root(e: G.Expr, c: G.Expr, k: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{test,yes,G.Block{G.Let{i,G.Share{G.Update{r,at,old}},rest}}}}:
      G.Block{G.If{test,yes,G.Block{G.Let{i,G.Share{G.Update{r,at,c}},k}}}}
    case _: G.Abort{}

def open_next(e: G.Expr, k: G.Expr) -> G.Expr:
  match e:
    case G.Let{i,x,rest}: G.Let{i,x,k}
    case _: G.Abort{}

def open_save(e: G.Expr, c: G.Expr) -> G.Expr:
  match e:
    case G.Let{i,G.Share{old},rest}: G.Let{i,G.Share{c},rest}
    case _: G.Abort{}

def open_local(e: G.Expr, k: G.Expr) -> G.Expr:
  match e:
    case G.Call{i,frame}: G.Call{i,open_local(frame,k)}
    case G.Let{28n,x,rest}: G.Let{28n,x,k}
    case G.Let{i,x,rest}: G.Let{i,x,open_local(rest,k)}
    case G.If{pre,yes,no}: G.If{pre,open_local(yes,k),no}
    case G.Block{x}: G.Block{open_local(x,k)}
    case _: G.Abort{}

def state(events: List<&2,List<&2,Nat>>, on: Bool, code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>, params: Nat) -> S.Value:
  S.Good{L.record(events,on,code,locals,params)}

def outer() -> G.Env:
  G.Bind{0n,S.put(34n,S.bit(True{}),S.put(47n,S.bit(False{}),S.blank())),G.EmptyEnv{}}

# The record after each statement stands before the older ones.
def env(r: S.Value, wide: Bool) -> G.Env:
  G.Bind{29n,S.bit(wide),G.Bind{1n,r,outer()}}

def next(r: S.Value, e: G.Env) -> G.Env:
  G.Bind{1n,r,e}

# The state at cg_save. The two older records are not read again.
def late(r: S.Value, r1: S.Value, r0: S.Value, wide: Bool) -> G.Env:
  next(r,next(r1,env(r0,wide)))

def saving_env(local: S.Value, r: S.Value, wide: Bool, e: G.Env) -> G.Env:
  G.Bind{28n,local,G.Bind{23n,S.word(L.kind(wide)),G.Bind{22n,r,e}}}

def ready(t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {G.prepare(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide)) == open_root(root(t),recorder(t),after(1n,t)) : G.Expr}:
  match t:
    case True{}: {==}
    case False{}: {==}

def opened(t: Bool, +c: G.Expr, +k: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {G.execute(open_root(root(t),c,k),C.inputs(True{},False{},events,on,code,locals,params,wide),p) ==
    S.chain(S.update(G.execute(c,env(state(events,on,code,locals,params),wide),p),state(events,on,code,locals,params),0n),
      +r => G.execute(k,next(r,env(state(events,on,code,locals,params),wide)),p)) : S.Value}:
  match t:
    case True{}: {==}
    case False{}: {==}

def parted(t: Bool) -> {after(1n,t) == open_next(after(1n,t),after(2n,t)) : G.Expr}:
  match t:
    case True{}: {==}
    case False{}: {==}

# Both bytes are below 128, so no loop runs.
def written(t: Bool, +k: G.Expr, p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +e: G.Env) ->
  {G.execute(open_next(after(1n,t),k),next(state(events,on,code,locals,params),e),p) ==
   G.execute(k,next(state(events,on,S.concat(code,[35n,11n]),locals,params),next(state(events,on,code,locals,params),e)),p) : S.Value}:
  match t p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

# The three results of cg_save go back into the record.
def stored(v: S.Value, r: S.Value) -> S.Value:
  S.chain(v,+v => S.chain(S.update(S.second(S.first(v)),r,3n),+r => S.chain(S.update(S.first(S.second(v)),r,0n),+r =>
    S.chain(S.update(S.settle(S.second(S.second(v))),r,2n),+r => S.apply(~S.pair,S.first(S.first(v)),r)))))

def split(t: Bool) -> {after(2n,t) == open_save(after(2n,t),saver(t)) : G.Expr}:
  match t:
    case True{}: {==}
    case False{}: {==}

def closing(t: Bool, +c: G.Expr, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +e: G.Env) ->
  {G.execute(open_save(after(2n,t),c),next(state(events,on,code,locals,params),e),p) ==
   stored(G.execute(c,next(state(events,on,code,locals,params),e),p),state(events,on,code,locals,params)) : S.Value}:
  match t:
    case True{}: {==}
    case False{}: {==}

# The event row of the caller, as the source builds it.
def row(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>) -> S.Value:
  E.build(events,S.cast32(S.Exact{},S.word(S.count(code))),S.word(11n),E.cast8(35n))

def tested(ok: Bool, on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>) -> S.Value:
  S.choose(S.choose(S.bit(ok),S.bit(True{}),S.bit(False{})),S.choose(S.bit(on),row(events,code),S.table(events)),S.Fault{})

def rows(on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, fits: {S.bit(E.fits(S.count(code))) == S.bit(True{}) : S.Value}) ->
  {S.choose(S.bit(on),row(events,code),S.table(events)) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}:
  match on:
    case True{}: E.checked(events,code,35n,11n,(fits,({==},{==})))
    case False{}: {==}

def recorded_in(t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +fits: {E.fits(S.count(code)) == True{} : Bool},
                same: {S.choose(S.bit(on),row(events,code),S.table(events)) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}) ->
  {G.execute(recorder(t),env(state(events,on,code,locals,params),wide),S.Exact{}) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}:
  match t:
    case False{}: same
    case True{}:
      +want = S.table(L.logged(on,events,code,35n,11n))
      %Equal.sym(Bool,E.fits(S.count(code)),True{},fits) : {tested(_,on,events,code) == want : S.Value}
      same

def recorded(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +fits: {E.fits(S.count(code)) == True{} : Bool}) ->
  {G.execute(recorder(t),env(state(events,on,code,locals,params),wide),S.Exact{}) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}:
  recorded_in(t,events,on,code,locals,params,wide,fits,rows(on,events,code,Equal.cong(Bool,S.Value,+b => S.bit(b),E.fits(S.count(code)),True{},fits)))

def recorded_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {G.execute(recorder(False{}),env(state(events,on,code,locals,params),wide),S.Modulo{m}) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}:
  match on:
    case False{}: {==}
    case True{}:
      %R.materialized(events,[S.Scalar{B.low(32n,S.count(code))},S.Scalar{11n},S.Scalar{35n}]) :
        {G.execute(recorder(False{}),env(state(events,True{},code,locals,params),wide),S.Modulo{m}) == S.table(_) : S.Value}
      {==}

def added(locals: List<&2,List<&2,Nat>>, ty: Nat, slot: Nat) -> S.Atom:
  S.Pair{S.Word{slot},S.Table{S.extend_cells(locals,[S.Scalar{ty}])}}

def saved(+on: Bool, +events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat) -> S.Atom:
  S.Pair{added(locals,ty,slot),S.Pair{S.Table{L.logged(on,events,code,33n,slot)},S.Buffer{code,N.instruction(33n,slot)}}}

# The new local. Its number comes from a checked addition.
def allotted(+safe: Bool, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat) -> S.Value:
  +idx = S.checked(safe,slot)
  S.seq(idx,S.apply(~S.pair,idx,S.table(S.extend_cells(locals,[S.Scalar{ty}]))))

def allowed(+t: Bool, +safe: Bool, +n: Nat, +slot: Nat, body: S.Value) -> S.Value:
  match t:
    case False{}: body
    case True{}: S.choose(A.valid(safe,n,slot),body,S.Fault{})

def bounded(t: Bool, safe: Bool, local: S.Value) -> S.Value:
  match t:
    case False{}: local
    case True{}: S.choose(S.bit(safe),local,S.Fault{})

def saving(+t: Bool, +k: G.Expr, +safe: Bool, +slot: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +r1: S.Value, +r0: S.Value) -> S.Value:
  +r = state(events,on,code,locals,params)
  allowed(t,safe,S.count(code),slot,S.bind(bounded(t,safe,allotted(safe,locals,L.kind(wide),slot)),
    +v => G.execute(k,saving_env(v,r,wide,late(r,r1,r0,wide)),S.Exact{})))

def entered(t: Bool, +k: G.Expr, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool, +r1: S.Value, +r0: S.Value) ->
  {G.execute(open_local(saver(t),k),late(state(events,on,code,locals,params),r1,r0,wide),S.Exact{}) ==
    saving(t,k,S.safe(S.Plus{},63n,params,S.rows(locals)),A.slot(params,locals),events,on,code,locals,params,wide,r1,r0) : S.Value}:
  match t wide:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def localized(t: Bool) -> {saver(t) == open_local(saver(t),inner(saver(t))) : G.Expr}:
  match t:
    case True{}: {==}
    case False{}: {==}

def passed(+a: Bool, +b: Bool, +local: S.Value, +log: S.Value, +out: S.Value, ok: T.Active(E.both(a,b))) ->
  {S.choose(E.both(a,b),S.apply(~S.pair,local,S.apply(~S.pair,S.choose(S.choose(S.bit(a),E.both(b,True{}),S.bit(False{})),log,S.Fault{}),out)),S.Fault{}) ==
   S.apply(~S.pair,local,S.apply(~S.pair,log,out)) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

def plain(+slot: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat) -> S.Value:
  S.apply(~S.pair,S.Good{added(locals,ty,slot)},I.source(events,True{},on,code,33n,slot))

def unguarded(t: Bool, +slot: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool, +r1: S.Value, +r0: S.Value,
              +ok: {E.both(E.fits(S.count(code)),E.fits(slot)) == S.bit(True{}) : S.Value}) ->
  {saving(t,inner(saver(t)),True{},slot,events,on,code,locals,params,wide,r1,r0) == plain(slot,events,on,code,locals,L.kind(wide)) : S.Value}:
  match t wide:
    case False{} True{}: {==}
    case False{} False{}: {==}
    case True{} +w:
      +log = S.choose(S.bit(on),I.row(events,code,33n,slot),S.table(events))
      passed(E.fits(S.count(code)),E.fits(slot),S.Good{added(locals,L.kind(w),slot)},log,S.bind(P.cast(33n),+v => U.op(code,v,slot)),
        T.yes(E.both(E.fits(S.count(code)),E.fits(slot)),ok))

def reserved(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +r1: S.Value, +r0: S.Value,
             safe: {S.safe(S.Plus{},63n,params,S.rows(locals)) == True{} : Bool},
             +ok: {E.both(E.fits(S.count(code)),E.fits(A.slot(params,locals))) == S.bit(True{}) : S.Value}) ->
  {G.execute(saver(t),late(state(events,on,code,locals,params),r1,r0,wide),S.Exact{}) == S.Good{saved(on,events,code,locals,L.kind(wide),A.slot(params,locals))} : S.Value}:
  +slot = A.slot(params,locals)
  +want : S.Value = S.Good{saved(on,events,code,locals,L.kind(wide),slot)}
  +here = late(state(events,on,code,locals,params),r1,r0,wide)
  %Equal.sym(G.Expr,saver(t),open_local(saver(t),inner(saver(t))),localized(t)) : {G.execute(_,here,S.Exact{}) == want : S.Value}
  %Equal.sym(S.Value,G.execute(open_local(saver(t),inner(saver(t))),here,S.Exact{}),
      saving(t,inner(saver(t)),S.safe(S.Plus{},63n,params,S.rows(locals)),slot,events,on,code,locals,params,wide,r1,r0),
      entered(t,inner(saver(t)),events,on,code,locals,params,wide,r1,r0)) : {_ == want : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,params,S.rows(locals)),True{},safe) :
    {saving(t,inner(saver(t)),_,slot,events,on,code,locals,params,wide,r1,r0) == want : S.Value}
  %Equal.sym(S.Value,saving(t,inner(saver(t)),True{},slot,events,on,code,locals,params,wide,r1,r0),plain(slot,events,on,code,locals,L.kind(wide)),
      unguarded(t,slot,events,on,code,locals,params,wide,r1,r0,ok)) : {_ == want : S.Value}
  %Equal.sym(S.Value,I.source(events,True{},on,code,33n,slot),S.Good{I.effect(events,True{},on,code,33n,slot)},
      I.verified(events,True{},on,code,33n,slot,E.split(E.fits(S.count(code)),E.fits(slot),T.yes(E.both(E.fits(S.count(code)),E.fits(slot)),ok)),{==})) :
    {S.apply(~S.pair,S.Good{added(locals,L.kind(wide),slot)},_) == want : S.Value}
  {==}

def numbered(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat, +slot: Nat) ->
  {S.apply(~S.pair,S.Good{added(locals,ty,slot)},S.apply(~S.pair,I.when(events,True{},on,M.logged(events,code,33n,slot)),U.op(code,S.word(33n),slot))) ==
   S.Good{saved(on,events,code,locals,ty,slot)} : S.Value}:
  +log = I.when(events,True{},on,M.logged(events,code,33n,slot))
  +local : S.Value = S.Good{added(locals,ty,slot)}
  +want : S.Value = S.Good{saved(on,events,code,locals,ty,slot)}
  %Equal.sym(S.Value,U.op(code,S.word(33n),slot),P.buffer(code,33n <> P.unsigned(slot)),U.opcode(code,33n,slot)) :
    {S.apply(~S.pair,local,S.apply(~S.pair,log,_)) == want : S.Value}
  %Equal.sym(S.Value,S.apply(~S.pair,log,P.buffer(code,33n <> P.unsigned(slot))),N.appended(L.logged(on,events,code,33n,slot),code,33n <> P.unsigned(slot)),
      N.chosen(events,True{},on,B.low(32n,S.count(code)),B.low(32n,slot),33n,code,33n <> P.unsigned(slot))) :
    {S.apply(~S.pair,local,_) == want : S.Value}
  {==}

def entered_wrapped(+m: Nat, +k: G.Expr, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool, +r1: S.Value, +r0: S.Value) ->
  {G.execute(open_local(saver(False{}),k),late(state(events,on,code,locals,params),r1,r0,wide),S.Modulo{m}) ==
   G.execute(k,saving_env(S.Good{added(locals,L.kind(wide),A.slot(params,locals))},state(events,on,code,locals,params),wide,
     late(state(events,on,code,locals,params),r1,r0,wide)),S.Modulo{m}) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def unchecked(+m: Nat, +slot: Nat, +ty: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +e: G.Env) ->
  {G.execute(inner(saver(False{})),saving_env(S.Good{added(locals,ty,slot)},state(events,on,code,locals,params),wide,e),S.Modulo{m}) ==
   S.Good{saved(on,events,code,locals,ty,slot)} : S.Value}:
  numbered(events,on,code,locals,ty,slot)

def reserved_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +r1: S.Value, +r0: S.Value) ->
  {G.execute(saver(False{}),late(state(events,on,code,locals,params),r1,r0,wide),S.Modulo{m}) ==
   S.Good{saved(on,events,code,locals,L.kind(wide),A.slot(params,locals))} : S.Value}:
  +here = late(state(events,on,code,locals,params),r1,r0,wide)
  +want : S.Value = S.Good{saved(on,events,code,locals,L.kind(wide),A.slot(params,locals))}
  +k = inner(saver(False{}))
  %Equal.sym(G.Expr,saver(False{}),open_local(saver(False{}),k),localized(False{})) : {G.execute(_,here,S.Modulo{m}) == want : S.Value}
  %Equal.sym(S.Value,G.execute(open_local(saver(False{}),k),here,S.Modulo{m}),
      G.execute(k,saving_env(S.Good{added(locals,L.kind(wide),A.slot(params,locals))},state(events,on,code,locals,params),wide,here),S.Modulo{m}),
      entered_wrapped(m,k,events,on,code,locals,params,wide,r1,r0)) : {_ == want : S.Value}
  unchecked(m,A.slot(params,locals),L.kind(wide),events,on,code,locals,params,wide,here)

def tidy(+on: Bool, +rows: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +slot: Nat) ->
  {stored(S.Good{saved(on,rows,out,locals,ty,slot)},state(rows,on,out,locals,params)) ==
   S.Good{S.Pair{S.Word{slot},L.record(L.logged(on,rows,out,33n,slot),on,S.concat(out,N.instruction(33n,slot)),S.extend_rows(locals,[ty]),params)}} : S.Value}:
  %R.materialized(locals,[S.Scalar{ty}]) :
    {stored(S.Good{saved(on,rows,out,locals,ty,slot)},state(rows,on,out,locals,params)) ==
     S.Good{S.Pair{S.Word{slot},L.record(L.logged(on,rows,out,33n,slot),on,S.concat(out,N.instruction(33n,slot)),_,params)}} : S.Value}
  {==}

def whole(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
          one: {G.execute(recorder(t),env(state(events,on,code,locals,params),wide),p) == S.table(L.logged(on,events,code,35n,11n)) : S.Value},
          two: {G.execute(saver(t),late(state(L.logged(on,events,code,35n,11n),on,S.concat(code,[35n,11n]),locals,params),
                  state(L.logged(on,events,code,35n,11n),on,code,locals,params),state(events,on,code,locals,params),wide),p) ==
                S.Good{saved(on,L.logged(on,events,code,35n,11n),S.concat(code,[35n,11n]),locals,L.kind(wide),A.slot(params,locals))} : S.Value}) ->
  {G.eval(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide),p) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}:
  +rows = L.logged(on,events,code,35n,11n)
  +out = S.concat(code,[35n,11n])
  +start = state(events,on,code,locals,params)
  +first = state(rows,on,code,locals,params)
  +last = state(rows,on,out,locals,params)
  +given = C.inputs(True{},False{},events,on,code,locals,params,wide)
  +want : S.Value = S.Good{L.marked(on,events,code,locals,params,wide)}
  %Equal.sym(G.Expr,G.prepare(tree(t),given),open_root(root(t),recorder(t),after(1n,t)),ready(t,events,on,code,locals,params,wide)) :
    {G.execute(_,given,p) == want : S.Value}
  %Equal.sym(S.Value,G.execute(open_root(root(t),recorder(t),after(1n,t)),given,p),
      S.chain(S.update(G.execute(recorder(t),env(start,wide),p),start,0n),+r => G.execute(after(1n,t),next(r,env(start,wide)),p)),
      opened(t,recorder(t),after(1n,t),p,events,on,code,locals,params,wide)) : {_ == want : S.Value}
  %Equal.sym(S.Value,G.execute(recorder(t),env(start,wide),p),S.table(rows),one) :
    {S.chain(S.update(_,start,0n),+r => G.execute(after(1n,t),next(r,env(start,wide)),p)) == want : S.Value}
  %Equal.sym(G.Expr,after(1n,t),open_next(after(1n,t),after(2n,t)),parted(t)) :
    {G.execute(_,next(first,env(start,wide)),p) == want : S.Value}
  %Equal.sym(S.Value,G.execute(open_next(after(1n,t),after(2n,t)),next(first,env(start,wide)),p),G.execute(after(2n,t),late(last,first,start,wide),p),
      written(t,after(2n,t),p,rows,on,code,locals,params,env(start,wide))) : {_ == want : S.Value}
  %Equal.sym(G.Expr,after(2n,t),open_save(after(2n,t),saver(t)),split(t)) :
    {G.execute(_,late(last,first,start,wide),p) == want : S.Value}
  %Equal.sym(S.Value,G.execute(open_save(after(2n,t),saver(t)),late(last,first,start,wide),p),stored(G.execute(saver(t),late(last,first,start,wide),p),last),
      closing(t,saver(t),p,rows,on,out,locals,params,next(first,env(start,wide)))) : {_ == want : S.Value}
  %Equal.sym(S.Value,G.execute(saver(t),late(last,first,start,wide),p),S.Good{saved(on,rows,out,locals,L.kind(wide),A.slot(params,locals))},two) :
    {stored(_,last) == want : S.Value}
  tidy(on,rows,out,locals,params,L.kind(wide),A.slot(params,locals))

# Without regions, or with publications left out.
def disabled(+t: Bool, p: S.Policy, +omitted: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {G.eval(tree(t),C.inputs(False{},omitted,events,on,code,locals,params,wide),p) ==
   S.Good{L.result(False{},on,events,code,locals,params,wide)} : S.Value}:
  match t p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

def left_out(+t: Bool, p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {G.eval(tree(t),C.inputs(True{},True{},events,on,code,locals,params,wide),p) ==
   S.Good{L.result(False{},on,events,code,locals,params,wide)} : S.Value}:
  match t p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

def either(+t: Bool, +p: S.Policy, regions: Bool, omitted: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
           run: {G.eval(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide),p) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}) ->
  {G.eval(tree(t),C.inputs(regions,omitted,events,on,code,locals,params,wide),p) ==
   S.Good{L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)} : S.Value}:
  match regions omitted:
    case True{} False{}: run
    case True{} True{}: left_out(t,p,events,on,code,locals,params,wide)
    case False{} +o: disabled(t,p,o,events,on,code,locals,params,wide)

# The entry condition of the caller gives the conditions of both calls.
def three(+a: Bool, +b: Bool, +c: Bool, ok: T.Active(S.choose(S.bit(a),S.choose(S.bit(b),S.bit(c),S.bit(False{})),S.bit(False{})))) ->
  {a == True{} : Bool} & ({b == True{} : Bool} & {c == True{} : Bool}):
  match a b c:
    case True{} True{} True{}: ({==},({==},{==}))
    case True{} True{} False{}: match ok:
    case True{} False{} _: match ok:
    case False{} _ _: match ok:

def grown(+code: List<&2,Nat>, +cap: Nat, room: Z.Below(Nat.add(2n,S.count(code)),cap)) -> Z.Below(S.count(S.concat(code,[35n,11n])),cap):
  Room.grown(code,[35n,11n],2n,0n,cap,Unit{},room)

def fitting(+n: Nat, +slot: Nat, small: {E.fits(n) == True{} : Bool}, fits: {E.fits(slot) == True{} : Bool}) ->
  {E.both(E.fits(n),E.fits(slot)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,E.fits(slot),True{},fits) : {E.both(E.fits(n),_) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,E.fits(n),True{},small) : {E.both(_,True{}) == S.bit(True{}) : S.Value}
  {==}

def checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
            +small: {Nat.is_lt(Nat.add(2n,S.count(code)),Z.weight(31n)) == True{} : Bool},
            safe: {S.safe(S.Plus{},63n,params,S.rows(locals)) == True{} : Bool}, slot: {E.fits(A.slot(params,locals)) == True{} : Bool}) ->
  {G.eval(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide),S.Exact{}) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}:
  +n = Nat.add(2n,S.count(code))
  +out = S.concat(code,[35n,11n])
  whole(t,S.Exact{},events,on,code,locals,params,wide,
    recorded(t,events,on,code,locals,params,wide,Room.fits(S.count(code),Room.start(2n,S.count(code),Z.weight(31n),Room.inside(n,Z.weight(31n),small)))),
    reserved(t,L.logged(on,events,code,35n,11n),on,out,locals,params,wide,
      state(L.logged(on,events,code,35n,11n),on,code,locals,params),state(events,on,code,locals,params),safe,
      fitting(S.count(out),A.slot(params,locals),Room.fits(S.count(out),grown(code,Z.weight(31n),Room.inside(n,Z.weight(31n),small))),slot)))

def conditions(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
            all: {Bool.not(Z.high(31n,Nat.add(2n,S.count(code)))) == True{} : Bool} &
                 ({S.safe(S.Plus{},63n,params,S.rows(locals)) == True{} : Bool} & {E.fits(A.slot(params,locals)) == True{} : Bool})) ->
  {G.eval(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide),S.Exact{}) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}:
  (short,(safe,slot)) = all
  +n = Nat.add(2n,S.count(code))
  checked(t,events,on,code,locals,params,wide,Equal.trans(Bool,Nat.is_lt(n,Z.weight(31n)),Bool.not(Z.high(31n,n)),True{},
    Equal.sym(Bool,Bool.not(Z.high(31n,n)),Nat.is_lt(n,Z.weight(31n)),Z.within(31n,n)),short),safe,slot)

# The condition as it is written: the sum is tested where it is used.
def asked(+short: Bool, +safe: Bool, +slot: Nat) -> S.Value:
  +i = S.checked(safe,slot)
  S.choose(S.bit(short),S.choose(S.bit(safe),S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),i)),i),S.bit(False{})),S.bit(False{}))

def answered(+short: Bool, +safe: Bool, +slot: Nat, ok: T.Active(asked(short,safe,slot))) ->
  T.Active(S.choose(S.bit(short),S.choose(S.bit(safe),S.bit(E.fits(slot)),S.bit(False{})),S.bit(False{}))):
  match short safe:
    case True{} True{}: ok
    case True{} False{}: match ok:
    case False{} _: match ok:

def result(+t: Bool, +regions: Bool, +omitted: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
           ok: {G.eval(Requires.entry(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(t),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{}) ==
   S.Good{L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)} : S.Value}:
  +short = Bool.not(Z.high(31n,Nat.add(2n,S.count(code))))
  +safe = S.safe(S.Plus{},63n,params,S.rows(locals))
  +slot = A.slot(params,locals)
  either(t,S.Exact{},regions,omitted,events,on,code,locals,params,wide,conditions(t,events,on,code,locals,params,wide,
    three(short,safe,E.fits(slot),answered(short,safe,slot,T.yes(asked(short,safe,slot),ok)))))

# Two continuations agree if they agree on every value.
def followed(v: S.Value, f: @+r:S.Value -> S.Value, g: @+r:S.Value -> S.Value, same: @+a:S.Atom -> {f(S.Good{a}) == g(S.Good{a}) : S.Value}) ->
  {S.chain(v,f) == S.chain(v,g) : S.Value}:
  match v:
    case S.Fault{}: {==}
    case S.Good{+a}: same(a)

def modelled(+r: S.Value, +wide: Bool) -> S.Value:
  S.chain(S.update(S.settle(Model.callee1(S.member(r,2n),S.word(35n),S.word(11n),wide)),r,2n),+r =>
    stored(Model.callee3(r,S.word(L.kind(wide)),wide),r))

def begun(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) ->
  {Model.run(True{},False{},events,on,code,locals,params,wide) ==
    S.chain(S.update(G.execute(recorder(False{}),env(state(events,on,code,locals,params),wide),S.Exact{}),state(events,on,code,locals,params),0n),+r => modelled(r,wide)) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

# The same steps for a record that is not known.
def appended(+k: G.Expr, +a: S.Atom, +wide: Bool, +r0: S.Value) ->
  {G.execute(open_next(after(1n,False{}),k),next(S.Good{a},env(r0,wide)),S.Exact{}) ==
    S.chain(S.update(S.settle(Model.callee1(S.member(S.Good{a},2n),S.word(35n),S.word(11n),wide)),S.Good{a},2n),
      +r => G.execute(k,late(r,S.Good{a},r0,wide),S.Exact{})) : S.Value}:
  {==}

# cg_local on a record that is not known.
def fresh(+a: S.Atom, +wide: Bool) -> S.Value:
  +number = S.calculate(S.Plus{},False{},S.Exact{},S.member(S.Good{a},25n),S.length(S.member(S.Good{a},3n)))
  S.seq(number,S.apply(~S.pair,number,S.apply(~S.push_row,S.member(S.Good{a},3n),R.cons(S.word(L.kind(wide)),R.empty()))))

# The rest of cg_save, for a local that is not known.
def placed(+a: S.Atom, +wide: Bool, +local: S.Value) -> S.Value:
  S.bind(S.first(local),+i =>
    S.apply(~S.pair,local,S.apply(~S.pair,Model.callee0(S.Good{a},S.word(33n),i,wide),Model.callee1(S.member(S.Good{a},2n),S.word(33n),i,wide))))

def allocating(+a: S.Atom, wide: Bool) ->
  {Model.callee3(S.Good{a},S.word(L.kind(wide)),wide) == S.bind(fresh(a,wide),+v => placed(a,wide,v)) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def fetched(+k: G.Expr, +a: S.Atom, wide: Bool, +r1: S.Value, +r0: S.Value) ->
  {G.execute(open_local(saver(False{}),k),late(S.Good{a},r1,r0,wide),S.Exact{}) ==
   S.bind(fresh(a,wide),+v => G.execute(k,saving_env(v,S.Good{a},wide,late(S.Good{a},r1,r0,wide)),S.Exact{})) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def kept(+a: S.Atom, +wide: Bool, +e: G.Env, +v: S.Value) ->
  {placed(a,wide,v) == G.execute(inner(saver(False{})),saving_env(v,S.Good{a},wide,e),S.Exact{}) : S.Value}:
  {==}

def allocated(+a: S.Atom, +wide: Bool, +r1: S.Value, +r0: S.Value) ->
  {Model.callee3(S.Good{a},S.word(L.kind(wide)),wide) == G.execute(saver(False{}),late(S.Good{a},r1,r0,wide),S.Exact{}) : S.Value}:
  +call = Model.callee3(S.Good{a},S.word(L.kind(wide)),wide)
  +here = late(S.Good{a},r1,r0,wide)
  +k = inner(saver(False{}))
  %Equal.sym(G.Expr,saver(False{}),open_local(saver(False{}),k),localized(False{})) : {call == G.execute(_,here,S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(open_local(saver(False{}),k),here,S.Exact{}),S.bind(fresh(a,wide),+v => G.execute(k,saving_env(v,S.Good{a},wide,here),S.Exact{})),
      fetched(k,a,wide,r1,r0)) : {call == _ : S.Value}
  %kept(a,wide,here,fresh(a,wide)) : {call == S.seq(fresh(a,wide),_) : S.Value}
  allocating(a,wide)

def replaced(+c: G.Expr, +a: S.Atom, +r1: S.Value, +r0: S.Value, +wide: Bool) ->
  {G.execute(open_save(after(2n,False{}),c),late(S.Good{a},r1,r0,wide),S.Exact{}) ==
   stored(G.execute(c,late(S.Good{a},r1,r0,wide),S.Exact{}),S.Good{a}) : S.Value}:
  {==}

def second(+wide: Bool, +r1: S.Value, +r0: S.Value, +a: S.Atom) ->
  {stored(Model.callee3(S.Good{a},S.word(L.kind(wide)),wide),S.Good{a}) == G.execute(after(2n,False{}),late(S.Good{a},r1,r0,wide),S.Exact{}) : S.Value}:
  +here = late(S.Good{a},r1,r0,wide)
  +call = G.execute(saver(False{}),here,S.Exact{})
  %Equal.sym(S.Value,Model.callee3(S.Good{a},S.word(L.kind(wide)),wide),call,allocated(a,wide,r1,r0)) :
    {stored(_,S.Good{a}) == G.execute(after(2n,False{}),here,S.Exact{}) : S.Value}
  %Equal.sym(G.Expr,after(2n,False{}),open_save(after(2n,False{}),saver(False{})),split(False{})) :
    {stored(call,S.Good{a}) == G.execute(_,here,S.Exact{}) : S.Value}
  Equal.sym(S.Value,G.execute(open_save(after(2n,False{}),saver(False{})),here,S.Exact{}),stored(call,S.Good{a}),
    replaced(saver(False{}),a,r1,r0,wide))

def first(+wide: Bool, +r0: S.Value, +a: S.Atom) ->
  {modelled(S.Good{a},wide) == G.execute(after(1n,False{}),next(S.Good{a},env(r0,wide)),S.Exact{}) : S.Value}:
  +k = after(2n,False{})
  +bytes = S.update(S.settle(Model.callee1(S.member(S.Good{a},2n),S.word(35n),S.word(11n),wide)),S.Good{a},2n)
  %Equal.sym(G.Expr,after(1n,False{}),open_next(after(1n,False{}),k),parted(False{})) :
    {modelled(S.Good{a},wide) == G.execute(_,next(S.Good{a},env(r0,wide)),S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(open_next(after(1n,False{}),k),next(S.Good{a},env(r0,wide)),S.Exact{}),
      S.chain(bytes,+r => G.execute(k,late(r,S.Good{a},r0,wide),S.Exact{})),appended(k,a,wide,r0)) : {modelled(S.Good{a},wide) == _ : S.Value}
  followed(bytes,+r => stored(Model.callee3(r,S.word(L.kind(wide)),wide),r),+r => G.execute(k,late(r,S.Good{a},r0,wide),S.Exact{}),
    +b => second(wide,S.Good{a},r0,b))

def running(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {Model.run(True{},False{},events,on,code,locals,params,wide) == G.eval(tree(False{}),C.inputs(True{},False{},events,on,code,locals,params,wide),S.Exact{}) : S.Value}:
  +start = state(events,on,code,locals,params)
  +given = C.inputs(True{},False{},events,on,code,locals,params,wide)
  +table = S.update(G.execute(recorder(False{}),env(start,wide),S.Exact{}),start,0n)
  +model = Model.run(True{},False{},events,on,code,locals,params,wide)
  +k = after(1n,False{})
  %Equal.sym(G.Expr,G.prepare(tree(False{}),given),open_root(root(False{}),recorder(False{}),k),ready(False{},events,on,code,locals,params,wide)) :
    {model == G.execute(_,given,S.Exact{}) : S.Value}
  %Equal.sym(S.Value,G.execute(open_root(root(False{}),recorder(False{}),k),given,S.Exact{}),S.chain(table,+r => G.execute(k,next(r,env(start,wide)),S.Exact{})),
      opened(False{},recorder(False{}),k,S.Exact{},events,on,code,locals,params,wide)) : {model == _ : S.Value}
  Equal.trans(S.Value,model,S.chain(table,+r => modelled(r,wide)),S.chain(table,+r => G.execute(k,next(r,env(start,wide)),S.Exact{})),
    begun(events,on,code,locals,params,wide),
    followed(table,+r => modelled(r,wide),+r => G.execute(k,next(r,env(start,wide)),S.Exact{}),+a => first(wide,start,a)))

# The model and the source take the same steps, also without the entry
# condition.
def translation(regions: Bool, omitted: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {Model.run(regions,omitted,events,on,code,locals,params,wide) == G.eval(C.tree(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{}) : S.Value}:
  match regions omitted:
    case False{} True{}: {==}
    case False{} False{}: {==}
    case True{} True{}: {==}
    case True{} False{}: running(events,on,code,locals,params,wide)

def L.mark(regions,omitted,events,on,code,locals,params,wide,ok):
  +regions = regions
  +omitted = omitted
  +events = events
  +on = on
  +code = code
  +locals = locals
  +params = params
  +wide = wide
  Equal.trans(S.Value,Model.run(regions,omitted,events,on,code,locals,params,wide),G.eval(C.tree(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{}),
    S.Good{L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)},
    translation(regions,omitted,events,on,code,locals,params,wide),result(False{},regions,omitted,events,on,code,locals,params,wide,ok))

def Safety.total(regions,omitted,events,on,code,locals,params,wide,ok):
  +regions = regions
  +omitted = omitted
  +events = events
  +on = on
  +code = code
  +locals = locals
  +params = params
  +wide = wide
  (L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide),L.mark(regions,omitted,events,on,code,locals,params,wide,ok))

def Safety.satisfiable():
  (True{},(False{},(Nil{},(True{},([11n],(Nil{},(1n,(False{},{==}))))))))

def Safety.calls(regions,omitted,events,on,code,locals,params,wide,ok):
  +regions = regions
  +omitted = omitted
  +events = events
  +on = on
  +code = code
  +locals = locals
  +params = params
  +wide = wide
  +ok = ok
  +want : S.Value = S.Good{L.result(Bool.and(regions,Bool.not(omitted)),on,events,code,locals,params,wide)}
  +plain = G.eval(C.tree(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{})
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{}),want,plain,
    result(True{},regions,omitted,events,on,code,locals,params,wide,ok),Equal.sym(S.Value,plain,want,result(False{},regions,omitted,events,on,code,locals,params,wide,ok)))
