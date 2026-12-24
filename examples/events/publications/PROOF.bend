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

# The statements after the early return.
def statements(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{G.If{test,yes,no}}: no
    case _: G.Abort{}

def env(r: S.Value, wide: Bool) -> G.Env:
  G.Bind{29n,S.bit(wide),G.Bind{1n,r,G.EmptyEnv{}}}

def state(events: List<&2,List<&2,Nat>>, on: Bool, code: List<&2,Nat>, locals: List<&2,List<&2,Nat>>, params: Nat) -> S.Value:
  S.Good{L.record(events,on,code,locals,params)}

# What follows the first n statements.
def after(+t: Bool, n: Nat, +p: S.Policy, +r: S.Value, +wide: Bool) -> S.Value:
  G.eval(N.remaining(n,statements(tree(t))),env(r,wide),p)

# The two calls that return a table or a pair.
def call_of(e: G.Expr) -> G.Expr:
  match e:
    case G.Block{x}: call_of(x)
    case G.Let{i,G.Share{G.Update{1n,0n,call}},rest}: call
    case G.Let{i,G.Share{call},rest}: call
    case _: G.Abort{}

def called(+t: Bool, n: Nat, +p: S.Policy, +r: S.Value, +wide: Bool) -> S.Value:
  G.eval(call_of(N.remaining(n,statements(tree(t)))),env(r,wide),p)

# The body of cg_save after its new local.
def inner(e: G.Expr) -> G.Expr:
  match e:
    case G.Call{i,frame}: inner(frame)
    case G.Let{28n,x,rest}: rest
    case G.Let{i,x,rest}: inner(rest)
    case G.If{pre,yes,no}: inner(yes)
    case G.Block{x}: inner(x)
    case _: G.Abort{}

def emitted(+t: Bool, +p: S.Policy, +local: S.Value, +r: S.Value, +wide: Bool) -> S.Value:
  G.eval(inner(call_of(N.remaining(2n,statements(tree(t))))),G.Bind{28n,local,G.Bind{23n,S.word(L.kind(wide)),G.Bind{22n,r,G.EmptyEnv{}}}},p)

def opened(+t: Bool, p: S.Policy, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) ->
  {G.eval(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide),p) ==
    S.chain(S.update(called(t,0n,p,state(events,on,code,locals,params),wide),state(events,on,code,locals,params),0n),+r => after(t,1n,p,r,wide)) : S.Value}:
  match t p on:
    case True{} S.Exact{} True{}: {==}
    case True{} S.Exact{} False{}: {==}
    case False{} S.Exact{} True{}: {==}
    case False{} S.Exact{} False{}: {==}
    case True{} S.Modulo{m} True{}: {==}
    case True{} S.Modulo{m} False{}: {==}
    case False{} S.Modulo{m} True{}: {==}
    case False{} S.Modulo{m} False{}: {==}

# Both bytes are below 128, so no loop runs.
def written(+t: Bool, p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {after(t,1n,p,state(events,on,code,locals,params),wide) == after(t,2n,p,state(events,on,S.concat(code,[35n,11n]),locals,params),wide) : S.Value}:
  match t p:
    case True{} S.Exact{}: {==}
    case False{} S.Exact{}: {==}
    case True{} S.Modulo{m}: {==}
    case False{} S.Modulo{m}: {==}

# The three results of cg_save go back into the record.
def stored(v: S.Value, r: S.Value) -> S.Value:
  S.chain(v,+v => S.chain(S.update(S.second(S.first(v)),r,3n),+r => S.chain(S.update(S.first(S.second(v)),r,0n),+r =>
    S.chain(S.update(S.settle(S.second(S.second(v))),r,2n),+r => S.apply(~S.pair,S.first(S.first(v)),r)))))

def closing(+t: Bool, p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) ->
  {after(t,2n,p,state(events,on,code,locals,params),wide) ==
    stored(called(t,2n,p,state(events,on,code,locals,params),wide),state(events,on,code,locals,params)) : S.Value}:
  match t p wide:
    case True{} S.Exact{} True{}: {==}
    case True{} S.Exact{} False{}: {==}
    case False{} S.Exact{} True{}: {==}
    case False{} S.Exact{} False{}: {==}
    case True{} S.Modulo{m} True{}: {==}
    case True{} S.Modulo{m} False{}: {==}
    case False{} S.Modulo{m} True{}: {==}
    case False{} S.Modulo{m} False{}: {==}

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
  {called(t,0n,S.Exact{},state(events,on,code,locals,params),wide) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}:
  match t:
    case False{}: same
    case True{}:
      +want = S.table(L.logged(on,events,code,35n,11n))
      %Equal.sym(Bool,E.fits(S.count(code)),True{},fits) : {tested(_,on,events,code) == want : S.Value}
      same

def recorded(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool, +fits: {E.fits(S.count(code)) == True{} : Bool}) ->
  {called(t,0n,S.Exact{},state(events,on,code,locals,params),wide) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}:
  recorded_in(t,events,on,code,locals,params,wide,fits,rows(on,events,code,Equal.cong(Bool,S.Value,+b => S.bit(b),E.fits(S.count(code)),True{},fits)))

def recorded_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) ->
  {called(False{},0n,S.Modulo{m},state(events,on,code,locals,params),wide) == S.table(L.logged(on,events,code,35n,11n)) : S.Value}:
  match on:
    case False{}: {==}
    case True{}:
      %R.materialized(events,[S.Scalar{B.low(32n,S.count(code))},S.Scalar{11n},S.Scalar{35n}]) :
        {called(False{},0n,S.Modulo{m},state(events,True{},code,locals,params),wide) == S.table(_) : S.Value}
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

def saving(+t: Bool, +safe: Bool, +slot: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool) -> S.Value:
  +r = state(events,on,code,locals,params)
  allowed(t,safe,S.count(code),slot,S.bind(bounded(t,safe,allotted(safe,locals,L.kind(wide),slot)),+v => emitted(t,S.Exact{},v,r,wide)))

def entered(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) ->
  {called(t,2n,S.Exact{},state(events,on,code,locals,params),wide) ==
    saving(t,S.safe(S.Plus{},63n,params,S.rows(locals)),A.slot(params,locals),events,on,code,locals,params,wide) : S.Value}:
  match t wide:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def passed(+a: Bool, +b: Bool, +local: S.Value, +log: S.Value, +out: S.Value, ok: T.Active(E.both(a,b))) ->
  {S.choose(E.both(a,b),S.apply(~S.pair,local,S.apply(~S.pair,S.choose(S.choose(S.bit(a),E.both(b,True{}),S.bit(False{})),log,S.Fault{}),out)),S.Fault{}) ==
   S.apply(~S.pair,local,S.apply(~S.pair,log,out)) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

def plain(+slot: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +ty: Nat) -> S.Value:
  S.apply(~S.pair,S.Good{added(locals,ty,slot)},I.source(events,True{},on,code,33n,slot))

def unguarded(t: Bool, +slot: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool,
              +ok: {E.both(E.fits(S.count(code)),E.fits(slot)) == S.bit(True{}) : S.Value}) ->
  {saving(t,True{},slot,events,on,code,locals,params,wide) == plain(slot,events,on,code,locals,L.kind(wide)) : S.Value}:
  match t wide:
    case False{} True{}: {==}
    case False{} False{}: {==}
    case True{} +w:
      +log = S.choose(S.bit(on),I.row(events,code,33n,slot),S.table(events))
      passed(E.fits(S.count(code)),E.fits(slot),S.Good{added(locals,L.kind(w),slot)},log,S.bind(P.cast(33n),+v => U.op(code,v,slot)),
        T.yes(E.both(E.fits(S.count(code)),E.fits(slot)),ok))

def reserved(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
             safe: {S.safe(S.Plus{},63n,params,S.rows(locals)) == True{} : Bool},
             +ok: {E.both(E.fits(S.count(code)),E.fits(A.slot(params,locals))) == S.bit(True{}) : S.Value}) ->
  {called(t,2n,S.Exact{},state(events,on,code,locals,params),wide) == S.Good{saved(on,events,code,locals,L.kind(wide),A.slot(params,locals))} : S.Value}:
  +slot = A.slot(params,locals)
  +flag = S.safe(S.Plus{},63n,params,S.rows(locals))
  +want : S.Value = S.Good{saved(on,events,code,locals,L.kind(wide),slot)}
  +middle = plain(slot,events,on,code,locals,L.kind(wide))
  +local : S.Value = S.Good{added(locals,L.kind(wide),slot)}
  Equal.trans(S.Value,called(t,2n,S.Exact{},state(events,on,code,locals,params),wide),saving(t,flag,slot,events,on,code,locals,params,wide),want,
    entered(t,events,on,code,locals,params,wide),
    Equal.trans(S.Value,saving(t,flag,slot,events,on,code,locals,params,wide),saving(t,True{},slot,events,on,code,locals,params,wide),want,
      Equal.cong(Bool,S.Value,+b => saving(t,b,slot,events,on,code,locals,params,wide),flag,True{},safe),
      Equal.trans(S.Value,saving(t,True{},slot,events,on,code,locals,params,wide),middle,want,unguarded(t,slot,events,on,code,locals,params,wide,ok),
        Equal.cong(S.Value,S.Value,+v => S.apply(~S.pair,local,v),I.source(events,True{},on,code,33n,slot),S.Good{I.effect(events,True{},on,code,33n,slot)},
          I.verified(events,True{},on,code,33n,slot,E.split(E.fits(S.count(code)),E.fits(slot),T.yes(E.both(E.fits(S.count(code)),E.fits(slot)),ok)),{==})))))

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

def reserved_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) ->
  {called(False{},2n,S.Modulo{m},state(events,on,code,locals,params),wide) == S.Good{saved(on,events,code,locals,L.kind(wide),A.slot(params,locals))} : S.Value}:
  match wide:
    case True{}: numbered(events,on,code,locals,126n,A.slot(params,locals))
    case False{}: numbered(events,on,code,locals,127n,A.slot(params,locals))

def tidy(+on: Bool, +rows: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +ty: Nat, +slot: Nat) ->
  {stored(S.Good{saved(on,rows,out,locals,ty,slot)},state(rows,on,out,locals,params)) ==
   S.Good{S.Pair{S.Word{slot},L.record(L.logged(on,rows,out,33n,slot),on,S.concat(out,N.instruction(33n,slot)),S.extend_rows(locals,[ty]),params)}} : S.Value}:
  %R.materialized(locals,[S.Scalar{ty}]) :
    {stored(S.Good{saved(on,rows,out,locals,ty,slot)},state(rows,on,out,locals,params)) ==
     S.Good{S.Pair{S.Word{slot},L.record(L.logged(on,rows,out,33n,slot),on,S.concat(out,N.instruction(33n,slot)),_,params)}} : S.Value}
  {==}

def whole(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, +wide: Bool,
          one: {called(t,0n,p,state(events,on,code,locals,params),wide) == S.table(L.logged(on,events,code,35n,11n)) : S.Value},
          two: {called(t,2n,p,state(L.logged(on,events,code,35n,11n),on,S.concat(code,[35n,11n]),locals,params),wide) ==
                S.Good{saved(on,L.logged(on,events,code,35n,11n),S.concat(code,[35n,11n]),locals,L.kind(wide),A.slot(params,locals))} : S.Value}) ->
  {G.eval(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide),p) == S.Good{L.marked(on,events,code,locals,params,wide)} : S.Value}:
  +rows = L.logged(on,events,code,35n,11n)
  +out = S.concat(code,[35n,11n])
  +first = state(events,on,code,locals,params)
  +last = state(rows,on,out,locals,params)
  +want : S.Value = S.Good{L.marked(on,events,code,locals,params,wide)}
  %Equal.sym(S.Value,G.eval(tree(t),C.inputs(True{},False{},events,on,code,locals,params,wide),p),
      S.chain(S.update(called(t,0n,p,first,wide),first,0n),+r => after(t,1n,p,r,wide)),opened(t,p,events,on,code,locals,params,wide)) :
    {_ == want : S.Value}
  %Equal.sym(S.Value,called(t,0n,p,first,wide),S.table(rows),one) :
    {S.chain(S.update(_,first,0n),+r => after(t,1n,p,r,wide)) == want : S.Value}
  %Equal.sym(S.Value,after(t,1n,p,state(rows,on,code,locals,params),wide),after(t,2n,p,last,wide),written(t,p,rows,on,code,locals,params,wide)) :
    {_ == want : S.Value}
  %Equal.sym(S.Value,after(t,2n,p,last,wide),stored(called(t,2n,p,last,wide),last),closing(t,p,rows,on,out,locals,params,wide)) :
    {_ == want : S.Value}
  %Equal.sym(S.Value,called(t,2n,p,last,wide),S.Good{saved(on,rows,out,locals,L.kind(wide),A.slot(params,locals))},two) :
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
    reserved(t,L.logged(on,events,code,35n,11n),on,out,locals,params,wide,safe,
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

def translated(regions: Bool, omitted: Bool, +events: List<&2,List<&2,Nat>>, on: Bool, +code: List<&2,Nat>, +locals: List<&2,List<&2,Nat>>, +params: Nat, wide: Bool) ->
  {Model.run(regions,omitted,events,on,code,locals,params,wide) == G.eval(C.tree(),C.inputs(regions,omitted,events,on,code,locals,params,wide),S.Exact{}) : S.Value}:
  match regions omitted on wide:
    case False{} o f w: {==}
    case True{} True{} f w: {==}
    case True{} False{} True{} True{}: {==}
    case True{} False{} True{} False{}: {==}
    case True{} False{} False{} True{}: {==}
    case True{} False{} False{} False{}: {==}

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
    translated(regions,omitted,events,on,code,locals,params,wide),result(False{},regions,omitted,events,on,code,locals,params,wide,ok))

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
