import Base
import ./Bits.bend as B
import ./EventInstruction.bend as I
import ./EventMachine.bend as M
import ./Event.bend as E
import ./Fields.bend as F
import ./Goose.bend as G
import ./Immediate.bend as U
import ./Parts.bend as P
import ./Refine.bend as R
import ./RowPush.bend as Rows
import ./Semantics.bend as S
import ./Token.bend as T

def instruction(+tag: Nat, +slot: Nat) -> List<&2,Nat>:
  B.low(8n,tag) <> P.unsigned(slot)

# An access to a parameter, or with recording off, leaves the table alone.
def logged(+events: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat, +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> List<&2,List<&2,Nat>>:
  Bool.pick(List<&2,List<&2,Nat>>,Bool.and(I.access(params,slot),on),
    S.extend_rows(events,[B.low(32n,S.count(code)),B.low(32n,slot),B.low(8n,tag)]),events)

def record(events: List<&2,List<&2,Nat>>, on: Bool, code: List<&2,Nat>, params: Nat) -> S.Atom:
  S.Field{0n,S.Table{events},S.Field{1n,S.Bit{on},S.Field{2n,S.Buffer{code,Nil{}},S.Field{25n,S.Word{params},S.EmptyRecord{}}}}}

def state(events: List<&2,List<&2,Nat>>, on: Bool, code: List<&2,Nat>, params: Nat) -> S.Value:
  S.Good{record(events,on,code,params)}

def both(pair: S.Value, r: S.Value, next: @+r:S.Value -> S.Value) -> S.Value:
  S.chain(pair,+pair => S.chain(S.update(S.first(pair),r,0n),+r =>
    S.chain(S.update(S.settle(S.second(pair)),r,2n),next)))

def bytes(out: S.Value, r: S.Value, next: @+r:S.Value -> S.Value) -> S.Value:
  S.chain(S.update(S.settle(out),r,2n),next)

# What one access, constant or operation leaves in the record.
def appended(rows: List<&2,List<&2,Nat>>, xs: List<&2,Nat>, ys: List<&2,Nat>) -> S.Value:
  S.Good{S.Pair{S.Table{rows},S.Buffer{xs,ys}}}

def accessed(+events: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat, +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> S.Value:
  appended(logged(events,on,params,code,tag,slot),code,instruction(tag,slot))

# Replace one call by its result. The rest of the caller stays opaque.
def event_step(+out: S.Value, next: @+r:S.Value -> S.Value,
               +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat,
               +rows: List<&2,List<&2,Nat>>, +ys: List<&2,Nat>,
               done: {out == appended(rows,code,ys) : S.Value}) ->
  {both(out,state(events,on,code,params),next) == next(state(rows,on,S.joined(code,ys),params)) : S.Value}:
  %Equal.sym(S.Value,out,appended(rows,code,ys),done) :
    {both(_,state(events,on,code,params),next) == next(state(rows,on,S.joined(code,ys),params)) : S.Value}
  {==}

def byte_step(+out: S.Value, next: @+r:S.Value -> S.Value,
              +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +ys: List<&2,Nat>,
              done: {out == S.Good{S.Buffer{code,ys}} : S.Value}) ->
  {bytes(out,state(events,on,code,params),next) == next(state(events,on,S.joined(code,ys),params)) : S.Value}:
  %Equal.sym(S.Value,out,S.Good{S.Buffer{code,ys}},done) :
    {bytes(_,state(events,on,code,params),next) == next(state(events,on,S.joined(code,ys),params)) : S.Value}
  {==}

def joined(+xs: List<&2,Nat>, ys: List<&2,Nat>) -> {S.joined(xs,ys) == S.concat(xs,ys) : List<&2,Nat>}:
  match ys:
    case Nil{}: Equal.sym(List<&2,Nat>,S.concat(xs,Nil{}),xs,F.empty(xs))
    case y <> more: {==}

# The access summary, for a table written cell by cell.
def chosen(+events: List<&2,List<&2,Nat>>, +active: Bool, +on: Bool, +a: Nat, +b: Nat, +t: Nat, +xs: List<&2,Nat>, +ys: List<&2,Nat>) ->
  {S.apply(~S.pair,I.when(events,active,on,S.table(S.extend_cells(events,[S.Scalar{a},S.Scalar{b},S.Scalar{t}]))),S.Good{S.Buffer{xs,ys}}) ==
   appended(Bool.pick(List<&2,List<&2,Nat>>,Bool.and(active,on),S.extend_rows(events,[a,b,t]),events),xs,ys) : S.Value}:
  match active on:
    case True{} True{}:
      %Rows.materialized(events,[S.Scalar{a},S.Scalar{b},S.Scalar{t}]) :
        {appended(S.extend_cells(events,[S.Scalar{a},S.Scalar{b},S.Scalar{t}]),xs,ys) == appended(_,xs,ys) : S.Value}
      {==}
    case True{} False{}: {==}
    case False{} _: {==}

def registered(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +slot: Nat, +tag: Nat) ->
  {M.source(events,on,code,params,slot,tag) == accessed(events,on,params,code,tag,slot) : S.Value}:
  +t = B.low(8n,tag)
  +log = I.when(events,I.access(params,slot),on,M.logged(events,code,t,slot))
  %Equal.sym(S.Value,U.op(code,S.word(t),slot),P.buffer(code,t <> P.unsigned(slot)),U.opcode(code,t,slot)) :
    {S.apply(~S.pair,log,_) == accessed(events,on,params,code,tag,slot) : S.Value}
  chosen(events,I.access(params,slot),on,B.low(32n,S.count(code)),B.low(32n,slot),t,code,instruction(tag,slot))

# With both conditions met, the tests before cg_get, cg_set and the
# nested cg_record all pass.
def guarded(+a: Bool, +b: Bool, +active: Bool, +on: Bool, +events: List<&2,List<&2,Nat>>, +row: S.Value, +out: S.Value,
            ok: T.Active(E.both(a,b))) ->
  {S.choose(E.both(a,b),S.apply(~S.pair,S.choose(S.bit(active),S.choose(S.choose(S.bit(a),E.both(b,True{}),S.bit(False{})),S.choose(S.bit(on),row,S.table(events)),S.Fault{}),S.table(events)),out),S.Fault{}) ==
   S.apply(~S.pair,I.when(events,active,on,row),out) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

# The calls of a captured caller, picked by the position of their let.
def call_of(e: G.Expr) -> G.Expr:
  match e:
    case G.Share{call}: call
    case G.Update{0n,2n,G.Settle{call}}: call
    case _: G.Abort{}

def picked(n: Nat, e: G.Expr) -> G.Expr:
  match n e:
    case n G.Block{x}: picked(n,x)
    case 0n G.Let{i,x,rest}: call_of(x)
    case 1n+n G.Let{i,x,rest}: picked(n,rest)
    case _ _: G.Abort{}

# A call without a condition on its inputs has one result under both policies.
def under(+call: G.Expr, +env: G.Env, p: S.Policy, +out: S.Atom, exact: {G.eval(call,env,S.Exact{}) == S.Good{out} : S.Value}) ->
  {G.eval(call,env,p) == S.Good{out} : S.Value}:
  match p:
    case S.Exact{}: exact
    case S.Modulo{m}: R.returned(call,env,m,out,exact)

# What follows the first n statements.
def remaining(n: Nat, e: G.Expr) -> G.Expr:
  match n e:
    case n G.Block{x}: remaining(n,x)
    case 0n e: e
    case 1n+n G.Let{i,x,rest}: remaining(n,rest)
    case _ _: G.Abort{}
