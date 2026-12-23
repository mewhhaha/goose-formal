import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./EventMachine.bend as M
import ./Fields.bend as F
import ./Goose.bend as G
import ./Immediate.bend as U
import ./LAWS.bend as L
import ./Parts.bend as P
import ./Refine.bend as R
import ./Requires.bend as Requires
import ./Residue.bend as Q
import ./Room.bend as Room
import ./RowPush.bend as Rows
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAddress.bend as A
import ./Token.bend as T

# The captured caller, with or without the callees' conditions tested.
def tree(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,K.enforce(C.tree(),Requires.rules()),C.tree())

# The four calls of the captured tree, picked by position.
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

def env(r: S.Value, cursor: Nat, amount: Nat, wide: Bool) -> G.Env:
  G.Bind{28n,S.bit(wide),G.Bind{2n,S.word64(amount),G.Bind{1n,S.word64(cursor),G.Bind{0n,r,G.EmptyEnv{}}}}}

def called(+t: Bool, n: Nat, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  G.eval(picked(n,tree(t)),env(r,cursor,amount,wide),p)

def both(pair: S.Value, r: S.Value, next: @+r:S.Value -> S.Value) -> S.Value:
  S.chain(pair,+pair => S.chain(S.update(S.first(pair),r,0n),+r =>
    S.chain(S.update(S.settle(S.second(pair)),r,2n),next)))

def bytes(out: S.Value, r: S.Value, next: @+r:S.Value -> S.Value) -> S.Value:
  S.chain(S.update(S.settle(out),r,2n),next)

def fourth(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  both(called(t,5n,p,r,cursor,amount,wide),r,+r => r)

def third(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  bytes(called(t,4n,p,r,cursor,amount,wide),r,+r => fourth(t,p,r,cursor,amount,wide))

def second(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  bytes(called(t,3n,p,r,cursor,amount,wide),r,+r => third(t,p,r,cursor,amount,wide))

def source(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  both(called(t,0n,p,r,cursor,amount,wide),r,+r => second(t,p,r,cursor,amount,wide))

def record(events: List<&2,List<&2,Nat>>, on: Bool, code: List<&2,Nat>, params: Nat) -> S.Value:
  S.Good{L.record(events,on,code,params)}

def captured(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),p) == source(t,p,record(events,on,code,params),cursor,amount,wide) : S.Value}:
  match t:
    case True{}: {==}
    case False{}: {==}

# What one access, constant or operation leaves in the record.
def appended(rows: List<&2,List<&2,Nat>>, xs: List<&2,Nat>, ys: List<&2,Nat>) -> S.Value:
  S.Good{S.Pair{S.Table{rows},S.Buffer{xs,ys}}}

def accessed(+events: List<&2,List<&2,Nat>>, +on: Bool, +params: Nat, +code: List<&2,Nat>, +tag: Nat, +slot: Nat) -> S.Value:
  appended(L.logged(events,on,params,code,tag,slot),code,L.instruction(tag,slot))

def constant(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(t,3n,S.Exact{},record(events,on,code,params),cursor,amount,wide) == S.Good{S.Buffer{code,A.bytes(S.bits64(amount),wide)}} : S.Value}:
  match t:
    case True{}: A.emitted(code,S.bits64(amount),wide)
    case False{}: A.emitted(code,S.bits64(amount),wide)

def operation(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(t,4n,S.Exact{},record(events,on,code,params),cursor,amount,wide) == S.Good{S.Buffer{code,[A.opcode(wide)]}} : S.Value}:
  match t wide:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

# Both hold under either policy, without a condition on the inputs.
def under(+t: Bool, +n: Nat, p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool, +out: S.Atom,
          exact: {called(t,n,S.Exact{},r,cursor,amount,wide) == S.Good{out} : S.Value}) ->
  {called(t,n,p,r,cursor,amount,wide) == S.Good{out} : S.Value}:
  match p:
    case S.Exact{}: exact
    case S.Modulo{m}: R.returned(picked(n,tree(t)),env(r,cursor,amount,wide),m,out,exact)

# Replace one call by its result. The rest of the caller stays opaque.
def event_step(+out: S.Value, next: @+r:S.Value -> S.Value,
               +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat,
               +rows: List<&2,List<&2,Nat>>, +ys: List<&2,Nat>,
               done: {out == appended(rows,code,ys) : S.Value}) ->
  {both(out,record(events,on,code,params),next) == next(record(rows,on,S.joined(code,ys),params)) : S.Value}:
  %Equal.sym(S.Value,out,appended(rows,code,ys),done) :
    {both(_,record(events,on,code,params),next) == next(record(rows,on,S.joined(code,ys),params)) : S.Value}
  {==}

def byte_step(+out: S.Value, next: @+r:S.Value -> S.Value,
              +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +ys: List<&2,Nat>,
              done: {out == S.Good{S.Buffer{code,ys}} : S.Value}) ->
  {bytes(out,record(events,on,code,params),next) == next(record(events,on,S.joined(code,ys),params)) : S.Value}:
  %Equal.sym(S.Value,out,S.Good{S.Buffer{code,ys}},done) :
    {bytes(_,record(events,on,code,params),next) == next(record(events,on,S.joined(code,ys),params)) : S.Value}
  {==}

def step0(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,Nat>,
          get: {called(t,0n,p,record(events,on,code,params),cursor,amount,wide) == appended(rows,code,ys) : S.Value}) ->
  {source(t,p,record(events,on,code,params),cursor,amount,wide) == second(t,p,record(rows,on,S.joined(code,ys),params),cursor,amount,wide) : S.Value}:
  event_step(called(t,0n,p,record(events,on,code,params),cursor,amount,wide),+r => second(t,p,r,cursor,amount,wide),events,on,code,params,rows,ys,get)

def joined(+xs: List<&2,Nat>, ys: List<&2,Nat>) -> {S.joined(xs,ys) == S.concat(xs,ys) : List<&2,Nat>}:
  match ys:
    case Nil{}: Equal.sym(List<&2,Nat>,S.concat(xs,Nil{}),xs,F.empty(xs))
    case y <> more: {==}

def step1(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {second(t,p,record(events,on,code,params),cursor,amount,wide) == third(t,p,record(events,on,S.concat(code,A.bytes(S.bits64(amount),wide)),params),cursor,amount,wide) : S.Value}:
  +ys = A.bytes(S.bits64(amount),wide)
  %joined(code,ys) :
    {second(t,p,record(events,on,code,params),cursor,amount,wide) == third(t,p,record(events,on,_,params),cursor,amount,wide) : S.Value}
  byte_step(called(t,3n,p,record(events,on,code,params),cursor,amount,wide),+r => third(t,p,r,cursor,amount,wide),events,on,code,params,ys,
    under(t,3n,p,record(events,on,code,params),cursor,amount,wide,S.Buffer{code,ys},constant(t,events,on,code,params,cursor,amount,wide)))

def step2(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {third(t,p,record(events,on,code,params),cursor,amount,wide) == fourth(t,p,record(events,on,S.concat(code,[A.opcode(wide)]),params),cursor,amount,wide) : S.Value}:
  byte_step(called(t,4n,p,record(events,on,code,params),cursor,amount,wide),+r => fourth(t,p,r,cursor,amount,wide),events,on,code,params,[A.opcode(wide)],
    under(t,4n,p,record(events,on,code,params),cursor,amount,wide,S.Buffer{code,[A.opcode(wide)]},operation(t,events,on,code,params,cursor,amount,wide)))

def step3(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,Nat>,
          set: {called(t,5n,p,record(events,on,code,params),cursor,amount,wide) == appended(rows,code,ys) : S.Value}) ->
  {fourth(t,p,record(events,on,code,params),cursor,amount,wide) == record(rows,on,S.joined(code,ys),params) : S.Value}:
  event_step(called(t,5n,p,record(events,on,code,params),cursor,amount,wide),+r => r,events,on,code,params,rows,ys,set)

def advanced(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool,
             get: {called(t,0n,p,record(events,on,code,params),cursor,amount,wide) == accessed(events,on,params,code,32n,S.bits64(cursor)) : S.Value},
             set: {called(t,5n,p,record(L.logged(events,on,params,code,32n,S.bits64(cursor)),on,L.summed(code,S.bits64(cursor),S.bits64(amount),wide),params),cursor,amount,wide) ==
                   accessed(L.logged(events,on,params,code,32n,S.bits64(cursor)),on,params,L.summed(code,S.bits64(cursor),S.bits64(amount),wide),33n,S.bits64(cursor)) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),p) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  +i = S.bits64(cursor)
  +v = S.bits64(amount)
  +rows = L.logged(events,on,params,code,32n,i)
  +a = S.concat(code,L.instruction(32n,i))
  +b = S.concat(a,A.bytes(v,wide))
  +c = L.summed(code,i,v,wide)
  +last = L.logged(rows,on,params,c,33n,i)
  +s0 = source(t,p,record(events,on,code,params),cursor,amount,wide)
  +s1 = second(t,p,record(rows,on,a,params),cursor,amount,wide)
  +s2 = third(t,p,record(rows,on,b,params),cursor,amount,wide)
  +s3 = fourth(t,p,record(rows,on,c,params),cursor,amount,wide)
  +s4 = record(last,on,S.concat(c,L.instruction(33n,i)),params)
  Equal.trans(S.Value,G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),p),s0,s4,captured(t,p,events,on,code,params,cursor,amount,wide),
    Equal.trans(S.Value,s0,s1,s4,step0(t,p,events,on,code,params,cursor,amount,wide,rows,L.instruction(32n,i),get),
      Equal.trans(S.Value,s1,s2,s4,step1(t,p,rows,on,a,params,cursor,amount,wide),
        Equal.trans(S.Value,s2,s3,s4,step2(t,p,rows,on,b,params,cursor,amount,wide),
          step3(t,p,rows,on,c,params,cursor,amount,wide,last,L.instruction(33n,i),set)))))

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
  chosen(events,I.access(params,slot),on,B.low(32n,S.count(code)),B.low(32n,slot),t,code,L.instruction(tag,slot))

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

def get_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(False{},0n,S.Modulo{m},record(events,on,code,params),cursor,amount,wide) == accessed(events,on,params,code,32n,S.bits64(cursor)) : S.Value}:
  registered(events,on,code,params,S.bits64(cursor),32n)

def get_checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(S.bits64(cursor))) == S.bit(True{}) : S.Value}) ->
  {called(t,0n,S.Exact{},record(events,on,code,params),cursor,amount,wide) == accessed(events,on,params,code,32n,S.bits64(cursor)) : S.Value}:
  match t:
    case False{}: I.read(events,on,code,params,S.bits64(cursor),32n,ok,{==})
    case True{}:
      +a = E.fits(S.count(code))
      +b = E.fits(S.bits64(cursor))
      +want = accessed(events,on,params,code,32n,S.bits64(cursor))
      Equal.trans(S.Value,called(True{},0n,S.Exact{},record(events,on,code,params),cursor,amount,wide),I.source(events,I.access(params,S.bits64(cursor)),on,code,32n,S.bits64(cursor)),want,
        guarded(a,b,I.access(params,S.bits64(cursor)),on,events,I.row(events,code,32n,S.bits64(cursor)),
          S.bind(P.cast(32n),+v => U.op(code,v,S.bits64(cursor))),T.yes(E.both(a,b),ok)),
        I.read(events,on,code,params,S.bits64(cursor),32n,ok,{==}))

def set_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(False{},5n,S.Modulo{m},record(events,on,code,params),cursor,amount,wide) == accessed(events,on,params,code,33n,S.bits64(cursor)) : S.Value}:
  registered(events,on,code,params,S.bits64(cursor),33n)

def set_checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(S.bits64(cursor))) == S.bit(True{}) : S.Value}) ->
  {called(t,5n,S.Exact{},record(events,on,code,params),cursor,amount,wide) == accessed(events,on,params,code,33n,S.bits64(cursor)) : S.Value}:
  match t:
    case False{}: I.read(events,on,code,params,S.bits64(cursor),33n,ok,{==})
    case True{}:
      +a = E.fits(S.count(code))
      +b = E.fits(S.bits64(cursor))
      +want = accessed(events,on,params,code,33n,S.bits64(cursor))
      Equal.trans(S.Value,called(True{},5n,S.Exact{},record(events,on,code,params),cursor,amount,wide),I.source(events,I.access(params,S.bits64(cursor)),on,code,33n,S.bits64(cursor)),want,
        guarded(a,b,I.access(params,S.bits64(cursor)),on,events,I.row(events,code,33n,S.bits64(cursor)),
          S.bind(P.cast(33n),+v => U.op(code,v,S.bits64(cursor))),T.yes(E.both(a,b),ok)),
        I.read(events,on,code,params,S.bits64(cursor),33n,ok,{==}))

def sure(b: Bool, ok: T.Active(S.bit(b))) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def inside(x: Nat, y: Nat, small: {Nat.is_lt(x,y) == True{} : Bool}) -> Z.Below(x,y):
  match x y:
    case 0n 0n: Empty.absurd(Empty,Room.never(small))
    case 1n+i 0n: Empty.absurd(Empty,Room.never(small))
    case 0n 1n+j: Unit{}
    case 1n+i 1n+j: inside(i,j,small)

def holds(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  sure(b,T.yes(S.bit(b),ok))

# The entry condition gives both callees their conditions, the second
# one for the code as it is after the addition.
def start_ok(+code: List<&2,Nat>, +slot: Nat, room: Z.Below(Nat.add(23n,S.count(code)),Z.weight(31n)), fits: {E.fits(slot) == True{} : Bool}) ->
  {E.both(E.fits(S.count(code)),E.fits(slot)) == S.bit(True{}) : S.Value}:
  +n = E.fits(S.count(code))
  %Equal.sym(Bool,E.fits(slot),True{},fits) : {E.both(n,_) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,n,True{},Room.fits(S.count(code),Room.start(23n,S.count(code),Z.weight(31n),room))) :
    {E.both(_,True{}) == S.bit(True{}) : S.Value}
  {==}

def end_ok(+code: List<&2,Nat>, +slot: Nat, +v: Nat, +wide: Bool, room: Z.Below(Nat.add(23n,S.count(code)),Z.weight(31n)), fits: {E.fits(slot) == True{} : Bool}) ->
  {E.both(E.fits(S.count(L.summed(code,slot,v,wide))),E.fits(slot)) == S.bit(True{}) : S.Value}:
  +n = E.fits(S.count(L.summed(code,slot,v,wide)))
  %Equal.sym(Bool,E.fits(slot),True{},fits) : {E.both(n,_) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,n,True{},Room.fits(S.count(L.summed(code,slot,v,wide)),Room.summed(code,slot,v,wide,Z.weight(31n),room))) :
    {E.both(_,True{}) == S.bit(True{}) : S.Value}
  {==}

def checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +small: {Nat.is_lt(Nat.add(23n,S.count(code)),Z.weight(31n)) == True{} : Bool},
            +fits: {E.fits(S.bits64(cursor)) == True{} : Bool}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  +i = S.bits64(cursor)
  +v = S.bits64(amount)
  +n = Nat.add(23n,S.count(code))
  advanced(t,S.Exact{},events,on,code,params,cursor,amount,wide,
    get_checked(t,events,on,code,params,cursor,amount,wide,start_ok(code,i,inside(n,Z.weight(31n),small),fits)),
    set_checked(t,L.logged(events,on,params,code,32n,i),on,L.summed(code,i,v,wide),params,cursor,amount,wide,
      end_ok(code,i,v,wide,inside(n,Z.weight(31n),small),fits)))

def conditions(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, both: {S.bit(Bool.not(Z.high(31n,Nat.add(23n,S.count(code))))) == S.bit(True{}) : S.Value} &
               {S.bit(E.fits(S.bits64(cursor))) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  (small,fits) = both
  +n = Nat.add(23n,S.count(code))
  checked(t,events,on,code,params,cursor,amount,wide,
    Equal.trans(Bool,Nat.is_lt(n,Z.weight(31n)),Bool.not(Z.high(31n,n)),True{},
      Equal.sym(Bool,Bool.not(Z.high(31n,n)),Nat.is_lt(n,Z.weight(31n)),Z.within(31n,n)),holds(Bool.not(Z.high(31n,n)),small)),
    holds(E.fits(S.bits64(cursor)),fits))

def result(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, ok: {G.eval(Requires.entry(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  +a = Bool.not(Z.high(31n,Nat.add(23n,S.count(code))))
  +b = E.fits(S.bits64(cursor))
  conditions(t,events,on,code,params,cursor,amount,wide,E.split(a,b,T.yes(E.both(a,b),ok)))
