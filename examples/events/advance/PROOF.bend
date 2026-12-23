import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Emission.bend as N
import ./EmissionRoom.bend as Room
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
import ./RowPush.bend as Rows
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedAddress.bend as A
import ./Token.bend as T
import ./Model.bend as Model
import ./Safety.bend as Safety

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

def fourth(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  N.both(called(t,5n,p,r,cursor,amount,wide),r,+r => r)

def third(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  N.bytes(called(t,4n,p,r,cursor,amount,wide),r,+r => fourth(t,p,r,cursor,amount,wide))

def second(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  N.bytes(called(t,3n,p,r,cursor,amount,wide),r,+r => third(t,p,r,cursor,amount,wide))

def source(+t: Bool, +p: S.Policy, +r: S.Value, +cursor: Nat, +amount: Nat, +wide: Bool) -> S.Value:
  N.both(called(t,0n,p,r,cursor,amount,wide),r,+r => second(t,p,r,cursor,amount,wide))

def captured(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),p) == source(t,p,N.state(events,on,code,params),cursor,amount,wide) : S.Value}:
  match t:
    case True{}: {==}
    case False{}: {==}

def constant(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(t,3n,S.Exact{},N.state(events,on,code,params),cursor,amount,wide) == S.Good{S.Buffer{code,A.bytes(S.bits64(amount),wide)}} : S.Value}:
  match t:
    case True{}: A.emitted(code,S.bits64(amount),wide)
    case False{}: A.emitted(code,S.bits64(amount),wide)

def operation(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(t,4n,S.Exact{},N.state(events,on,code,params),cursor,amount,wide) == S.Good{S.Buffer{code,[A.opcode(wide)]}} : S.Value}:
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

def step0(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,Nat>,
          get: {called(t,0n,p,N.state(events,on,code,params),cursor,amount,wide) == N.appended(rows,code,ys) : S.Value}) ->
  {source(t,p,N.state(events,on,code,params),cursor,amount,wide) == second(t,p,N.state(rows,on,S.joined(code,ys),params),cursor,amount,wide) : S.Value}:
  N.event_step(called(t,0n,p,N.state(events,on,code,params),cursor,amount,wide),+r => second(t,p,r,cursor,amount,wide),events,on,code,params,rows,ys,get)

def step1(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {second(t,p,N.state(events,on,code,params),cursor,amount,wide) == third(t,p,N.state(events,on,S.concat(code,A.bytes(S.bits64(amount),wide)),params),cursor,amount,wide) : S.Value}:
  +ys = A.bytes(S.bits64(amount),wide)
  %N.joined(code,ys) :
    {second(t,p,N.state(events,on,code,params),cursor,amount,wide) == third(t,p,N.state(events,on,_,params),cursor,amount,wide) : S.Value}
  N.byte_step(called(t,3n,p,N.state(events,on,code,params),cursor,amount,wide),+r => third(t,p,r,cursor,amount,wide),events,on,code,params,ys,
    under(t,3n,p,N.state(events,on,code,params),cursor,amount,wide,S.Buffer{code,ys},constant(t,events,on,code,params,cursor,amount,wide)))

def step2(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {third(t,p,N.state(events,on,code,params),cursor,amount,wide) == fourth(t,p,N.state(events,on,S.concat(code,[A.opcode(wide)]),params),cursor,amount,wide) : S.Value}:
  N.byte_step(called(t,4n,p,N.state(events,on,code,params),cursor,amount,wide),+r => fourth(t,p,r,cursor,amount,wide),events,on,code,params,[A.opcode(wide)],
    under(t,4n,p,N.state(events,on,code,params),cursor,amount,wide,S.Buffer{code,[A.opcode(wide)]},operation(t,events,on,code,params,cursor,amount,wide)))

def step3(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +rows: List<&2,List<&2,Nat>>, +ys: List<&2,Nat>,
          set: {called(t,5n,p,N.state(events,on,code,params),cursor,amount,wide) == N.appended(rows,code,ys) : S.Value}) ->
  {fourth(t,p,N.state(events,on,code,params),cursor,amount,wide) == N.state(rows,on,S.joined(code,ys),params) : S.Value}:
  N.event_step(called(t,5n,p,N.state(events,on,code,params),cursor,amount,wide),+r => r,events,on,code,params,rows,ys,set)

def advanced(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool,
             get: {called(t,0n,p,N.state(events,on,code,params),cursor,amount,wide) == N.accessed(events,on,params,code,32n,S.bits64(cursor)) : S.Value},
             set: {called(t,5n,p,N.state(N.logged(events,on,params,code,32n,S.bits64(cursor)),on,L.summed(code,S.bits64(cursor),S.bits64(amount),wide),params),cursor,amount,wide) ==
                   N.accessed(N.logged(events,on,params,code,32n,S.bits64(cursor)),on,params,L.summed(code,S.bits64(cursor),S.bits64(amount),wide),33n,S.bits64(cursor)) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),p) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  +i = S.bits64(cursor)
  +v = S.bits64(amount)
  +rows = N.logged(events,on,params,code,32n,i)
  +a = S.concat(code,N.instruction(32n,i))
  +b = S.concat(a,A.bytes(v,wide))
  +c = L.summed(code,i,v,wide)
  +last = N.logged(rows,on,params,c,33n,i)
  +s0 = source(t,p,N.state(events,on,code,params),cursor,amount,wide)
  +s1 = second(t,p,N.state(rows,on,a,params),cursor,amount,wide)
  +s2 = third(t,p,N.state(rows,on,b,params),cursor,amount,wide)
  +s3 = fourth(t,p,N.state(rows,on,c,params),cursor,amount,wide)
  +s4 = N.state(last,on,S.concat(c,N.instruction(33n,i)),params)
  Equal.trans(S.Value,G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),p),s0,s4,captured(t,p,events,on,code,params,cursor,amount,wide),
    Equal.trans(S.Value,s0,s1,s4,step0(t,p,events,on,code,params,cursor,amount,wide,rows,N.instruction(32n,i),get),
      Equal.trans(S.Value,s1,s2,s4,step1(t,p,rows,on,a,params,cursor,amount,wide),
        Equal.trans(S.Value,s2,s3,s4,step2(t,p,rows,on,b,params,cursor,amount,wide),
          step3(t,p,rows,on,c,params,cursor,amount,wide,last,N.instruction(33n,i),set)))))

def get_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(False{},0n,S.Modulo{m},N.state(events,on,code,params),cursor,amount,wide) == N.accessed(events,on,params,code,32n,S.bits64(cursor)) : S.Value}:
  N.registered(events,on,code,params,S.bits64(cursor),32n)

def get_checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(S.bits64(cursor))) == S.bit(True{}) : S.Value}) ->
  {called(t,0n,S.Exact{},N.state(events,on,code,params),cursor,amount,wide) == N.accessed(events,on,params,code,32n,S.bits64(cursor)) : S.Value}:
  match t:
    case False{}: I.read(events,on,code,params,S.bits64(cursor),32n,ok,{==})
    case True{}:
      +a = E.fits(S.count(code))
      +b = E.fits(S.bits64(cursor))
      +want = N.accessed(events,on,params,code,32n,S.bits64(cursor))
      Equal.trans(S.Value,called(True{},0n,S.Exact{},N.state(events,on,code,params),cursor,amount,wide),I.source(events,I.access(params,S.bits64(cursor)),on,code,32n,S.bits64(cursor)),want,
        N.guarded(a,b,I.access(params,S.bits64(cursor)),on,events,I.row(events,code,32n,S.bits64(cursor)),
          S.bind(P.cast(32n),+v => U.op(code,v,S.bits64(cursor))),T.yes(E.both(a,b),ok)),
        I.read(events,on,code,params,S.bits64(cursor),32n,ok,{==}))

def set_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {called(False{},5n,S.Modulo{m},N.state(events,on,code,params),cursor,amount,wide) == N.accessed(events,on,params,code,33n,S.bits64(cursor)) : S.Value}:
  N.registered(events,on,code,params,S.bits64(cursor),33n)

def set_checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(S.bits64(cursor))) == S.bit(True{}) : S.Value}) ->
  {called(t,5n,S.Exact{},N.state(events,on,code,params),cursor,amount,wide) == N.accessed(events,on,params,code,33n,S.bits64(cursor)) : S.Value}:
  match t:
    case False{}: I.read(events,on,code,params,S.bits64(cursor),33n,ok,{==})
    case True{}:
      +a = E.fits(S.count(code))
      +b = E.fits(S.bits64(cursor))
      +want = N.accessed(events,on,params,code,33n,S.bits64(cursor))
      Equal.trans(S.Value,called(True{},5n,S.Exact{},N.state(events,on,code,params),cursor,amount,wide),I.source(events,I.access(params,S.bits64(cursor)),on,code,33n,S.bits64(cursor)),want,
        N.guarded(a,b,I.access(params,S.bits64(cursor)),on,events,I.row(events,code,33n,S.bits64(cursor)),
          S.bind(P.cast(33n),+v => U.op(code,v,S.bits64(cursor))),T.yes(E.both(a,b),ok)),
        I.read(events,on,code,params,S.bits64(cursor),33n,ok,{==}))

# The code length before the final access still fits an event's offset.
def summed_size(+code: List<&2,Nat>, +cursor: Nat, +amount: Nat, +wide: Bool, +cap: Nat, room: Z.Below(Nat.add(23n,S.count(code)),cap)) ->
  Z.Below(S.count(L.summed(code,cursor,amount,wide)),cap):
  +a = S.concat(code,N.instruction(32n,cursor))
  +b = S.concat(a,A.bytes(amount,wide))
  Room.grown(b,[A.opcode(wide)],1n,0n,cap,Unit{},
    Room.grown(a,A.bytes(amount,wide),11n,1n,cap,Room.constant_size(amount,wide),
      Room.grown(code,N.instruction(32n,cursor),11n,12n,cap,Room.access_size(32n,cursor),room)))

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
  %Equal.sym(Bool,n,True{},Room.fits(S.count(L.summed(code,slot,v,wide)),summed_size(code,slot,v,wide,Z.weight(31n),room))) :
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
    get_checked(t,events,on,code,params,cursor,amount,wide,start_ok(code,i,Room.inside(n,Z.weight(31n),small),fits)),
    set_checked(t,N.logged(events,on,params,code,32n,i),on,L.summed(code,i,v,wide),params,cursor,amount,wide,
      end_ok(code,i,v,wide,Room.inside(n,Z.weight(31n),small),fits)))

def conditions(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, both: {S.bit(Bool.not(Z.high(31n,Nat.add(23n,S.count(code))))) == S.bit(True{}) : S.Value} &
               {S.bit(E.fits(S.bits64(cursor))) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  (small,fits) = both
  +n = Nat.add(23n,S.count(code))
  checked(t,events,on,code,params,cursor,amount,wide,
    Equal.trans(Bool,Nat.is_lt(n,Z.weight(31n)),Bool.not(Z.high(31n,n)),True{},
      Equal.sym(Bool,Bool.not(Z.high(31n,n)),Nat.is_lt(n,Z.weight(31n)),Z.within(31n,n)),Room.holds(Bool.not(Z.high(31n,n)),small)),
    Room.holds(E.fits(S.bits64(cursor)),fits))

def result(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool, ok: {G.eval(Requires.entry(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) ==
   S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)} : S.Value}:
  +a = Bool.not(Z.high(31n,Nat.add(23n,S.count(code))))
  +b = E.fits(S.bits64(cursor))
  conditions(t,events,on,code,params,cursor,amount,wide,E.split(a,b,T.yes(E.both(a,b),ok)))

def translated(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +cursor: Nat, +amount: Nat, +wide: Bool) ->
  {Model.run(events,on,code,params,cursor,amount,wide) == G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}) : S.Value}:
  {==}

def L.advance(events,on,code,params,cursor,amount,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +cursor = cursor
  +amount = amount
  +wide = wide
  +want : S.Value = S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)}
  Equal.trans(S.Value,Model.run(events,on,code,params,cursor,amount,wide),G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}),want,
    translated(events,on,code,params,cursor,amount,wide),result(False{},events,on,code,params,cursor,amount,wide,ok))

def Safety.total(events,on,code,params,cursor,amount,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +cursor = cursor
  +amount = amount
  +wide = wide
  (L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide),L.advance(events,on,code,params,cursor,amount,wide,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(1n,(128n,(64n,(False{},{==})))))))

def Safety.calls(events,on,code,params,cursor,amount,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +cursor = cursor
  +amount = amount
  +wide = wide
  +ok = ok
  +want : S.Value = S.Good{L.advanced(events,on,code,params,S.bits64(cursor),S.bits64(amount),wide)}
  +plain = G.eval(C.tree(),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{})
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(events,on,code,params,cursor,amount,wide),S.Exact{}),want,plain,
    result(True{},events,on,code,params,cursor,amount,wide,ok),Equal.sym(S.Value,plain,want,result(False{},events,on,code,params,cursor,amount,wide,ok)))
