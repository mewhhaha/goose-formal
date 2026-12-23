import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Contracts.bend as K
import ./Emission.bend as N
import ./EmissionRoom.bend as Room
import ./Event.bend as E
import ./EventInstruction.bend as I
import ./Goose.bend as G
import ./Immediate.bend as U
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Parts.bend as P
import ./Requires.bend as Requires
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# The captured caller, with or without the callees' conditions tested.
def tree(checked: Bool) -> G.Expr:
  Bool.pick(G.Expr,checked,K.enforce(C.tree(),Requires.rules()),C.tree())

def env(r: S.Value, base: Nat, node: Nat, wide: Bool) -> G.Env:
  G.Bind{41n,S.bit(wide),G.Bind{2n,S.word64(node),G.Bind{1n,S.word64(base),G.Bind{0n,r,G.EmptyEnv{}}}}}

def called(+t: Bool, n: Nat, +p: S.Policy, +r: S.Value, +base: Nat, +node: Nat, +wide: Bool) -> S.Value:
  G.eval(N.picked(n,tree(t)),env(r,base,node,wide),p)

# The four calls after both reads write bytes only.
def third(+t: Bool, +p: S.Policy, +r: S.Value, +base: Nat, +node: Nat, +wide: Bool) -> S.Value:
  G.eval(N.remaining(6n,tree(t)),env(r,base,node,wide),p)

def second(+t: Bool, +p: S.Policy, +r: S.Value, +base: Nat, +node: Nat, +wide: Bool) -> S.Value:
  N.both(called(t,3n,p,r,base,node,wide),r,+r => third(t,p,r,base,node,wide))

def source(+t: Bool, +p: S.Policy, +r: S.Value, +base: Nat, +node: Nat, +wide: Bool) -> S.Value:
  N.both(called(t,0n,p,r,base,node,wide),r,+r => second(t,p,r,base,node,wide))

def captured(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,base,node,wide),p) == source(t,p,N.state(events,on,code,params),base,node,wide) : S.Value}:
  match t:
    case True{}: {==}
    case False{}: {==}

def pushed(xs: List<&2,Nat>, wide: Bool) -> List<&2,Nat>:
  match wide:
    case True{}: S.concat(S.concat(S.concat(xs,[66n,9n]),[134n]),[124n])
    case False{}: S.concat(S.concat(S.concat(S.concat(xs,[66n,9n]),[134n]),[167n]),[106n])

def together(+xs: List<&2,Nat>, +wide: Bool) -> {pushed(xs,wide) == S.concat(xs,L.scaled(wide)) : List<&2,Nat>}:
  match wide:
    case True{}:
      %Equal.sym(List<&2,Nat>,S.concat(S.concat(xs,[66n,9n]),[134n]),S.concat(xs,[66n,9n,134n]),P.assoc(xs,[66n,9n],[134n])) :
        {S.concat(_,[124n]) == S.concat(xs,[66n,9n,134n,124n]) : List<&2,Nat>}
      P.assoc(xs,[66n,9n,134n],[124n])
    case False{}:
      %Equal.sym(List<&2,Nat>,S.concat(S.concat(xs,[66n,9n]),[134n]),S.concat(xs,[66n,9n,134n]),P.assoc(xs,[66n,9n],[134n])) :
        {S.concat(S.concat(_,[167n]),[106n]) == S.concat(xs,[66n,9n,134n,167n,106n]) : List<&2,Nat>}
      %Equal.sym(List<&2,Nat>,S.concat(S.concat(xs,[66n,9n,134n]),[167n]),S.concat(xs,[66n,9n,134n,167n]),P.assoc(xs,[66n,9n,134n],[167n])) :
        {S.concat(_,[106n]) == S.concat(xs,[66n,9n,134n,167n,106n]) : List<&2,Nat>}
      P.assoc(xs,[66n,9n,134n,167n],[106n])

def closing(+t: Bool, p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool) ->
  {third(t,p,N.state(events,on,code,params),base,node,wide) == N.state(events,on,pushed(code,wide),params) : S.Value}:
  match t p wide:
    case True{} S.Exact{} True{}: {==}
    case True{} S.Exact{} False{}: {==}
    case False{} S.Exact{} True{}: {==}
    case False{} S.Exact{} False{}: {==}
    case True{} S.Modulo{m} True{}: {==}
    case True{} S.Modulo{m} False{}: {==}
    case False{} S.Modulo{m} True{}: {==}
    case False{} S.Modulo{m} False{}: {==}

def closed(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool) ->
  {third(t,p,N.state(events,on,code,params),base,node,wide) == N.state(events,on,S.concat(code,L.scaled(wide)),params) : S.Value}:
  %together(code,wide) : {third(t,p,N.state(events,on,code,params),base,node,wide) == N.state(events,on,_,params) : S.Value}
  closing(t,p,events,on,code,params,base,node,wide)

def addressed(+t: Bool, +p: S.Policy, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool,
              one: {called(t,0n,p,N.state(events,on,code,params),base,node,wide) == N.accessed(events,on,params,code,32n,S.bits64(base)) : S.Value},
              two: {called(t,3n,p,N.state(N.logged(events,on,params,code,32n,S.bits64(base)),on,S.concat(code,N.instruction(32n,S.bits64(base))),params),base,node,wide) ==
                    N.accessed(N.logged(events,on,params,code,32n,S.bits64(base)),on,params,S.concat(code,N.instruction(32n,S.bits64(base))),32n,S.bits64(node)) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,base,node,wide),p) == S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)} : S.Value}:
  +i = S.bits64(base)
  +j = S.bits64(node)
  +rows = N.logged(events,on,params,code,32n,i)
  +a = S.concat(code,N.instruction(32n,i))
  +last = N.logged(rows,on,params,a,32n,j)
  +b = S.concat(a,N.instruction(32n,j))
  +s0 = source(t,p,N.state(events,on,code,params),base,node,wide)
  +s1 = second(t,p,N.state(rows,on,a,params),base,node,wide)
  +s2 = third(t,p,N.state(last,on,b,params),base,node,wide)
  +s3 = N.state(last,on,S.concat(b,L.scaled(wide)),params)
  Equal.trans(S.Value,G.eval(tree(t),C.inputs(events,on,code,params,base,node,wide),p),s0,s3,captured(t,p,events,on,code,params,base,node,wide),
    Equal.trans(S.Value,s0,s1,s3,
      N.event_step(called(t,0n,p,N.state(events,on,code,params),base,node,wide),+r => second(t,p,r,base,node,wide),events,on,code,params,rows,N.instruction(32n,i),one),
      Equal.trans(S.Value,s1,s2,s3,
        N.event_step(called(t,3n,p,N.state(rows,on,a,params),base,node,wide),+r => third(t,p,r,base,node,wide),rows,on,a,params,last,N.instruction(32n,j),two),
        closed(t,p,last,on,b,params,base,node,wide))))

def base_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool) ->
  {called(False{},0n,S.Modulo{m},N.state(events,on,code,params),base,node,wide) == N.accessed(events,on,params,code,32n,S.bits64(base)) : S.Value}:
  N.registered(events,on,code,params,S.bits64(base),32n)

def base_checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(S.bits64(base))) == S.bit(True{}) : S.Value}) ->
  {called(t,0n,S.Exact{},N.state(events,on,code,params),base,node,wide) == N.accessed(events,on,params,code,32n,S.bits64(base)) : S.Value}:
  match t:
    case False{}: I.read(events,on,code,params,S.bits64(base),32n,ok,{==})
    case True{}:
      +a = E.fits(S.count(code))
      +b = E.fits(S.bits64(base))
      Equal.trans(S.Value,called(True{},0n,S.Exact{},N.state(events,on,code,params),base,node,wide),I.source(events,I.access(params,S.bits64(base)),on,code,32n,S.bits64(base)),
        N.accessed(events,on,params,code,32n,S.bits64(base)),
        N.guarded(a,b,I.access(params,S.bits64(base)),on,events,I.row(events,code,32n,S.bits64(base)),
          S.bind(P.cast(32n),+v => U.op(code,v,S.bits64(base))),T.yes(E.both(a,b),ok)),
        I.read(events,on,code,params,S.bits64(base),32n,ok,{==}))

def node_wrapped(+m: Nat, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool) ->
  {called(False{},3n,S.Modulo{m},N.state(events,on,code,params),base,node,wide) == N.accessed(events,on,params,code,32n,S.bits64(node)) : S.Value}:
  N.registered(events,on,code,params,S.bits64(node),32n)

def node_checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool, +ok: {E.both(E.fits(S.count(code)),E.fits(S.bits64(node))) == S.bit(True{}) : S.Value}) ->
  {called(t,3n,S.Exact{},N.state(events,on,code,params),base,node,wide) == N.accessed(events,on,params,code,32n,S.bits64(node)) : S.Value}:
  match t:
    case False{}: I.read(events,on,code,params,S.bits64(node),32n,ok,{==})
    case True{}:
      +a = E.fits(S.count(code))
      +b = E.fits(S.bits64(node))
      Equal.trans(S.Value,called(True{},3n,S.Exact{},N.state(events,on,code,params),base,node,wide),I.source(events,I.access(params,S.bits64(node)),on,code,32n,S.bits64(node)),
        N.accessed(events,on,params,code,32n,S.bits64(node)),
        N.guarded(a,b,I.access(params,S.bits64(node)),on,events,I.row(events,code,32n,S.bits64(node)),
          S.bind(P.cast(32n),+v => U.op(code,v,S.bits64(node))),T.yes(E.both(a,b),ok)),
        I.read(events,on,code,params,S.bits64(node),32n,ok,{==}))

def fitting(+n: Nat, +slot: Nat, small: {E.fits(n) == True{} : Bool}, fits: {E.fits(slot) == True{} : Bool}) ->
  {E.both(E.fits(n),E.fits(slot)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,E.fits(slot),True{},fits) : {E.both(E.fits(n),_) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,E.fits(n),True{},small) : {E.both(_,True{}) == S.bit(True{}) : S.Value}
  {==}

def read_size(+code: List<&2,Nat>, +slot: Nat, +cap: Nat, room: Z.Below(Nat.add(11n,S.count(code)),cap)) ->
  Z.Below(S.count(S.concat(code,N.instruction(32n,slot))),cap):
  Room.grown(code,N.instruction(32n,slot),11n,0n,cap,Room.access_size(32n,slot),room)

# Neither operand affects the length that the first event records. The
# second one records at most 11 more bytes.
def checked(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool, +small: {Nat.is_lt(Nat.add(11n,S.count(code)),Z.weight(31n)) == True{} : Bool},
            one: {E.fits(S.bits64(base)) == True{} : Bool}, two: {E.fits(S.bits64(node)) == True{} : Bool}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,base,node,wide),S.Exact{}) == S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)} : S.Value}:
  +i = S.bits64(base)
  +n = Nat.add(11n,S.count(code))
  +first = S.concat(code,N.instruction(32n,i))
  addressed(t,S.Exact{},events,on,code,params,base,node,wide,
    base_checked(t,events,on,code,params,base,node,wide,fitting(S.count(code),i,
      Room.fits(S.count(code),Room.start(11n,S.count(code),Z.weight(31n),Room.inside(n,Z.weight(31n),small))),one)),
    node_checked(t,N.logged(events,on,params,code,32n,i),on,first,params,base,node,wide,fitting(S.count(first),S.bits64(node),
      Room.fits(S.count(first),read_size(code,i,Z.weight(31n),Room.inside(n,Z.weight(31n),small))),two)))

def three(+a: Bool, +b: Bool, +c: Bool, ok: T.Active(S.choose(S.bit(a),S.choose(S.bit(b),S.bit(c),S.bit(False{})),S.bit(False{})))) ->
  {a == True{} : Bool} & ({b == True{} : Bool} & {c == True{} : Bool}):
  match a b c:
    case True{} True{} True{}: ({==},({==},{==}))
    case True{} True{} False{}: match ok:
    case True{} False{} _: match ok:
    case False{} _ _: match ok:

def conditions(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool, all: {Bool.not(Z.high(31n,Nat.add(11n,S.count(code)))) == True{} : Bool} &
               ({E.fits(S.bits64(base)) == True{} : Bool} & {E.fits(S.bits64(node)) == True{} : Bool})) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,base,node,wide),S.Exact{}) == S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)} : S.Value}:
  (small,(one,two)) = all
  +n = Nat.add(11n,S.count(code))
  checked(t,events,on,code,params,base,node,wide,Equal.trans(Bool,Nat.is_lt(n,Z.weight(31n)),Bool.not(Z.high(31n,n)),True{},
    Equal.sym(Bool,Bool.not(Z.high(31n,n)),Nat.is_lt(n,Z.weight(31n)),Z.within(31n,n)),small),one,two)

def result(+t: Bool, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool, ok: {G.eval(Requires.entry(),C.inputs(events,on,code,params,base,node,wide),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  {G.eval(tree(t),C.inputs(events,on,code,params,base,node,wide),S.Exact{}) == S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)} : S.Value}:
  +a = Bool.not(Z.high(31n,Nat.add(11n,S.count(code))))
  +b = E.fits(S.bits64(base))
  +c = E.fits(S.bits64(node))
  conditions(t,events,on,code,params,base,node,wide,three(a,b,c,T.yes(S.choose(S.bit(a),S.choose(S.bit(b),S.bit(c),S.bit(False{})),S.bit(False{})),ok)))

def translated(+events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +base: Nat, +node: Nat, +wide: Bool) ->
  {Model.run(events,on,code,params,base,node,wide) == G.eval(C.tree(),C.inputs(events,on,code,params,base,node,wide),S.Exact{}) : S.Value}:
  match wide:
    case True{}: {==}
    case False{}: {==}

def L.address(events,on,code,params,base,node,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +base = base
  +node = node
  +wide = wide
  +want : S.Value = S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)}
  Equal.trans(S.Value,Model.run(events,on,code,params,base,node,wide),G.eval(C.tree(),C.inputs(events,on,code,params,base,node,wide),S.Exact{}),want,translated(events,on,code,params,base,node,wide),result(False{},events,on,code,params,base,node,wide,ok))

def Safety.total(events,on,code,params,base,node,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +base = base
  +node = node
  +wide = wide
  (L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide),L.address(events,on,code,params,base,node,wide,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(1n,(128n,(64n,(False{},{==})))))))

def Safety.calls(events,on,code,params,base,node,wide,ok):
  +events = events
  +on = on
  +code = code
  +params = params
  +base = base
  +node = node
  +wide = wide
  +ok = ok
  +want : S.Value = S.Good{L.addressed(events,on,code,params,S.bits64(base),S.bits64(node),wide)}
  +plain = G.eval(C.tree(),C.inputs(events,on,code,params,base,node,wide),S.Exact{})
  Equal.trans(S.Value,G.eval(K.enforce(C.tree(),Requires.rules()),C.inputs(events,on,code,params,base,node,wide),S.Exact{}),want,plain,
    result(True{},events,on,code,params,base,node,wide,ok),Equal.sym(S.Value,plain,want,result(False{},events,on,code,params,base,node,wide,ok)))
