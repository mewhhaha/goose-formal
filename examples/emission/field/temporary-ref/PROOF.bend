import Base
import ./Bits.bend as B
import ./DecimalParts.bend as P
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Positive.bend as Pos
import ./Residue.bend as R
import ./RowChoice.bend as Ch
import ./RowRange.bend as D
import ./RowWalk.bend as Walk
import ./Safety.bend as Safety
import ./SearchCounter.bend as Q
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# The generated search is the walk of the source.
def round(+k: Nat,+e: G.Env,+v: S.Value) ->
  {Q.turn(G.lookup(e,2n),G.lookup(e,3n),v,S.bind(S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),
     +a => Model.scan5(k,G.lookup(e,2n),G.lookup(e,3n),a))) == Model.scan5(1n+k,G.lookup(e,2n),G.lookup(e,3n),v) : S.Value}:
  +r = G.lookup(e,2n)
  +w = G.lookup(e,3n)
  +read = S.apply(~S.index,S.member(r,23n),v)
  +rest = S.bind(S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),+a => Model.scan5(k,r,w,a))
  +test = S.binary(S.Lt{},S.Exact{},v,S.length(S.member(r,23n)))
  +miss = S.boundary(True{},0n)
  %Walk.share(read,S.binary(S.Eq{},S.Exact{},S.member(read,0n),w),S.member(read,1n),rest) :
    {S.choose(test,S.choose(S.seq(read,S.binary(S.Eq{},S.Exact{},S.member(read,0n),w)),S.seq(read,S.member(read,1n)),rest),miss) ==
     S.choose(test,_,miss) : S.Value}
  {==}

def rounds(n: Nat,+e: G.Env,+v: S.Value) ->
  {Q.walk(n,e,v,S.Exact{}) == Model.scan5(n,G.lookup(e,2n),G.lookup(e,3n),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +inc = S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n))
      +env : G.Env = G.Bind{4n,v,e}
      +r = G.lookup(e,2n)
      +w = G.lookup(e,3n)
      +out = Model.scan5(1n+k,r,w,v)
      %Equal.sym(S.Value,Q.walk(1n+k,e,v,S.Exact{}),Q.turn(r,w,v,S.seq(inc,Q.walk(k,env,inc,S.Exact{}))),Q.turned(k,e,v,S.Exact{})) :
        {_ == out : S.Value}
      %Equal.sym(S.Value,Q.walk(k,env,inc,S.Exact{}),Model.scan5(k,r,w,inc),rounds(k,env,inc)) :
        {Q.turn(r,w,v,S.seq(inc,_)) == out : S.Value}
      round(k,e,v)

def searched(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,valid: D.admitted(S.rows(t),t)) ->
  {Ch.reject(Q.negative(x),Q.query(x),Model.scan5(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n))) == S.Good{Q.found(t,x)} : S.Value}:
  +e : G.Env = G.Bind{3n,S.word(x),G.Bind{2n,Q.entry(xs,n,t),G.EmptyEnv{}}}
  +size : Nat = 1n+S.rows(t)
  %rounds(size,e,S.word(0n)) : {Ch.reject(Q.negative(x),Q.query(x),_) == S.Good{Q.found(t,x)} : S.Value}
  %Equal.sym(S.Value,Q.walk(size,e,S.word(0n),S.Exact{}),D.run(size,S.Exact{},False{},0n,S.rows(t),t,Q.query(x)),
     Q.walked(size,S.Exact{},xs,n,t,x,0n,e,{==},{==})) : {Ch.reject(Q.negative(x),Q.query(x),_) == S.Good{Q.found(t,x)} : S.Value}
  Ch.total(Q.negative(x),False{},0n,S.rows(t),t,Q.query(x),Unit{},valid)

# The entry condition gives a table that fits an i64 and a serial number
# that can still grow.
def table(a: Bool,+b: Bool,ok: T.Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) -> T.Active(S.bit(a)):
  match a b:
    case True{} _: Unit{}
    case False{} _: match ok:

def countable(a: Bool,+b: Bool,ok: T.Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) -> {b == True{} : Bool}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: match ok:
    case False{} _: match ok:

def opened(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {Model.run(xs,serial,t,value) == Q.continued(Ch.reject(Q.negative(B.low(64n,value)),Q.query(B.low(64n,value)),
     Model.scan5(1n+S.rows(t),Q.entry(xs,B.low(64n,serial),t),S.word(B.low(64n,value)),S.word(0n))),
     S.checked(S.safe(S.Plus{},63n,B.low(64n,serial),1n),S.sum(64n,B.low(64n,serial),1n)),xs,B.low(64n,serial),t,B.low(64n,value)) : S.Value}:
  {==}

def inputs(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) -> {C.inputs(xs,serial,t,value) == E.env(xs,B.low(64n,serial),t,B.low(64n,value)) : G.Env}:
  {==}

# The source with its search in the form of the model.
def sourced(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {G.eval(C.tree(),C.inputs(xs,serial,t,value),S.Exact{}) == Q.continued(Ch.reject(Q.negative(B.low(64n,value)),Q.query(B.low(64n,value)),Model.scan5(1n+S.rows(t),Q.entry(xs,B.low(64n,serial),t),S.word(B.low(64n,value)),S.word(0n))),S.checked(S.safe(S.Plus{},63n,B.low(64n,serial),1n),S.sum(64n,B.low(64n,serial),1n)),xs,B.low(64n,serial),t,B.low(64n,value)) : S.Value}:
  %Equal.sym(G.Env,C.inputs(xs,serial,t,value),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),inputs(xs,serial,t,value)) : {G.eval(C.tree(),_,S.Exact{}) == Q.continued(Ch.reject(Q.negative(B.low(64n,value)),Q.query(B.low(64n,value)),Model.scan5(1n+S.rows(t),Q.entry(xs,B.low(64n,serial),t),S.word(B.low(64n,value)),S.word(0n))),S.checked(S.safe(S.Plus{},63n,B.low(64n,serial),1n),S.sum(64n,B.low(64n,serial),1n)),xs,B.low(64n,serial),t,B.low(64n,value)) : S.Value}
  %rounds(1n+S.rows(t),G.Bind{3n,S.word(B.low(64n,value)),G.Bind{2n,Q.entry(xs,B.low(64n,serial),t),E.env(xs,B.low(64n,serial),t,B.low(64n,value))}},S.word(0n)) : {G.eval(C.tree(),E.env(xs,B.low(64n,serial),t,B.low(64n,value)),S.Exact{}) == Q.continued(Ch.reject(Q.negative(B.low(64n,value)),Q.query(B.low(64n,value)),_),S.checked(S.safe(S.Plus{},63n,B.low(64n,serial),1n),S.sum(64n,B.low(64n,serial),1n)),xs,B.low(64n,serial),t,B.low(64n,value)) : S.Value}
  E.exact(xs,B.low(64n,serial),t,B.low(64n,value),P.masked(64n,serial),P.masked(64n,value))

def translation(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat) ->
  {Model.run(xs,serial,t,value) == G.eval(C.tree(),C.inputs(xs,serial,t,value),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,Model.run(xs,serial,t,value),Q.continued(Ch.reject(Q.negative(B.low(64n,value)),Q.query(B.low(64n,value)),Model.scan5(1n+S.rows(t),Q.entry(xs,B.low(64n,serial),t),S.word(B.low(64n,value)),S.word(0n))),S.checked(S.safe(S.Plus{},63n,B.low(64n,serial),1n),S.sum(64n,B.low(64n,serial),1n)),xs,B.low(64n,serial),t,B.low(64n,value)),G.eval(C.tree(),C.inputs(xs,serial,t,value),S.Exact{}),opened(xs,serial,t,value),
    Equal.sym(S.Value,G.eval(C.tree(),C.inputs(xs,serial,t,value),S.Exact{}),Q.continued(Ch.reject(Q.negative(B.low(64n,value)),Q.query(B.low(64n,value)),Model.scan5(1n+S.rows(t),Q.entry(xs,B.low(64n,serial),t),S.word(B.low(64n,value)),S.word(0n))),S.checked(S.safe(S.Plus{},63n,B.low(64n,serial),1n),S.sum(64n,B.low(64n,serial),1n)),xs,B.low(64n,serial),t,B.low(64n,value)),sourced(xs,serial,t,value)))

# The two conditions of a call that is allowed.
def fits(+rows: Nat) -> Bool:
  Bool.not(Z.high(63n,rows))

def grows(+n: Nat) -> Bool:
  S.safe(S.Plus{},63n,n,1n)

def allowed(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(fits(S.rows(t))),S.bit(grows(B.low(64n,serial))),S.bit(False{}))

def small(b: Bool,ok: T.Active(S.bit(b))) -> {S.bit(b) == S.bit(True{}) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: match ok:

def admitted(+t: List<&2,List<&2,Nat>>,ok: T.Active(S.bit(fits(S.rows(t))))) -> D.admitted(S.rows(t),t):
  (Pos.below(63n,S.rows(t),small(fits(S.rows(t)),ok)),R.self(S.rows(t)))

def checked(+fits: Bool,+next: Nat,+v: S.Value,+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,yes: {fits == True{} : Bool}) ->
  {Q.continued(v,S.checked(fits,next),xs,n,t,x) == Q.continued(v,S.word(next),xs,n,t,x) : S.Value}:
  %Equal.sym(Bool,fits,True{},yes) : {Q.continued(v,S.checked(_,next),xs,n,t,x) == Q.continued(v,S.word(next),xs,n,t,x) : S.Value}
  {==}

def referred(+xs: List<&2,Nat>,+serial: Nat,+t: List<&2,List<&2,Nat>>,+value: Nat,
             +ok: {allowed(xs,serial,t) == S.bit(True{}) : S.Value}) ->
  {Model.run(xs,serial,t,value) == S.Good{Q.outcome(Q.found(t,B.low(64n,value)),xs,B.low(64n,serial),t,B.low(64n,value))} : S.Value}:
  +n = B.low(64n,serial)
  +x = B.low(64n,value)
  +next = S.sum(64n,n,1n)
  +scan = Ch.reject(Q.negative(x),Q.query(x),Model.scan5(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n)))
  +goal : S.Value = S.Good{Q.outcome(Q.found(t,x),xs,n,t,x)}
  %Equal.sym(S.Value,Model.run(xs,serial,t,value),Q.continued(scan,S.checked(grows(n),next),xs,n,t,x),opened(xs,serial,t,value)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,Q.continued(scan,S.checked(grows(n),next),xs,n,t,x),Q.continued(scan,S.word(next),xs,n,t,x),
     checked(grows(n),next,scan,xs,n,t,x,countable(fits(S.rows(t)),grows(n),T.yes(allowed(xs,serial,t),ok)))) : {_ == goal : S.Value}
  %Equal.sym(S.Value,scan,S.Good{Q.found(t,x)},searched(xs,n,t,x,admitted(t,table(fits(S.rows(t)),grows(n),T.yes(allowed(xs,serial,t),ok))))) :
    {Q.continued(_,S.word(next),xs,n,t,x) == goal : S.Value}
  Q.concluded(Q.found(t,x),xs,n,t,x,Q.shaped(t,x),P.masked(64n,serial),P.masked(64n,value))

def L.refer(xs,serial,channels,value,ok):
  referred(xs,serial,channels,value,ok)

def Safety.total(xs,serial,channels,value,ok):
  +xs = xs
  +serial = serial
  +channels = channels
  +value = value
  (Q.outcome(Q.found(channels,B.low(64n,value)),xs,B.low(64n,serial),channels,B.low(64n,value)),L.refer(xs,serial,channels,value,ok))

def Safety.satisfiable():
  (Nil{},(0n,(Nil{},(0n,{==}))))
