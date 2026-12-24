import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./Goose.bend as G
import ./Positive.bend as Pos
import ./Residue.bend as R
import ./RowChoice.bend as Ch
import ./RowRange.bend as D
import ./RowWalk.bend as Walk
import ./SearchCounter.bend as Q
import ./SearchCounterSource.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# The generated model of a counting writer behind a search.
# The generated search is the walk of the source.
def round(+k: Nat,+e: G.Env,+v: S.Value) ->
  {Q.turn(G.lookup(e,N.ref_owner()),G.lookup(e,N.ref_key()),v,S.bind(S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),
     +a => N.scan(k,G.lookup(e,N.ref_owner()),G.lookup(e,N.ref_key()),a))) == N.scan(1n+k,G.lookup(e,N.ref_owner()),G.lookup(e,N.ref_key()),v) : S.Value}:
  +r = G.lookup(e,N.ref_owner())
  +w = G.lookup(e,N.ref_key())
  +read = S.apply(~S.index,S.member(r,23n),v)
  +rest = S.bind(S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n)),+a => N.scan(k,r,w,a))
  +test = S.binary(S.Lt{},S.Exact{},v,S.length(S.member(r,23n)))
  +miss = S.boundary(True{},0n)
  %Walk.share(read,S.binary(S.Eq{},S.Exact{},S.member(read,0n),w),S.member(read,1n),rest) :
    {S.choose(test,S.choose(S.seq(read,S.binary(S.Eq{},S.Exact{},S.member(read,0n),w)),S.seq(read,S.member(read,1n)),rest),miss) ==
     S.choose(test,_,miss) : S.Value}
  {==}

def rounds(n: Nat,+e: G.Env,+v: S.Value) ->
  {Q.walk(n,e,v,S.Exact{}) == N.scan(n,G.lookup(e,N.ref_owner()),G.lookup(e,N.ref_key()),v) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +inc = S.calculate(S.Plus{},False{},S.Exact{},v,S.word(1n))
      +env : G.Env = G.Bind{N.ref_at(),v,e}
      +r = G.lookup(e,N.ref_owner())
      +w = G.lookup(e,N.ref_key())
      +out = N.scan(1n+k,r,w,v)
      %Equal.sym(S.Value,Q.walk(1n+k,e,v,S.Exact{}),Q.turn(r,w,v,S.seq(inc,Q.walk(k,env,inc,S.Exact{}))),Q.turned(k,e,v,S.Exact{})) :
        {_ == out : S.Value}
      %Equal.sym(S.Value,Q.walk(k,env,inc,S.Exact{}),N.scan(k,r,w,inc),rounds(k,env,inc)) :
        {Q.turn(r,w,v,S.seq(inc,_)) == out : S.Value}
      round(k,e,v)

def searched(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,valid: D.admitted(S.rows(t),t)) ->
  {Ch.reject(Q.negative(x),Q.query(x),N.scan(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n))) == S.Good{Q.found(t,x)} : S.Value}:
  +e : G.Env = G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),G.EmptyEnv{}}}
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

def opened(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat) ->
  {N.answer(Q.entry(xs,n,t),S.word(x)) == Q.continued(Ch.reject(Q.negative(x),Q.query(x),
     N.scan(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n))),
     S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x) : S.Value}:
  {==}

# The source with its search in the form of the model.
def sourced(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}) == Q.continued(Ch.reject(Q.negative(x),Q.query(x),N.scan(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n))),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x) : S.Value}:
  %rounds(1n+S.rows(t),G.Bind{N.ref_key(),S.word(x),G.Bind{N.ref_owner(),Q.entry(xs,n,t),E.env(xs,n,t,x,up)}},S.word(0n)) : {G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}) == Q.continued(Ch.reject(Q.negative(x),Q.query(x),_),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x) : S.Value}
  E.exact(xs,n,t,x,up,fn,fx)

def translation(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,+up: G.Env,+fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat}) ->
  {N.answer(Q.entry(xs,n,t),S.word(x)) == G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}) : S.Value}:
  Equal.trans(S.Value,N.answer(Q.entry(xs,n,t),S.word(x)),Q.continued(Ch.reject(Q.negative(x),Q.query(x),N.scan(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n))),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x),G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}),
    opened(xs,n,t,x),
    Equal.sym(S.Value,G.eval(N.refer(),E.env(xs,n,t,x,up),S.Exact{}),Q.continued(Ch.reject(Q.negative(x),Q.query(x),N.scan(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n))),S.checked(S.safe(S.Plus{},63n,n,1n),S.sum(64n,n,1n)),xs,n,t,x),sourced(xs,n,t,x,up,fn,fx)))

# The two conditions of a call that is allowed.
def fits(+rows: Nat) -> Bool:
  Bool.not(Z.high(63n,rows))

def grows(+n: Nat) -> Bool:
  S.safe(S.Plus{},63n,n,1n)

def allowed(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>) -> S.Value:
  S.choose(S.bit(fits(S.rows(t))),S.bit(grows(n)),S.bit(False{}))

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

def referred(+xs: List<&2,Nat>,+n: Nat,+t: List<&2,List<&2,Nat>>,+x: Nat,
             +fn: {B.low(64n,n) == n : Nat},+fx: {B.low(64n,x) == x : Nat},
             +ok: {allowed(xs,n,t) == S.bit(True{}) : S.Value}) ->
  {N.answer(Q.entry(xs,n,t),S.word(x)) == S.Good{Q.outcome(Q.found(t,x),xs,n,t,x)} : S.Value}:
  +next = S.sum(64n,n,1n)
  +scan = Ch.reject(Q.negative(x),Q.query(x),N.scan(1n+S.rows(t),Q.entry(xs,n,t),S.word(x),S.word(0n)))
  +goal : S.Value = S.Good{Q.outcome(Q.found(t,x),xs,n,t,x)}
  %Equal.sym(S.Value,N.answer(Q.entry(xs,n,t),S.word(x)),Q.continued(scan,S.checked(grows(n),next),xs,n,t,x),opened(xs,n,t,x)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,Q.continued(scan,S.checked(grows(n),next),xs,n,t,x),Q.continued(scan,S.word(next),xs,n,t,x),
     checked(grows(n),next,scan,xs,n,t,x,countable(fits(S.rows(t)),grows(n),T.yes(allowed(xs,n,t),ok)))) : {_ == goal : S.Value}
  %Equal.sym(S.Value,scan,S.Good{Q.found(t,x)},searched(xs,n,t,x,admitted(t,table(fits(S.rows(t)),grows(n),T.yes(allowed(xs,n,t),ok))))) :
    {Q.continued(_,S.word(next),xs,n,t,x) == goal : S.Value}
  Q.concluded(Q.found(t,x),xs,n,t,x,Q.shaped(t,x),fn,fx)
