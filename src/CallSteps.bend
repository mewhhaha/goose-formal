import Base
import ./Emission.bend as N
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# The source of a function that calls writers one after the other. Each
# call returns the event table and the bytes, and both go back into the
# record. What follows a call stays opaque while the call is replaced.
def both(pair: S.Value, +r: S.Value, next: @+s:S.Value -> @+q:S.Value -> @+v:S.Value -> S.Value) -> S.Value:
  S.chain(pair,+v => S.chain(S.update(S.first(v),r,0n),+q => S.chain(S.update(S.settle(S.second(v)),q,2n),+s => next(s,q,v))))

def event(+out: S.Value, next: @+s:S.Value -> @+q:S.Value -> @+v:S.Value -> S.Value,
          +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>,
          done: {out == N.appended(rows,code,y <> ys) : S.Value}) ->
  {both(out,N.state(events,on,code,params),next) ==
   next(N.state(rows,on,S.concat(code,y <> ys),params),N.state(rows,on,code,params),N.appended(rows,code,y <> ys)) : S.Value}:
  %Equal.sym(S.Value,out,N.appended(rows,code,y <> ys),done) :
    {both(_,N.state(events,on,code,params),next) ==
     next(N.state(rows,on,S.concat(code,y <> ys),params),N.state(rows,on,code,params),N.appended(rows,code,y <> ys)) : S.Value}
  {==}

# The last writer appends bytes only.
def bytes(out: S.Value, +r: S.Value) -> S.Value:
  S.chain(S.update(S.settle(out),r,2n),+s => s)

def byte(+out: S.Value, +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +y: Nat, +ys: List<&2,Nat>,
         done: {out == S.Good{S.Buffer{code,y <> ys}} : S.Value}) ->
  {bytes(out,N.state(events,on,code,params)) == N.state(events,on,S.concat(code,y <> ys),params) : S.Value}:
  %Equal.sym(S.Value,out,S.Good{S.Buffer{code,y <> ys}},done) :
    {bytes(_,N.state(events,on,code,params)) == N.state(events,on,S.concat(code,y <> ys),params) : S.Value}
  {==}

# A call under a test that is known to hold. The record is all that the
# statements after the test see.
def kept(out: S.Value, +r: S.Value, next: @+w:S.Value -> S.Value) -> S.Value:
  S.chain(both(out,r,+s => +q => +v => s),next)

def nested(+out: S.Value, next: @+w:S.Value -> S.Value,
           +events: List<&2,List<&2,Nat>>, +on: Bool, +code: List<&2,Nat>, +params: Nat, +rows: List<&2,List<&2,Nat>>, +y: Nat, +ys: List<&2,Nat>,
           done: {out == N.appended(rows,code,y <> ys) : S.Value}) ->
  {kept(out,N.state(events,on,code,params),next) == next(N.state(rows,on,S.concat(code,y <> ys),params)) : S.Value}:
  %Equal.sym(S.Value,out,N.appended(rows,code,y <> ys),done) :
    {kept(_,N.state(events,on,code,params),next) == next(N.state(rows,on,S.concat(code,y <> ys),params)) : S.Value}
  {==}

# The parts of a condition that is a conjunction.
def first(a: Bool, rest: S.Value, ok: {S.choose(S.bit(a),rest,S.bit(False{})) == S.bit(True{}) : S.Value}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},T.yes(S.bit(False{}),ok))

def others(a: Bool, rest: S.Value, ok: {S.choose(S.bit(a),rest,S.bit(False{})) == S.bit(True{}) : S.Value}) -> {rest == S.bit(True{}) : S.Value}:
  match a:
    case True{}: ok
    case False{}: Empty.absurd({rest == S.bit(True{}) : S.Value},T.yes(S.bit(False{}),ok))

# A length below 2^31 leaves room for the accesses that follow.
def short(+n: Nat, small: {Bool.not(Z.high(31n,n)) == True{} : Bool}) -> {Nat.is_lt(n,Z.weight(31n)) == True{} : Bool}:
  Equal.trans(Bool,Nat.is_lt(n,Z.weight(31n)),Bool.not(Z.high(31n,n)),True{},
    Equal.sym(Bool,Bool.not(Z.high(31n,n)),Nat.is_lt(n,Z.weight(31n)),Z.within(31n,n)),small)
