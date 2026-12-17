import Base
import ./Bits.bend as B
import ./CacheSource.bend as A
import ./CacheRound.bend as C
import ./Semantics.bend as S
import ./Model.bend as Model

def low(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom) ->
  {Model.stage0_0(A.state(a,b,c,d,e)) == A.middle(a,b,c,d,e) : S.Value}:
  {==}

def high(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom) ->
  {Model.stage0_1(A.middle(a,b,c,d,e)) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  {==}

def joined(+x: S.Value,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom,ok: {x == A.middle(a,b,c,d,e) : S.Value}) ->
  {S.chain(x,+v => Model.stage0_1(v)) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  %Equal.sym(S.Value,x,A.middle(a,b,c,d,e),ok) :
    {S.chain(_,+v => Model.stage0_1(v)) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}
  high(a,b,c,d,e)

def stages(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+e: S.Atom) ->
  {Model.staged0(A.state(a,b,c,d,e)) == S.Good{C.state(C.round(a,b,c,d),e)} : S.Value}:
  joined(Model.stage0_0(A.state(a,b,c,d,e)),a,b,c,d,e,low(a,b,c,d,e))

def words(count: Nat) -> S.Atom:
  S.Field{4n,S.Word{count},S.EmptyRecord{}}

def finish(+x: S.Value,+v: Nat,+p: S.Policy) -> S.Value:
  S.bind(S.update(S.binary(S.BitXor{64n},p,S.member(x,0n),S.word(v)),x,0n),
    +y => S.update(S.binary(S.WrapAdd{64n},p,S.member(y,4n),S.word(1n)),y,4n))

def post(+x: S.Value,+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat,+p: S.Policy,
    ok: {x == S.Good{C.state(C.round(a,b,c,d),words(k))} : S.Value}) ->
  {S.chain(x,+y => finish(y,v,p)) == S.Good{C.finish(C.round(a,b,c,d),k,v)} : S.Value}:
  %Equal.sym(S.Value,x,S.Good{C.state(C.round(a,b,c,d),words(k))},ok) :
    {S.chain(_,+y => finish(y,v,p)) == S.Good{C.finish(C.round(a,b,c,d),k,v)} : S.Value}
  {==}

def word(+a: Nat,+b: Nat,+c: Nat,+d: Nat,+k: Nat,+v: Nat) ->
  {S.chain(Model.staged0(A.state(a,b,c,B.exclusive(64n,d,v),words(k))),+y => finish(y,v,S.Exact{}))
    == S.Good{C.absorb(a,b,c,d,k,v)} : S.Value}:
  +last = B.exclusive(64n,d,v)
  post(Model.staged0(A.state(a,b,c,last,words(k))),a,b,c,last,k,v,S.Exact{},stages(a,b,c,last,words(k)))
