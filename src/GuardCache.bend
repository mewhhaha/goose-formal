import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./Goose.bend as G
import ./GuardRule.bend as R
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as A
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeBounds.bend as L
import ./SizeCheckWrite.bend as W
import ./SizeClass.bend as D
import ./SizeMemo.bend as H
import ./SizePlan.bend as P
import ./SizeQuery.bend as C

def policy(check: Bool,p: S.Policy) -> S.Policy:
  Bool.pick(S.Policy,check,S.Exact{},p)

def Small(check: Bool,i: Nat) -> Data:
  {Bool.pick(Bool,check,L.small(i),True{}) == True{} : Bool}

def Inside(check: Bool,ys: List<&2,List<&2,Nat>>,i: Nat) -> Data:
  {Bool.pick(Bool,check,Nat.is_lt(i,S.rows(ys)),True{}) == True{} : Bool}

def get(+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,tag: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(M.tag(ys,i))),tag),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(M.bits(ys,i))),S.word(4n)),S.word(3n)))

def read(check: Bool,p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  +bound = Nat.is_lt(i,S.rows(ys))
  +value = get(ys,i,bound,S.cast32(p,S.word(i)))
  Bool.pick(S.Value,check,S.choose(M.valid(bound,L.small(i)),value,S.Fault{}),value)

def plain(+check: Bool,+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          inside: Inside(check,ys,i),small: Small(check,i)) ->
  {read(check,p,ys,i) == get(ys,i,Nat.is_lt(i,S.rows(ys)),S.cast32(p,S.word(i))) : S.Value}:
  match check:
    case False{}: {==}
    case True{}:
      +v = get(ys,i,Nat.is_lt(i,S.rows(ys)),S.cast32(p,S.word(i)))
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
        {S.choose(M.valid(_,L.small(i)),v,S.Fault{}) == v : S.Value}
      %Equal.sym(Bool,L.small(i),True{},small) :
        {S.choose(M.valid(True{},_),v,S.Fault{}) == v : S.Value}
      {==}

def decode(+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,+fits: Bool) ->
  {get(ys,i,inside,S.within(fits,S.word(B.low(32n,i)))) ==
   S.within(Bool.and(inside,fits),C.encode(R.lookup(ys,i))) : S.Value}:
  match inside fits:
    case True{} True{}:
      +old = B.half(B.half(B.half(B.half(M.bits(ys,i)))))
      C.unpack(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
    case True{} False{}: {==}
    case False{} _: {==}

def unpack(+check: Bool,+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           inside: Inside(check,ys,i),small: Small(check,i)) ->
  {read(check,p,ys,i) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),C.encode(R.lookup(ys,i))) : S.Value}:
  +bound = Nat.is_lt(i,S.rows(ys))
  +goal = S.within(Bool.and(bound,D.valid_key(p,i)),C.encode(R.lookup(ys,i)))
  %Equal.sym(S.Value,read(check,p,ys,i),get(ys,i,bound,S.cast32(p,S.word(i))),plain(check,p,ys,i,inside,small)) :
    {_ == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(p,S.word(i)),S.within(D.valid_key(p,i),S.word(B.low(32n,i))),C.cast(p,i)) :
    {get(ys,i,bound,_) == goal : S.Value}
  decode(ys,i,bound,D.valid_key(p,i))

def put(check: Bool,p: S.Policy,+r: S.Value,i: Nat,v: Nat) -> S.Value:
  match check:
    case True{}: W.put(r,i,4n,v)
    case False{}:
      S.seq(r,G.execute(N.setter(),G.Bind{N.set_value(),S.word(v),G.Bind{N.set_shift(),S.word(4n),
        G.Bind{N.set_id(),S.word(i),G.Bind{N.set_owner(),r,G.EmptyEnv{}}}}},p))

def save(+check: Bool,+p: S.Policy,+i: Nat,+r: S.Value,v: S.Value) -> S.Value:
  S.bind(v,+b => S.chain(S.choose(b,put(check,p,r,i,2n),put(check,p,r,i,1n)),+out => S.apply(~S.pair,b,out)))

def inserted(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,
             small: Small(check,i)) ->
  {put(check,p,P.input(xs,ys),i,v) ==
   A.after(H.prepare(xs,ys,i,S.cast32(policy(check,p),S.word(i)),Nat.is_lt(i,S.rows(ys))),i,4n,v) : S.Value}:
  match check p:
    case True{} _: W.checked(xs,ys,i,4n,v,small)
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

def select(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool) ->
  {save(check,p,i,P.input(xs,ys),S.bit(b)) ==
   S.chain(put(check,p,P.input(xs,ys),i,X.code(b)),+r => S.apply(~S.pair,S.bit(b),r)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def finish(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+inside: Bool,
           ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {S.chain(A.after(H.prepare(xs,ys,i,S.word(B.low(32n,i)),inside),i,4n,X.code(b)),+r => S.apply(~S.pair,S.bit(b),r)) ==
   X.value(xs,Bool.pick(X.Reply,inside,X.Flagged{b,R.changed(ys,i,b)},X.Failed{})) : S.Value}:
  match inside:
    case True{}:
      +tag = B.low(32n,i)
      +zs = R.changed(ys,i,b)
      %Equal.sym(S.Value,A.after(H.prepare(xs,ys,i,S.word(tag),True{}),i,4n,X.code(b)),P.input(xs,zs),
        H.written(xs,ys,i,tag,4n,X.code(b),ok)) :
        {S.chain(_,+r => S.apply(~S.pair,S.bit(b),r)) == X.value(xs,X.Flagged{b,zs}) : S.Value}
      {==}
    case False{}: {==}

def value(answer: Maybe<&2,Bool>) -> S.Value:
  match answer:
    case None{}: S.Fault{}
    case Some{b}: S.bit(b)

def write(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +out: Maybe<&2,Bool>,valid: {D.valid_key(policy(check,p),i) == True{} : Bool},small: Small(check,i)) ->
  {save(check,p,i,P.input(xs,ys),value(out)) == X.value(xs,R.write(ys,i,out)) : S.Value}:
  match out:
    case None{}: {==}
    case Some{+b}:
      +q = policy(check,p)
      +v = X.code(b)
      +inside = Nat.is_lt(i,S.rows(ys))
      +tag = S.cast32(q,S.word(i))
      +target = X.value(xs,R.write(ys,i,Some{b}))
      %Equal.sym(S.Value,save(check,p,i,P.input(xs,ys),S.bit(b)),
        S.chain(put(check,p,P.input(xs,ys),i,v),+r => S.apply(~S.pair,S.bit(b),r)),select(check,p,xs,ys,i,b)) :
        {_ == target : S.Value}
      %Equal.sym(S.Value,put(check,p,P.input(xs,ys),i,v),A.after(H.prepare(xs,ys,i,tag,inside),i,4n,v),
        inserted(check,p,xs,ys,i,v,small)) :
        {S.chain(_,+r => S.apply(~S.pair,S.bit(b),r)) == target : S.Value}
      %Equal.sym(S.Value,tag,S.word(B.low(32n,i)),H.fits(q,i,valid)) :
        {S.chain(A.after(H.prepare(xs,ys,i,_,inside),i,4n,v),+r => S.apply(~S.pair,S.bit(b),r)) == target : S.Value}
      finish(xs,ys,i,b,inside,{==})
