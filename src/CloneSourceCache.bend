import Base
import ./BINDINGS.bend as N
import ./Bits.bend as B
import ./Goose.bend as G
import ./CloneRule.bend as R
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

def get_at(+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+inside: Bool,tag: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(M.tag(ys,i))),tag),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(M.bits(ys,i))),S.apply(~S.narrow,S.word(5n),S.word(k))),S.word(3n)))

def read_at(check: Bool,p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat,k: Nat) -> S.Value:
  +bound = Nat.is_lt(i,S.rows(ys))
  +value = get_at(ys,i,k,bound,S.cast32(p,S.word(i)))
  Bool.pick(S.Value,check,S.choose(M.valid(bound,L.small(i)),value,S.Fault{}),value)

def get(ys: List<&2,List<&2,Nat>>,i: Nat,inside: Bool,tag: S.Value) -> S.Value:
  get_at(ys,i,18n,inside,tag)

def read(check: Bool,p: S.Policy,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  read_at(check,p,ys,i,18n)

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
      +old = B.high(18n,M.bits(ys,i))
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

def put_at(check: Bool,p: S.Policy,+r: S.Value,i: Nat,shift: Nat,v: Nat) -> S.Value:
  match check:
    case True{}: W.put(r,i,shift,v)
    case False{}:
      S.seq(r,G.execute(N.setter(),G.Bind{N.set_value(),S.word(v),G.Bind{N.set_shift(),S.word(shift),
        G.Bind{N.set_id(),S.word(i),G.Bind{N.set_owner(),r,G.EmptyEnv{}}}}},p))

def put(check: Bool,p: S.Policy,r: S.Value,i: Nat,v: Nat) -> S.Value:
  put_at(check,p,r,i,18n,v)

def save_at(+check: Bool,+p: S.Policy,+i: Nat,+k: Nat,+r: S.Value,+b: S.Value) -> S.Value:
  S.chain(S.choose(b,put_at(check,p,r,i,k,2n),put_at(check,p,r,i,k,1n)),+out => S.apply(~S.pair,b,out))

def save(check: Bool,p: S.Policy,i: Nat,r: S.Value,b: S.Value) -> S.Value:
  save_at(check,p,i,18n,r,b)

def inserted(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+shift: Nat,+v: Nat,
             small: Small(check,i)) ->
  {put_at(check,p,P.input(xs,ys),i,shift,v) ==
   A.after(H.prepare(xs,ys,i,S.cast32(policy(check,p),S.word(i)),Nat.is_lt(i,S.rows(ys))),i,shift,v) : S.Value}:
  match check p:
    case True{} _: W.checked(xs,ys,i,shift,v,small)
    case False{} S.Exact{}: {==}
    case False{} S.Modulo{m}: {==}

def select(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+b: Bool) ->
  {save_at(check,p,i,k,P.input(xs,ys),S.bit(b)) ==
   S.chain(put_at(check,p,P.input(xs,ys),i,k,X.code(b)),+r => S.apply(~S.pair,S.bit(b),r)) : S.Value}:
  match b:
    case True{}: {==}
    case False{}: {==}

def finish(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+b: Bool,+inside: Bool,
           ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {S.chain(A.after(H.prepare(xs,ys,i,S.word(B.low(32n,i)),inside),i,k,X.code(b)),+r => S.apply(~S.pair,S.bit(b),r)) ==
   X.value(xs,Bool.pick(X.Reply,inside,X.Flagged{b,A.replace(M.clean(ys,i,B.low(32n,i)),i,k,X.code(b))},X.Failed{})) : S.Value}:
  match inside:
    case True{}:
      +tag = B.low(32n,i)
      +zs = A.replace(M.clean(ys,i,B.low(32n,i)),i,k,X.code(b))
      %Equal.sym(S.Value,A.after(H.prepare(xs,ys,i,S.word(tag),True{}),i,k,X.code(b)),P.input(xs,zs),
        H.written(xs,ys,i,tag,k,X.code(b),ok)) :
        {S.chain(_,+r => S.apply(~S.pair,S.bit(b),r)) == X.value(xs,X.Flagged{b,zs}) : S.Value}
      {==}
    case False{}: {==}

# Both early image success and a completed search publish only at
# depth zero. The write always uses the record returned by that path.
def commit_at(+check: Bool,+p: S.Policy,+i: Nat,+d: Nat,k: Nat,result: S.Value) -> S.Value:
  S.chain(result,+v => S.bind(S.second(v),+r => S.bind(S.first(v),+b =>
    S.choose(S.bit(Nat.is_eq(d,0n)),save_at(check,p,i,k,r,b),S.apply(~S.pair,b,r)))))

def early_at(+check: Bool,+p: S.Policy,+i: Nat,+d: Nat,k: Nat,+r: S.Value) -> S.Value:
  S.chain(S.choose(S.bit(Nat.is_eq(d,0n)),put_at(check,p,r,i,k,2n),r),+out => S.apply(~S.pair,S.bit(True{}),out))

def commit(check: Bool,p: S.Policy,i: Nat,d: Nat,result: S.Value) -> S.Value:
  commit_at(check,p,i,d,18n,result)

def early(check: Bool,p: S.Policy,i: Nat,d: Nat,r: S.Value) -> S.Value:
  early_at(check,p,i,d,18n,r)

def write(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
          +b: Bool,valid: {D.valid_key(policy(check,p),i) == True{} : Bool},small: Small(check,i)) ->
  {save_at(check,p,i,k,P.input(xs,ys),S.bit(b)) ==
   X.value(xs,Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{b,A.replace(M.clean(ys,i,B.low(32n,i)),i,k,X.code(b))},X.Failed{})) : S.Value}:
  +q = policy(check,p)
  +v = X.code(b)
  +inside = Nat.is_lt(i,S.rows(ys))
  +tag = S.cast32(q,S.word(i))
  +target = X.value(xs,Bool.pick(X.Reply,inside,X.Flagged{b,A.replace(M.clean(ys,i,B.low(32n,i)),i,k,X.code(b))},X.Failed{}))
  %Equal.sym(S.Value,save_at(check,p,i,k,P.input(xs,ys),S.bit(b)),
    S.chain(put_at(check,p,P.input(xs,ys),i,k,v),+r => S.apply(~S.pair,S.bit(b),r)),select(check,p,xs,ys,i,k,b)) :
    {_ == target : S.Value}
  %Equal.sym(S.Value,put_at(check,p,P.input(xs,ys),i,k,v),A.after(H.prepare(xs,ys,i,tag,inside),i,k,v),
    inserted(check,p,xs,ys,i,k,v,small)) :
    {S.chain(_,+r => S.apply(~S.pair,S.bit(b),r)) == target : S.Value}
  %Equal.sym(S.Value,tag,S.word(B.low(32n,i)),H.fits(q,i,valid)) :
    {S.chain(A.after(H.prepare(xs,ys,i,_,inside),i,k,v),+r => S.apply(~S.pair,S.bit(b),r)) == target : S.Value}
  finish(xs,ys,i,k,b,inside,{==})

def published(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+b: Bool,+root: Bool,
              valid: {D.valid_key(policy(check,p),i) == True{} : Bool},small: Small(check,i)) ->
  {S.choose(S.bit(root),save(check,p,i,P.input(xs,ys),S.bit(b)),X.value(xs,X.Flagged{b,ys})) ==
   X.value(xs,Bool.pick(X.Reply,root,Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),
     X.Flagged{b,R.changed(ys,i,b)},X.Failed{}),X.Flagged{b,ys})) : S.Value}:
  match root:
    case False{}: {==}
    case True{}: write(check,p,xs,ys,i,18n,b,valid,small)

def written(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+r: X.Reply,
            valid: {D.valid_key(policy(check,p),i) == True{} : Bool},small: Small(check,i)) ->
  {commit(check,p,i,d,X.value(xs,r)) == X.value(xs,R.commit(i,d,r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,ys}: published(check,p,xs,ys,i,b,Nat.is_eq(d,0n),valid,small)

def early_commit(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+root: Bool) ->
  {S.chain(S.choose(S.bit(root),put(check,p,P.input(xs,ys),i,2n),P.input(xs,ys)),
     +out => S.apply(~S.pair,S.bit(True{}),out)) ==
   S.choose(S.bit(root),save(check,p,i,P.input(xs,ys),S.bit(True{})),X.value(xs,X.Flagged{True{},ys})) : S.Value}:
  match root:
    case False{}: {==}
    case True{}: {==}

def positive(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
             valid: {D.valid_key(policy(check,p),i) == True{} : Bool},small: Small(check,i)) ->
  {early(check,p,i,d,P.input(xs,ys)) == X.value(xs,R.commit(i,d,X.Flagged{True{},ys})) : S.Value}:
  +v : X.Reply = X.Flagged{True{},ys}
  Equal.trans(S.Value,early(check,p,i,d,P.input(xs,ys)),commit(check,p,i,d,X.value(xs,v)),
    X.value(xs,R.commit(i,d,v)),early_commit(check,p,xs,ys,i,Nat.is_eq(d,0n)),written(check,p,xs,i,d,v,valid,small))
