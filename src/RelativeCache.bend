import Base
import ./Bits.bend as B
import ./Capture.bend as T
import ./Contracts.bend as K
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheSource.bend as Y
import ./RelativeRule.bend as R
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./SizeBounds.bend as L
import ./SizeClass.bend as D
import ./TwoBits.bend as U

def policy(check: Bool,p: S.Policy) -> S.Policy:
  Bool.pick(S.Policy,check,S.Exact{},p)

# The memo call checks are the same as for the storage cache. The shift
# stays a variable in every shared step.
def guard(check: Bool,id: Nat,+e: G.Expr) -> G.Expr:
  Bool.pick(G.Expr,check,K.guard(Q.rules(),id,K.enforce(e,Q.rules())),e)

# A checked call needs an i32 key inside the table at every callee.
def Small(check: Bool,i: Nat) -> Data:
  {Bool.pick(Bool,check,L.small(i),True{}) == True{} : Bool}

def Inside(check: Bool,ys: List<&2,List<&2,Nat>>,i: Nat) -> Data:
  {Bool.pick(Bool,check,Nat.is_lt(i,S.rows(ys)),True{}) == True{} : Bool}

def allow(check: Bool,ok: S.Value,+v: S.Value) -> S.Value:
  Bool.pick(S.Value,check,S.choose(ok,v,S.Fault{}),v)

def get(+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+inside: Bool,tag: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(M.tag(ys,i))),tag),S.word(0n),
    S.binary(S.BitAnd{32n},S.Exact{},S.apply(~S.shr,S.within(inside,S.word(M.bits(ys,i))),S.apply(~S.narrow,S.word(5n),S.word(k))),S.word(3n)))

def read(check: Bool,p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat,k: Nat) -> S.Value:
  +bound = Nat.is_lt(i,S.rows(ys))
  allow(check,M.valid(bound,L.small(i)),get(ys,i,k,bound,S.cast32(p,S.word(i))))

def permit(+check: Bool,+a: Bool,+b: Bool,+v: S.Value,
           one: {Bool.pick(Bool,check,a,True{}) == True{} : Bool},
           two: {Bool.pick(Bool,check,b,True{}) == True{} : Bool}) ->
  {allow(check,M.valid(a,b),v) == v : S.Value}:
  match check:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,a,True{},one) : {S.choose(M.valid(_,b),v,S.Fault{}) == v : S.Value}
      %Equal.sym(Bool,b,True{},two) : {S.choose(M.valid(True{},_),v,S.Fault{}) == v : S.Value}
      {==}

def encode(hit: Maybe<&2,D.Class>) -> S.Value:
  match hit:
    case None{}: S.word(0n)
    case Some{c}: S.word(1n+D.size(c))

def unpack(+miss: Bool,+low: Bool,+high: Bool) ->
  {S.choose(S.bit(miss),S.word(0n),S.word(B.push(low,B.push(high,0n)))) ==
   encode(D.cached(miss,low,high)) : S.Value}:
  match miss low high:
    case True{} _ _: {==}
    case False{} False{} False{}: {==}
    case False{} False{} True{}: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}

def decode(+own: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,+fits: Bool) ->
  {get(ys,i,R.shift(own),inside,S.within(fits,S.word(B.low(32n,i)))) ==
   S.within(Bool.and(inside,fits),encode(R.lookup(own,ys,i))) : S.Value}:
  match own inside fits:
    case True{} True{} True{}:
      +old = B.high(10n,M.bits(ys,i))
      unpack(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
    case False{} True{} True{}:
      +old = B.high(8n,M.bits(ys,i))
      unpack(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
    case _ True{} False{}: {==}
    case _ False{} _: {==}

def loaded(+own: Bool,+check: Bool,+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           inside: Inside(check,ys,i),small: Small(check,i)) ->
  {read(check,p,ys,i,R.shift(own)) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),encode(R.lookup(own,ys,i))) : S.Value}:
  +bound = Nat.is_lt(i,S.rows(ys))
  +goal = S.within(Bool.and(bound,D.valid_key(p,i)),encode(R.lookup(own,ys,i)))
  %Equal.sym(S.Value,read(check,p,ys,i,R.shift(own)),get(ys,i,R.shift(own),bound,S.cast32(p,S.word(i))),
    permit(check,bound,L.small(i),get(ys,i,R.shift(own),bound,S.cast32(p,S.word(i))),inside,small)) : {_ == goal : S.Value}
  %Equal.sym(S.Value,S.cast32(p,S.word(i)),S.within(D.valid_key(p,i),S.word(B.low(32n,i))),Y.cast(p,i)) :
    {get(ys,i,R.shift(own),bound,_) == goal : S.Value}
  decode(own,ys,i,bound,D.valid_key(p,i))

# The setter for a Boolean calls the setter for a two-bit code, which
# calls the invalidation. Every call check uses the same table length.
def save(check: Bool,p: S.Policy,+r: S.Value,i: Nat,k: Nat,+b: S.Value) -> S.Value:
  S.seq(r,S.seq(b,G.execute(guard(check,3n,T.body3()),G.Bind{22n,b,G.Bind{21n,S.word(k),
    G.Bind{20n,S.word(i),G.Bind{19n,r,G.EmptyEnv{}}}}},p)))

def checked(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
            +v: Nat,+ok: S.Value) -> S.Value:
  allow(check,ok,allow(check,ok,I.after(allow(check,ok,Y.prepare(p,Y.input(xs,ys),i)),i,k,v)))

def split(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+b: Bool) ->
  {save(check,policy(check,p),Y.input(xs,ys),i,k,S.bit(b)) ==
   checked(check,policy(check,p),xs,ys,i,k,X.code(b),M.valid(Nat.is_lt(i,S.rows(ys)),L.small(i))) : S.Value}:
  match check p b:
    case True{} _ True{}: {==}
    case True{} _ False{}: {==}
    case False{} S.Exact{} True{}: {==}
    case False{} S.Exact{} False{}: {==}
    case False{} S.Modulo{m} True{}: {==}
    case False{} S.Modulo{m} False{}: {==}

def insert(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+v: Nat,
           +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {I.assign(Y.input(xs,ys),i,k,v) == Y.input(xs,I.replace(ys,i,k,v)) : S.Value}:
  +bits = M.bits(ys,i)
  +value = B.value(U.raw(32n,B.low(5n,k),bits,v))
  %U.faithful(32n,B.low(5n,k),bits,v) :
    {I.assign(Y.input(xs,ys),i,k,v) == Y.input(xs,S.replaced(ys,i,25n,B.value(_))) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
    {M.write(Y.input(xs,ys),i,25n,I.calculate(S.within(_,S.word(bits)),k,v)) ==
     Y.input(xs,S.replaced(ys,i,25n,value)) : S.Value}
  Y.store(xs,ys,i,25n,value,ok)

def stored(xs: List<&2,List<&2,Nat>>,r: X.Reply) -> S.Value:
  match r:
    case X.Failed{}: S.Fault{}
    case X.Flagged{_,ys}: Y.input(xs,ys)

def outside(+check: Bool,+small: Bool,+i: Nat,+k: Nat,+v: Nat) ->
  {allow(check,M.valid(False{},small),allow(check,M.valid(False{},small),
     I.after(allow(check,M.valid(False{},small),S.Fault{}),i,k,v))) == S.Fault{} : S.Value}:
  match check:
    case False{}: {==}
    case True{}: {==}

def same(+check: Bool) -> {Bool.pick(Bool,check,True{},True{}) == True{} : Bool}:
  match check:
    case True{}: {==}
    case False{}: {==}

def finish(+own: Bool,+check: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+inside: Bool,
           +ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},+small: Small(check,i)) ->
  {allow(check,M.valid(inside,L.small(i)),allow(check,M.valid(inside,L.small(i)),
     I.after(allow(check,M.valid(inside,L.small(i)),S.within(inside,Y.input(xs,C.prepared(ys,i)))),i,R.shift(own),X.code(b)))) ==
   stored(xs,Bool.pick(X.Reply,inside,X.Flagged{b,R.changed(own,ys,i,b)},X.Failed{})) : S.Value}:
  match inside:
    case False{}: outside(check,L.small(i),i,R.shift(own),X.code(b))
    case True{}:
      +zs = C.prepared(ys,i)
      +g = M.valid(True{},L.small(i))
      +v = Y.input(xs,zs)
      +w = I.after(v,i,R.shift(own),X.code(b))
      +goal = Y.input(xs,R.changed(own,ys,i,b))
      +yes : {Bool.pick(Bool,check,True{},True{}) == True{} : Bool} = same(check)
      %Equal.sym(S.Value,allow(check,g,v),v,permit(check,True{},L.small(i),v,yes,small)) :
        {allow(check,g,allow(check,g,I.after(_,i,R.shift(own),X.code(b)))) == goal : S.Value}
      %Equal.sym(S.Value,allow(check,g,w),w,permit(check,True{},L.small(i),w,yes,small)) :
        {allow(check,g,_) == goal : S.Value}
      %Equal.sym(S.Value,allow(check,g,w),w,permit(check,True{},L.small(i),w,yes,small)) :
        {_ == goal : S.Value}
      insert(xs,zs,i,R.shift(own),X.code(b),%Equal.sym(Nat,S.rows(zs),S.rows(ys),I.size(ys,i,B.low(32n,i))) :
        {Nat.is_lt(i,_) == True{} : Bool} ok)

def commit(check: Bool,p: S.Policy,+i: Nat,k: Nat,result: S.Value) -> S.Value:
  S.chain(result,+v => S.bind(S.second(v),+r => S.bind(S.first(v),+b =>
    S.chain(save(check,p,r,i,k,b),+out => S.apply(~S.pair,b,out)))))

def paired(+xs: List<&2,List<&2,Nat>>,+b: Bool,+ys: List<&2,List<&2,Nat>>,+inside: Bool) ->
  {S.chain(stored(xs,Bool.pick(X.Reply,inside,X.Flagged{b,ys},X.Failed{})),+out => S.apply(~S.pair,S.bit(b),out)) ==
   X.value(xs,Bool.pick(X.Reply,inside,X.Flagged{b,ys},X.Failed{})) : S.Value}:
  match inside:
    case True{}: {==}
    case False{}: {==}

def written(+own: Bool,+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,
            valid: {D.valid_key(policy(check,p),i) == True{} : Bool},small: Small(check,i)) ->
  {commit(check,policy(check,p),i,R.shift(own),X.value(xs,r)) == X.value(xs,R.commit(own,i,r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+ys}:
      +q = policy(check,p)
      +in = Nat.is_lt(i,S.rows(ys))
      +g = M.valid(in,L.small(i))
      +v = Y.input(xs,ys)
      +goal = X.value(xs,R.commit(own,i,X.Flagged{b,ys}))
      +out = Bool.pick(X.Reply,in,X.Flagged{b,R.changed(own,ys,i,b)},X.Failed{})
      +raw = allow(check,g,allow(check,g,I.after(allow(check,g,S.within(in,Y.input(xs,C.prepared(ys,i)))),i,R.shift(own),X.code(b))))
      %Equal.sym(S.Value,save(check,q,v,i,R.shift(own),S.bit(b)),checked(check,q,xs,ys,i,R.shift(own),X.code(b),g),split(check,p,xs,ys,i,R.shift(own),b)) :
        {S.chain(_,+out => S.apply(~S.pair,S.bit(b),out)) == goal : S.Value}
      %Equal.sym(S.Value,Y.prepare(q,v,i),S.within(in,Y.input(xs,C.prepared(ys,i))),Y.ready(q,xs,ys,i,valid)) :
        {S.chain(allow(check,g,allow(check,g,I.after(allow(check,g,_),i,R.shift(own),X.code(b)))),
          +out => S.apply(~S.pair,S.bit(b),out)) == goal : S.Value}
      %Equal.sym(S.Value,raw,stored(xs,out),finish(own,check,xs,ys,i,b,in,{==},small)) :
        {S.chain(_,+out => S.apply(~S.pair,S.bit(b),out)) == goal : S.Value}
      paired(xs,b,R.changed(own,ys,i,b),in)
