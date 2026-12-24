import Base
import ./Bits.bend as B
import ./FlagField.bend as F
import ./FrameCache.bend as K
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./RegionCacheSource.bend as T
import ./Revision.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

def mark(+r: S.Value,+i: Nat) -> S.Value:
  M.write(r,i,25n,S.binary(S.BitOr{32n},S.Exact{},T.column(r,i,25n),S.power(21n)))

def put(+i: Nat,r: S.Value,+w: S.Value) -> S.Value:
  S.chain(r,+a => S.chain(M.write(a,i,26n,w),+b =>
    S.chain(mark(b,i),+out => S.apply(~S.pair,w,out))))

def save(+p: S.Policy,+i: Nat,body: S.Value) -> S.Value:
  S.chain(body,+a => S.bind(S.second(a),+r => S.bind(S.first(a),+w => put(i,T.prepare(p,r,i),w))))

def select(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           outside: S.Value,check: S.Value,inside: Bool,miss: S.Value) -> S.Value:
  +r = T.input(xs,ys)
  S.choose(outside,S.apply(~S.pair,S.word(0n),r),
    S.choose(check,S.apply(~S.pair,S.within(inside,S.word(S.cell(S.row_at(ys,i),26n))),r),miss))

def begin(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,miss: S.Value) -> S.Value:
  +inside = Nat.is_lt(i,S.rows(ys))
  check = F.check(21n,inside,M.tag(ys,i),M.bits(ys,i),S.cast32(p,S.word(i)))
  select(xs,ys,i,T.guard(i,ys),check,inside,miss)

def marked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {mark(T.input(xs,ys),i) == T.input(xs,K.mark(ys,i)) : S.Value}:
  +bits = M.bits(ys,i)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
    {M.write(T.input(xs,ys),i,25n,S.binary(S.BitOr{32n},S.Exact{},S.within(_,S.word(bits)),S.power(21n))) ==
      T.input(xs,K.mark(ys,i)) : S.Value}
  T.store(xs,ys,i,25n,F.marked_word(21n,bits),ok)

def finish(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+inside: Bool,
           ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {put(i,S.within(inside,T.input(xs,C.prepared(ys,i))),S.word(w)) ==
   C.value(xs,Bool.pick(C.Reply,inside,C.Width{w,K.changed(ys,i,w)},C.Failed{})) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +base = C.prepared(ys,i)
      +mid = K.stored(ys,i,w)
      +out = K.changed(ys,i,w)
      +valid = E.ready(ys,i,ok)
      +answer = C.value(xs,C.Width{w,out})
      %Equal.sym(S.Value,M.write(T.input(xs,base),i,26n,S.word(w)),T.input(xs,mid),T.store(xs,base,i,26n,w,valid)) :
        {S.chain(_,+b => S.chain(mark(b,i),+r => S.apply(~S.pair,S.word(w),r))) == answer : S.Value}
      %Equal.sym(S.Value,mark(T.input(xs,mid),i),T.input(xs,out),marked(xs,mid,i,R.length(base,i,26n,w,valid))) :
        {S.chain(_,+r => S.apply(~S.pair,S.word(w),r)) == answer : S.Value}
      {==}

def commit(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: C.Reply,
           valid: {D.valid_key(p,i) == True{} : Bool}) ->
  {save(p,i,C.value(xs,r)) == C.value(xs,K.write(i,r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+w,+ys}:
      +inside = Nat.is_lt(i,S.rows(ys))
      +prepared = S.within(inside,T.input(xs,C.prepared(ys,i)))
      %Equal.sym(S.Value,T.prepare(p,T.input(xs,ys),i),prepared,T.ready(p,xs,ys,i,valid)) :
        {put(i,_,S.word(w)) == C.value(xs,K.write(i,C.Width{w,ys})) : S.Value}
      finish(xs,ys,i,w,inside,{==})

def decode(+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,+fits: Bool) ->
  {F.check(21n,inside,M.tag(ys,i),M.bits(ys,i),S.within(fits,S.word(B.low(32n,i)))) ==
   S.within(Bool.and(inside,fits),S.bit(K.hit(ys,i))) : S.Value}:
  match inside fits:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +same = Nat.is_eq(M.tag(ys,i),B.low(32n,i))
      +bits = M.bits(ys,i)
      %F.observe(21n,10n,bits) :
        {F.check(21n,True{},M.tag(ys,i),bits,S.word(B.low(32n,i))) == S.bit(Bool.and(same,_)) : S.Value}
      T.both(same,F.test(21n,bits))

def check(+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {F.check(21n,Nat.is_lt(i,S.rows(ys)),M.tag(ys,i),M.bits(ys,i),S.cast32(p,S.word(i))) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),S.bit(K.hit(ys,i))) : S.Value}:
  +inside = Nat.is_lt(i,S.rows(ys))
  %Equal.sym(S.Value,S.cast32(p,S.word(i)),S.within(D.valid_key(p,i),S.word(B.low(32n,i))),T.cast(p,i)) :
    {F.check(21n,inside,M.tag(ys,i),M.bits(ys,i),_) ==
     S.within(Bool.and(inside,D.valid_key(p,i)),S.bit(K.hit(ys,i))) : S.Value}
  decode(ys,i,inside,D.valid_key(p,i))

# No evaluation of the body is required outside the table or on a hit.
def Miss(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,miss: S.Value,r: C.Reply) -> Type:
  @outside: {X.outside(i,ys) == False{} : Bool} ->
  @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  @valid: {D.valid_key(p,i) == True{} : Bool} ->
  @cold: {K.hit(ys,i) == False{} : Bool} ->
  {miss == C.value(xs,K.write(i,r)) : S.Value}

def route(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +miss: S.Value,+r: C.Reply,+outside: Bool,+inside: Bool,+valid: Bool,+hit: Bool,
          guard_ok: {X.outside(i,ys) == outside : Bool},inside_ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},
          width_ok: {D.valid_key(p,i) == valid : Bool},test: {K.hit(ys,i) == hit : Bool},
          ih: Miss(p,xs,ys,i,miss,r)) ->
  {select(xs,ys,i,S.bit(outside),S.within(Bool.and(inside,valid),S.bit(hit)),inside,miss) ==
    C.value(xs,Bool.pick(C.Reply,outside,C.Width{0n,ys},
      Bool.pick(C.Reply,Bool.and(inside,valid),
        Bool.pick(C.Reply,hit,C.Width{K.cached(ys,i),ys},K.write(i,r)),C.Failed{}))) : S.Value}:
  match outside inside valid hit:
    case True{} _ _ _: {==}
    case False{} False{} _ _: {==}
    case False{} True{} False{} _: {==}
    case False{} True{} True{} True{}: {==}
    case False{} True{} True{} False{}: ih(guard_ok,inside_ok,width_ok,test)

def query(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +miss: S.Value,+r: C.Reply,ih: Miss(p,xs,ys,i,miss,r)) ->
  {begin(p,xs,ys,i,miss) == C.value(xs,K.query(p,ys,i,r)) : S.Value}:
  +outside = X.outside(i,ys)
  +inside = Nat.is_lt(i,S.rows(ys))
  +valid = D.valid_key(p,i)
  +hit = K.hit(ys,i)
  +test = F.check(21n,inside,M.tag(ys,i),M.bits(ys,i),S.cast32(p,S.word(i)))
  +target = C.value(xs,K.query(p,ys,i,r))
  %Equal.sym(S.Value,T.guard(i,ys),S.bit(outside),
    T.either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
    {select(xs,ys,i,_,test,inside,miss) == target : S.Value}
  %Equal.sym(S.Value,test,S.within(Bool.and(inside,valid),S.bit(hit)),check(p,ys,i)) :
    {select(xs,ys,i,S.bit(outside),_,inside,miss) == target : S.Value}
  route(p,xs,ys,i,miss,r,outside,inside,valid,hit,{==},{==},{==},{==},ih)
