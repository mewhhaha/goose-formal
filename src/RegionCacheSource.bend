import Base
import ./Bits.bend as B
import ./FlagField.bend as F
import ./ImageTypeRule.bend as X
import ./ListLinks.bend as L
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./Revision.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D

def input(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.Good{D.record(xs,ys)}

def column(r: S.Value,i: Nat,k: Nat) -> S.Value:
  S.apply(~S.column,S.member(r,5n),S.apply(~S.pair,S.word(i),S.word(k)))

def cast(+p: S.Policy,+i: Nat) ->
  {S.cast32(p,S.word(i)) == S.within(D.valid_key(p,i),S.word(B.low(32n,i))) : S.Value}:
  match p:
    case S.Exact{}: {==}
    case S.Modulo{m}: {==}

# The same prepare callee as the class cache, acting on the complete
# program record. The nodes table is retained on both branches.
def prepare(p: S.Policy,+r: S.Value,+i: Nat) -> S.Value:
  +tag = S.cast32(p,S.word(i))
  S.seq(r,S.choose(S.binary(S.Ne{},S.Exact{},column(r,i,24n),tag),
    S.chain(M.write(r,i,24n,tag),+q => M.write(q,i,25n,S.word(0n))),r))

def mark(+r: S.Value,+i: Nat) -> S.Value:
  M.write(r,i,25n,S.binary(S.BitOr{32n},S.Exact{},column(r,i,25n),S.power(20n)))

def put(+i: Nat,r: S.Value,width: S.Value,+answer: S.Value) -> S.Value:
  S.chain(r,+a => S.chain(M.write(a,i,27n,width),+b =>
    S.chain(mark(b,i),+out => S.apply(~S.pair,answer,out))))

def save(+p: S.Policy,+i: Nat,body: S.Value) -> S.Value:
  S.chain(body,+a => S.bind(S.second(a),+r => S.bind(S.first(a),+w =>
    put(i,prepare(p,r,i),S.cast32(p,w),w))))

def guard(+i: Nat,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(Cmp.is_ge(Z.compare(i,S.rows(ys)))))

def select(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           outside: S.Value,check: S.Value,inside: Bool,miss: S.Value) -> S.Value:
  +r = input(xs,ys)
  +raw = S.within(inside,S.word(S.cell(S.row_at(ys,i),27n)))
  S.choose(outside,S.apply(~S.pair,S.word(0n),r),
    S.choose(check,S.apply(~S.pair,S.widen32(raw),r),miss))

def begin(p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,miss: S.Value) -> S.Value:
  +inside = Nat.is_lt(i,S.rows(ys))
  check = F.check(20n,inside,M.tag(ys,i),M.bits(ys,i),S.cast32(p,S.word(i)))
  select(xs,ys,i,guard(i,ys),check,inside,miss)

def store(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+v: Nat,
          ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {M.write(input(xs,ys),i,k,S.word(v)) == input(xs,S.replaced(ys,i,k,v)) : S.Value}:
  %L.allowed(ys,i,k,v,ok) :
    {S.update(S.set_row(ys,i,k,v),input(xs,ys),5n) == S.update(_,input(xs,ys),5n) : S.Value}
  {==}

def clear(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+tag: Nat,
          +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {S.chain(M.write(input(xs,ys),i,24n,S.word(tag)),+q => M.write(q,i,25n,S.word(0n))) ==
   input(xs,M.reset(ys,i,tag)) : S.Value}:
  +zs = S.replaced(ys,i,24n,tag)
  %Equal.sym(S.Value,M.write(input(xs,ys),i,24n,S.word(tag)),input(xs,zs),store(xs,ys,i,24n,tag,ok)) :
    {S.chain(_,+q => M.write(q,i,25n,S.word(0n))) == input(xs,M.reset(ys,i,tag)) : S.Value}
  store(xs,zs,i,25n,0n,R.length(ys,i,24n,tag,ok))

def branch(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
           +miss: Bool,+v: S.Value,ok: {v == input(xs,zs) : S.Value}) ->
  {S.choose(S.bit(miss),v,input(xs,ys)) ==
   input(xs,Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys)) : S.Value}:
  match miss:
    case True{}: ok
    case False{}: {==}

def reset(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+tag: S.Value,inside: Bool) -> S.Value:
  +r = input(xs,ys)
  S.choose(S.binary(S.Ne{},S.Exact{},S.within(inside,S.word(M.tag(ys,i))),tag),
    S.chain(M.write(r,i,24n,tag),+q => M.write(q,i,25n,S.word(0n))),r)

def prepared(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,
             ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {reset(xs,ys,i,S.word(B.low(32n,i)),inside) == S.within(inside,input(xs,C.prepared(ys,i))) : S.Value}:
  match inside:
    case False{}: {==}
    case True{}:
      +tag = B.low(32n,i)
      branch(xs,ys,M.reset(ys,i,tag),Nat.is_ne(M.tag(ys,i),tag),
        S.chain(M.write(input(xs,ys),i,24n,S.word(tag)),+q => M.write(q,i,25n,S.word(0n))),
        clear(xs,ys,i,tag,ok))

def ready(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          valid: {D.valid_key(p,i) == True{} : Bool}) ->
  {prepare(p,input(xs,ys),i) == S.within(Nat.is_lt(i,S.rows(ys)),input(xs,C.prepared(ys,i))) : S.Value}:
  +inside = Nat.is_lt(i,S.rows(ys))
  +target = S.within(inside,input(xs,C.prepared(ys,i)))
  %Equal.sym(S.Value,S.cast32(p,S.word(i)),S.within(D.valid_key(p,i),S.word(B.low(32n,i))),cast(p,i)) :
    {reset(xs,ys,i,_,inside) == target : S.Value}
  %Equal.sym(Bool,D.valid_key(p,i),True{},valid) :
    {reset(xs,ys,i,S.within(_,S.word(B.low(32n,i))),inside) == target : S.Value}
  prepared(xs,ys,i,inside,{==})

def marked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {mark(input(xs,ys),i) == input(xs,C.mark(ys,i)) : S.Value}:
  +bits = M.bits(ys,i)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
    {M.write(input(xs,ys),i,25n,S.binary(S.BitOr{32n},S.Exact{},S.within(_,S.word(bits)),S.power(20n))) ==
      input(xs,C.mark(ys,i)) : S.Value}
  store(xs,ys,i,25n,F.marked_word(20n,bits),ok)

def finish(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+w: Nat,+inside: Bool,+fits: Bool,
           ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}) ->
  {put(i,S.within(inside,input(xs,C.prepared(ys,i))),S.within(fits,S.word(B.low(32n,w))),S.word(w)) ==
   C.value(xs,Bool.pick(C.Reply,Bool.and(inside,fits),C.Width{w,C.changed(ys,i,w)},C.Failed{})) : S.Value}:
  match inside fits:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +base = C.prepared(ys,i)
      +mid = C.stored(ys,i,w)
      +out = C.changed(ys,i,w)
      +v = B.low(32n,w)
      +valid = E.ready(ys,i,ok)
      +answer = C.value(xs,C.Width{w,out})
      %Equal.sym(S.Value,M.write(input(xs,base),i,27n,S.word(v)),input(xs,mid),store(xs,base,i,27n,v,valid)) :
        {S.chain(_,+b => S.chain(mark(b,i),+r => S.apply(~S.pair,S.word(w),r))) == answer : S.Value}
      %Equal.sym(S.Value,mark(input(xs,mid),i),input(xs,out),marked(xs,mid,i,R.length(base,i,27n,v,valid))) :
        {S.chain(_,+r => S.apply(~S.pair,S.word(w),r)) == answer : S.Value}
      {==}

def commit(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: C.Reply,
           valid: {D.valid_key(p,i) == True{} : Bool}) ->
  {save(p,i,C.value(xs,r)) == C.value(xs,C.write(p,i,r)) : S.Value}:
  match r:
    case C.Failed{}: {==}
    case C.Width{+w,+ys}:
      +target = C.value(xs,C.write(p,i,C.Width{w,ys}))
      +inside = Nat.is_lt(i,S.rows(ys))
      +prepared = S.within(inside,input(xs,C.prepared(ys,i)))
      %Equal.sym(S.Value,prepare(p,input(xs,ys),i),prepared,ready(p,xs,ys,i,valid)) :
        {put(i,_,S.cast32(p,S.word(w)),S.word(w)) == target : S.Value}
      %Equal.sym(S.Value,S.cast32(p,S.word(w)),S.within(D.valid_key(p,w),S.word(B.low(32n,w))),cast(p,w)) :
        {put(i,prepared,_,S.word(w)) == target : S.Value}
      finish(xs,ys,i,w,inside,D.valid_key(p,w),{==})

def either(+a: Bool,+b: Bool) ->
  {S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def both(+a: Bool,+b: Bool) ->
  {S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def decode(+ys: List<&2,List<&2,Nat>>,+i: Nat,+inside: Bool,+fits: Bool) ->
  {F.check(20n,inside,M.tag(ys,i),M.bits(ys,i),S.within(fits,S.word(B.low(32n,i)))) ==
   S.within(Bool.and(inside,fits),S.bit(C.hit(ys,i))) : S.Value}:
  match inside fits:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +same = Nat.is_eq(M.tag(ys,i),B.low(32n,i))
      +bits = M.bits(ys,i)
      %F.observe(20n,11n,bits) :
        {F.check(20n,True{},M.tag(ys,i),bits,S.word(B.low(32n,i))) == S.bit(Bool.and(same,_)) : S.Value}
      both(same,F.test(20n,bits))

def check(+p: S.Policy,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {F.check(20n,Nat.is_lt(i,S.rows(ys)),M.tag(ys,i),M.bits(ys,i),S.cast32(p,S.word(i))) ==
   S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),S.bit(C.hit(ys,i))) : S.Value}:
  +inside = Nat.is_lt(i,S.rows(ys))
  %Equal.sym(S.Value,S.cast32(p,S.word(i)),S.within(D.valid_key(p,i),S.word(B.low(32n,i))),cast(p,i)) :
    {F.check(20n,inside,M.tag(ys,i),M.bits(ys,i),_) ==
     S.within(Bool.and(inside,D.valid_key(p,i)),S.bit(C.hit(ys,i))) : S.Value}
  decode(ys,i,inside,D.valid_key(p,i))

# No evaluation of the child is required outside the table or on a hit.
def Miss(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,miss: S.Value,r: C.Reply) -> Type:
  @outside: {X.outside(i,ys) == False{} : Bool} ->
  @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  @valid: {D.valid_key(p,i) == True{} : Bool} ->
  @cold: {C.hit(ys,i) == False{} : Bool} ->
  {miss == C.value(xs,C.write(p,i,r)) : S.Value}

def route(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +miss: S.Value,+r: C.Reply,+outside: Bool,+inside: Bool,+valid: Bool,+hit: Bool,
          guard_ok: {X.outside(i,ys) == outside : Bool},inside_ok: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},
          width_ok: {D.valid_key(p,i) == valid : Bool},test: {C.hit(ys,i) == hit : Bool},
          ih: Miss(p,xs,ys,i,miss,r)) ->
  {select(xs,ys,i,S.bit(outside),S.within(Bool.and(inside,valid),S.bit(hit)),inside,miss) ==
    C.value(xs,Bool.pick(C.Reply,outside,C.Width{0n,ys},
      Bool.pick(C.Reply,Bool.and(inside,valid),
        Bool.pick(C.Reply,hit,C.Width{C.cached(ys,i),ys},C.write(p,i,r)),C.Failed{}))) : S.Value}:
  match outside inside valid hit:
    case True{} _ _ _: {==}
    case False{} False{} _ _: {==}
    case False{} True{} False{} _: {==}
    case False{} True{} True{} True{}: {==}
    case False{} True{} True{} False{}: ih(guard_ok,inside_ok,width_ok,test)

def query(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +miss: S.Value,+r: C.Reply,ih: Miss(p,xs,ys,i,miss,r)) ->
  {begin(p,xs,ys,i,miss) == C.value(xs,C.query(p,ys,i,r)) : S.Value}:
  +outside = X.outside(i,ys)
  +inside = Nat.is_lt(i,S.rows(ys))
  +valid = D.valid_key(p,i)
  +hit = C.hit(ys,i)
  +test = F.check(20n,inside,M.tag(ys,i),M.bits(ys,i),S.cast32(p,S.word(i)))
  +target = C.value(xs,C.query(p,ys,i,r))
  %Equal.sym(S.Value,guard(i,ys),S.bit(outside),
    either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
    {select(xs,ys,i,_,test,inside,miss) == target : S.Value}
  %Equal.sym(S.Value,test,S.within(Bool.and(inside,valid),S.bit(hit)),check(p,ys,i)) :
    {select(xs,ys,i,S.bit(outside),_,inside,miss) == target : S.Value}
  route(p,xs,ys,i,miss,r,outside,inside,valid,hit,{==},{==},{==},{==},ih)
