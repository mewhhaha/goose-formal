import Base
import ./Bucket.bend as Hash
import ./Edges.bend as Edge
import ./Enlarge.bend as E
import ./Positive.bend as Positive
import ./BINDINGS.bend as Site
import ./Bits.bend as B
import ./Bounds.bend as A
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./Mask.bend as H
import ./Model.bend as M
import ./ProbeStep.bend as Step
import ./Residue.bend as N
import ./Ring.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L
import ./TypeSyncResult.bend as R

def record(xs: W.Rows(), count: Nat) -> S.Value:
  S.put(Site.slots(),S.table(xs),S.put(Site.count(),S.word(count),S.blank()))

def loop(n: Nat, +m: Nat, xs: W.Rows(), +old: W.Rows(), +count: Nat, pos: Nat, row: List<&2,Nat>,
         i: S.Value) -> S.Value:
  M.loop0_2(n,record(xs,count),record(old,count),S.word(1n+m),S.word(1n+m),S.table(old),S.word(m),
            S.word(pos),S.Good{S.Row{row}},i)

# The ith probe reads the signed set reference. Any negative reference
# terminates the search, even if the key cells match a live row.
def live(+xs: W.Rows(), +i: Nat, inside: W.Less(i,S.rows(xs))) ->
  {S.binary(S.SignedGe32{},S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(Site.marker()))),
    S.word(0n)) == S.bit(W.present(S.row_at(xs,i))) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) :
    {S.binary(S.SignedGe32{},S.Exact{},S.within(_,S.word(S.cell(S.row_at(xs,i),Site.marker()))),
     S.word(0n)) == S.bit(W.present(S.row_at(xs,i))) : S.Value}
  {==}

def turn(+n: Nat, +k: Nat, +xs: W.Rows(), +old: W.Rows(), +count: Nat, +pos: Nat, +row: List<&2,Nat>,
         +i: Nat, cap: W.Less(k,63n), width: {S.rows(xs) == Z.weight(k) : Nat}, +p: W.Less(i,Z.weight(k))) ->
  {loop(1n+n,Z.mask(k),xs,old,count,pos,row,S.word(i)) ==
   S.choose(S.bit(W.present(S.row_at(xs,i))),loop(n,Z.mask(k),xs,old,count,pos,row,S.word(N.tick(Z.mask(k),i))),
            S.word(i)) : S.Value}:
  +m = Z.mask(k)
  +a = loop(1n+n,m,xs,old,count,pos,row,S.word(i))
  +j = N.tick(m,i)
  %live(xs,i,%Equal.sym(Nat,S.rows(xs),Z.weight(k),width) : W.Less(i,_) p) :
    {a == S.choose(_,loop(n,m,xs,old,count,pos,row,S.word(j)),S.word(i)) : S.Value}
  %Equal.sym(S.Value,Step.advance(63n,m,i),S.word(j),Step.step(63n,k,i,W.bound(k,63n,cap),W.bound(i,Z.weight(k),p))) :
    {S.choose(S.binary(S.SignedGe32{},S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(Site.marker()))),
      S.word(0n)),S.chain(_,+v => loop(n,m,xs,old,count,pos,row,v)),S.word(i)) ==
     S.choose(S.binary(S.SignedGe32{},S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(Site.marker()))),
      S.word(0n)),loop(n,m,xs,old,count,pos,row,S.word(j)),S.word(i)) : S.Value}
  {==}

def first(n: Nat, +m: Nat, +xs: W.Rows(), +i: Nat) -> Nat:
  match n:
    case 0n: i
    case 1n+t: Bool.pick(Nat,W.present(S.row_at(xs,i)),first(t,m,xs,N.tick(m,i)),i)

def Free(+m: Nat, +xs: W.Rows(), +j: Nat, +v: S.Value) -> Type:
  W.Less(j,1n+m) & {W.present(S.row_at(xs,j)) == False{} : Bool} & {v == S.word(j) : S.Value}

def pick(+m: Nat, +xs: W.Rows(), +i: Nat, +j: Nat, +v: S.Value, +weight: Nat, +n: Nat,
         b: Bool, test: {W.present(S.row_at(xs,i)) == b : Bool}, p: W.Less(i,1n+m),
         room: W.Less(W.bump(b,weight),1n+n), next: W.Less(weight,n) -> Free(m,xs,j,v)) ->
  Free(m,xs,Bool.pick(Nat,b,j,i),S.choose(S.bit(b),v,S.word(i))):
  match b:
    case False{}: (p,test,{==})
    case True{}: next(room)

def seek(n: Nat, bound: Nat, +k: Nat, +xs: W.Rows(), +old: W.Rows(), +count: Nat, +pos: Nat, +row: List<&2,Nat>,
         +i: Nat, +cap: W.Less(k,63n), +width: {S.rows(xs) == Z.weight(k) : Nat}, +p: W.Less(i,Z.weight(k)),
         limit: W.Less(bound,1n+n), room: W.Less(W.score(bound,Z.mask(k),i,xs),bound)) ->
  Free(Z.mask(k),xs,first(n,Z.mask(k),xs,i),loop(n,Z.mask(k),xs,old,count,pos,row,S.word(i))):
  match n bound:
    case +fuel 0n:
      L.conflict(Free(Z.mask(k),xs,first(fuel,Z.mask(k),xs,i),loop(fuel,Z.mask(k),xs,old,count,pos,row,S.word(i))),room)
    case 0n 1n+ +j:
      L.conflict(Free(Z.mask(k),xs,i,S.Fault{}),R.nothing(j,limit))
    case 1n+ +d 1n+ +b:
      +m = Z.mask(k)
      +t = N.tick(m,i)
      +v = loop(d,m,xs,old,count,pos,row,S.word(t))
      +j = first(d,m,xs,t)
      %Equal.sym(S.Value,loop(1n+d,m,xs,old,count,pos,row,S.word(i)),
        S.choose(S.bit(W.present(S.row_at(xs,i))),v,S.word(i)),turn(d,k,xs,old,count,pos,row,i,cap,width,p)) :
        Free(m,xs,first(1n+d,m,xs,i),_)
      pick(m,xs,i,j,v,W.score(b,m,t,xs),b,W.present(S.row_at(xs,i)),{==},p,room,
        tail => seek(d,b,k,xs,old,count,pos,row,t,cap,width,W.inside(m,i,p),limit,tail))

def low(+k: Nat, +x: Nat) -> W.Less(B.low(k,x),Z.weight(k)):
  N.smaller(B.low(k,x),Z.weight(k),%B.size(k,x) : Z.Below(B.low(k,x),Z.weight(_))
    B.bounded(B.digits(k,x)))

def masked(+k: Nat, +x: Nat, gap: (&d:Nat -> {Nat.add(d,k) == 64n : Nat})) ->
  {S.binary(S.BitAnd{64n},S.Exact{},S.word(x),S.word(Z.mask(k))) == S.word(B.low(k,x)) : S.Value}:
  (+d,eq) = gap
  %eq : {S.binary(S.BitAnd{_},S.Exact{},S.word(x),S.word(Z.mask(k))) == S.word(B.low(k,x)) : S.Value}
  %A.swap(k,d) : {S.binary(S.BitAnd{_},S.Exact{},S.word(x),S.word(Z.mask(k))) == S.word(B.low(k,x)) : S.Value}
  %H.low_mask(k,d,x) : {S.binary(S.BitAnd{Nat.add(k,d)},S.Exact{},S.word(x),S.word(Z.mask(k))) == S.word(_) : S.Value}
  {==}

def home(+k: Nat, +x: Nat, cap: W.Less(k,63n)) ->
  {S.binary(S.BitAnd{64n},S.Exact{},S.word(x),S.word(Z.mask(k))) == S.word(B.low(k,x)) : S.Value}:
  masked(k,x,F.gap(k,64n,W.bound(k,65n,R.later(k,64n,R.later(k,63n,cap)))))

# The summary and list tables mask a stored key. The span and typed
# tables hash two signed i32 fields before applying that same mask.
def wide(r: List<&2,Nat>, i: Nat) -> Nat:
  B.extend(31n,32n,S.cell(r,i))

def raw(mixed: Bool, +r: List<&2,Nat>) -> Nat:
  match mixed:
    case False{}: S.cell(r,0n)
    case True{}: Hash.shift_xor(64n,29n,Hash.initial(64n,Hash.first(),Hash.second(),wide(r,0n),wide(r,1n)))

def key(r: List<&2,Nat>) -> Nat:
  raw(Site.mixed(),r)

def pair(+x: S.Value, +y: S.Value, +mask: S.Value) -> S.Value:
  +a = S.binary(S.Multiply{64n},S.Exact{},x,S.Good{S.Flags{Hash.first()}})
  +b = S.binary(S.Multiply{64n},S.Exact{},y,S.Good{S.Flags{Hash.second()}})
  S.seq(x,S.seq(y,S.seq(mask,
    S.bind(S.binary(S.BitXor{64n},S.Exact{},a,b),+h =>
      S.bind(S.binary(S.BitXor{64n},S.Exact{},h,S.apply(~S.shr,h,S.word(29n))),+t =>
        S.checked_signed(S.Exact{},63n,S.binary(S.BitAnd{64n},S.Exact{},t,mask)))))))

def start(mixed: Bool, +r: S.Value, +m: Nat) -> S.Value:
  match mixed:
    case False{}: S.binary(S.BitAnd{64n},S.Exact{},S.member(r,0n),S.word(m))
    case True{}: pair(S.widen32(S.member(r,0n)),S.widen32(S.member(r,1n)),S.word(m))

def initial(r: S.Value, m: Nat) -> S.Value:
  start(Site.mixed(),r,m)

def allowed(+k: Nat, gap: (&d:Nat -> {Nat.add(d,k) == 63n : Nat})) -> Hash.Allowed(63n,Z.mask(k)):
  (+d,eq) = gap
  +m = Z.mask(k)
  %eq : Hash.Allowed(_,m)
  %Equal.sym(Bool,Z.high(Nat.add(d,k),m),False{},E.above(d,k,m,Edge.max_sign(k))) :
    {S.bit(Bool.not(_)) == S.bit(True{}) : S.Value}
  {==}

def clear(+x: Nat, +m: Nat, ok: Hash.Allowed(63n,m)) ->
  {S.checked_signed(S.Exact{},63n,S.word(B.masked(64n,x,m))) == S.word(B.masked(64n,x,m)) : S.Value}:
  Hash.accept(63n,B.masked(64n,x,m),Hash.limited(64n,63n,x,m,Positive.below(63n,m,ok)))

def pair_key(+x: Nat, +y: Nat, +m: Nat, ok: Hash.Allowed(63n,m)) ->
  {pair(S.word(x),S.word(y),S.word(m)) == S.binary(S.BitAnd{64n},S.Exact{},
    S.word(Hash.shift_xor(64n,29n,Hash.initial(64n,Hash.first(),Hash.second(),x,y))),S.word(m)) : S.Value}:
  %clear(Hash.shift_xor(64n,29n,Hash.initial(64n,Hash.first(),Hash.second(),x,y)),m,ok) :
    {pair(S.word(x),S.word(y),S.word(m)) == _ : S.Value}
  {==}

def hashed(+k: Nat, +r: List<&2,Nat>, mixed: Bool, cap: W.Less(k,63n)) ->
  {start(mixed,S.Good{S.Row{r}},Z.mask(k)) ==
   S.binary(S.BitAnd{64n},S.Exact{},S.word(raw(mixed,r)),S.word(Z.mask(k))) : S.Value}:
  match mixed:
    case False{}: {==}
    case True{}:
      pair_key(wide(r,0n),wide(r,1n),Z.mask(k),allowed(k,F.gap(k,63n,W.bound(k,64n,R.later(k,63n,cap)))))

def home_row(+k: Nat, +r: List<&2,Nat>, +cap: W.Less(k,63n)) ->
  {initial(S.Good{S.Row{r}},Z.mask(k)) == S.word(B.low(k,key(r))) : S.Value}:
  %home(k,key(r),cap) : {initial(S.Good{S.Row{r}},Z.mask(k)) == _ : S.Value}
  hashed(k,r,Site.mixed(),cap)

def slot(+k: Nat, +n: Nat, xs: W.Rows(), key: Nat) -> Nat:
  first(1n+n,Z.mask(k),xs,B.low(k,key))

def probe(+k: Nat, +old: W.Rows(), +count: Nat, +pos: Nat, +row: List<&2,Nat>, +h: V.Journal,
          +fill: List<&2,S.Cell>, off: {W.present(S.materialize(fill)) == False{} : Bool},
          +cap: W.Less(k,63n), space: W.Less(V.used(h),Z.weight(k)), less: W.Less(V.depth(h),S.rows(old))) ->
  Free(Z.mask(k),V.table(h,Z.mask(k),fill),slot(k,S.rows(old),V.table(h,Z.mask(k),fill),key(row)),
       loop(1n+S.rows(old),Z.mask(k),V.table(h,Z.mask(k),fill),old,count,pos,row,S.word(B.low(k,key(row))))):
  +m = Z.mask(k)
  +i = B.low(k,key(row))
  +p = low(k,key(row))
  +xs = V.table(h,m,fill)
  +seen = V.used(h)
  +limit = V.through(seen,1n+V.depth(h),S.rows(old),V.bound(h),less)
  seek(1n+S.rows(old),1n+seen,k,xs,old,count,pos,row,i,cap,V.length(h,m,fill),p,
    R.later(seen,S.rows(old),limit),V.budget(h,m,fill,off,1n+seen,i,p,space))
