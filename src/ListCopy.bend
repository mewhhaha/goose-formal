import Base
import ./BINDINGS.bend as Site
import ./BitmapMath.bend as Step
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./ListProbe.bend as P
import ./ListSpare.bend as Spare
import ./ListVacancy.bend as V
import ./ListWindow.bend as W
import ./ListWrites.bend as D
import ./Model.bend as M
import ./RehashBounds.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeSyncResult.bend as R

def added(+k: Nat, n: Nat, +h: V.Journal, fill: List<&2,S.Cell>, +r: List<&2,Nat>) -> V.Journal:
  V.Write{h,P.slot(k,n,V.table(h,Z.mask(k),fill),S.cell(r,0n)),r}

def advance(+k: Nat, n: Nat, +h: V.Journal, fill: List<&2,S.Cell>, +r: List<&2,Nat>) -> V.Journal:
  Bool.pick(V.Journal,Spare.negative(r),V.Skip{h},added(k,n,h,fill,r))

def by_one(b: Bool, +h: V.Journal, j: Nat, r: List<&2,Nat>) ->
  {V.depth(Bool.pick(V.Journal,b,V.Skip{h},V.Write{h,j,r})) == 1n+V.depth(h) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def following(+k: Nat, +n: Nat, +h: V.Journal, +fill: List<&2,S.Cell>, +r: List<&2,Nat>) ->
  {V.depth(advance(k,n,h,fill,r)) == 1n+V.depth(h) : Nat}:
  by_one(Spare.negative(r),h,P.slot(k,n,V.table(h,Z.mask(k),fill),S.cell(r,0n)),r)

def cost(b: Bool, +h: V.Journal, j: Nat, r: List<&2,Nat>) ->
  {V.used(Bool.pick(V.Journal,b,V.Skip{h},V.Write{h,j,r})) == Spare.count(b,V.used(h)) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def paid(+k: Nat, +n: Nat, +h: V.Journal, +fill: List<&2,S.Cell>, +r: List<&2,Nat>) ->
  {V.used(advance(k,n,h,fill,r)) == Spare.count(Spare.negative(r),V.used(h)) : Nat}:
  cost(Spare.negative(r),h,P.slot(k,n,V.table(h,Z.mask(k),fill),S.cell(r,0n)),r)

def choose(+n: Nat, +m: Nat, +xs: W.Rows(), +old: W.Rows(), +c: Nat, +i: Nat, +r: S.Value) -> S.Value:
  +v = P.record(xs,c)
  S.choose(S.binary(S.SignedLt32{},S.Exact{},S.member(r,1n),S.word(0n)),
    D.scan(n,m,v,old,c,D.bumped(i)),
    S.chain(S.binary(S.BitAnd{64n},S.Exact{},S.member(r,0n),S.word(m)),+start =>
      S.chain(M.loop0_2(1n+S.rows(old),v,P.record(old,c),S.word(1n+m),S.word(1n+m),S.table(old),S.word(m),
                         S.word(i),r,start),+j =>
        S.bind(j,+at => S.chain(S.update(D.three(S.member(v,Site.slots()),at,r),v,Site.slots()),
          +next => D.scan(n,m,next,old,c,D.bumped(i)))))))

def enter(+n: Nat, +m: Nat, +xs: W.Rows(), +old: W.Rows(), +c: Nat, +i: Nat,
          inside: W.Less(i,S.rows(old))) ->
  {D.scan(1n+n,m,P.record(xs,c),old,c,S.word(i)) == choose(n,m,xs,old,c,i,D.item(S.row_at(old,i))) : S.Value}:
  +r = D.item(S.row_at(old,i))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(old)),True{},inside) :
    {S.choose(S.bit(_),S.bind(S.within(_,r),+v => choose(n,m,xs,old,c,i,v)),P.record(xs,c)) ==
     choose(n,m,xs,old,c,i,r) : S.Value}
  {==}

def exit(+m: Nat, +xs: W.Rows(), +old: W.Rows(), +c: Nat, +i: Nat, done: {i == S.rows(old) : Nat}) ->
  {D.scan(1n,m,P.record(xs,c),old,c,S.word(i)) == P.record(xs,c) : S.Value}:
  +r = D.item(S.row_at(old,i))
  +failed : {Nat.is_lt(i,S.rows(old)) == False{} : Bool} = %done : {Nat.is_lt(i,_) == False{} : Bool} Q.equal(i)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(old)),False{},failed) :
    {S.choose(S.bit(_),S.bind(S.within(_,r),+v => choose(0n,m,xs,old,c,i,v)),P.record(xs,c)) ==
     P.record(xs,c) : S.Value}
  {==}

def run(+n: Nat, +k: Nat, +old: W.Rows(), +c: Nat, +h: V.Journal, +fill: List<&2,S.Cell>, i: S.Value) -> S.Value:
  D.scan(n,Z.mask(k),P.record(V.table(h,Z.mask(k),fill),c),old,c,i)

def acted(+n: Nat, +k: Nat, +old: W.Rows(), +c: Nat, +h: V.Journal, +fill: List<&2,S.Cell>, +i: Nat,
          +new: V.Journal, skip: Bool, +placed: S.Value,
          written: {skip == False{} : Bool} -> {placed == run(n,k,old,c,new,fill,D.bumped(i)) : S.Value}) ->
  {S.choose(S.bit(skip),run(n,k,old,c,h,fill,D.bumped(i)),placed) ==
   run(n,k,old,c,Bool.pick(V.Journal,skip,V.Skip{h},new),fill,D.bumped(i)) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}: written({==})

def step(+n: Nat, +k: Nat, +old: W.Rows(), +c: Nat, +h: V.Journal, +fill: List<&2,S.Cell>,
         off: {W.present(S.materialize(fill)) == False{} : Bool}, +cap: W.Less(k,63n),
         +room: Spare.Room(old,h,Z.weight(k)), +less: W.Less(V.depth(h),S.rows(old))) ->
  {run(1n+n,k,old,c,h,fill,S.word(V.depth(h))) ==
   run(n,k,old,c,advance(k,S.rows(old),h,fill,S.row_at(old,V.depth(h))),fill,D.bumped(V.depth(h))) : S.Value}:
  +i = V.depth(h)
  +r = S.row_at(old,i)
  +m = Z.mask(k)
  +xs = V.table(h,m,fill)
  +more = advance(k,S.rows(old),h,fill,r)
  +v = D.find(n,m,xs,old,c,i,r,S.binary(S.BitAnd{64n},S.Exact{},S.word(S.cell(r,0n)),S.word(m)))
  %Equal.sym(S.Value,D.scan(1n+n,m,P.record(xs,c),old,c,S.word(i)),choose(n,m,xs,old,c,i,D.item(r)),
    enter(n,m,xs,old,c,i,less)) :
    {_ == run(n,k,old,c,more,fill,D.bumped(i)) : S.Value}
  acted(n,k,old,c,h,fill,i,added(k,S.rows(old),h,fill,r),Spare.negative(r),v,
    live => D.install(n,k,xs,old,c,i,r,P.slot(k,S.rows(old),xs,S.cell(r,0n)),V.length(h,m,fill),cap,
      P.probe(k,old,c,i,r,h,fill,off,cap,Spare.open(old,h,Z.weight(k),less,live,room),less)))

# Keep a pure journal of the source rows, in order. A skipped row
# advances the input cursor without taking a slot in the new table.
def history(n: Nat, +k: Nat, +old: W.Rows(), +h: V.Journal, +fill: List<&2,S.Cell>) -> V.Journal:
  match n:
    case 0n: h
    case 1n+d:
      history(d,k,old,advance(k,S.rows(old),h,fill,S.row_at(old,V.depth(h))),fill)

def remaining(+t: Nat, +i: Nat, +j: Nat, +len: Nat, extra: {Nat.add(1n+t,i) == len : Nat},
              next: {j == 1n+i : Nat}) -> {Nat.add(t,j) == len : Nat}:
  %extra : {Nat.add(t,j) == _ : Nat}
  %Equal.sym(Nat,j,1n+i,next) : {Nat.add(t,_) == Nat.add(1n+t,i) : Nat}
  A.right_succ(t,i)

def copied(n: Nat, +k: Nat, +old: W.Rows(), +c: Nat, +h: V.Journal, +fill: List<&2,S.Cell>,
           +off: {W.present(S.materialize(fill)) == False{} : Bool}, +cap: W.Less(k,63n),
           +room: Spare.Room(old,h,Z.weight(k)), +small: Q.Small(S.rows(old)),
           +counted: {Nat.add(n,V.depth(h)) == S.rows(old) : Nat}) ->
  {run(1n+n,k,old,c,h,fill,S.word(V.depth(h))) == P.record(V.table(history(n,k,old,h,fill),Z.mask(k),fill),c) : S.Value}:
  match n:
    case 0n: exit(Z.mask(k),V.table(h,Z.mask(k),fill),old,c,V.depth(h),counted)
    case 1n+ +t:
      +i = V.depth(h)
      +len = S.rows(old)
      +r = S.row_at(old,i)
      +next = advance(k,len,h,fill,r)
      +j = V.depth(next)
      +later = following(k,len,h,fill,r)
      +inside : W.Less(i,len) =
        %remaining(t,i,1n+i,len,counted,{==}) : W.Less(i,_) R.later_by(t,i)
      +limit = R.shrunk(32n,i,len,inside,small)
      +out = P.record(V.table(history(t,k,old,next,fill),Z.mask(k),fill),c)
      %Equal.sym(S.Value,run(2n+t,k,old,c,h,fill,S.word(i)),run(1n+t,k,old,c,next,fill,D.bumped(i)),
        step(1n+t,k,old,c,h,fill,off,cap,room,inside)) : {_ == out : S.Value}
      %Equal.sym(S.Value,D.bumped(i),S.word(1n+i),Step.increment(i,E.below(32n,i,limit))) :
        {run(1n+t,k,old,c,next,fill,_) == out : S.Value}
      %later : {run(1n+t,k,old,c,next,fill,S.word(_)) == out : S.Value}
      copied(t,k,old,c,next,fill,off,cap,
        Spare.keep(old,h,next,Z.weight(k),inside,later,paid(k,len,h,fill,r),room),
        small,remaining(t,i,j,len,counted,later))

def rebuilt(+k: Nat, +old: W.Rows(), +fill: List<&2,S.Cell>) -> W.Rows():
  V.table(history(S.rows(old),k,old,V.Start{},fill),Z.mask(k),fill)

def fresh(+k: Nat, +old: W.Rows(), +c: Nat, +fill: List<&2,S.Cell>,
          off: {W.present(S.materialize(fill)) == False{} : Bool}, cap: W.Less(k,63n),
          short: W.Less(Spare.live(old),1n+Z.weight(k)), small: Q.Small(S.rows(old))) ->
  {D.scan(1n+S.rows(old),Z.mask(k),P.record(S.repeated_cells(Z.weight(k),fill),c),old,c,S.word(0n)) ==
   P.record(rebuilt(k,old,fill),c) : S.Value}:
  copied(S.rows(old),k,old,c,V.Start{},fill,off,cap,Spare.start(old,Z.weight(k),short),small,A.right_zero(S.rows(old)))
