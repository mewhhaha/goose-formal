import Base
import ./BitmapMask.bend as M
import ./BitmapMath.bend as N
import ./BitmapSummary.bend as D
import ./Bits.bend as B
import ./Bounds.bend as A
import ./LiveCell.bend as V
import ./MaskPacking.bend as K
import ./MemoRows.bend as R
import ./PairWrites.bend as P
import ./Positive.bend as H
import ./Residue.bend as O
import ./Revision.bend as C
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Threshold.bend as G

# Setting or clearing one bit of a word keeps the summary exact: every
# summary word still has one bit for each nonempty word of its group.
def Less(a: Nat,b: Nat) -> Data:
  {Nat.is_lt(a,b) == True{} : Bool}

def put(bits: List<&2,Bool>,k: Nat,v: Bool) -> List<&2,Bool>:
  match bits k:
    case Nil{} _: Nil{}
    case _ <> t 0n: v <> t
    case h <> t 1n+n: h <> put(t,n,v)

def above(+a: Nat,+b: Nat,lt: Less(a,b)) -> {Nat.is_eq(b,a) == False{} : Bool}:
  match a b:
    case 0n 0n: Empty.absurd({Nat.is_eq(0n,0n) == False{} : Bool},%lt : A.Truth(Bool.not(_)) Unit{})
    case 1n+i 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 1n+j: above(i,j,lt)

def under(+a: Nat,+b: Nat,lt: Less(a,b)) -> {Nat.is_eq(a,b) == False{} : Bool}:
  match a b:
    case 0n 0n: Empty.absurd({Nat.is_eq(0n,0n) == False{} : Bool},%lt : A.Truth(Bool.not(_)) Unit{})
    case 1n+i 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 1n+j: under(i,j,lt)

def step(+a: Nat,+b: Nat,lt: Less(a,b)) -> Less(a,1n+b):
  match a b:
    case 0n _: {==}
    case 1n+i 0n: Empty.absurd(Less(1n+i,1n),%lt : A.Truth(Bool.not(_)) Unit{})
    case 1n+i 1n+j: step(i,j,lt)

def grow(n: Nat,+a: Nat,+b: Nat,lt: Less(a,b)) -> Less(a,Nat.add(n,b)):
  match n:
    case 0n: lt
    case 1n++m: step(a,Nat.add(m,b),grow(m,a,b,lt))

def lower(+a: Nat,+b: Nat,lt: Less(1n+a,b)) -> Less(a,b):
  match a b:
    case +i 0n: Empty.absurd(Less(i,0n),%lt : A.Truth(Bool.not(_)) Unit{})
    case 0n 1n+j: {==}
    case 1n+i 1n+j: lower(i,j,lt)

def drop(n: Nat,+a: Nat,+b: Nat,lt: Less(Nat.add(n,a),b)) -> Less(a,b):
  match n:
    case 0n: lt
    case 1n++m: drop(m,a,b,lower(Nat.add(m,a),b,lt))

def next(a: Nat) -> Less(a,1n+a):
  match a:
    case 0n: {==}
    case 1n+i: next(i)

def reach(n: Nat,+a: Nat,+k: Nat) -> Less(a,1n+Nat.add(Nat.add(n,a),k)):
  match n:
    case 0n:
      %A.right_succ(a,k) : Less(a,_)
      O.more(a,k)
    case 1n++m: step(a,1n+Nat.add(Nat.add(m,a),k),reach(m,a,k))

# Writing one row leaves the liveness of every other row unchanged.
def other(+xs: List<&2,List<&2,Nat>>,+i: Nat,+s: Nat,+v: Nat,ne: {Nat.is_eq(s,i) == False{} : Bool}) ->
  {S.row_at(S.replaced(xs,i,0n,v),s) == S.row_at(xs,s) : List<&2,Nat>}:
  match xs i s:
    case Nil{} _ _: {==}
    case +h <> +t 0n 0n:
      Empty.absurd({S.row_at(S.replaced(h <> t,0n,0n,v),0n) == h : List<&2,Nat>},%ne : A.Truth(_) Unit{})
    case h <> t 0n 1n+m: {==}
    case h <> t 1n+n 0n: {==}
    case h <> t 1n+n 1n+m: other(t,n,m,v,ne)

def apart(+xs: List<&2,List<&2,Nat>>,+i: Nat,+s: Nat,+v: Nat,ne: {Nat.is_eq(s,i) == False{} : Bool}) ->
  {D.live(S.replaced(xs,i,0n,v),s) == D.live(xs,s) : Bool}:
  +zs = S.replaced(xs,i,0n,v)
  %Equal.sym(List<&2,Nat>,S.row_at(zs,s),S.row_at(xs,s),other(xs,i,s,v,ne)) :
    {Bool.and(Nat.is_lt(s,S.rows(zs)),Nat.is_ne(S.cell(_,0n),0n)) == D.live(xs,s) : Bool}
  %Equal.sym(Nat,S.rows(zs),S.rows(xs),R.length(xs,i,0n,v)) :
    {Bool.and(Nat.is_lt(s,_),Nat.is_ne(D.word(xs,s),0n)) == D.live(xs,s) : Bool}
  {==}

def written(+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+inside: Less(i,S.rows(xs))) ->
  {D.live(S.replaced(xs,i,0n,v),i) == Nat.is_ne(v,0n) : Bool}:
  +zs = S.replaced(xs,i,0n,v)
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},C.length(xs,i,0n,v,inside)) :
    {Bool.and(_,Nat.is_ne(D.word(zs,i),0n)) == Nat.is_ne(v,0n) : Bool}
  %Equal.sym(Nat,D.word(zs,i),v,C.read(xs,i,0n,v,C.active(Nat.is_lt(i,S.rows(xs)),inside))) :
    {Nat.is_ne(_,0n) == Nat.is_ne(v,0n) : Bool}
  {==}

def before(n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+s: Nat,+v: Nat,+lt: Less(i,s)) ->
  {S.bitmap_flags(n,S.replaced(xs,i,0n,v),s) == S.bitmap_flags(n,xs,s) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++m:
      +zs = S.replaced(xs,i,0n,v)
      %Equal.sym(Bool,D.live(zs,s),D.live(xs,s),apart(xs,i,s,v,above(i,s,lt))) :
        {_ <> S.bitmap_flags(m,zs,1n+s) == D.live(xs,s) <> S.bitmap_flags(m,xs,1n+s) : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,S.bitmap_flags(m,zs,1n+s),S.bitmap_flags(m,xs,1n+s),before(m,xs,i,1n+s,v,step(i,s,lt))) :
        {D.live(xs,s) <> _ == D.live(xs,s) <> S.bitmap_flags(m,xs,1n+s) : List<&2,Bool>}
      {==}

def after(n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+s: Nat,+v: Nat,+lt: Less(Nat.add(n,s),1n+i)) ->
  {S.bitmap_flags(n,S.replaced(xs,i,0n,v),s) == S.bitmap_flags(n,xs,s) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++m:
      +zs = S.replaced(xs,i,0n,v)
      %Equal.sym(Bool,D.live(zs,s),D.live(xs,s),apart(xs,i,s,v,under(s,i,drop(m,s,i,lt)))) :
        {_ <> S.bitmap_flags(m,zs,1n+s) == D.live(xs,s) <> S.bitmap_flags(m,xs,1n+s) : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,S.bitmap_flags(m,zs,1n+s),S.bitmap_flags(m,xs,1n+s),
         after(m,xs,i,1n+s,v,%Equal.sym(Nat,Nat.add(m,1n+s),1n+Nat.add(m,s),A.right_succ(m,s)) : Less(_,1n+i) lt)) :
        {D.live(xs,s) <> _ == D.live(xs,s) <> S.bitmap_flags(m,xs,1n+s) : List<&2,Bool>}
      {==}

def within(n: Nat,+xs: List<&2,List<&2,Nat>>,+s: Nat,k: Nat,+v: Nat,small: Less(k,n),+inside: Less(Nat.add(s,k),S.rows(xs))) ->
  {S.bitmap_flags(n,S.replaced(xs,Nat.add(s,k),0n,v),s) == put(S.bitmap_flags(n,xs,s),k,Nat.is_ne(v,0n)) : List<&2,Bool>}:
  match n k:
    case 0n +k: {==}
    case 1n++m 0n:
      +tail = S.bitmap_flags(m,xs,1n+s)
      %Equal.sym(Nat,Nat.add(s,0n),s,A.right_zero(s)) :
        {S.bitmap_flags(1n+m,S.replaced(xs,_,0n,v),s) == Nat.is_ne(v,0n) <> tail : List<&2,Bool>}
      +zs = S.replaced(xs,s,0n,v)
      %Equal.sym(Bool,D.live(zs,s),Nat.is_ne(v,0n),written(xs,s,v,%A.right_zero(s) : Less(_,S.rows(xs)) inside)) :
        {_ <> S.bitmap_flags(m,zs,1n+s) == Nat.is_ne(v,0n) <> tail : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,S.bitmap_flags(m,zs,1n+s),tail,before(m,xs,s,1n+s,v,next(s))) :
        {Nat.is_ne(v,0n) <> _ == Nat.is_ne(v,0n) <> tail : List<&2,Bool>}
      {==}
    case 1n++m 1n++j:
      +tail = S.bitmap_flags(m,xs,1n+s)
      +i = Nat.add(1n+s,j)
      +zs = S.replaced(xs,i,0n,v)
      %Equal.sym(Nat,Nat.add(s,1n+j),i,A.right_succ(s,j)) :
        {S.bitmap_flags(1n+m,S.replaced(xs,_,0n,v),s) == D.live(xs,s) <> put(tail,j,Nat.is_ne(v,0n)) : List<&2,Bool>}
      %Equal.sym(Bool,D.live(zs,s),D.live(xs,s),apart(xs,i,s,v,under(s,i,%A.right_succ(s,j) : Less(s,_) O.more(s,j)))) :
        {_ <> S.bitmap_flags(m,zs,1n+s) == D.live(xs,s) <> put(tail,j,Nat.is_ne(v,0n)) : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,S.bitmap_flags(m,zs,1n+s),put(tail,j,Nat.is_ne(v,0n)),
         within(m,xs,1n+s,j,v,small,%A.right_succ(s,j) : Less(_,S.rows(xs)) inside)) :
        {D.live(xs,s) <> _ == D.live(xs,s) <> put(tail,j,Nat.is_ne(v,0n)) : List<&2,Bool>}
      {==}

# Two nonzero values are equally live, so replacing one by the other
# leaves every group as it was.
def alike(+b: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+inside: Less(i,S.rows(xs)),+s: Nat,
          +same: {D.live(xs,i) == Nat.is_ne(v,0n) : Bool},eq: {Nat.is_eq(s,i) == b : Bool}) ->
  {D.live(S.replaced(xs,i,0n,v),s) == D.live(xs,s) : Bool}:
  match b:
    case False{}: apart(xs,i,s,v,eq)
    case True{}:
      %Equal.sym(Nat,s,i,Q.identical(s,i,D.truth(Nat.is_eq(s,i),eq))) :
        {D.live(S.replaced(xs,i,0n,v),_) == D.live(xs,_) : Bool}
      Equal.trans(Bool,D.live(S.replaced(xs,i,0n,v),i),Nat.is_ne(v,0n),D.live(xs,i),written(xs,i,v,inside),
        Equal.sym(Bool,D.live(xs,i),Nat.is_ne(v,0n),same))

def steady(n: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+inside: Less(i,S.rows(xs)),+s: Nat,
           +same: {D.live(xs,i) == Nat.is_ne(v,0n) : Bool}) ->
  {S.bitmap_flags(n,S.replaced(xs,i,0n,v),s) == S.bitmap_flags(n,xs,s) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++m:
      +zs = S.replaced(xs,i,0n,v)
      %Equal.sym(Bool,D.live(zs,s),D.live(xs,s),alike(Nat.is_eq(s,i),xs,i,v,inside,s,same,{==})) :
        {_ <> S.bitmap_flags(m,zs,1n+s) == D.live(xs,s) <> S.bitmap_flags(m,xs,1n+s) : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,S.bitmap_flags(m,zs,1n+s),S.bitmap_flags(m,xs,1n+s),steady(m,xs,i,v,inside,1n+s,same)) :
        {D.live(xs,s) <> _ == D.live(xs,s) <> S.bitmap_flags(m,xs,1n+s) : List<&2,Bool>}
      {==}

# One entry of the directory check, with its row count and flags replaced
# by those of the old table.
def directory(+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+y: List<&2,Nat>,+g: Nat,+more: Bool,+old: Bool,
              same: {D.flags(S.replaced(xs,i,0n,v),g) == D.flags(xs,g) : List<&2,Bool>},rest: {more == old : Bool}) ->
  {Bool.and(Nat.is_lt(D.base(g),S.rows(S.replaced(xs,i,0n,v))),
     Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(S.replaced(xs,i,0n,v),g))),more)) ==
   Bool.and(Nat.is_lt(D.base(g),S.rows(xs)),Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(xs,g))),old)) : Bool}:
  +zs = S.replaced(xs,i,0n,v)
  +out = Bool.and(Nat.is_lt(D.base(g),S.rows(xs)),Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(xs,g))),old))
  %Equal.sym(Nat,S.rows(zs),S.rows(xs),R.length(xs,i,0n,v)) :
    {Bool.and(Nat.is_lt(D.base(g),_),Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(zs,g))),more)) == out : Bool}
  %Equal.sym(List<&2,Bool>,D.flags(zs,g),D.flags(xs,g),same) :
    {Bool.and(Nat.is_lt(D.base(g),S.rows(xs)),Bool.and(Nat.is_eq(S.cell(y,0n),B.value(_)),more)) == out : Bool}
  %Equal.sym(Bool,more,old,rest) :
    {Bool.and(Nat.is_lt(D.base(g),S.rows(xs)),Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(xs,g))),_)) == out : Bool}
  {==}

def ended(+xs: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+g: Nat) ->
  {S.bitmap_groups(S.replaced(xs,i,0n,v),[],g) == S.bitmap_groups(xs,[],g) : Bool}:
  %Equal.sym(Nat,S.rows(S.replaced(xs,i,0n,v)),S.rows(xs),R.length(xs,i,0n,v)) :
    {Bool.not(Nat.is_lt(D.base(g),_)) == S.bitmap_groups(xs,[],g) : Bool}
  {==}

def retained(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+inside: Less(i,S.rows(xs)),+g: Nat,
             +same: {D.live(xs,i) == Nat.is_ne(v,0n) : Bool}) ->
  {S.bitmap_groups(S.replaced(xs,i,0n,v),ys,g) == S.bitmap_groups(xs,ys,g) : Bool}:
  match ys:
    case Nil{}: ended(xs,i,v,g)
    case +y <> +rest:
      directory(xs,i,v,y,g,S.bitmap_groups(S.replaced(xs,i,0n,v),rest,1n+g),S.bitmap_groups(xs,rest,1n+g),
        steady(64n,xs,i,v,inside,D.base(g),same),retained(xs,rest,i,v,inside,1n+g,same))

# Groups after the changed one never read the changed row.
def beyond(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+g: Nat,+lt: Less(i,D.base(g))) ->
  {S.bitmap_groups(S.replaced(xs,i,0n,v),ys,g) == S.bitmap_groups(xs,ys,g) : Bool}:
  match ys:
    case Nil{}: ended(xs,i,v,g)
    case +y <> +rest:
      directory(xs,i,v,y,g,S.bitmap_groups(S.replaced(xs,i,0n,v),rest,1n+g),S.bitmap_groups(xs,rest,1n+g),
        before(64n,xs,i,D.base(g),v,lt),beyond(xs,rest,i,v,1n+g,grow(64n,i,D.base(g),lt)))

def along(+a: Bool,+b: Bool,p: A.Truth(a),q: A.Truth(b)) -> A.Truth(Bool.and(a,b)):
  match a:
    case True{}: q
    case False{}: match p:

def none(j: Nat,room: Less(j,0n)) -> Empty:
  match j:
    case 0n: %room : A.Truth(Bool.not(_)) Unit{}
    case 1n+m: %room : A.Truth(Bool.not(_)) Unit{}

# The changed group. Its summary word receives the new liveness.
def rewritten(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+start: Nat,j: Nat,+r: Nat,+v: Nat,+w: Nat,
              +ok: {S.bitmap_groups(xs,ys,start) == True{} : Bool},+small: Less(r,64n),
              +inside: Less(Nat.add(D.base(Nat.add(j,start)),r),S.rows(xs)),
              +room: Less(j,S.rows(ys)),
              +new: {w == B.value(put(D.flags(xs,Nat.add(j,start)),r,Nat.is_ne(v,0n))) : Nat}) ->
  A.Truth(S.bitmap_groups(S.replaced(xs,Nat.add(D.base(Nat.add(j,start)),r),0n,v),S.replaced(ys,j,0n,w),start)):
  match ys j:
    case Nil{} +j:
      Empty.absurd(A.Truth(S.bitmap_groups(S.replaced(xs,Nat.add(D.base(Nat.add(j,start)),r),0n,v),S.replaced([],j,0n,w),start)),none(j,room))
    case +y <> +rest 0n:
      +i = Nat.add(D.base(start),r)
      +zs = S.replaced(xs,i,0n,v)
      +row = S.set_cell(y,0n,w)
      +lt : Less(i,D.base(1n+start)) = O.smaller(i,D.base(1n+start),D.progress(start,r,O.below(r,64n,D.truth(Nat.is_lt(r,64n),small))))
      along(Nat.is_lt(D.base(start),S.rows(zs)),Bool.and(Nat.is_eq(S.cell(row,0n),B.value(D.flags(zs,start))),S.bitmap_groups(zs,rest,1n+start)),
        (%Equal.sym(Nat,S.rows(zs),S.rows(xs),R.length(xs,i,0n,v)) : A.Truth(Nat.is_lt(D.base(start),_))
         D.head(Nat.is_lt(D.base(start),S.rows(xs)),
           Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(xs,start))),S.bitmap_groups(xs,rest,1n+start)),D.truth(S.bitmap_groups(xs,y <> rest,start),ok))),
        along(Nat.is_eq(S.cell(row,0n),B.value(D.flags(zs,start))),S.bitmap_groups(zs,rest,1n+start),
          (%Equal.sym(Nat,S.cell(row,0n),w,C.at_cell(0n,y,w)) : A.Truth(Nat.is_eq(_,B.value(D.flags(zs,start))))
           %Equal.sym(List<&2,Bool>,D.flags(zs,start),put(D.flags(xs,start),r,Nat.is_ne(v,0n)),
             within(64n,xs,D.base(start),r,v,small,inside)) : A.Truth(Nat.is_eq(w,B.value(_)))
           %new : A.Truth(Nat.is_eq(w,_))
           D.truth(Nat.is_eq(w,w),Q.reflexive(w))),
          (%Equal.sym(Bool,S.bitmap_groups(zs,rest,1n+start),S.bitmap_groups(xs,rest,1n+start),beyond(xs,rest,i,v,1n+start,lt)) : A.Truth(_)
           D.more(xs,y,rest,start,D.truth(S.bitmap_groups(xs,y <> rest,start),ok)))))
    case +y <> +rest 1n++m:
      +h = Nat.add(m,1n+start)
      +i = Nat.add(D.base(h),r)
      +zs = S.replaced(xs,i,0n,v)
      +ws = S.replaced(rest,m,0n,w)
      +old = Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(xs,start))),S.bitmap_groups(xs,rest,1n+start))
      +lt : Less(Nat.add(64n,D.base(start)),1n+i) =
        (%Equal.sym(Nat,D.base(h),Nat.add(D.base(m),D.base(1n+start)),B.shift_sum(6n,m,1n+start)) :
          Less(D.base(1n+start),1n+Nat.add(_,r))
         reach(D.base(m),D.base(1n+start),r))
      %A.right_succ(m,start) : A.Truth(S.bitmap_groups(S.replaced(xs,Nat.add(D.base(_),r),0n,v),y <> ws,start))
      along(Nat.is_lt(D.base(start),S.rows(zs)),Bool.and(Nat.is_eq(S.cell(y,0n),B.value(D.flags(zs,start))),S.bitmap_groups(zs,ws,1n+start)),
        (%Equal.sym(Nat,S.rows(zs),S.rows(xs),R.length(xs,i,0n,v)) : A.Truth(Nat.is_lt(D.base(start),_))
         D.head(Nat.is_lt(D.base(start),S.rows(xs)),old,D.truth(S.bitmap_groups(xs,y <> rest,start),ok))),
        along(Nat.is_eq(S.cell(y,0n),B.value(D.flags(zs,start))),S.bitmap_groups(zs,ws,1n+start),
          (%Equal.sym(List<&2,Bool>,D.flags(zs,start),D.flags(xs,start),after(64n,xs,i,D.base(start),v,lt)) :
             A.Truth(Nat.is_eq(S.cell(y,0n),B.value(_)))
           D.head(Nat.is_eq(S.cell(y,0n),B.value(D.flags(xs,start))),S.bitmap_groups(xs,rest,1n+start),
             D.tail(Nat.is_lt(D.base(start),S.rows(xs)),old,D.truth(S.bitmap_groups(xs,y <> rest,start),ok)))),
          rewritten(xs,rest,1n+start,m,r,v,w,D.yes(S.bitmap_groups(xs,rest,1n+start),D.more(xs,y,rest,start,D.truth(S.bitmap_groups(xs,y <> rest,start),ok))),small,
            (%Equal.sym(Nat,h,1n+Nat.add(m,start),A.right_succ(m,start)) : Less(Nat.add(D.base(_),r),S.rows(xs)) inside),room,
            (%Equal.sym(Nat,h,1n+Nat.add(m,start),A.right_succ(m,start)) :
              {w == B.value(put(D.flags(xs,_),r,Nat.is_ne(v,0n))) : Nat} new))))

# The word operations on bit lists. A mask has its one bit at place k.
def nothing(n: Nat) -> {B.digits(n,0n) == B.zeros(n,Nil{}) : List<&2,Bool>}:
  match n:
    case 0n: {==}
    case 1n++m:
      %Equal.sym(List<&2,Bool>,B.digits(m,0n),B.zeros(m,Nil{}),nothing(m)) :
        {False{} <> _ == False{} <> B.zeros(m,Nil{}) : List<&2,Bool>}
      {==}

def set_bit(b: Bool) -> {Bool.or(b,True{}) == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def union_none(+bits: List<&2,Bool>) -> {B.union(bits,B.digits(B.width(bits),0n)) == bits : List<&2,Bool>}:
  match bits:
    case Nil{}: {==}
    case +b <> +t:
      %Equal.sym(Bool,Bool.or(b,False{}),b,K.retain(b)) :
        {_ <> B.union(t,B.digits(B.width(t),0n)) == b <> t : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,B.union(t,B.digits(B.width(t),0n)),t,union_none(t)) : {b <> _ == b <> t : List<&2,Bool>}
      {==}

def mark_bits(+bits: List<&2,Bool>,k: Nat) ->
  {B.union(bits,B.digits(B.width(bits),Z.weight(k))) == put(bits,k,True{}) : List<&2,Bool>}:
  match bits k:
    case Nil{} +k: {==}
    case +b <> +t 0n:
      %Equal.sym(Bool,Bool.or(b,True{}),True{},set_bit(b)) :
        {_ <> B.union(t,B.digits(B.width(t),0n)) == True{} <> t : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,B.union(t,B.digits(B.width(t),0n)),t,union_none(t)) : {True{} <> _ == True{} <> t : List<&2,Bool>}
      {==}
    case +b <> +t 1n++m:
      +w = Z.weight(m)
      +out : List<&2,Bool> = b <> put(t,m,True{})
      %Equal.sym(Bool,B.odd(Z.twice(w)),False{},B.even(w)) :
        {Bool.or(b,_) <> B.union(t,B.digits(B.width(t),B.half(Z.twice(w)))) == out : List<&2,Bool>}
      %Equal.sym(Nat,B.half(Z.twice(w)),w,B.halve(w)) :
        {Bool.or(b,False{}) <> B.union(t,B.digits(B.width(t),_)) == out : List<&2,Bool>}
      %Equal.sym(Bool,Bool.or(b,False{}),b,K.retain(b)) :
        {_ <> B.union(t,B.digits(B.width(t),w)) == out : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,B.union(t,B.digits(B.width(t),w)),put(t,m,True{}),mark_bits(t,m)) :
        {b <> _ == out : List<&2,Bool>}
      {==}

def keep(+n: Nat,+x: Nat) -> List<&2,Bool>:
  B.truncate(n,B.xor(B.digits(n,x),B.ones(n)))

def keep_all(+bits: List<&2,Bool>) -> {B.intersect(bits,keep(B.width(bits),0n)) == bits : List<&2,Bool>}:
  match bits:
    case Nil{}: {==}
    case +b <> +t:
      %Equal.sym(List<&2,Bool>,B.intersect(t,keep(B.width(t),0n)),t,keep_all(t)) : {b <> _ == b <> t : List<&2,Bool>}
      {==}

def clear_bits(+bits: List<&2,Bool>,k: Nat) ->
  {B.intersect(bits,keep(B.width(bits),Z.weight(k))) == put(bits,k,False{}) : List<&2,Bool>}:
  match bits k:
    case Nil{} +k: {==}
    case +b <> +t 0n:
      %Equal.sym(List<&2,Bool>,B.intersect(t,keep(B.width(t),0n)),t,keep_all(t)) : {False{} <> _ == False{} <> t : List<&2,Bool>}
      {==}
    case +b <> +t 1n++m:
      +w = Z.weight(m)
      +out : List<&2,Bool> = b <> put(t,m,False{})
      %Equal.sym(Bool,B.odd(Z.twice(w)),False{},B.even(w)) :
        {Bool.and(Bool.xor(_,True{}),b) <> B.intersect(t,keep(B.width(t),B.half(Z.twice(w)))) == out : List<&2,Bool>}
      %Equal.sym(Nat,B.half(Z.twice(w)),w,B.halve(w)) :
        {b <> B.intersect(t,keep(B.width(t),_)) == out : List<&2,Bool>}
      %Equal.sym(List<&2,Bool>,B.intersect(t,keep(B.width(t),w)),put(t,m,False{}),clear_bits(t,m)) :
        {b <> _ == out : List<&2,Bool>}
      {==}

def doubled(+x: Nat,ne: {Nat.is_eq(x,0n) == False{} : Bool}) -> {Nat.is_eq(Z.twice(x),0n) == False{} : Bool}:
  Equal.trans(Bool,Nat.is_eq(Z.twice(x),0n),Nat.is_eq(x,0n),False{},M.zero_twice(x),ne)

def nonzero(+bits: List<&2,Bool>,k: Nat,small: Less(k,B.width(bits))) ->
  {Nat.is_eq(B.value(put(bits,k,True{})),0n) == False{} : Bool}:
  match bits k:
    case Nil{} +k: Empty.absurd({Nat.is_eq(0n,0n) == False{} : Bool},none(k,small))
    case +b <> +t 0n: {==}
    case True{} <> +t 1n++m: {==}
    case False{} <> +t 1n++m: doubled(B.value(put(t,m,True{})),nonzero(t,m,small))

def whole(n: Nat,+x: Nat) -> {B.join(n,B.low(n,x),B.high(n,x)) == x : Nat}:
  match n:
    case 0n: {==}
    case 1n++i:
      +b = B.odd(x)
      +h = B.half(x)
      %B.low_step(i,x) : {Nat.add(_,Z.twice(B.shift(i,B.high(i,h)))) == x : Nat}
      %Equal.sym(Nat,Nat.add(B.push(b,B.low(i,h)),Z.twice(B.shift(i,B.high(i,h)))),B.push(b,B.join(i,B.low(i,h),B.high(i,h))),
         B.push_add(b,B.low(i,h),B.shift(i,B.high(i,h)))) : {_ == x : Nat}
      %Equal.sym(Nat,B.join(i,B.low(i,h),B.high(i,h)),h,whole(i,h)) : {B.push(b,_) == x : Nat}
      B.unwind(x)

def place(+i: Nat) -> {Nat.add(D.base(B.high(6n,i)),B.low(6n,i)) == i : Nat}:
  Equal.trans(Nat,Nat.add(D.base(B.high(6n,i)),B.low(6n,i)),B.join(6n,B.low(6n,i),B.high(6n,i)),i,
    A.swap(D.base(B.high(6n,i)),B.low(6n,i)),whole(6n,i))

def digits_of(+x: Nat) -> {B.digits(64n,B.low(64n,x)) == B.digits(64n,x) : List<&2,Bool>}:
  +xs = B.digits(64n,x)
  %B.size(64n,x) : {B.digits(_,B.value(xs)) == xs : List<&2,Bool>}
  K.digits_value(xs)

# The computed mask holds exactly the bit of its index.
def mask_bits(+k: Nat) -> {B.digits(64n,V.mask(k)) == B.digits(64n,Z.weight(B.low(6n,k))) : List<&2,Bool>}:
  +r = B.low(6n,k)
  +one = B.shift(B.low(6n,B.masked(64n,k,63n)),1n)
  %Equal.sym(List<&2,Bool>,B.digits(64n,B.low(64n,one)),B.digits(64n,one),digits_of(one)) :
    {_ == B.digits(64n,Z.weight(r)) : List<&2,Bool>}
  %Equal.sym(Nat,B.low(6n,B.masked(64n,k,63n)),r,M.count(k)) :
    {B.digits(64n,B.shift(_,1n)) == B.digits(64n,Z.weight(r)) : List<&2,Bool>}
  %Equal.sym(Nat,B.shift(r,1n),Z.weight(r),B.unit_weight(r)) :
    {B.digits(64n,_) == B.digits(64n,Z.weight(r)) : List<&2,Bool>}
  {==}

def choice(e: P.Edit) -> Bool:
  match e:
    case P.Mark{}: True{}
    case P.Clear{}: False{}

def marks(+bits: List<&2,Bool>,+k: Nat,+n: Nat,size: {B.width(bits) == n : Nat}) ->
  {B.union(bits,B.digits(n,Z.weight(k))) == put(bits,k,True{}) : List<&2,Bool>}:
  %size : {B.union(bits,B.digits(_,Z.weight(k))) == put(bits,k,True{}) : List<&2,Bool>}
  mark_bits(bits,k)

def clears(+bits: List<&2,Bool>,+k: Nat,+n: Nat,size: {B.width(bits) == n : Nat}) ->
  {B.intersect(bits,keep(n,Z.weight(k))) == put(bits,k,False{}) : List<&2,Bool>}:
  %size : {B.intersect(bits,keep(_,Z.weight(k))) == put(bits,k,False{}) : List<&2,Bool>}
  clear_bits(bits,k)

def word(+e: P.Edit,+x: Nat,+k: Nat) ->
  {P.word(e,x,V.mask(k)) == B.value(put(B.digits(64n,x),B.low(6n,k),choice(e))) : Nat}:
  match e:
    case P.Mark{}:
      +bits = B.digits(64n,x)
      +r = B.low(6n,k)
      +out = B.value(put(bits,r,True{}))
      %Equal.sym(Nat,B.word_or(64n,x,V.mask(k)),B.value(B.union(bits,B.digits(64n,V.mask(k)))),B.word_or_bits(64n,x,V.mask(k))) :
        {_ == out : Nat}
      %Equal.sym(List<&2,Bool>,B.digits(64n,V.mask(k)),B.digits(64n,Z.weight(r)),mask_bits(k)) :
        {B.value(B.union(bits,_)) == out : Nat}
      %Equal.sym(List<&2,Bool>,B.union(bits,B.digits(64n,Z.weight(r))),put(bits,r,True{}),marks(bits,r,64n,B.size(64n,x))) :
        {B.value(_) == out : Nat}
      {==}
    case P.Clear{}:
      +bits = B.digits(64n,x)
      +r = B.low(6n,k)
      +out = B.value(put(bits,r,False{}))
      %Equal.sym(Nat,B.and_not(64n,x,V.mask(k)),B.cleared(64n,x,V.mask(k)),B.and_not_bits(64n,x,V.mask(k))) : {_ == out : Nat}
      %Equal.sym(List<&2,Bool>,B.digits(64n,V.mask(k)),B.digits(64n,Z.weight(r)),mask_bits(k)) :
        {B.value(B.intersect(bits,B.truncate(64n,B.xor(_,B.ones(64n))))) == out : Nat}
      %Equal.sym(List<&2,Bool>,B.intersect(bits,keep(64n,Z.weight(r))),put(bits,r,False{}),clears(bits,r,64n,B.size(64n,x))) :
        {B.value(_) == out : Nat}
      {==}

def bit_place(+k: Nat) -> Less(B.low(6n,k),64n):
  O.smaller(B.low(6n,k),64n,B.low_fits(6n,k))

def turned(b: Bool,+c: Bool,eq: {b == c : Bool}) -> {Bool.not(b) == Bool.not(c) : Bool}:
  %eq : {Bool.not(b) == Bool.not(_) : Bool}
  {==}

# A set bit always leaves a nonzero word.
def lit(+x: Nat,+k: Nat) -> {Nat.is_ne(P.word(P.Mark{},x,V.mask(k)),0n) == True{} : Bool}:
  +bits = B.digits(64n,x)
  +r = B.low(6n,k)
  %Equal.sym(Nat,P.word(P.Mark{},x,V.mask(k)),B.value(put(bits,r,True{})),word(P.Mark{},x,k)) : {Nat.is_ne(_,0n) == True{} : Bool}
  turned(Nat.is_eq(B.value(put(bits,r,True{})),0n),False{},
    nonzero(bits,r,%Equal.sym(Nat,B.width(bits),64n,B.size(64n,x)) : Less(r,_) bit_place(k)))

def dark(n: Nat,+ys: List<&2,Bool>) -> {B.value(B.intersect(B.digits(n,0n),ys)) == 0n : Nat}:
  match n ys:
    case 0n +ys: {==}
    case 1n++m Nil{}: {==}
    case 1n++m +y <> +t:
      %Equal.sym(Bool,Bool.and(y,False{}),False{},B.and_false(y)) :
        {B.value(_ <> B.intersect(B.digits(m,0n),t)) == 0n : Nat}
      %Equal.sym(Nat,B.value(B.intersect(B.digits(m,0n),t)),0n,dark(m,t)) : {Z.twice(_) == 0n : Nat}
      {==}

def put_width(+bits: List<&2,Bool>,k: Nat,+v: Bool) -> {B.width(put(bits,k,v)) == B.width(bits) : Nat}:
  match bits k:
    case Nil{} +k: {==}
    case b <> t 0n: {==}
    case b <> +t 1n++m:
      %Equal.sym(Nat,B.width(put(t,m,v)),B.width(t),put_width(t,m,v)) : {1n+_ == 1n+B.width(t) : Nat}
      {==}

def in_word(+e: P.Edit,+x: Nat,+k: Nat) -> A.Truth(Bool.not(Z.high(64n,P.word(e,x,V.mask(k))))):
  +v = P.word(e,x,V.mask(k))
  +bits = B.digits(64n,x)
  +r = B.low(6n,k)
  +new = put(bits,r,choice(e))
  %Equal.sym(Bool,Bool.not(Z.high(64n,v)),Nat.is_lt(v,Z.weight(64n)),Z.within(64n,v)) : A.Truth(_)
  D.truth(Nat.is_lt(v,Z.weight(64n)),O.smaller(v,Z.weight(64n),
    %Equal.sym(Nat,v,B.value(new),word(e,x,k)) : Z.Below(_,Z.weight(64n))
    D.packed_fits(64n,new,Equal.trans(Nat,B.width(new),B.width(bits),64n,put_width(bits,r,choice(e)),B.size(64n,x)))))

def words(+xs: List<&2,List<&2,Nat>>,i: Nat,+v: Nat,+ok: {S.bitmap_words(xs) == True{} : Bool},fit: A.Truth(Bool.not(Z.high(64n,v)))) ->
  A.Truth(S.bitmap_words(S.replaced(xs,i,0n,v))):
  match xs i:
    case Nil{} _: Unit{}
    case +x <> +rest 0n:
      along(Bool.not(Z.high(64n,S.cell(S.set_cell(x,0n,v),0n))),S.bitmap_words(rest),
        (%Equal.sym(Nat,S.cell(S.set_cell(x,0n,v),0n),v,C.at_cell(0n,x,v)) : A.Truth(Bool.not(Z.high(64n,_))) fit),
        D.tail(Bool.not(Z.high(64n,S.cell(x,0n))),S.bitmap_words(rest),D.truth(S.bitmap_words(x <> rest),ok)))
    case +x <> +rest 1n++j:
      along(Bool.not(Z.high(64n,S.cell(x,0n))),S.bitmap_words(S.replaced(rest,j,0n,v)),
        D.head(Bool.not(Z.high(64n,S.cell(x,0n))),S.bitmap_words(rest),D.truth(S.bitmap_words(x <> rest),ok)),
        words(rest,j,v,D.yes(S.bitmap_words(rest),D.tail(Bool.not(Z.high(64n,S.cell(x,0n))),S.bitmap_words(rest),D.truth(S.bitmap_words(x <> rest),ok))),fit))

# The summary word of row i lies in the summary table.
def covered(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},+inside: Less(i,S.rows(xs))) ->
  Less(B.high(6n,i),S.rows(ys)):
  +g = B.high(6n,i)
  +r = B.low(6n,i)
  Equal.trans(Bool,Nat.is_lt(g,S.rows(ys)),Nat.is_lt(D.base(g),S.rows(xs)),True{},D.coverage(xs,ys,g,ok),
    drop(r,D.base(g),S.rows(xs),
      %A.swap(D.base(g),r) : Less(_,S.rows(xs))
      %Equal.sym(Nat,Nat.add(D.base(g),r),i,place(i)) : Less(_,S.rows(xs))
      inside))

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+c: P.Edit,
          +ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},+inside: Less(i,S.rows(xs)),
          +same: {Nat.is_ne(v,0n) == choice(c) : Bool}) ->
  A.Truth(S.bitmap_groups(S.replaced(xs,i,0n,v),P.edited(c,ys,B.high(6n,i),V.mask(i)),0n)):
  +g = B.high(6n,i)
  +r = B.low(6n,i)
  +w = P.word(c,P.cell(ys,g),V.mask(i))
  +room = covered(xs,ys,i,ok,inside)
  +new : {w == B.value(put(D.flags(xs,g),r,Nat.is_ne(v,0n))) : Nat} =
    (%Equal.sym(Bool,Nat.is_ne(v,0n),choice(c),same) : {w == B.value(put(D.flags(xs,g),r,_)) : Nat}
     %D.digits(xs,ys,g,ok,O.below(g,S.rows(ys),D.truth(Nat.is_lt(g,S.rows(ys)),room))) : {w == B.value(put(_,r,choice(c))) : Nat}
     word(c,P.cell(ys,g),i))
  %place(i) : A.Truth(S.bitmap_groups(S.replaced(xs,_,0n,v),S.replaced(ys,g,0n,w),0n))
  %A.right_zero(g) : A.Truth(S.bitmap_groups(S.replaced(xs,Nat.add(D.base(_),r),0n,v),S.replaced(ys,g,0n,w),0n))
  rewritten(xs,ys,0n,g,r,v,w,ok,bit_place(i),
    (%Equal.sym(Nat,Nat.add(g,0n),g,A.right_zero(g)) : Less(Nat.add(D.base(_),r),S.rows(xs))
     %Equal.sym(Nat,Nat.add(D.base(g),r),i,place(i)) : Less(_,S.rows(xs))
     inside),room,
    (%Equal.sym(Nat,Nat.add(g,0n),g,A.right_zero(g)) : {w == B.value(put(D.flags(xs,_),r,Nat.is_ne(v,0n))) : Nat} new))

def mark(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
         +ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},+inside: Less(i,S.rows(xs))) ->
  A.Truth(S.bitmap_groups(P.edited(P.Mark{},xs,i,V.mask(k)),P.edited(P.Mark{},ys,B.high(6n,i),V.mask(i)),0n)):
  exact(xs,ys,i,P.word(P.Mark{},P.cell(xs,i),V.mask(k)),P.Mark{},ok,inside,lit(P.cell(xs,i),k))

def was(+x: Nat,+m: Nat,+z: Bool,ne: {Nat.is_eq(P.word(P.Clear{},x,m),0n) == False{} : Bool},
        old: {Nat.is_eq(x,0n) == z : Bool}) -> {Nat.is_ne(x,0n) == True{} : Bool}:
  match x:
    case 0n: 
      Empty.absurd({False{} == True{} : Bool},%ne : A.Truth(_)
        D.truth(Nat.is_eq(P.word(P.Clear{},0n,m),0n),
          %Equal.sym(Nat,P.word(P.Clear{},0n,m),0n,dark(64n,keep(64n,m))) : {Nat.is_eq(_,0n) == True{} : Bool} {==}))
    case 1n+n: {==}

def clear(+z: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
          +ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},+inside: Less(i,S.rows(xs)),
          +empty: {Nat.is_eq(P.word(P.Clear{},P.cell(xs,i),V.mask(k)),0n) == z : Bool}) ->
  A.Truth(S.bitmap_groups(P.edited(P.Clear{},xs,i,V.mask(k)),
    Bool.pick(List<&2,List<&2,Nat>>,z,P.edited(P.Clear{},ys,B.high(6n,i),V.mask(i)),ys),0n)):
  match z:
    case True{}:
      +v = P.word(P.Clear{},P.cell(xs,i),V.mask(k))
      exact(xs,ys,i,v,P.Clear{},ok,inside,turned(Nat.is_eq(v,0n),True{},empty))
    case False{}:
      +x = P.cell(xs,i)
      +v = P.word(P.Clear{},x,V.mask(k))
      +full : {D.live(xs,i) == True{} : Bool} =
        (%Equal.sym(Bool,Nat.is_lt(i,S.rows(xs)),True{},inside) : {Bool.and(_,Nat.is_ne(x,0n)) == True{} : Bool}
         was(x,V.mask(k),Nat.is_eq(x,0n),empty,{==}))
      %Equal.sym(Bool,S.bitmap_groups(S.replaced(xs,i,0n,v),ys,0n),S.bitmap_groups(xs,ys,0n),
         retained(xs,ys,i,v,inside,0n,Equal.trans(Bool,D.live(xs,i),True{},Nat.is_ne(v,0n),full,
           Equal.sym(Bool,Nat.is_ne(v,0n),True{},turned(Nat.is_eq(v,0n),False{},empty))))) : A.Truth(_)
      D.truth(S.bitmap_groups(xs,ys,0n),ok)

# The premise of the scans survives the update of one live bit.
def bitmap(live: Bool) -> P.Edit:
  match live:
    case True{}: P.Mark{}
    case False{}: P.Clear{}

def summary(live: Bool,+zs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> List<&2,List<&2,Nat>>:
  match live:
    case True{}: P.edited(P.Mark{},ys,P.group(i),V.mask(i))
    case False{}: P.summary(zs,ys,i,P.group(i),V.mask(i))

def small(+xs: List<&2,List<&2,Nat>>,+i: Nat,ok: A.Truth(Bool.not(Z.high(32n,S.rows(xs)))),+inside: Less(i,S.rows(xs))) ->
  Z.Below(i,Z.weight(63n)):
  +n = S.rows(xs)
  N.resize(Nat.add(31n,32n),63n,i,{==},H.widen(31n,32n,i,
    G.grow(i,n,Z.weight(32n),O.below(i,n,D.truth(Nat.is_lt(i,n),inside)),
      A.weaken(n,Z.weight(32n),O.below(n,Z.weight(32n),%Z.within(32n,n) : A.Truth(_) ok)))))

def groups(live: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
           +ok: {S.bitmap_groups(xs,ys,0n) == True{} : Bool},+inside: Less(i,S.rows(xs)),down: {P.group(i) == B.high(6n,i) : Nat}) ->
  A.Truth(S.bitmap_groups(P.edited(bitmap(live),xs,i,V.mask(k)),summary(live,P.edited(bitmap(live),xs,i,V.mask(k)),ys,i),0n)):
  match live:
    case True{}:
      %Equal.sym(Nat,P.group(i),B.high(6n,i),down) :
        A.Truth(S.bitmap_groups(P.edited(P.Mark{},xs,i,V.mask(k)),P.edited(P.Mark{},ys,_,V.mask(i)),0n))
      mark(xs,ys,i,k,ok,inside)
    case False{}:
      +v = P.word(P.Clear{},P.cell(xs,i),V.mask(k))
      +zs = P.edited(P.Clear{},xs,i,V.mask(k))
      %Equal.sym(Nat,P.group(i),B.high(6n,i),down) :
        A.Truth(S.bitmap_groups(zs,P.summary(zs,ys,i,_,V.mask(i)),0n))
      clear(Nat.is_eq(P.cell(zs,i),0n),xs,ys,i,k,ok,inside,
        %C.read(xs,i,0n,v,C.active(Nat.is_lt(i,S.rows(xs)),inside)) : {Nat.is_eq(_,0n) == Nat.is_eq(P.cell(zs,i),0n) : Bool}
        {==})

def rows(+e: P.Edit,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> {S.rows(P.edited(e,xs,i,m)) == S.rows(xs) : Nat}:
  R.length(xs,i,0n,P.word(e,P.cell(xs,i),m))

def chosen(b: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {S.rows(Bool.pick(List<&2,List<&2,Nat>>,b,P.edited(P.Clear{},ys,P.group(i),V.mask(i)),ys)) == S.rows(ys) : Nat}:
  match b:
    case True{}: rows(P.Clear{},ys,P.group(i),V.mask(i))
    case False{}: {==}

def sized(live: Bool,+zs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> {S.rows(summary(live,zs,ys,i)) == S.rows(ys) : Nat}:
  match live:
    case True{}: rows(P.Mark{},ys,P.group(i),V.mask(i))
    case False{}: chosen(Nat.is_eq(P.cell(zs,i),0n),ys,i)

def valid(+live: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+i: Nat,+k: Nat,
          +ok: {S.bitmap_valid(xs,ys,after) == True{} : Bool},+inside: Less(i,S.rows(xs))) ->
  {S.bitmap_valid(P.edited(bitmap(live),xs,i,V.mask(k)),summary(live,P.edited(bitmap(live),xs,i,V.mask(k)),ys,i),after) == True{} : Bool}:
  +zs = P.edited(bitmap(live),xs,i,V.mask(k))
  +ws = summary(live,zs,ys,i)
  +a = Bool.or(S.negative_equal(0n,after),Bool.not(Z.high(63n,1n+after)))
  +b = Bool.not(Z.high(32n,S.rows(xs)))
  +c = Bool.not(Z.high(32n,S.rows(ys)))
  +d = S.bitmap_words(xs)
  +e = S.bitmap_groups(xs,ys,0n)
  +all = Bool.and(a,Bool.and(b,Bool.and(c,Bool.and(d,e))))
  +pb = D.yes(b,D.head(b,Bool.and(c,Bool.and(d,e)),D.tail(a,Bool.and(b,Bool.and(c,Bool.and(d,e))),D.truth(all,ok))))
  +from_c = D.yes(Bool.and(c,Bool.and(d,e)),D.tail(b,Bool.and(c,Bool.and(d,e)),D.tail(a,Bool.and(b,Bool.and(c,Bool.and(d,e))),D.truth(all,ok))))
  +from_d = D.yes(Bool.and(d,e),D.tail(c,Bool.and(d,e),D.truth(Bool.and(c,Bool.and(d,e)),from_c)))
  D.yes(S.bitmap_valid(zs,ws,after),
    (%Equal.sym(Nat,S.rows(zs),S.rows(xs),rows(bitmap(live),xs,i,V.mask(k))) :
       A.Truth(Bool.and(a,Bool.and(Bool.not(Z.high(32n,_)),Bool.and(Bool.not(Z.high(32n,S.rows(ws))),Bool.and(S.bitmap_words(zs),S.bitmap_groups(zs,ws,0n))))))
     %Equal.sym(Nat,S.rows(ws),S.rows(ys),sized(live,zs,ys,i)) :
       A.Truth(Bool.and(a,Bool.and(b,Bool.and(Bool.not(Z.high(32n,_)),Bool.and(S.bitmap_words(zs),S.bitmap_groups(zs,ws,0n))))))
     along(a,Bool.and(b,Bool.and(c,Bool.and(S.bitmap_words(zs),S.bitmap_groups(zs,ws,0n)))),
       D.head(a,Bool.and(b,Bool.and(c,Bool.and(d,e))),D.truth(all,ok)),
       along(b,Bool.and(c,Bool.and(S.bitmap_words(zs),S.bitmap_groups(zs,ws,0n))),D.truth(b,pb),
         along(c,Bool.and(S.bitmap_words(zs),S.bitmap_groups(zs,ws,0n)),D.head(c,Bool.and(d,e),D.truth(Bool.and(c,Bool.and(d,e)),from_c)),
           along(S.bitmap_words(zs),S.bitmap_groups(zs,ws,0n),
             words(xs,i,P.word(bitmap(live),P.cell(xs,i),V.mask(k)),D.yes(d,D.head(d,e,D.truth(Bool.and(d,e),from_d))),in_word(bitmap(live),P.cell(xs,i),k)),
             groups(live,xs,ys,i,k,D.yes(e,D.tail(d,e,D.truth(Bool.and(d,e),from_d))),inside,
               N.down(i,small(xs,i,D.truth(b,pb),inside)))))))))

# The check that the scans make on the two tables of a final record.
def scanned(+r: S.Value,+after: Nat) -> S.Value:
  S.bitmap(S.member(r,0n),S.member(r,1n),S.word(after))

# Every outcome of the call satisfies the premise of the three scans.
def outcome(+go: Bool,+live: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+after: Nat,+i: Nat,+k: Nat,
            +new: S.Atom,+old: S.Atom,+ok: {S.bitmap_valid(xs,ys,after) == True{} : Bool},+inside: Less(i,S.rows(xs))) ->
  {scanned(S.Good{Bool.pick(S.Atom,go,V.after(live,xs,ys,i,P.group(i),V.mask(k),V.mask(i),new),P.owner(xs,ys,old))},after) == S.bit(True{}) : S.Value}:
  match go live:
    case False{} +live:
      %Equal.sym(Bool,S.bitmap_valid(xs,ys,after),True{},ok) : {S.bit(_) == S.bit(True{}) : S.Value}
      {==}
    case True{} True{}:
      %Equal.sym(Bool,S.bitmap_valid(P.edited(P.Mark{},xs,i,V.mask(k)),P.edited(P.Mark{},ys,P.group(i),V.mask(i)),after),True{},
         valid(True{},xs,ys,after,i,k,ok,inside)) : {S.bit(_) == S.bit(True{}) : S.Value}
      {==}
    case True{} False{}:
      +zs = P.edited(P.Clear{},xs,i,V.mask(k))
      %Equal.sym(Bool,S.bitmap_valid(zs,P.summary(zs,ys,i,P.group(i),V.mask(i)),after),True{},
         valid(False{},xs,ys,after,i,k,ok,inside)) : {S.bit(_) == S.bit(True{}) : S.Value}
      {==}

# A stale summary fails the check in both directions. One word gains its
# first bit, or loses its last one, and the summary keeps its old value.
def missed() -> {scanned(S.Good{P.owner(P.edited(P.Mark{},[[0n],[0n]],1n,V.mask(3n)),[[0n]],S.EmptyRecord{})},0n) == S.bit(False{}) : S.Value}:
  {==}

def leftover() -> {scanned(S.Good{P.owner(P.edited(P.Clear{},[[0n],[8n]],1n,V.mask(3n)),[[2n]],S.EmptyRecord{})},0n) == S.bit(False{}) : S.Value}:
  {==}

# The same updates with the summary written pass it.
def restored() -> {scanned(S.Good{P.owner(P.edited(P.Clear{},[[0n],[8n]],1n,V.mask(3n)),P.edited(P.Clear{},[[2n]],0n,V.mask(1n)),S.EmptyRecord{})},0n) == S.bit(True{}) : S.Value}:
  {==}
