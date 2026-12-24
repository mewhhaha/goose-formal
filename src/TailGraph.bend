import Base
import ./ImageGraph.bend as I
import ./ImageTypeRule.bend as X
import ./RegionGraph.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U
import ./StageRule.bend as T
import ./StorageGraph.bend as H
import ./StorageRule.bend as F
import ./TailRule.bend as R

def tails() -> S.Tails:
  S.TailColumns{16n,3n,4n}

def valid(n: Nat,xs: R.Rows(),ys: R.Rows(),i: Nat) -> Bool:
  S.tail(n,A.shape(),H.arrays(),13n,4n,0n,G.memo(),tails(),xs,ys,S.word(i))

def allowed(+xs: R.Rows(),+ys: R.Rows(),i: Nat) -> Bool:
  valid(1n+S.rows(ys),xs,ys,i)

def Safe(n: Nat,xs: R.Rows(),ys: R.Rows(),i: Nat) -> Data:
  {valid(n,xs,ys,i) == True{} : Bool}

# The width of a prefix field fits without help from the cache.
def width(+xs: R.Rows(),+ys: R.Rows(),+i: Nat) -> Bool:
  +s = F.plan(xs,ys)
  Bool.and(G.valid(s,1n,xs,ys,D.At{i}),Bool.not(Z.high(31n,G.weight(s,1n,xs,ys,D.At{i}))))

def item(+xs: R.Rows(),+ys: R.Rows(),+i: Nat) -> Bool:
  Bool.and(H.allowed(xs,ys,i),width(xs,ys,i))

def fields(n: Nat,+stop: Nat,+xs: R.Rows(),+ys: R.Rows(),+j: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+n:
      +row = S.row_at(xs,j)
      Bool.pick(Bool,Bool.and(D.nonnegative(j),Nat.is_ne(j,stop)),
        Bool.and(Nat.is_lt(j,S.rows(xs)),
          Bool.and(Bool.pick(Bool,D.active(row),item(xs,ys,D.wide(row,10n)),True{}),
            fields(n,stop,xs,ys,D.wide(row,6n)))),True{})

# What the query for an image that refers to itself needs of its element.
def image(+xs: R.Rows(),+ys: R.Rows(),+i: Nat) -> Bool:
  +row = S.row_at(ys,i)
  +decl = S.cell(row,3n)
  Bool.or(X.outside(i,ys),Bool.and(A.allowed(xs,ys,i),Bool.or(Nat.is_ne(S.cell(row,0n),8n),
    Bool.and(Bool.and(D.nonnegative(decl),Nat.is_lt(decl,S.rows(xs))),I.allowed(xs,ys,i)))))

def array(+xs: R.Rows(),+ys: R.Rows(),+k: Nat) -> Bool:
  +row = S.row_at(ys,k)
  +e = S.cell(row,1n)
  Bool.pick(Bool,T.growing(row),
    Bool.and(Bool.or(Nat.is_ne(S.cell(row,9n),3n),image(xs,ys,e)),H.allowed(xs,ys,e)),True{})

def inside(+ys: R.Rows(),+k: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(k,0n)),Nat.is_lt(k,S.rows(ys)))

def record(+xs: R.Rows(),+ys: R.Rows(),+i: Nat,+decl: Nat,+stop: Nat,rest: @+k: Nat -> Bool) -> Bool:
  +k = D.wide(S.row_at(xs,stop),10n)
  Bool.and(Bool.and(Nat.is_lt(stop,S.rows(xs)),inside(ys,k)),
    Bool.and(Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i)),
      Bool.and(fields(1n+S.rows(xs),stop,xs,ys,D.wide(S.row_at(xs,decl),4n)),
        Bool.and(Bool.or(Cmp.is_lt(Z.compare(k,0n)),array(xs,ys,k)),rest(k)))))

def named(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(S.cell(row,3n)))

def level(+xs: R.Rows(),+ys: R.Rows(),+i: Nat,rest: @+k: Nat -> Bool) -> Bool:
  +row = S.row_at(ys,i)
  +decl = S.cell(row,3n)
  +stop = S.cell(row,16n)
  Bool.or(X.outside(i,ys),Bool.and(K.small(i),Bool.pick(Bool,named(row),
    Bool.and(Nat.is_lt(decl,S.rows(xs)),Bool.pick(Bool,D.nonnegative(stop),
      record(xs,ys,i,decl,stop,rest),True{})),True{})))

# The trusted condition is stated for any column layout. For the layout of
# the compiler tables it is the same test as the one above.
def prefix(+n: Nat,+stop: Nat,+xs: R.Rows(),+ys: R.Rows(),+j: Nat) ->
  {S.tail_prefix(n,A.shape(),H.arrays(),13n,4n,0n,G.memo(),stop,xs,ys,S.word(j)) == fields(n,stop,xs,ys,j) : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +row = S.row_at(xs,j)
      +next = D.wide(row,6n)
      %prefix(m,stop,xs,ys,next) :
        {S.tail_prefix(1n+m,A.shape(),H.arrays(),13n,4n,0n,G.memo(),stop,xs,ys,S.word(j)) ==
         Bool.pick(Bool,Bool.and(D.nonnegative(j),Nat.is_ne(j,stop)),Bool.and(Nat.is_lt(j,S.rows(xs)),
           Bool.and(Bool.pick(Bool,D.active(row),item(xs,ys,D.wide(row,10n)),True{}),_)),True{}) : Bool}
      {==}

def unfold(+n: Nat,+xs: R.Rows(),+ys: R.Rows(),+i: Nat) ->
  {valid(1n+n,xs,ys,i) == level(xs,ys,i,+k => valid(n,xs,ys,k)) : Bool}:
  +row = S.row_at(ys,i)
  +stop = S.cell(row,16n)
  %prefix(1n+S.rows(xs),stop,xs,ys,D.wide(S.row_at(xs,S.cell(row,3n)),4n)) :
    {valid(1n+n,xs,ys,i) == Bool.or(X.outside(i,ys),Bool.and(K.small(i),Bool.pick(Bool,named(row),
      Bool.and(Nat.is_lt(S.cell(row,3n),S.rows(xs)),Bool.pick(Bool,D.nonnegative(stop),
        (+k = D.wide(S.row_at(xs,stop),10n)
        Bool.and(Bool.and(Nat.is_lt(stop,S.rows(xs)),inside(ys,k)),
          Bool.and(Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i)),Bool.and(_,
            Bool.and(Bool.or(Cmp.is_lt(Z.compare(k,0n)),array(xs,ys,k)),valid(n,xs,ys,k)))))),True{})),True{}))) : Bool}
  {==}
