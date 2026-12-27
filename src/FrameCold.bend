import Base
import ./FrameCache.bend as F
import ./FrameProbe.bend as P
import ./MemoRows.bend as M
import ./RegionCacheFrame.bend as K
import ./RegionGraphFrame.bend as T
import ./Semantics.bend as S
import ./SizeFrame.bend as H
import ./SizeTotal.bend as V
import ./TailRule.bend as U

# The pinned Type has 24 ordinary fields followed by the four C memo
# fields. A short logical row reads as zero past its end. Copy every
# ordinary field and omit all four memo fields, in every row.
def columns(n: Nat,+i: Nat,+k: Nat,+ys: U.Rows()) -> List<&2,Nat>:
  match n:
    case 0n: []
    case 1n+m: S.cell(S.row_at(ys,i),k) <> columns(m,i,1n+k,ys)

def copy(n: Nat,+i: Nat,+ys: U.Rows()) -> U.Rows():
  match n:
    case 0n: []
    case 1n+m: columns(24n,i,0n,ys) <> copy(m,1n+i,ys)

def table(+ys: U.Rows()) -> U.Rows():
  copy(S.rows(ys),0n,ys)

def size(n: Nat,+i: Nat,+ys: U.Rows()) -> {S.rows(copy(n,i,ys)) == n : Nat}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      %size(m,1n+i,ys) : {1n+S.rows(copy(m,1n+i,ys)) == 1n+_ : Nat}
      {==}

def omitted(n: Nat,+i: Nat,+k: Nat,+ys: U.Rows(),+more: Nat) ->
  {S.cell(columns(n,i,k,ys),Nat.add(n,more)) == 0n : Nat}:
  match n:
    case 0n: {==}
    case 1n+m: omitted(m,i,1n+k,ys,more)

def clear(n: Nat,+i: Nat,+ys: U.Rows(),j: Nat,+more: Nat) ->
  {S.cell(S.row_at(copy(n,i,ys),j),Nat.add(24n,more)) == 0n : Nat}:
  match n j:
    case 0n _: {==}
    case 1n+_ 0n: omitted(24n,i,0n,ys,more)
    case 1n+m 1n+l: clear(m,1n+i,ys,l,more)

def blank(+ys: U.Rows(),+i: Nat) -> {M.bits(table(ys),i) == 0n : Nat}:
  clear(S.rows(ys),0n,ys,i,1n)

# The history covers every nested image, tail, width and frame query.
# Even writes to shared descendants leave all ordinary fields intact.
def Preserved(+ys: U.Rows(),+zs: U.Rows()) -> Type:
  @+q:H.Probe -> @stable: {K.stable(q) == True{} : Bool} -> {H.read(q,zs) == H.read(q,ys) : Nat}

def unchanged(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,
              +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log)) -> Preserved(ys,zs):
  +q => stable => T.read(xs,ys,zs,log,q,done,safe,stable)

def ordinary(n: Nat,+i: Nat,+k: Nat) -> Bool:
  match n:
    case 0n: True{}
    case 1n+m: Bool.and(K.stable(H.Cell{i,k}),ordinary(m,i,1n+k))

# The projection is invariant under a complete admissible history
# and also under writing one frame into an existing cache.
type Change is Data:
  Run{xs: U.Rows(),log: T.Trace}
  Put{i: Nat,w: Nat}

def Done(ys: U.Rows(),zs: U.Rows(),p: Change) -> Data:
  match p:
    case Run{xs,log}: T.Done(xs,ys,zs,log)
    case Put{i,w}: {F.changed(ys,i,w) == zs : U.Rows()}

def Safe(ys: U.Rows(),p: Change) -> Data:
  match p:
    case Run{xs,log}: T.Safe(xs,ys,log)
    case Put{_,_}: {True{} == True{} : Bool}

def kept(+ys: U.Rows(),+zs: U.Rows(),+p: Change,+q: H.Probe,done: Done(ys,zs,p),safe: Safe(ys,p),
         stable: {K.stable(q) == True{} : Bool}) -> {H.read(q,zs) == H.read(q,ys) : Nat}:
  match p:
    case Run{xs,log}: T.read(xs,ys,zs,log,q,done,safe,stable)
    case Put{+i,+w}:
      %done : {H.read(q,_) == H.read(q,ys) : Nat}
      P.framed(q,ys,i,w,T.calm_frame(q,stable))

def same_cells(n: Nat,+i: Nat,+k: Nat,+ys: U.Rows(),+zs: U.Rows(),
               +p: Change,+done: Done(ys,zs,p),+safe: Safe(ys,p),
               +ok: {ordinary(n,i,k) == True{} : Bool}) ->
  {columns(n,i,k,zs) == columns(n,i,k,ys) : List<&2,Nat>}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +q : H.Probe = H.Cell{i,k}
      +rest = ordinary(m,i,1n+k)
      %kept(ys,zs,p,q,done,safe,V.left(K.stable(q),rest,ok)) :
        {columns(1n+m,i,k,zs) == _ <> columns(m,i,1n+k,ys) : List<&2,Nat>}
      %same_cells(m,i,1n+k,ys,zs,p,done,safe,V.right(K.stable(q),rest,ok)) :
        {columns(1n+m,i,k,zs) == H.read(q,zs) <> _ : List<&2,Nat>}
      {==}

def same_rows(n: Nat,+i: Nat,+ys: U.Rows(),+zs: U.Rows(),
              +p: Change,+done: Done(ys,zs,p),+safe: Safe(ys,p)) ->
  {copy(n,i,zs) == copy(n,i,ys) : U.Rows()}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      %same_cells(24n,i,0n,ys,zs,p,done,safe,{==}) :
        {copy(1n+m,i,zs) == _ <> copy(m,1n+i,ys) : U.Rows()}
      %same_rows(m,1n+i,ys,zs,p,done,safe) :
        {copy(1n+m,i,zs) == columns(24n,i,0n,zs) <> _ : U.Rows()}
      {==}

def project(+ys: U.Rows(),+zs: U.Rows(),+p: Change,+done: Done(ys,zs,p),+safe: Safe(ys,p)) ->
  {table(zs) == table(ys) : U.Rows()}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),kept(ys,zs,p,H.Count{},done,safe,{==})) :
    {copy(_,0n,zs) == table(ys) : U.Rows()}
  same_rows(S.rows(ys),0n,ys,zs,p,done,safe)

def same(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),
         +log: T.Trace,done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log)) ->
  {table(zs) == table(ys) : U.Rows()}:
  project(ys,zs,Run{xs,log},done,safe)

def put(+ys: U.Rows(),+i: Nat,+w: Nat) -> {table(F.changed(ys,i,w)) == table(ys) : U.Rows()}:
  project(ys,F.changed(ys,i,w),Put{i,w},{==},{==})

# Rebuilding the table after an admitted query is a genuine cold start.
# A second clearing cannot change the normalized rows.
def shifted(n: Nat,+i: Nat,+row: List<&2,Nat>,+ys: U.Rows()) ->
  {copy(n,1n+i,row <> ys) == copy(n,i,ys) : U.Rows()}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      %shifted(m,1n+i,row,ys) :
        {copy(1n+m,1n+i,row <> ys) == columns(24n,i,0n,ys) <> _ : U.Rows()}
      {==}

def twice(n: Nat,+i: Nat,+ys: U.Rows()) ->
  {copy(n,0n,copy(n,i,ys)) == copy(n,i,ys) : U.Rows()}:
  match n:
    case 0n: {==}
    case 1n+ +m:
      +row = columns(24n,i,0n,ys)
      +rest = copy(m,1n+i,ys)
      %Equal.sym(U.Rows(),copy(m,1n,row <> rest),copy(m,0n,rest),shifted(m,0n,row,rest)) :
        {row <> _ == row <> rest : U.Rows()}
      %twice(m,1n+i,ys) : {row <> copy(m,0n,rest) == row <> _ : U.Rows()}
      {==}

def idempotent(+ys: U.Rows()) -> {table(table(ys)) == table(ys) : U.Rows()}:
  %Equal.sym(Nat,S.rows(table(ys)),S.rows(ys),size(S.rows(ys),0n,ys)) :
    {copy(_,0n,table(ys)) == table(ys) : U.Rows()}
  twice(S.rows(ys),0n,ys)
