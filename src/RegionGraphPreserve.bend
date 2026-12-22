import Base
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./RegionRows.bend as M
import ./ImageGraph.bend as H
import ./ImagePreserve.bend as P
import ./ImageTypeRule.bend as X
import ./RegionGraph.bend as G
import ./RegionGraphFrame.bend as T
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeGraph.bend as A
import ./SizeClass.bend as D
import ./SizeFrame.bend as F

# The same graph projection applies to the complete certified history
# and to individual calls under either arithmetic policy.
type Change is Data:
  Logged{log: T.Trace}
  Width{s: S.Schedule,p: S.Policy,i: Nat,w: Nat}
  Image{p: S.Policy,i: Nat}

def Done(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,op: Change) -> Data:
  match op:
    case Logged{log}: T.Done(xs,ys,zs,log)
    case Width{s,p,i,w}: {R.run(s,p,1n,xs,ys,D.At{i},0n) == C.Width{w,zs} : C.Reply}
    case Image{p,i}: {X.run(p,xs,ys,i) == X.Flagged{False{},zs} : X.Reply}

def Safe(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,op: Change) -> Data:
  match op:
    case Logged{log}: T.Safe(xs,ys,log)
    case _: Unit

def read(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         +op: Change,+q: F.Probe,done: Done(xs,ys,zs,op),ok: Safe(xs,ys,op),stable: {E.stable(q) == True{} : Bool}) ->
  {F.read(q,zs) == F.read(q,ys) : Nat}:
  match op:
    case Logged{log}: T.read(xs,ys,zs,log,q,done,ok,stable)
    case Width{s,p,i,w}:
      %done : M.Held(q,F.read(q,ys),_)
      M.frame(s,q,p,1n,xs,ys,D.At{i},0n,stable)
    case Image{p,i}:
      %done : M.ImageHeld(q,F.read(q,ys),_)
      M.image(q,p,xs,ys,i,E.first(F.stable(q),E.unaltered(q),stable))

# Follow SizeGraph.preserve and ImagePreserve.preserve over an entire
# width history. Each test depends only on columns outside all three
# memo cells. The field links in xs are immutable.
def head(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,
         +done: Done(xs,ys,zs,log),
         +ok: Safe(xs,ys,log)) ->
  {S.layout_head(A.shape(),xs,S.row_at(zs,i)) == S.layout_head(A.shape(),xs,S.row_at(ys,i)) : S.Value}:
  +row = S.row_at(zs,i)
  +d = S.cell(row,3n)
  +r = S.layout_head(A.shape(),xs,S.row_at(ys,i))
  %Equal.sym(Nat,S.cell(row,0n),S.cell(S.row_at(ys,i),0n),read(xs,ys,zs,log,F.Cell{i,0n},done,ok,{==})) :
    {S.field_head(xs,_,8n,9n,d,4n) == r : S.Value}
  %Equal.sym(Nat,d,S.cell(S.row_at(ys,i),3n),read(xs,ys,zs,log,F.Cell{i,3n},done,ok,{==})) :
    {S.field_head(xs,S.cell(S.row_at(ys,i),0n),8n,9n,_,4n) == r : S.Value}
  {==}

def layout(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+log: Change,+at: D.Cursor,
           +done: Done(xs,ys,zs,log),
           +ok: Safe(xs,ys,log)) ->
  {A.valid(s,xs,zs,at) == A.valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{+fields} D.At{+i}:
      +first = S.layout_head(A.shape(),xs,S.row_at(ys,i))
      +later = S.layout_head(A.shape(),xs,S.row_at(zs,i))
      +valid_head = S.layout(fields,A.shape(),xs,ys,first)
      +target = S.layout_key(i,S.rows(ys),valid_head)
      %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(xs,ys,zs,log,F.Count{},done,ok,{==})) :
        {S.layout_key(i,_,S.layout(fields,A.shape(),xs,zs,later)) == target : Bool}
      %Equal.sym(S.Value,later,first,head(xs,ys,zs,log,i,done,ok)) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,zs,_)) == target : Bool}
      +j = A.start(xs,S.row_at(ys,i))
      %Equal.sym(S.Value,first,D.index(j),A.index(xs,S.row_at(ys,i))) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,zs,_)) ==
         S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,ys,_)) : Bool}
      %layout(fields,xs,ys,zs,log,j,done,ok) :
        {S.layout_key(i,S.rows(ys),A.valid(fields,xs,zs,j)) == S.layout_key(i,S.rows(ys),_) : Bool}
      {==}
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +key = S.word(D.wide(row,10n))
      +j = S.word(D.wide(row,6n))
      +left = S.layout(sub,A.shape(),xs,zs,key)
      +right = S.layout(rest,A.shape(),xs,zs,j)
      %layout(sub,xs,ys,zs,log,D.At{D.wide(row,10n)},done,ok) :
        {A.link(xs,i,left,right) == A.link(xs,i,_,S.layout(rest,A.shape(),xs,ys,j)) : Bool}
      %layout(rest,xs,ys,zs,log,D.At{D.wide(row,6n)},done,ok) :
        {A.link(xs,i,left,right) == A.link(xs,i,left,_) : Bool}
      {==}
    case S.Query{_} D.Outside{}: {==}
    case S.Query{_} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def sized(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,
          +done: Done(xs,ys,zs,log),
          +ok: Safe(xs,ys,log)) ->
  {A.allowed(xs,zs,i) == A.allowed(xs,ys,i) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(xs,ys,zs,log,F.Count{},done,ok,{==})) :
    {A.valid(S.schedule(1n+_,1n+S.rows(xs)),xs,zs,D.At{i}) == A.allowed(xs,ys,i) : Bool}
  layout(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,zs,log,D.At{i},done,ok)

def held(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,+child: Bool,+fields: Bool,
         +done: Done(xs,ys,zs,log),
         +ok: Safe(xs,ys,log)) ->
  {P.row(i,S.rows(zs),S.cell(S.row_at(zs,i),0n),S.cell(S.row_at(zs,i),9n),S.cell(S.row_at(zs,i),2n),child,fields) ==
   P.row(i,S.rows(ys),S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n),child,fields) : Bool}:
  +a = S.row_at(zs,i)
  +b = S.row_at(ys,i)
  +t = P.row(i,S.rows(zs),S.cell(a,0n),S.cell(a,9n),S.cell(a,2n),child,fields)
  %read(xs,ys,zs,log,F.Count{},done,ok,{==}) :
    {t == P.row(i,_,S.cell(b,0n),S.cell(b,9n),S.cell(b,2n),child,fields) : Bool}
  %read(xs,ys,zs,log,F.Cell{i,0n},done,ok,{==}) :
    {t == P.row(i,S.rows(zs),_,S.cell(b,9n),S.cell(b,2n),child,fields) : Bool}
  %read(xs,ys,zs,log,F.Cell{i,9n},done,ok,{==}) :
    {t == P.row(i,S.rows(zs),S.cell(a,0n),_,S.cell(b,2n),child,fields) : Bool}
  %read(xs,ys,zs,log,F.Cell{i,2n},done,ok,{==}) :
    {t == P.row(i,S.rows(zs),S.cell(a,0n),S.cell(a,9n),_,child,fields) : Bool}
  {==}

def image(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: Change,+at: D.Cursor,
          +done: Done(xs,ys,zs,log),
          +ok: Safe(xs,ys,log)) ->
  {H.valid(s,xs,zs,at) == H.valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{S.Visit{+sub,+fields}} D.At{+i}:
      +a = S.row_at(zs,i)
      +b = S.row_at(ys,i)
      +j = A.start(xs,b)
      +k : D.Cursor = D.At{S.cell(b,1n)}
      +first = S.layout_head(A.shape(),xs,b)
      +later = S.layout_head(A.shape(),xs,a)
      +children = S.image(fields,H.shape(),H.arrays(),xs,zs,later)
      +target = P.choose(ys,i,H.valid(sub,xs,ys,k),S.image(fields,H.shape(),H.arrays(),xs,ys,first))
      %Equal.sym(Nat,S.cell(a,1n),S.cell(b,1n),read(xs,ys,zs,log,F.Cell{i,1n},done,ok,{==})) :
        {P.choose(zs,i,H.valid(sub,xs,zs,D.At{_}),children) == target : Bool}
      %Equal.sym(S.Value,later,first,head(xs,ys,zs,log,i,done,ok)) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),S.image(fields,H.shape(),H.arrays(),xs,zs,_)) == target : Bool}
      %Equal.sym(S.Value,first,D.index(j),A.index(xs,b)) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),S.image(fields,H.shape(),H.arrays(),xs,zs,_)) ==
         P.choose(ys,i,H.valid(sub,xs,ys,k),S.image(fields,H.shape(),H.arrays(),xs,ys,_)) : Bool}
      %image(sub,xs,ys,zs,log,k,done,ok) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j)) == P.choose(ys,i,_,H.valid(fields,xs,ys,j)) : Bool}
      %image(fields,xs,ys,zs,log,j,done,ok) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j)) == P.choose(ys,i,H.valid(sub,xs,zs,k),_) : Bool}
      held(xs,ys,zs,log,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j),done,ok)
    case S.Query{S.Query{_}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +key = S.word(D.wide(row,10n))
      +j = S.word(D.wide(row,6n))
      +left = S.image(sub,H.shape(),H.arrays(),xs,zs,key)
      +right = S.image(rest,H.shape(),H.arrays(),xs,zs,j)
      %image(sub,xs,ys,zs,log,D.At{D.wide(row,10n)},done,ok) :
        {A.link(xs,i,left,right) == A.link(xs,i,_,S.image(rest,H.shape(),H.arrays(),xs,ys,j)) : Bool}
      %image(rest,xs,ys,zs,log,D.At{D.wide(row,6n)},done,ok) :
        {A.link(xs,i,left,right) == A.link(xs,i,left,_) : Bool}
      {==}
    case S.Query{S.Visit{_,_}} D.Outside{}: {==}
    case S.Query{S.Visit{_,_}} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def imaged(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,
           +done: Done(xs,ys,zs,log),
           +ok: Safe(xs,ys,log)) ->
  {H.allowed(xs,zs,i) == H.allowed(xs,ys,i) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(xs,ys,zs,log,F.Count{},done,ok,{==})) :
    {H.valid(S.schedule(1n+_,1n+(1n+S.rows(xs))),xs,zs,D.At{i}) == H.allowed(xs,ys,i) : Bool}
  image(S.schedule(1n+S.rows(ys),1n+(1n+S.rows(xs))),xs,ys,zs,log,D.At{i},done,ok)

def check(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,
          +done: Done(xs,ys,zs,log),
          +ok: Safe(xs,ys,log)) ->
  {G.call(xs,zs,i) == G.call(xs,ys,i) : Bool}:
  %sized(xs,ys,zs,log,i,done,ok) :
    {G.call(xs,zs,i) == Bool.and(_,H.allowed(xs,ys,i)) : Bool}
  %imaged(xs,ys,zs,log,i,done,ok) :
    {G.call(xs,zs,i) == Bool.and(A.allowed(xs,zs,i),_) : Bool}
  {==}

def outer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,
          +done: Done(xs,ys,zs,log),
          +ok: Safe(xs,ys,log)) ->
  {X.outside(i,zs) == X.outside(i,ys) : Bool}:
  %read(xs,ys,zs,log,F.Count{},done,ok,{==}) :
    {X.outside(i,zs) == Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))) : Bool}
  {==}

def direction(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,
              +done: Done(xs,ys,zs,log),
              +ok: Safe(xs,ys,log)) ->
  {G.kind(S.row_at(zs,i)) == G.kind(S.row_at(ys,i)) : Nat}:
  %read(xs,ys,zs,log,F.Cell{i,0n},done,ok,{==}) :
    {G.kind(S.row_at(zs,i)) == R.mode(_) : Nat}
  {==}

def origin(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+log: Change,+i: Nat,
           +done: Done(xs,ys,zs,log),
           +ok: Safe(xs,ys,log)) ->
  {R.first(xs,S.row_at(zs,i)) == R.first(xs,S.row_at(ys,i)) : D.Cursor}:
  +row = S.row_at(ys,i)
  +start = R.first(xs,S.row_at(zs,i))
  +k = S.cell(S.row_at(zs,i),0n)
  %read(xs,ys,zs,log,F.Cell{i,0n},done,ok,{==}) :
    {start == Bool.pick(D.Cursor,Nat.is_eq(_,13n),D.At{S.cell(row,4n)},D.first(xs,_,S.cell(row,3n))) : D.Cursor}
  %read(xs,ys,zs,log,F.Cell{i,3n},done,ok,{==}) :
    {start == Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},D.first(xs,k,_)) : D.Cursor}
  %read(xs,ys,zs,log,F.Cell{i,4n},done,ok,{==}) :
    {start == Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{_},A.start(xs,S.row_at(zs,i))) : D.Cursor}
  {==}

def call(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
         +done: T.Done(xs,ys,zs,log),
         +ok: T.Safe(xs,ys,log)) ->
  {G.call(xs,zs,i) == G.call(xs,ys,i) : Bool}:
  check(xs,ys,zs,Logged{log},i,done,ok)

def kind(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
         +done: T.Done(xs,ys,zs,log),
         +ok: T.Safe(xs,ys,log)) ->
  {G.kind(S.row_at(zs,i)) == G.kind(S.row_at(ys,i)) : Nat}:
  direction(xs,ys,zs,Logged{log},i,done,ok)

def outside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
            +done: T.Done(xs,ys,zs,log),
            +ok: T.Safe(xs,ys,log)) ->
  {X.outside(i,zs) == X.outside(i,ys) : Bool}:
  outer(xs,ys,zs,Logged{log},i,done,ok)

def first(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),
          +ok: T.Safe(xs,ys,log)) ->
  {R.first(xs,S.row_at(zs,i)) == R.first(xs,S.row_at(ys,i)) : D.Cursor}:
  origin(xs,ys,zs,Logged{log},i,done,ok)
