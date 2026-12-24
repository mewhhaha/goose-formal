import Base
import ./CloneDepth.bend as L
import ./CloneGraph.bend as G
import ./CloneRule.bend as R
import ./CloneStable.bend as C
import ./ImageGraph.bend as H
import ./ImagePreserve.bend as P
import ./ImageTypeRule.bend as X
import ./PrefixStable.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as A

# The graph may be reused after either the preliminary image call or a
# recursive clone call. Their policies and schedules need not coincide.
# A step of a frame prefix query keeps the size and image graphs too.
type Change is Data:
  Image{p: S.Policy,i: Nat}
  Run{s: S.Schedule,p: S.Policy,m: Nat,at: D.Cursor,d: Nat}
  Prefix{op: E.Change}

def reply(op: Change,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> X.Reply:
  match op:
    case Image{p,i}: X.run(p,xs,ys,i)
    case Run{s,p,m,at,d}: R.run(s,p,m,xs,ys,at,d)
    case Prefix{op}: E.reply(op,xs,ys)

def Done(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,zs: List<&2,List<&2,Nat>>,op: Change,b: Bool) -> Data:
  {reply(op,xs,ys) == X.Flagged{b,zs} : X.Reply}

def read(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
         +op: Change,+q: F.Probe,+flag: Bool,same: Done(xs,ys,zs,op,flag),safe: {F.stable(q) == True{} : Bool}) ->
  {F.read(q,zs) == F.read(q,ys) : Nat}:
  match op:
    case Image{p,i}: C.image(p,xs,ys,i,zs,flag,same,q,safe)
    case Run{s,p,m,at,d}: C.stable(s,p,m,xs,ys,at,d,zs,flag,same,q,safe)
    case Prefix{op}: E.read(op,xs,ys,zs,flag,q,same,safe)

# As in SizeGraph.preserve and ImagePreserve.preserve, each test depends
# only on columns outside the memo cells. Links in xs are immutable.
def head(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+op: Change,+i: Nat,
         +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {S.layout_head(A.shape(),xs,S.row_at(zs,i)) == S.layout_head(A.shape(),xs,S.row_at(ys,i)) : S.Value}:
  +row = S.row_at(zs,i)
  +d = S.cell(row,3n)
  +r = S.layout_head(A.shape(),xs,S.row_at(ys,i))
  %Equal.sym(Nat,S.cell(row,0n),S.cell(S.row_at(ys,i),0n),read(xs,ys,zs,op,F.Cell{i,0n},flag,same,{==})) :
    {S.field_head(xs,_,8n,9n,d,4n) == r : S.Value}
  %Equal.sym(Nat,d,S.cell(S.row_at(ys,i),3n),read(xs,ys,zs,op,F.Cell{i,3n},flag,same,{==})) :
    {S.field_head(xs,S.cell(S.row_at(ys,i),0n),8n,9n,_,4n) == r : S.Value}
  {==}

def layout(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+op: Change,+at: D.Cursor,
           +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {A.valid(s,xs,zs,at) == A.valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{+fields} D.At{+i}:
      +first = S.layout_head(A.shape(),xs,S.row_at(ys,i))
      +later = S.layout_head(A.shape(),xs,S.row_at(zs,i))
      +valid_head = S.layout(fields,A.shape(),xs,ys,first)
      +target = S.layout_key(i,S.rows(ys),valid_head)
      %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(xs,ys,zs,op,F.Count{},flag,same,{==})) :
        {S.layout_key(i,_,S.layout(fields,A.shape(),xs,zs,later)) == target : Bool}
      %Equal.sym(S.Value,later,first,head(xs,ys,zs,op,i,flag,same)) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,zs,_)) == target : Bool}
      +j = A.start(xs,S.row_at(ys,i))
      %Equal.sym(S.Value,first,D.index(j),A.index(xs,S.row_at(ys,i))) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,zs,_)) ==
         S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,ys,_)) : Bool}
      %layout(fields,xs,ys,zs,op,j,flag,same) :
        {S.layout_key(i,S.rows(ys),A.valid(fields,xs,zs,j)) == S.layout_key(i,S.rows(ys),_) : Bool}
      {==}
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +key = S.word(D.wide(row,10n))
      +j = S.word(D.wide(row,6n))
      +left = S.layout(sub,A.shape(),xs,zs,key)
      +right = S.layout(rest,A.shape(),xs,zs,j)
      %layout(sub,xs,ys,zs,op,D.At{D.wide(row,10n)},flag,same) :
        {A.link(xs,i,left,right) == A.link(xs,i,_,S.layout(rest,A.shape(),xs,ys,j)) : Bool}
      %layout(rest,xs,ys,zs,op,D.At{D.wide(row,6n)},flag,same) :
        {A.link(xs,i,left,right) == A.link(xs,i,left,_) : Bool}
      {==}
    case S.Query{_} D.Outside{}: {==}
    case S.Query{_} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def sized(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+op: Change,+i: Nat,
          +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {A.allowed(xs,zs,i) == A.allowed(xs,ys,i) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(xs,ys,zs,op,F.Count{},flag,same,{==})) :
    {A.valid(S.schedule(1n+_,1n+S.rows(xs)),xs,zs,D.At{i}) == A.allowed(xs,ys,i) : Bool}
  layout(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,zs,op,D.At{i},flag,same)

def held(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+op: Change,+i: Nat,+child: Bool,+fields: Bool,
         +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {P.row(i,S.rows(zs),S.cell(S.row_at(zs,i),0n),S.cell(S.row_at(zs,i),9n),S.cell(S.row_at(zs,i),2n),child,fields) ==
   P.row(i,S.rows(ys),S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n),child,fields) : Bool}:
  +a = S.row_at(zs,i)
  +b = S.row_at(ys,i)
  +t = P.row(i,S.rows(zs),S.cell(a,0n),S.cell(a,9n),S.cell(a,2n),child,fields)
  %read(xs,ys,zs,op,F.Count{},flag,same,{==}) :
    {t == P.row(i,_,S.cell(b,0n),S.cell(b,9n),S.cell(b,2n),child,fields) : Bool}
  %read(xs,ys,zs,op,F.Cell{i,0n},flag,same,{==}) :
    {t == P.row(i,S.rows(zs),_,S.cell(b,9n),S.cell(b,2n),child,fields) : Bool}
  %read(xs,ys,zs,op,F.Cell{i,9n},flag,same,{==}) :
    {t == P.row(i,S.rows(zs),S.cell(a,0n),_,S.cell(b,2n),child,fields) : Bool}
  %read(xs,ys,zs,op,F.Cell{i,2n},flag,same,{==}) :
    {t == P.row(i,S.rows(zs),S.cell(a,0n),S.cell(a,9n),_,child,fields) : Bool}
  {==}

def image(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+op: Change,+at: D.Cursor,
          +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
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
      %Equal.sym(Nat,S.cell(a,1n),S.cell(b,1n),read(xs,ys,zs,op,F.Cell{i,1n},flag,same,{==})) :
        {P.choose(zs,i,H.valid(sub,xs,zs,D.At{_}),children) == target : Bool}
      %Equal.sym(S.Value,later,first,head(xs,ys,zs,op,i,flag,same)) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),S.image(fields,H.shape(),H.arrays(),xs,zs,_)) == target : Bool}
      %Equal.sym(S.Value,first,D.index(j),A.index(xs,b)) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),S.image(fields,H.shape(),H.arrays(),xs,zs,_)) ==
         P.choose(ys,i,H.valid(sub,xs,ys,k),S.image(fields,H.shape(),H.arrays(),xs,ys,_)) : Bool}
      %image(sub,xs,ys,zs,op,k,flag,same) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j)) == P.choose(ys,i,_,H.valid(fields,xs,ys,j)) : Bool}
      %image(fields,xs,ys,zs,op,j,flag,same) :
        {P.choose(zs,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j)) == P.choose(ys,i,H.valid(sub,xs,zs,k),_) : Bool}
      held(xs,ys,zs,op,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j),flag,same)
    case S.Query{S.Query{_}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +key = S.word(D.wide(row,10n))
      +j = S.word(D.wide(row,6n))
      +left = S.image(sub,H.shape(),H.arrays(),xs,zs,key)
      +right = S.image(rest,H.shape(),H.arrays(),xs,zs,j)
      %image(sub,xs,ys,zs,op,D.At{D.wide(row,10n)},flag,same) :
        {A.link(xs,i,left,right) == A.link(xs,i,_,S.image(rest,H.shape(),H.arrays(),xs,ys,j)) : Bool}
      %image(rest,xs,ys,zs,op,D.At{D.wide(row,6n)},flag,same) :
        {A.link(xs,i,left,right) == A.link(xs,i,left,_) : Bool}
      {==}
    case S.Query{S.Visit{_,_}} D.Outside{}: {==}
    case S.Query{S.Visit{_,_}} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def imaged(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+op: Change,+i: Nat,
           +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {H.allowed(xs,zs,i) == H.allowed(xs,ys,i) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),read(xs,ys,zs,op,F.Count{},flag,same,{==})) :
    {H.valid(S.schedule(1n+_,1n+(1n+S.rows(xs))),xs,zs,D.At{i}) == H.allowed(xs,ys,i) : Bool}
  image(S.schedule(1n+S.rows(ys),1n+(1n+S.rows(xs))),xs,ys,zs,op,D.At{i},flag,same)

def check(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+op: Change,+i: Nat,
          +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {G.call(xs,zs,i) == G.call(xs,ys,i) : Bool}:
  %sized(xs,ys,zs,op,i,flag,same) :
    {G.call(xs,zs,i) == Bool.and(_,H.allowed(xs,ys,i)) : Bool}
  %imaged(xs,ys,zs,op,i,flag,same) :
    {G.call(xs,zs,i) == Bool.and(A.allowed(xs,zs,i),_) : Bool}
  {==}

def outer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+op: Change,+i: Nat,
          +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {X.outside(i,zs) == X.outside(i,ys) : Bool}:
  %read(xs,ys,zs,op,F.Count{},flag,same,{==}) :
    {X.outside(i,zs) == Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))) : Bool}
  {==}

def origin(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +zs: List<&2,List<&2,Nat>>,+op: Change,+i: Nat,
           +flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {R.first(xs,S.row_at(zs,i)) == R.first(xs,S.row_at(ys,i)) : D.Cursor}:
  +row = S.row_at(ys,i)
  +start = R.first(xs,S.row_at(zs,i))
  +k = S.cell(S.row_at(zs,i),0n)
  %read(xs,ys,zs,op,F.Cell{i,0n},flag,same,{==}) :
    {start == Bool.pick(D.Cursor,Nat.is_eq(_,13n),D.At{S.cell(row,4n)},D.first(xs,_,S.cell(row,3n))) : D.Cursor}
  %read(xs,ys,zs,op,F.Cell{i,3n},flag,same,{==}) :
    {start == Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{S.cell(row,4n)},D.first(xs,k,_)) : D.Cursor}
  %read(xs,ys,zs,op,F.Cell{i,4n},flag,same,{==}) :
    {start == Bool.pick(D.Cursor,Nat.is_eq(k,13n),D.At{_},A.start(xs,S.row_at(zs,i))) : D.Cursor}
  {==}

def query(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat) -> Bool:
  Bool.or(X.outside(i,ys),Bool.and(G.call(xs,ys,i),Bool.or(L.cut(d),G.edge(sub,tail,xs,ys,S.row_at(ys,i),d))))

def unfold(+sub: S.Schedule,+tail: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat) ->
  {G.valid(S.Query{S.Visit{sub,tail}},m,xs,ys,D.At{i},d) == query(sub,tail,xs,ys,i,d) : Bool}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +next = G.valid(sub,1n,xs,ys,D.At{S.cell(row,1n)},L.next(d))
  +arr = Bool.or(R.owner(S.cell(row,9n)),next)
  +t = Nat.is_eq(k,5n)
  +skip = Nat.is_eq(R.mode(k),0n)
  +start = S.clone_head(H.shape(),13n,4n,xs,row)
  +s : S.Schedule = S.Visit{sub,tail}
  +goal = G.valid(S.Query{s},m,xs,ys,D.At{i},d)
  %G.index(xs,row) :
    {goal == Bool.or(X.outside(i,ys),Bool.and(G.call(xs,ys,i),Bool.or(L.cut(d),Bool.pick(Bool,t,arr,
      S.clone(s,H.shape(),H.arrays(),13n,4n,3n,4n,skip,xs,ys,_,d))))) : Bool}
  %G.modes(k) :
    {goal == Bool.or(X.outside(i,ys),Bool.and(G.call(xs,ys,i),Bool.or(L.cut(d),Bool.pick(Bool,t,arr,
      S.clone(s,H.shape(),H.arrays(),13n,4n,3n,4n,_,xs,ys,start,d))))) : Bool}
  {==}

def branch(k: Nat,mode: Nat,child: Bool,fields: Bool) -> Bool:
  Bool.pick(Bool,Nat.is_eq(k,5n),Bool.or(R.owner(mode),child),fields)

def edges(+sub: S.Schedule,+tail: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,+op: Change,+flag: Bool,+same: Done(xs,ys,zs,op,flag),
          child: {G.valid(sub,1n,xs,zs,D.At{S.cell(S.row_at(ys,i),1n)},L.next(d)) ==
                  G.valid(sub,1n,xs,ys,D.At{S.cell(S.row_at(ys,i),1n)},L.next(d)) : Bool},
          fields: {G.valid(S.Visit{sub,tail},R.mode(S.cell(S.row_at(ys,i),0n)),xs,zs,R.first(xs,S.row_at(ys,i)),d) ==
                   G.valid(S.Visit{sub,tail},R.mode(S.cell(S.row_at(ys,i),0n)),xs,ys,R.first(xs,S.row_at(ys,i)),d) : Bool}) ->
  {G.edge(sub,tail,xs,zs,S.row_at(zs,i),d) == G.edge(sub,tail,xs,ys,S.row_at(ys,i),d) : Bool}:
  +a = S.row_at(zs,i)
  +b = S.row_at(ys,i)
  +k = S.cell(b,0n)
  +n = S.cell(b,9n)
  +s : S.Schedule = S.Visit{sub,tail}
  +left = G.edge(sub,tail,xs,zs,a,d)
  +next = G.valid(sub,1n,xs,zs,D.At{S.cell(b,1n)},L.next(d))
  +later = G.valid(s,R.mode(k),xs,zs,R.first(xs,b),d)
  %child : {left == branch(k,n,_,G.valid(s,R.mode(k),xs,ys,R.first(xs,b),d)) : Bool}
  %fields : {left == branch(k,n,next,_) : Bool}
  %read(xs,ys,zs,op,F.Cell{i,9n},flag,same,{==}) :
    {left == branch(k,_,next,later) : Bool}
  %read(xs,ys,zs,op,F.Cell{i,1n},flag,same,{==}) :
    {left == branch(k,S.cell(a,9n),G.valid(sub,1n,xs,zs,D.At{_},L.next(d)),later) : Bool}
  +grown = G.valid(sub,1n,xs,zs,D.At{S.cell(a,1n)},L.next(d))
  %origin(xs,ys,zs,op,i,flag,same) :
    {left == branch(k,S.cell(a,9n),grown,G.valid(s,R.mode(k),xs,zs,_,d)) : Bool}
  %read(xs,ys,zs,op,F.Cell{i,0n},flag,same,{==}) :
    {left == branch(_,S.cell(a,9n),grown,G.valid(s,R.mode(_),xs,zs,R.first(xs,a),d)) : Bool}
  {==}

def link(m: Nat,+xs: List<&2,List<&2,Nat>>,+j: Nat,child: Bool,rest: Bool) -> Bool:
  +active = Bool.or(Bool.not(Nat.is_eq(m,0n)),D.active(S.row_at(xs,j)))
  Bool.pick(Bool,D.nonnegative(j),Bool.and(Nat.is_lt(j,S.rows(xs)),Bool.and(Bool.pick(Bool,active,child,True{}),rest)),True{})

def valid(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,
          +at: D.Cursor,+d: Nat,+op: Change,+flag: Bool,+same: Done(xs,ys,zs,op,flag)) ->
  {G.valid(s,m,xs,zs,at,d) == G.valid(s,m,xs,ys,at,d) : Bool}:
  match s at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      +s : S.Schedule = S.Query{S.Visit{sub,tail}}
      +b = S.row_at(ys,i)
      +left = query(sub,tail,xs,zs,i,d)
      +right = query(sub,tail,xs,ys,i,d)
      %Equal.sym(Bool,G.valid(s,m,xs,zs,D.At{i},d),left,unfold(sub,tail,m,xs,zs,i,d)) :
        {_ == G.valid(s,m,xs,ys,D.At{i},d) : Bool}
      %Equal.sym(Bool,G.valid(s,m,xs,ys,D.At{i},d),right,unfold(sub,tail,m,xs,ys,i,d)) :
        {left == _ : Bool}
      %outer(xs,ys,zs,op,i,flag,same) :
        {left == Bool.or(_,Bool.and(G.call(xs,ys,i),Bool.or(L.cut(d),G.edge(sub,tail,xs,ys,b,d)))) : Bool}
      %check(xs,ys,zs,op,i,flag,same) :
        {left == Bool.or(X.outside(i,zs),Bool.and(_,Bool.or(L.cut(d),G.edge(sub,tail,xs,ys,b,d)))) : Bool}
      %edges(sub,tail,xs,ys,zs,i,d,op,flag,same,
             valid(sub,1n,xs,ys,zs,D.At{S.cell(b,1n)},L.next(d),op,flag,same),
             valid(S.Visit{sub,tail},R.mode(S.cell(b,0n)),xs,ys,zs,R.first(xs,b),d,op,flag,same)) :
        {left == Bool.or(X.outside(i,zs),Bool.and(G.call(xs,zs,i),Bool.or(L.cut(d),_))) : Bool}
      {==}
    case S.Visit{+sub,+tail} D.At{+j}:
      +row = S.row_at(xs,j)
      +key : D.Cursor = D.At{D.wide(row,10n)}
      +next : D.Cursor = D.At{D.wide(row,6n)}
      +child = G.valid(sub,1n,xs,zs,key,L.next(d))
      +rest = G.valid(tail,m,xs,zs,next,d)
      %valid(sub,1n,xs,ys,zs,key,L.next(d),op,flag,same) :
        {link(m,xs,j,child,rest) == link(m,xs,j,_,G.valid(tail,m,xs,ys,next,d)) : Bool}
      %valid(tail,m,xs,ys,zs,next,d,op,flag,same) :
        {link(m,xs,j,child,rest) == link(m,xs,j,child,_) : Bool}
      {==}
    case S.Query{S.Query{_}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.Query{S.Visit{_,_}} D.Outside{}: {==}
    case S.Query{S.Visit{_,_}} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}
