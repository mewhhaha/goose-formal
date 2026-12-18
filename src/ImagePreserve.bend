import Base
import ./SizeGraph.bend as A
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./ImageGraph.bend as H
import ./Semantics.bend as S
import ./Signed.bend as Z

# The two-bit size update changes only the tag and memo columns.
# The image graph depends on a different set of columns, including
# the direct element edge of arrays. Field links live in xs.
def test(+mode: Nat,count: Nat) -> Bool:
  Bool.or(Nat.is_eq(mode,1n),Bool.and(Nat.is_eq(mode,2n),Cmp.is_lt(Z.compare(count,0n))))

def row(i: Nat,count: Nat,k: Nat,m: Nat,n: Nat,child: Bool,fields: Bool) -> Bool:
  Bool.and(Nat.is_lt(i,count),Bool.pick(Bool,Nat.is_eq(k,5n),Bool.or(test(m,n),child),fields))

def held(+op: A.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+c: D.Class,+i: Nat,+child: Bool,+fields: Bool,
         +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {row(i,S.rows(zs),S.cell(S.row_at(zs,i),0n),S.cell(S.row_at(zs,i),9n),S.cell(S.row_at(zs,i),2n),child,fields) ==
   row(i,S.rows(ys),S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),9n),S.cell(S.row_at(ys,i),2n),child,fields) : Bool}:
  +a = S.row_at(zs,i)
  +b = S.row_at(ys,i)
  +t = row(i,S.rows(zs),S.cell(a,0n),S.cell(a,9n),S.cell(a,2n),child,fields)
  %A.read(op,xs,ys,zs,c,F.Count{},done,{==}) :
    {t == row(i,_,S.cell(b,0n),S.cell(b,9n),S.cell(b,2n),child,fields) : Bool}
  %A.read(op,xs,ys,zs,c,F.Cell{i,0n},done,{==}) :
    {t == row(i,S.rows(zs),_,S.cell(b,9n),S.cell(b,2n),child,fields) : Bool}
  %A.read(op,xs,ys,zs,c,F.Cell{i,9n},done,{==}) :
    {t == row(i,S.rows(zs),S.cell(a,0n),_,S.cell(b,2n),child,fields) : Bool}
  %A.read(op,xs,ys,zs,c,F.Cell{i,2n},done,{==}) :
    {t == row(i,S.rows(zs),S.cell(a,0n),S.cell(a,9n),_,child,fields) : Bool}
  {==}

def choose(+ys: List<&2,List<&2,Nat>>,+i: Nat,child: Bool,fields: Bool) -> Bool:
  +a = S.row_at(ys,i)
  row(i,S.rows(ys),S.cell(a,0n),S.cell(a,9n),S.cell(a,2n),child,fields)

def preserve(+s: S.Schedule,+op: A.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +zs: List<&2,List<&2,Nat>>,+c: D.Class,+at: D.Cursor,
             +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {H.valid(s,xs,zs,at) == H.valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{S.Visit{+sub,+fields}} D.At{+i}:
      +a = S.row_at(zs,i)
      +b = S.row_at(ys,i)
      +j = A.start(xs,b)
      +k : D.Cursor = D.At{S.cell(b,1n)}
      +first = S.layout_head(A.shape(),xs,b)
      +later = S.layout_head(A.shape(),xs,a)
      +head = S.image(fields,H.shape(),H.arrays(),xs,zs,later)
      +target = choose(ys,i,H.valid(sub,xs,ys,k),S.image(fields,H.shape(),H.arrays(),xs,ys,first))
      %Equal.sym(Nat,S.cell(a,1n),S.cell(b,1n),A.read(op,xs,ys,zs,c,F.Cell{i,1n},done,{==})) :
        {choose(zs,i,H.valid(sub,xs,zs,D.At{_}),head) == target : Bool}
      %Equal.sym(S.Value,later,first,A.head(op,xs,ys,zs,c,i,done)) :
        {choose(zs,i,H.valid(sub,xs,zs,k),S.image(fields,H.shape(),H.arrays(),xs,zs,_)) == target : Bool}
      %Equal.sym(S.Value,first,D.index(j),A.index(xs,b)) :
        {choose(zs,i,H.valid(sub,xs,zs,k),S.image(fields,H.shape(),H.arrays(),xs,zs,_)) ==
         choose(ys,i,H.valid(sub,xs,ys,k),S.image(fields,H.shape(),H.arrays(),xs,ys,_)) : Bool}
      %preserve(sub,op,xs,ys,zs,c,k,done) :
        {choose(zs,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j)) == choose(ys,i,_,H.valid(fields,xs,ys,j)) : Bool}
      %preserve(fields,op,xs,ys,zs,c,j,done) :
        {choose(zs,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j)) == choose(ys,i,H.valid(sub,xs,zs,k),_) : Bool}
      held(op,xs,ys,zs,c,i,H.valid(sub,xs,zs,k),H.valid(fields,xs,zs,j),done)
    case S.Query{S.Query{_}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +key = S.word(D.wide(row,10n))
      +j = S.word(D.wide(row,6n))
      +left = S.image(sub,H.shape(),H.arrays(),xs,zs,key)
      +right = S.image(rest,H.shape(),H.arrays(),xs,zs,j)
      %preserve(sub,op,xs,ys,zs,c,D.At{D.wide(row,10n)},done) :
        {A.link(xs,i,left,right) == A.link(xs,i,_,S.image(rest,H.shape(),H.arrays(),xs,ys,j)) : Bool}
      %preserve(rest,op,xs,ys,zs,c,D.At{D.wide(row,6n)},done) :
        {A.link(xs,i,left,right) == A.link(xs,i,left,_) : Bool}
      {==}
    case S.Query{S.Visit{_,_}} D.Outside{}: {==}
    case S.Query{S.Visit{_,_}} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def invariant(+op: A.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +zs: List<&2,List<&2,Nat>>,+c: D.Class,+i: Nat,
              +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {H.allowed(xs,zs,i) == H.allowed(xs,ys,i) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),A.read(op,xs,ys,zs,c,F.Count{},done,{==})) :
    {H.valid(S.schedule(1n+_,1n+(1n+S.rows(xs))),xs,zs,D.At{i}) == H.allowed(xs,ys,i) : Bool}
  preserve(S.schedule(1n+S.rows(ys),1n+(1n+S.rows(xs))),op,xs,ys,zs,c,D.At{i},done)
