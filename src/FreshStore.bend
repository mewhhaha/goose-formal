import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeFrame.bend as F
import ./SizeGuarded.bend as G
import ./SizeFresh.bend as V
import ./FreshSchedule.bend as J

# Only the cells used by the classification rule. The low two bits
# and tag can change after any child. Neither occurs in this list.
def shape(+r: List<&2,Nat>) -> List<&2,Nat>:
  [S.cell(r,0n),0n,S.cell(r,2n),S.cell(r,3n),0n,S.cell(r,5n),0n,0n,0n,S.cell(r,9n),S.cell(r,10n),S.cell(r,11n)]

def cells(+op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +i: Nat, +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {shape(S.row_at(zs,i)) == shape(S.row_at(ys,i)) : List<&2,Nat>}:
  +old = S.row_at(ys,i)
  +new = S.row_at(zs,i)
  %A.read(op,xs,ys,zs,c,F.Cell{i,0n},done,{==}) :
    {shape(new) == [_,0n,S.cell(old,2n),S.cell(old,3n),0n,S.cell(old,5n),0n,0n,0n,S.cell(old,9n),S.cell(old,10n),S.cell(old,11n)] : List<&2,Nat>}
  %A.read(op,xs,ys,zs,c,F.Cell{i,2n},done,{==}) :
    {shape(new) == [S.cell(new,0n),0n,_,S.cell(old,3n),0n,S.cell(old,5n),0n,0n,0n,S.cell(old,9n),S.cell(old,10n),S.cell(old,11n)] : List<&2,Nat>}
  %A.read(op,xs,ys,zs,c,F.Cell{i,3n},done,{==}) :
    {shape(new) == [S.cell(new,0n),0n,S.cell(new,2n),_,0n,S.cell(old,5n),0n,0n,0n,S.cell(old,9n),S.cell(old,10n),S.cell(old,11n)] : List<&2,Nat>}
  %A.read(op,xs,ys,zs,c,F.Cell{i,5n},done,{==}) :
    {shape(new) == [S.cell(new,0n),0n,S.cell(new,2n),S.cell(new,3n),0n,_,0n,0n,0n,S.cell(old,9n),S.cell(old,10n),S.cell(old,11n)] : List<&2,Nat>}
  %A.read(op,xs,ys,zs,c,F.Cell{i,9n},done,{==}) :
    {shape(new) == [S.cell(new,0n),0n,S.cell(new,2n),S.cell(new,3n),0n,S.cell(new,5n),0n,0n,0n,_,S.cell(old,10n),S.cell(old,11n)] : List<&2,Nat>}
  %A.read(op,xs,ys,zs,c,F.Cell{i,10n},done,{==}) :
    {shape(new) == [S.cell(new,0n),0n,S.cell(new,2n),S.cell(new,3n),0n,S.cell(new,5n),0n,0n,0n,S.cell(new,9n),_,S.cell(old,11n)] : List<&2,Nat>}
  %A.read(op,xs,ys,zs,c,F.Cell{i,11n},done,{==}) :
    {shape(new) == [S.cell(new,0n),0n,S.cell(new,2n),S.cell(new,3n),0n,S.cell(new,5n),0n,0n,0n,S.cell(new,9n),S.cell(new,10n),_] : List<&2,Nat>}
  {==}

def choice(+op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +i: Nat, +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {D.choose(xs,S.row_at(zs,i)) == D.choose(xs,S.row_at(ys,i)) : D.Decision}:
  %cells(op,xs,ys,zs,c,i,done) :
    {D.choose(xs,S.row_at(zs,i)) == D.choose(xs,_) : D.Decision} {==}

def promoted(+op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +i: Nat, +a: D.Class, +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {V.promote(xs,S.row_at(zs,i),a) == V.promote(xs,S.row_at(ys,i),a) : D.Class}:
  %cells(op,xs,ys,zs,c,i,done) :
    {V.promote(xs,S.row_at(zs,i),a) == V.promote(xs,_,a) : D.Class} {==}

def Stable(+s: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>) -> Type:
  @+at:D.Cursor -> @+a:D.Class -> {V.eval(s,xs,zs,at,a) == V.eval(s,xs,ys,at,a) : D.Class}

def route(+s: S.Schedule, +op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +i: Nat, +k: D.Decision, ih: Stable(s,xs,ys,zs), +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {J.route(s,xs,zs,i,k) == J.route(s,xs,ys,i,k) : D.Class}:
  match k:
    case D.Direct{_}: {==}
    case D.Fields{+j,+a}:
      %ih(j,a) :
        {V.promote(xs,S.row_at(zs,i),V.eval(s,xs,zs,j,a)) == V.promote(xs,S.row_at(ys,i),_) : D.Class}
      promoted(op,xs,ys,zs,c,i,V.eval(s,xs,zs,j,a),done)

def query(+s: S.Schedule, +op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +i: Nat, ih: Stable(s,xs,ys,zs), +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {J.run(s,xs,zs,i,Cmp.is_lt(Z.compare(i,0n))) == J.run(s,xs,ys,i,Cmp.is_lt(Z.compare(i,0n))) : D.Class}:
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +k = D.choose(xs,S.row_at(zs,i))
  %choice(op,xs,ys,zs,c,i,done) :
    {J.run(s,xs,zs,i,neg) == Bool.pick(D.Class,neg,D.Class0{},J.route(s,xs,ys,i,_)) : D.Class}
  %route(s,op,xs,ys,zs,c,i,k,ih,done) :
    {J.run(s,xs,zs,i,neg) == Bool.pick(D.Class,neg,D.Class0{},_) : D.Class}
  {==}

def top(+s: S.Schedule, +op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +at: D.Cursor, +a: D.Class, ih: Stable(s,xs,ys,zs), +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {V.eval(S.Query{s},xs,zs,at,a) == V.eval(S.Query{s},xs,ys,at,a) : D.Class}:
  match at:
    case D.At{+i}: query(s,op,xs,ys,zs,c,i,ih,done)
    case D.NoFields{}: {==}
    case D.Outside{}: {==}

def visit(+s: S.Schedule, +t: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +at: D.Cursor, +a: D.Class,
          child: Stable(s,xs,ys,zs), tail: Stable(t,xs,ys,zs)) ->
  {V.eval(S.Visit{s,t},xs,zs,at,a) == V.eval(S.Visit{s,t},xs,ys,at,a) : D.Class}:
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: {==}
    case D.At{+i}:
      +row = S.row_at(xs,i)
      +k : D.Cursor = D.At{D.wide(row,10n)}
      +j : D.Cursor = D.At{D.wide(row,6n)}
      +b = V.level(row,a,V.eval(s,xs,zs,k,D.Class0{}))
      +sign = D.nonnegative(i)
      %child(k,D.Class0{}) :
        {V.eval(S.Visit{s,t},xs,zs,D.At{i},a) == Bool.pick(D.Class,sign,V.eval(t,xs,ys,j,V.level(row,a,_)),a) : D.Class}
      %tail(j,b) :
        {V.eval(S.Visit{s,t},xs,zs,D.At{i},a) == Bool.pick(D.Class,sign,_,a) : D.Class} {==}

def stable(+s: S.Schedule, +op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) -> Stable(s,xs,ys,zs):
  match s:
    case S.NoChild{}: +at => +a => {==}
    case S.Exhausted{}: +at => +a => {==}
    case S.Query{+f}: +at => +a => top(f,op,xs,ys,zs,c,at,a,stable(f,op,xs,ys,zs,c,done),done)
    case S.Visit{+u,+v}: +at => +a =>
      visit(u,v,xs,ys,zs,at,a,stable(u,op,xs,ys,zs,c,done),stable(v,op,xs,ys,zs,c,done))

def plan(+op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {G.root(xs,zs) == G.root(xs,ys) : S.Schedule}:
  %A.read(op,xs,ys,zs,c,F.Count{},done,{==}) :
    {G.root(xs,zs) == S.schedule(1n+_,1n+S.rows(xs)) : S.Schedule} {==}

def fresh(+op: A.Change, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +c: D.Class, +i: Nat, +done: {A.reply(op,xs,ys) == D.Sized{c,zs} : D.Reply}) ->
  {V.fresh(xs,zs,i) == V.fresh(xs,ys,i) : D.Class}:
  %plan(op,xs,ys,zs,c,done) :
    {V.fresh(xs,zs,i) == V.eval(_,xs,ys,D.At{i},D.Class0{}) : D.Class}
    stable(G.root(xs,zs),op,xs,ys,zs,c,done)(D.At{i},D.Class0{})
