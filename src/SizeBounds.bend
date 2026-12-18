import Base
import ./LayoutSchedule.bend as J
import ./Bits.bend as B
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./SizeGraph.bend as A
import ./Signed.bend as Z

def small(+i: Nat) -> Bool:
  Bool.not(Z.high(31n,i))

def key(ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(Nat.is_lt(i,S.rows(ys)),small(i))

def links(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  A.valid(s,xs,ys,A.start(xs,S.row_at(ys,i)))

def Ready(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  {Bool.and(key(ys,i),links(s,xs,ys,i)) == True{} : Bool}

def ready(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
          ok: U.safe(S.Query{s},xs,ys,D.At{i})) -> Ready(s,xs,ys,i):
  +row = S.row_at(ys,i)
  +first = S.layout_head(A.shape(),xs,row)
  %A.index(xs,row) :
    {Bool.and(key(ys,i),S.layout(s,A.shape(),xs,ys,_)) == True{} : Bool}
  %sign :
    {Bool.or(_,Bool.and(key(ys,i),S.layout(s,A.shape(),xs,ys,first))) == True{} : Bool}
  ok

def inside(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: Ready(s,xs,ys,i)) -> {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  U.left(Nat.is_lt(i,S.rows(ys)),small(i),U.left(key(ys,i),links(s,xs,ys,i),ok))

def narrow(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: Ready(s,xs,ys,i)) -> {small(i) == True{} : Bool}:
  U.right(Nat.is_lt(i,S.rows(ys)),small(i),U.left(key(ys,i),links(s,xs,ys,i),ok))

def width(+i: Nat,ok: {small(i) == True{} : Bool}) ->
  {D.valid_key(S.Exact{},i) == True{} : Bool}:
  +large = Nat.is_eq(S.link(True{},B.low(32n,i)),i)
  %Equal.sym(Bool,small(i),True{},ok) :
    {Bool.or(_,large) == True{} : Bool}
  {==}

def missing(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            bad: U.safe(s,xs,ys,D.Outside{})) -> Empty:
  match s:
    case S.Visit{_,_}: U.impossible(Empty,bad)
    case S.Query{_}: U.impossible(Empty,bad)
    case S.Exhausted{}: U.impossible(Empty,bad)
    case S.NoChild{}: U.impossible(Empty,bad)

def guard(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +record: Bool,+enum: Bool,+positive: Bool,+in_range: Bool,+n: Nat,
          ok: U.safe(s,xs,ys,Bool.pick(D.Cursor,Bool.and(Bool.or(record,enum),positive),
            Bool.pick(D.Cursor,in_range,D.At{n},D.Outside{}),D.NoFields{}))) ->
  {Bool.or(Bool.not(Bool.and(record,positive)),in_range) == True{} : Bool}:
  match record positive in_range:
    case False{} _ _: {==}
    case True{} False{} _: {==}
    case True{} True{} True{}: {==}
    case True{} True{} False{}:
      J.absurd({False{} == True{} : Bool},missing(s,xs,ys,ok))

def active(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(S.cell(row,3n)))

def declaration(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
                ok: Ready(s,xs,ys,i)) ->
  {Bool.or(Bool.not(active(S.row_at(ys,i))),Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs))) == True{} : Bool}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  guard(s,xs,ys,Nat.is_eq(k,8n),Nat.is_eq(k,9n),D.nonnegative(d),Nat.is_lt(d,S.rows(xs)),
    D.wide(S.row_at(xs,d),4n),U.right(key(ys,i),links(s,xs,ys,i),ok))

# A direct decision never enters the loop. A field decision must
# use the very cursor certified by the graph precondition.
def Uses(j: D.Cursor,action: D.Decision) -> Type:
  match action:
    case D.Direct{_}: Unit
    case D.Fields{k,_}: {k == j : D.Cursor}

def select(+j: D.Cursor,+a: Bool,+b: Bool,+c: Bool,+d: Bool,
           +x: D.Class,+y: D.Class,+z: D.Class,+level: D.Class) ->
  Uses(j,Bool.pick(D.Decision,a,D.Direct{x},
    Bool.pick(D.Decision,b,D.Direct{y},
      Bool.pick(D.Decision,c,D.Direct{z},
        Bool.pick(D.Decision,d,D.Direct{D.Class0{}},D.Fields{j,level}))))):
  match a b c d:
    case True{} _ _ _: Unit{}
    case False{} True{} _ _: Unit{}
    case False{} False{} True{} _: Unit{}
    case False{} False{} False{} True{}: Unit{}
    case False{} False{} False{} False{}: {==}

def chosen(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) ->
  Uses(A.start(xs,row),D.choose(xs,row)):
  +k = S.cell(row,0n)
  +enum = Nat.is_eq(k,9n)
  select(A.start(xs,row),Nat.is_eq(k,3n),Nat.is_eq(k,7n),Nat.is_eq(k,5n),
    Bool.and(enum,Nat.is_eq(B.single(31n,S.cell(row,5n)),0n)),
    Bool.pick(D.Class,Nat.is_ne(S.cell(row,10n),0n),D.Class1{},D.Class0{}),
    Bool.pick(D.Class,Nat.is_eq(S.cell(row,11n),0n),D.Class1{},D.Class0{}),
    D.array(S.cell(row,9n),S.cell(row,2n)),Bool.pick(D.Class,enum,D.Class1{},D.Class0{}))

def permitted(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
              +i: Nat,+j: D.Cursor,ok: Ready(s,xs,ys,i),
              same: {j == A.start(xs,S.row_at(ys,i)) : D.Cursor}) ->
  U.safe(s,xs,ys,j):
  %Equal.sym(D.Cursor,j,A.start(xs,S.row_at(ys,i)),same) : U.safe(s,xs,ys,_)
  U.right(key(ys,i),links(s,xs,ys,i),ok)
