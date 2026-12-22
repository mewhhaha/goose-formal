import Base
import ./ImageGraph.bend as H
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as I
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U

# The same ranked graph supports both the termination argument and
# an independent bound on the magnitude returned by each query.
def memo() -> S.WidthMemo:
  S.WidthColumns{24n,25n,20n,27n}

def valid(s: S.Schedule,mode: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Bool:
  S.region(s,H.shape(),H.arrays(),13n,4n,Nat.is_eq(mode,0n),xs,ys,D.index(at))

def weight(s: S.Schedule,+mode: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Nat:
  S.region_weight(s,H.shape(),13n,4n,memo(),Nat.is_eq(mode,0n),Nat.is_eq(mode,2n),xs,ys,D.index(at))

def allowed(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  S.region_allowed(H.shape(),H.arrays(),13n,4n,memo(),xs,ys,i)

def cached(ys: List<&2,List<&2,Nat>>,+i: Nat) -> Nat:
  S.region_cached(memo(),S.row_at(ys,i),i)

def Safe(s: S.Schedule,mode: Nat,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Data:
  {valid(s,mode,xs,ys,at) == True{} : Bool}

def cursor(+t: Bool,+n: Nat,+other: D.Cursor) ->
  {Bool.pick(S.Value,t,S.word(n),D.index(other)) == D.index(Bool.pick(D.Cursor,t,D.At{n},other)) : S.Value}:
  match t:
    case False{}: {==}
    case True{}: {==}

def index(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) ->
  {S.region_head(H.shape(),13n,4n,xs,row) == D.index(R.first(xs,row)) : S.Value}:
  +t = Nat.is_eq(S.cell(row,0n),13n)
  +n = S.cell(row,4n)
  +other = A.start(xs,row)
  %Equal.sym(S.Value,S.layout_head(H.shape(),xs,row),D.index(other),A.index(xs,row)) :
    {Bool.pick(S.Value,t,S.word(n),_) == D.index(R.first(xs,row)) : S.Value}
  cursor(t,n,other)

def modes(+k: Nat) ->
  {Nat.is_eq(k,8n) == Nat.is_eq(R.mode(k),0n) : Bool} & {Nat.is_eq(k,9n) == Nat.is_eq(R.mode(k),2n) : Bool}:
  match k:
    case 0n: ({==},{==})
    case 1n: ({==},{==})
    case 2n: ({==},{==})
    case 3n: ({==},{==})
    case 4n: ({==},{==})
    case 5n: ({==},{==})
    case 6n: ({==},{==})
    case 7n: ({==},{==})
    case 8n: ({==},{==})
    case 9n: ({==},{==})
    case 10n+n: ({==},{==})

def skip(+k: Nat,p: {Nat.is_eq(k,8n) == Nat.is_eq(R.mode(k),0n) : Bool} & {Nat.is_eq(k,9n) == Nat.is_eq(R.mode(k),2n) : Bool}) ->
  {Nat.is_eq(k,8n) == Nat.is_eq(R.mode(k),0n) : Bool}:
  (a,b) = p
  a

def largest(+k: Nat,p: {Nat.is_eq(k,8n) == Nat.is_eq(R.mode(k),0n) : Bool} & {Nat.is_eq(k,9n) == Nat.is_eq(R.mode(k),2n) : Bool}) ->
  {Nat.is_eq(k,9n) == Nat.is_eq(R.mode(k),2n) : Bool}:
  (a,b) = p
  b

def kind(row: List<&2,Nat>) -> Nat:
  R.mode(S.cell(row,0n))

def call(xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  +xs = xs
  Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i))

def fields(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Bool:
  valid(s,kind(row),xs,ys,R.first(xs,row))

def cost(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Nat:
  weight(s,kind(row),xs,ys,R.first(xs,row))

def ready(+s: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{s},mode,xs,ys,D.At{i})) ->
  {Bool.and(call(xs,ys,i),fields(s,xs,ys,S.row_at(ys,i))) == True{} : Bool}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +start = S.region_head(H.shape(),13n,4n,xs,row)
  %index(xs,row) :
    {Bool.and(call(xs,ys,i),S.region(s,H.shape(),H.arrays(),13n,4n,Nat.is_eq(kind(row),0n),xs,ys,_)) == True{} : Bool}
  %skip(k,modes(k)) : {Bool.and(call(xs,ys,i),S.region(s,H.shape(),H.arrays(),13n,4n,_,xs,ys,start)) == True{} : Bool}
  %out : {Bool.or(_,Bool.and(call(xs,ys,i),S.region(s,H.shape(),H.arrays(),13n,4n,Nat.is_eq(k,8n),xs,ys,start))) == True{} : Bool}
  ok

def cost_start(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) ->
  {S.region_weight(s,H.shape(),13n,4n,memo(),S.region_record(H.shape(),row),S.region_enum(H.shape(),row),
    xs,ys,S.region_head(H.shape(),13n,4n,xs,row)) == cost(s,xs,ys,row) : Nat}:
  +k = S.cell(row,0n)
  +start = S.region_head(H.shape(),13n,4n,xs,row)
  +n = S.region_weight(s,H.shape(),13n,4n,memo(),Nat.is_eq(k,8n),Nat.is_eq(k,9n),xs,ys,start)
  %index(xs,row) :
    {n == S.region_weight(s,H.shape(),13n,4n,memo(),Nat.is_eq(kind(row),0n),Nat.is_eq(kind(row),2n),xs,ys,_) : Nat}
  %skip(k,modes(k)) : {n == S.region_weight(s,H.shape(),13n,4n,memo(),_,Nat.is_eq(kind(row),2n),xs,ys,start) : Nat}
  %largest(k,modes(k)) : {n == S.region_weight(s,H.shape(),13n,4n,memo(),Nat.is_eq(k,8n),_,xs,ys,start) : Nat}
  {==}

def take_cost(+out: Bool,+c: Nat,+a: Nat,+b: Nat,no: {out == False{} : Bool},same: {a == b : Nat}) ->
  {Bool.pick(Nat,out,0n,S.region_max(c,S.region_max(1n,a))) == S.region_max(c,S.region_max(1n,b)) : Nat}:
  %same : {Bool.pick(Nat,out,0n,S.region_max(c,S.region_max(1n,a))) == S.region_max(c,S.region_max(1n,_)) : Nat}
  %no : {Bool.pick(Nat,out,0n,S.region_max(c,S.region_max(1n,a))) == Bool.pick(Nat,_,0n,S.region_max(c,S.region_max(1n,a))) : Nat}
  {==}

def amount(+s: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           out: {X.outside(i,ys) == False{} : Bool}) ->
  {weight(S.Query{s},mode,xs,ys,D.At{i}) == S.region_max(cached(ys,i),S.region_max(1n,cost(s,xs,ys,S.row_at(ys,i)))) : Nat}:
  +row = S.row_at(ys,i)
  +start = S.region_head(H.shape(),13n,4n,xs,row)
  +n = S.region_weight(s,H.shape(),13n,4n,memo(),Nat.is_eq(S.cell(row,0n),8n),Nat.is_eq(S.cell(row,0n),9n),xs,ys,start)
  take_cost(X.outside(i,ys),cached(ys,i),n,cost(s,xs,ys,row),out,cost_start(s,xs,ys,row))

def named(+s: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{s},mode,xs,ys,D.At{i})) ->
  {call(xs,ys,i) == True{} : Bool}:
  U.left(call(xs,ys,i),fields(s,xs,ys,S.row_at(ys,i)),ready(s,mode,xs,ys,i,out,ok))

def follow(+s: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           out: {X.outside(i,ys) == False{} : Bool},ok: Safe(S.Query{s},mode,xs,ys,D.At{i})) ->
  {fields(s,xs,ys,S.row_at(ys,i)) == True{} : Bool}:
  U.right(call(xs,ys,i),fields(s,xs,ys,S.row_at(ys,i)),ready(s,mode,xs,ys,i,out,ok))

def inside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           out: {X.outside(i,ys) == False{} : Bool},ok: {call(xs,ys,i) == True{} : Bool}) ->
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  K.inside(I.fields(xs,ys),xs,ys,i,I.ready(xs,ys,i,out,U.left(A.allowed(xs,ys,i),H.allowed(xs,ys,i),ok)))

def narrow(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           out: {X.outside(i,ys) == False{} : Bool},ok: {call(xs,ys,i) == True{} : Bool}) ->
  {D.valid_key(S.Exact{},i) == True{} : Bool}:
  K.width(i,K.narrow(I.fields(xs,ys),xs,ys,i,I.ready(xs,ys,i,out,U.left(A.allowed(xs,ys,i),H.allowed(xs,ys,i),ok))))

def child(row: List<&2,Nat>) -> D.Cursor:
  D.At{D.wide(row,10n)}

def rest(row: List<&2,Nat>) -> D.Cursor:
  D.At{D.wide(row,6n)}

def links(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+yes: Bool) -> Bool:
  +row = S.row_at(xs,i)
  +sub = Bool.pick(Bool,yes,valid(s,1n,xs,ys,child(row)),True{})
  Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(sub,valid(t,mode,xs,ys,rest(row))))

def linked(+s: S.Schedule,+t: S.Schedule,+mode: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,yes: {D.nonnegative(i) == True{} : Bool},ok: Safe(S.Visit{s,t},mode,xs,ys,D.At{i})) ->
  {links(s,t,mode,xs,ys,i,R.active(mode,S.row_at(xs,i))) == True{} : Bool}:
  %yes : {Bool.pick(Bool,_,links(s,t,mode,xs,ys,i,R.active(mode,S.row_at(xs,i))),True{}) == True{} : Bool}
  ok
