import Base
import ./ImageRule.bend as A
import ./SizeClass.bend as R
import ./Refine.bend as F
import ./Bounds.bend as B
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Capture.bend as C
import ./Requires.bend as Q
import ./Token.bend as T

def shape() -> S.Layout:
  S.Columns{0n,8n,9n,3n,4n,6n,10n,1n,19n}

def arrays() -> S.Arrays:
  S.Elements{0n,5n,9n,1n,2n,2n,1n}

def valid(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: R.Cursor) -> Bool:
  S.image(s,shape(),arrays(),xs,ys,R.index(at))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  valid(A.plan(xs,ys),xs,ys,R.At{i})

def contract(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(allowed(xs,ys,i)) : S.Value}:
  {==}

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  B.Truth(allowed(xs,ys,i)):
  +b = allowed(xs,ys,i)
  +valid = T.enabled(True{},b,T.yes(S.bit(b),(%contract(xs,ys,i) : {_ == S.bit(True{}) : S.Value} ok)))
  %Equal.sym(Bool,b,True{},valid) : B.Truth(_)
  Unit{}

def cursor(+t: Bool,+b: Bool,+n: Nat) ->
  {Bool.pick(S.Value,t,Bool.pick(S.Value,b,S.word(n),S.Fault{}),S.boundary(True{},0n)) ==
   R.index(Bool.pick(R.Cursor,t,Bool.pick(R.Cursor,b,R.At{n},R.Outside{}),R.NoFields{})) : S.Value}:
  match t b:
    case False{} _: {==}
    case True{} True{}: {==}
    case True{} False{}: {==}

def index(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {S.layout_head(shape(),xs,row) == R.index(A.head(xs,row)) : S.Value}:
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +t = Bool.and(Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),R.nonnegative(d))
  cursor(t,Nat.is_lt(d,S.rows(xs)),R.wide(S.row_at(xs,d),4n))

def Safe(b: Bool,r: Maybe<&2,Bool>) -> Type:
  @ok: B.Truth(b) -> F.HasAnswer(r)

def absurd(-A: Type,bad: Empty) -> A:
  match bad:

def require(inside: Bool,valid: Bool,r: Maybe<&2,Bool>,done: Safe(valid,r)) ->
  Safe(Bool.and(inside,valid),A.pick(inside,r,None{})):
  match inside:
    case True{}: done
    case False{}: ok => absurd(Empty,ok)

def early(t: Bool,answer: Bool,b: Bool,r: Maybe<&2,Bool>,done: Safe(b,r)) ->
  Safe(b,A.pick(t,Some{answer},r)):
  match t:
    case True{}: ok => Unit{}
    case False{}: done

def edge(t: Bool,u: Bool,b: Bool,c: Bool,x: Maybe<&2,Bool>,y: Maybe<&2,Bool>,
         left: Safe(b,x),right: Safe(c,y)) ->
  Safe(Bool.pick(Bool,t,Bool.or(u,b),c),A.pick(t,A.pick(u,Some{True{}},x),y)):
  match t u:
    case True{} True{}: ok => Unit{}
    case True{} False{}: left
    case False{} _: right

def decide(+row: List<&2,Nat>,+b: Bool,+c: Bool,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
           left: Safe(b,x),right: Safe(c,y)) ->
  Safe(S.image_row(arrays(),row,+i => b,c),A.decide(row,x,y)):
  +k = S.cell(row,0n)
  +t = Nat.is_eq(k,5n)
  +u = A.open(S.cell(row,9n),S.cell(row,2n))
  +active = Bool.pick(Bool,t,Bool.or(u,b),c)
  +int = Nat.is_ne(S.cell(row,10n),0n)
  +ref = Nat.is_eq(S.cell(row,11n),0n)
  +tail = A.pick(t,A.pick(u,Some{True{}},x),y)
  +last = A.pick(Nat.is_eq(k,7n),Some{ref},tail)
  early(A.variable(row),True{},active,A.pick(Nat.is_eq(k,3n),Some{int},last),
    early(Nat.is_eq(k,3n),int,active,last,
      early(Nat.is_eq(k,7n),ref,active,tail,edge(t,u,b,c,x,y,left,right))))

def join(x: Maybe<&2,Bool>,y: Maybe<&2,Bool>,a: F.HasAnswer(x),b: F.HasAnswer(y)) ->
  F.HasAnswer(A.any(x,y)):
  match x:
    case None{}: a
    case Some{True{}}: Unit{}
    case Some{False{}}: b

def step(used: Bool,b: Bool,c: Bool,+x: Maybe<&2,Bool>,+y: Maybe<&2,Bool>,
         left: Safe(b,x),right: Safe(c,y)) ->
  Safe(Bool.and(Bool.pick(Bool,used,b,True{}),c),A.step(used,x,y)):
  match used b:
    case False{} _: right
    case True{} True{}: ok => join(x,y,left(Unit{}),right(ok))
    case True{} False{}: ok => absurd(F.HasAnswer(A.any(x,y)),ok)

def loop(t: Bool,inside: Bool,valid: Bool,r: Maybe<&2,Bool>,done: Safe(valid,r)) ->
  Safe(Bool.pick(Bool,t,Bool.and(inside,valid),True{}),A.walk(t,inside,r)):
  match t:
    case False{}: ok => Unit{}
    case True{}: require(inside,valid,r,done)

def Total(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) -> Type:
  @+at: R.Cursor -> Safe(valid(s,xs,ys,at),A.run(s,xs,ys,at))

def visit(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          child: Total(sub,xs,ys),tail: Total(rest,xs,ys),+i: Nat) ->
  Safe(valid(S.Visit{sub,rest},xs,ys,R.At{i}),A.run(S.Visit{sub,rest},xs,ys,R.At{i})):
  +row = S.row_at(xs,i)
  +used = A.active(row)
  +k : R.Cursor = R.At{R.wide(row,10n)}
  +next : R.Cursor = R.At{R.wide(row,6n)}
  +b = valid(sub,xs,ys,k)
  +c = valid(rest,xs,ys,next)
  +x = A.run(sub,xs,ys,k)
  +y = A.run(rest,xs,ys,next)
  loop(R.nonnegative(i),Nat.is_lt(i,S.rows(xs)),Bool.and(Bool.pick(Bool,used,b,True{}),c),
    A.step(used,x,y),step(used,b,c,x,y,child(k),tail(next)))

def fields(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +row: List<&2,Nat>,tail: Total(s,xs,ys)) ->
  Safe(S.image(s,shape(),arrays(),xs,ys,S.layout_head(shape(),xs,row)),A.run(s,xs,ys,A.head(xs,row))):
  %Equal.sym(S.Value,S.layout_head(shape(),xs,row),R.index(A.head(xs,row)),index(xs,row)) :
    Safe(S.image(s,shape(),arrays(),xs,ys,_),A.run(s,xs,ys,A.head(xs,row)))
  tail(A.head(xs,row))

def query(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          child: Total(sub,xs,ys),tail: Total(rest,xs,ys),+i: Nat) ->
  Safe(valid(S.Query{S.Visit{sub,rest}},xs,ys,R.At{i}),A.run(S.Query{S.Visit{sub,rest}},xs,ys,R.At{i})):
  +row = S.row_at(ys,i)
  +k : R.Cursor = R.At{S.cell(row,1n)}
  +b = valid(sub,xs,ys,k)
  +c = S.image(rest,shape(),arrays(),xs,ys,S.layout_head(shape(),xs,row))
  +x = A.run(sub,xs,ys,k)
  +y = A.run(rest,xs,ys,A.head(xs,row))
  require(Nat.is_lt(i,S.rows(ys)),S.image_row(arrays(),row,+j => b,c),A.decide(row,x,y),
    decide(row,b,c,x,y,child(k),fields(rest,xs,ys,row,tail)))

def total(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,at: R.Cursor) ->
  Safe(valid(s,xs,ys,at),A.run(s,xs,ys,at)):
  match s at:
    case S.Query{S.Visit{+sub,+rest}} R.At{+i}:
      query(sub,rest,xs,ys,+k => total(sub,xs,ys,k),+k => total(rest,xs,ys,k),i)
    case S.Visit{+sub,+rest} R.At{+i}:
      visit(sub,rest,xs,ys,+k => total(sub,xs,ys,k),+k => total(rest,xs,ys,k),i)
    case S.Visit{_,_} R.NoFields{}: ok => Unit{}
    case S.Query{S.Visit{_,_}} R.NoFields{}: ok => absurd(Empty,ok)
    case S.Query{S.Visit{_,_}} R.Outside{}: ok => absurd(Empty,ok)
    case S.Query{S.Query{_}} _: ok => absurd(Empty,ok)
    case S.Query{S.Exhausted{}} _: ok => absurd(Empty,ok)
    case S.Query{S.NoChild{}} _: ok => absurd(Empty,ok)
    case S.Visit{_,_} R.Outside{}: ok => absurd(Empty,ok)
    case S.NoChild{} _: ok => absurd(Empty,ok)
    case S.Exhausted{} _: ok => absurd(Empty,ok)

def answer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: {G.eval(Q.entry(),C.inputs(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}) ->
  (&b:Bool -> {A.result(xs,ys,i) == Some{b} : Maybe<&2,Bool>}):
  F.bit_result(A.result(xs,ys,i),total(A.plan(xs,ys),xs,ys,R.At{i},checked(xs,ys,i,ok)))
