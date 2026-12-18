import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./ImageCheck.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeTotal.bend as U
import ./ImageGraph.bend as H
import ./ImageRule.bend as I
import ./ImageAgreement.bend as P
import ./ImageMeaning.bend as M

# A field may be padding, in which case there is no obligation
# for its type key. Every nonnegative cursor still reads a real row.
def loaded(+x: G.Expr,n: Nat,+e: G.Env,r: S.Value,+v: S.Value) -> S.Value:
  pad = S.binary(S.BitAnd{64n},S.Exact{},S.member(v,1n),S.power(19n))
  active = S.binary(S.Eq{},S.Exact{},pad,S.word(0n))
  hit = M.test(active,P.upper(S.Exact{},x,r,S.widen32(S.member(v,10n)),G.Bind{N.image_row(),v,e}))
  +advance = S.seq(v,S.widen32(S.member(v,6n)))
  S.choose(S.seq(v,hit),S.seq(v,S.bit(True{})),
    S.seq(advance,P.walk(S.Exact{},n,x,G.Bind{N.image_cursor(),advance,e})))

def turn(x: G.Expr,n: Nat,e: G.Env,+r: S.Value,+i: S.Value) -> S.Value:
  +v = S.apply(~S.index,S.member(r,4n),i)
  S.choose(S.binary(S.SignedGe{},S.Exact{},i,S.word(0n)),loaded(x,n,e,r,v),S.bit(False{}))

def pair(+b: Bool,+x: S.Value,+y: S.Value,+u: S.Value,+v: S.Value,
         same: @ok: {b == True{} : Bool} -> {x == y : S.Value},more: {u == v : S.Value}) ->
  {S.choose(M.test(S.bit(b),x),S.bit(True{}),u) == S.choose(M.test(S.bit(b),y),S.bit(True{}),v) : S.Value}:
  match b:
    case True{}:
      %same({==}) :
        {S.choose(M.test(S.bit(True{}),x),S.bit(True{}),u) == S.choose(M.test(S.bit(True{}),_),S.bit(True{}),v) : S.Value}
      %more :
        {S.choose(M.test(S.bit(True{}),x),S.bit(True{}),u) == S.choose(M.test(S.bit(True{}),x),S.bit(True{}),_) : S.Value}
      {==}
    case False{}: more

def step(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +n: Nat,+x: G.Expr,+y: G.Expr,+e: G.Env,+row: List<&2,Nat>,child: C.Calls(sub,xs,ys,x,y),
         tail: C.Paths(rest,xs,ys,n,x,y),r: {G.lookup(e,N.image_owner()) == P.owner(xs,ys) : S.Value},
         ok: {Bool.pick(Bool,I.active(row),H.valid(sub,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         next: {H.valid(rest,xs,ys,D.At{D.wide(row,6n)}) == True{} : Bool}) ->
  {loaded(x,n,e,P.owner(xs,ys),S.Good{S.Row{row}}) ==
   loaded(y,n,e,P.owner(xs,ys),S.Good{S.Row{row}}) : S.Value}:
  +k = D.wide(row,10n)
  +j = D.wide(row,6n)
  +owner = P.owner(xs,ys)
  +env : G.Env = G.Bind{N.image_row(),S.Good{S.Row{row}},e}
  +after : G.Env = G.Bind{N.image_cursor(),S.word(j),e}
  pair(I.active(row),P.upper(S.Exact{},x,owner,S.word(k),env),P.upper(S.Exact{},y,owner,S.word(k),env),
    P.walk(S.Exact{},n,x,after),P.walk(S.Exact{},n,y,after),
    yes => child(k,env,(%yes : {Bool.pick(Bool,_,H.valid(sub,xs,ys,D.At{k}),True{}) == True{} : Bool} ok)),
    tail(D.At{j},after,next,r,{==}))

def row(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
        +n: Nat,+x: G.Expr,+y: G.Expr,+e: G.Env,+i: Nat,+sign: Bool,
        child: C.Calls(sub,xs,ys,x,y),tail: C.Paths(rest,xs,ys,n,x,y),
        r: {G.lookup(e,N.image_owner()) == P.owner(xs,ys) : S.Value},
        +ok: {Bool.pick(Bool,sign,Bool.and(Nat.is_lt(i,S.rows(xs)),
             Bool.and(Bool.pick(Bool,I.active(S.row_at(xs,i)),
               H.valid(sub,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)}),True{}),
               H.valid(rest,xs,ys,D.At{D.wide(S.row_at(xs,i),6n)}))),True{}) == True{} : Bool}) ->
  {S.choose(S.bit(sign),loaded(x,n,e,P.owner(xs,ys),S.within(Nat.is_lt(i,S.rows(xs)),S.Good{S.Row{S.row_at(xs,i)}})),S.bit(False{})) ==
   S.choose(S.bit(sign),loaded(y,n,e,P.owner(xs,ys),S.within(Nat.is_lt(i,S.rows(xs)),S.Good{S.Row{S.row_at(xs,i)}})),S.bit(False{})) : S.Value}:
  match sign:
    case False{}: {==}
    case True{}:
      +v = S.row_at(xs,i)
      +inside = Nat.is_lt(i,S.rows(xs))
      +a = Bool.pick(Bool,I.active(v),H.valid(sub,xs,ys,D.At{D.wide(v,10n)}),True{})
      +b = H.valid(rest,xs,ys,D.At{D.wide(v,6n)})
      +both = U.right(inside,Bool.and(a,b),ok)
      %Equal.sym(Bool,inside,True{},U.left(inside,Bool.and(a,b),ok)) :
        {loaded(x,n,e,P.owner(xs,ys),S.within(_,S.Good{S.Row{v}})) ==
         loaded(y,n,e,P.owner(xs,ys),S.within(_,S.Good{S.Row{v}})) : S.Value}
      step(sub,rest,xs,ys,n,x,y,e,v,child,tail,r,U.left(a,b,both),U.right(a,b,both))

def cursor(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +n: Nat,+x: G.Expr,+y: G.Expr,+e: G.Env,+at: D.Cursor,child: C.Calls(sub,xs,ys,x,y),
           tail: C.Paths(rest,xs,ys,n,x,y),r: {G.lookup(e,N.image_owner()) == P.owner(xs,ys) : S.Value},
           ok: {H.valid(S.Visit{sub,rest},xs,ys,at) == True{} : Bool}) ->
  {turn(x,n,e,P.owner(xs,ys),D.index(at)) == turn(y,n,e,P.owner(xs,ys),D.index(at)) : S.Value}:
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: {==}
    case D.At{+i}: row(sub,rest,xs,ys,n,x,y,e,i,D.nonnegative(i),child,tail,r,ok)

def scan(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +n: Nat,+x: G.Expr,+y: G.Expr,child: C.Calls(sub,xs,ys,x,y),
         tail: C.Paths(rest,xs,ys,n,x,y)) ->
  C.Paths(S.Visit{sub,rest},xs,ys,1n+n,x,y):
  +at => +env => ok => +r => k =>
    +p : S.Policy = S.Exact{}
    +a = G.lookup(env,N.image_owner())
    +b = G.lookup(env,N.image_cursor())
    +owner = P.owner(xs,ys)
    %Equal.sym(P.Path(),P.walk(p,1n+n,x),P.turn(P.upper(p,x),P.walk(p,n,x)),P.link(p,n,x)) :
      {_(env) == P.walk(p,1n+n,y,env) : S.Value}
    %Equal.sym(P.Path(),P.walk(p,1n+n,y),P.turn(P.upper(p,y),P.walk(p,n,y)),P.link(p,n,y)) :
      {turn(x,n,env,a,b) == _(env) : S.Value}
    %Equal.sym(S.Value,a,owner,r) : {turn(x,n,env,_,b) == turn(y,n,env,_,b) : S.Value}
    %Equal.sym(S.Value,b,D.index(at),k) : {turn(x,n,env,owner,_) == turn(y,n,env,owner,_) : S.Value}
    cursor(sub,rest,xs,ys,n,x,y,env,at,child,tail,r,ok)
