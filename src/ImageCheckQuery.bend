import Base
import ./Signed.bend as Z
import ./Bits.bend as B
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

# Only an array with a stored element calls the direct child. Other
# kinds can search fields, using the declaration's first link.
def When(+ok: Bool,+x: S.Value,+y: S.Value) -> Type:
  @yes: {ok == True{} : Bool} -> {x == y : S.Value}

def either(+a: Bool,+b: Bool,+c: Bool,+u: Bool,+x: S.Value,+y: S.Value,
           same: When(u,x,y),ok: {Bool.or(Bool.or(a,Bool.and(b,c)),u) == True{} : Bool}) ->
  {M.either(M.either(S.bit(a),M.test(S.bit(b),S.bit(c))),x) ==
   M.either(M.either(S.bit(a),M.test(S.bit(b),S.bit(c))),y) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} True{} False{}:
      %same(ok) : {M.either(S.bit(False{}),x) == M.either(S.bit(False{}),_) : S.Value}
      {==}
    case False{} False{} _:
      %same(ok) : {M.either(S.bit(False{}),x) == M.either(S.bit(False{}),_) : S.Value}
      {==}

def choose(+tag: Bool,+mode: Nat,+n: Nat,+a: Bool,+b: Bool,+x: S.Value,+y: S.Value,+v: S.Value,+w: S.Value,
           child: When(a,x,y),tail: When(b,v,w),
           ok: {Bool.pick(Bool,tag,Bool.or(I.open(mode,n),a),b) == True{} : Bool}) ->
  {S.choose(S.bit(tag),M.array(mode,n,x),v) == S.choose(S.bit(tag),M.array(mode,n,y),w) : S.Value}:
  match tag:
    case True{}: either(Nat.is_eq(mode,1n),Nat.is_eq(mode,2n),Cmp.is_lt(Z.compare(n,0n)),a,x,y,child,ok)
    case False{}: tail(ok)

def prefix(+row: List<&2,Nat>,tail: S.Value) -> S.Value:
  +k = S.cell(row,0n)
  flag = Nat.is_ne(B.single(31n,S.cell(row,5n)),0n)
  S.choose(M.test(S.bit(Nat.is_eq(k,9n)),S.bit(flag)),S.bit(True{}),
    S.choose(S.bit(Nat.is_eq(k,3n)),S.bit(Nat.is_ne(S.cell(row,10n),0n)),
      S.choose(S.bit(Nat.is_eq(k,7n)),S.bit(Nat.is_eq(S.cell(row,11n),0n)),tail)))

def decide(+row: List<&2,Nat>,+a: Bool,+b: Bool,+x: S.Value,+y: S.Value,+v: S.Value,+w: S.Value,
           child: When(a,x,y),tail: When(b,v,w),
           ok: {S.image_row(H.arrays(),row,+k => a,b) == True{} : Bool}) ->
  {M.decision(row,x,v) == M.decision(row,y,w) : S.Value}:
  %choose(Nat.is_eq(S.cell(row,0n),5n),S.cell(row,9n),S.cell(row,2n),a,b,x,y,v,w,child,tail,ok) :
    {M.decision(row,x,v) == prefix(row,_) : S.Value}
  {==}

def scan(x: G.Expr,n: Nat,e: G.Env,+j: S.Value) -> S.Value:
  S.seq(j,P.walk(S.Exact{},n,x,G.Bind{N.image_cursor(),j,G.Bind{N.image_cursor(),S.boundary(True{},0n),e}}))

def fields(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,
           +x: G.Expr,+y: G.Expr,+e: G.Env,+row: List<&2,Nat>,tail: C.Paths(s,xs,ys,n,x,y),
           r: {G.lookup(e,N.image_owner()) == P.owner(xs,ys) : S.Value}) ->
  When(S.image(s,H.shape(),H.arrays(),xs,ys,S.layout_head(H.shape(),xs,row)),
    scan(x,n,e,M.cursor(xs,S.cell(row,0n),S.cell(row,3n))),scan(y,n,e,M.cursor(xs,S.cell(row,0n),S.cell(row,3n)))):
  +j = I.head(xs,row)
  +d = D.index(j)
  +v = M.cursor(xs,S.cell(row,0n),S.cell(row,3n))
  %Equal.sym(S.Value,S.layout_head(H.shape(),xs,row),d,H.index(xs,row)) :
    When(S.image(s,H.shape(),H.arrays(),xs,ys,_),scan(x,n,e,v),scan(y,n,e,v))
  %Equal.sym(S.Value,v,d,M.first(xs,S.cell(row,0n),S.cell(row,3n))) :
    When(H.valid(s,xs,ys,j),scan(x,n,e,_),scan(y,n,e,_))
  ok =>
    +env : G.Env = G.Bind{N.image_cursor(),d,G.Bind{N.image_cursor(),S.boundary(True{},0n),e}}
    %tail(j,env,ok,r,{==}) : {scan(x,n,e,d) == S.seq(d,_) : S.Value}
    {==}

def begin(+x: G.Expr,n: Nat,+env: G.Env,+r: S.Value,+i: Nat,+row: S.Value) -> S.Value:
  +e : G.Env = G.Bind{N.image_type(),row,
    G.Bind{N.image_id(),S.word(i),G.Bind{N.image_owner(),r,env}}}
  +k = S.member(row,0n)
  +d = S.member(row,3n)
  +m = S.member(row,9n)
  flag = M.nz(S.binary(S.BitAnd{64n},S.Exact{},S.member(row,5n),S.power(31n)))
  open = M.either(M.eq(m,1n),M.test(M.eq(m,2n),S.binary(S.SignedLt{},S.Exact{},S.member(row,2n),S.word(0n))))
  guard = M.test(M.either(M.eq(k,8n),M.eq(k,9n)),S.binary(S.SignedGe{},S.Exact{},d,S.word(0n)))
  first = S.widen32(S.apply(~S.column,S.member(r,4n),S.apply(~S.pair,d,S.word(4n))))
  S.seq(row,S.choose(M.test(M.eq(k,9n),flag),S.bit(True{}),
    S.choose(M.eq(k,3n),M.nz(S.member(row,10n)),
      S.choose(M.eq(k,7n),M.eq(S.member(row,11n),0n),
        S.choose(M.eq(k,5n),M.either(open,P.upper(S.Exact{},x,r,S.member(row,1n),e)),
          scan(x,n,e,S.choose(guard,first,S.boundary(True{},0n))))))))

def enter(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +n: Nat,+x: G.Expr,+y: G.Expr,child: C.Calls(sub,xs,ys,x,y),
          tail: C.Paths(rest,xs,ys,n,x,y),+i: Nat,+env: G.Env,
          +ok: {H.valid(S.Query{S.Visit{sub,rest}},xs,ys,D.At{i}) == True{} : Bool}) ->
  {P.extend(P.upper(S.Exact{},x),P.walk(S.Exact{},n,x),P.owner(xs,ys),S.word(i),env) ==
   P.extend(P.upper(S.Exact{},y),P.walk(S.Exact{},n,y),P.owner(xs,ys),S.word(i),env) : S.Value}:
  +r = P.owner(xs,ys)
  +row = S.row_at(ys,i)
  +k = S.cell(row,1n)
  +a = H.valid(sub,xs,ys,D.At{k})
  +b = S.image(rest,H.shape(),H.arrays(),xs,ys,S.layout_head(H.shape(),xs,row))
  +inside = Nat.is_lt(i,S.rows(ys))
  +valid = S.image_row(H.arrays(),row,+v => a,b)
  +e : G.Env = G.Bind{N.image_type(),S.Good{S.Row{row}},
    G.Bind{N.image_id(),S.word(i),G.Bind{N.image_owner(),r,env}}}
  +j = M.cursor(xs,S.cell(row,0n),S.cell(row,3n))
  %Equal.sym(Bool,inside,True{},U.left(inside,valid,ok)) :
    {begin(x,n,env,r,i,S.within(_,S.Good{S.Row{row}})) ==
     begin(y,n,env,r,i,S.within(_,S.Good{S.Row{row}})) : S.Value}
  decide(row,a,b,P.upper(S.Exact{},x,r,S.word(k),e),P.upper(S.Exact{},y,r,S.word(k),e),
    scan(x,n,e,j),scan(y,n,e,j),yes => child(k,e,yes),fields(rest,xs,ys,n,x,y,e,row,tail,{==}),U.right(inside,valid,ok))

def query(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +n: Nat,+x: G.Expr,+y: G.Expr,child: C.Calls(sub,xs,ys,C.marked(x),y),
          tail: C.Paths(rest,xs,ys,n,C.marked(x),y)) ->
  C.Calls(S.Query{S.Visit{sub,rest}},xs,ys,
    G.Block{G.plug(C.body(),n,x)},G.Block{G.plug(P.body(N.image()),n,y)}):
  +i => +env => ok =>
    +p : S.Policy = S.Exact{}
    +r = P.owner(xs,ys)
    +k = S.word(i)
    +a : G.Expr = G.Block{G.plug(C.body(),n,x)}
    +b : G.Expr = G.Block{G.plug(P.body(N.image()),n,y)}
    +guard = C.marked(x)
    %Equal.sym(P.Query(),P.upper(p,a),P.extend(P.upper(p,guard),P.walk(p,n,guard)),C.region(n,x)) :
      {_(r,k,env) == P.upper(p,b,r,k,env) : S.Value}
    %Equal.sym(P.Query(),P.upper(p,b),P.extend(P.upper(p,y),P.walk(p,n,y)),P.region(p,n,y)) :
      {P.extend(P.upper(p,guard),P.walk(p,n,guard),r,k,env) == _(r,k,env) : S.Value}
    enter(sub,rest,xs,ys,n,guard,y,child,tail,i,env,ok)
