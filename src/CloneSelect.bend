import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./CloneCode.bend as C
import ./CloneRule.bend as Z
import ./CloneLoop.bend as U
import ./CloneEnter.bend as N
import ./CloneBranches.bend as H
import ./CloneStart.bend as V
import ./ImageTypeRule.bend as X
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./Signed.bend as Y

def array(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,d: Nat,+m: Nat) -> X.Reply:
  Z.array(S.Modulo{m},ys,S.row_at(ys,i),d,
    +zs => +j => +e => Z.run(Z.sub(s),S.Modulo{m},1n,xs,zs,D.At{j},e))

def expected(+k: Nat,+sign: Cmp,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +i: Nat,+d: Nat,+m: Nat) -> X.Reply:
  +row = S.row_at(ys,i)
  +decl = S.cell(row,3n)
  +positive = Cmp.is_ge(sign)
  +record = Nat.is_eq(k,8n)
  +enum = Nat.is_eq(k,9n)
  +tuple = Nat.is_eq(k,13n)
  +container = Bool.or(Bool.and(record,positive),Bool.or(Bool.and(enum,positive),tuple))
  +j = Bool.pick(D.Cursor,Bool.and(Bool.or(record,enum),positive),
    Bool.pick(D.Cursor,Nat.is_lt(decl,S.rows(xs)),D.At{D.wide(S.row_at(xs,decl),4n)},D.Outside{}),D.NoFields{})
  +first = Bool.pick(D.Cursor,tuple,D.At{S.cell(row,4n)},j)
  Bool.pick(X.Reply,Nat.is_eq(k,5n),array(s,xs,ys,i,d,m),
    Bool.pick(X.Reply,container,Z.run(s,S.Modulo{m},Z.mode(k),xs,ys,first,d),X.Flagged{False{},ys}))

def other(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  H.other(U.code(s,0n,a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs))

def applied(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,ls: W.Locals,m: Nat) -> U.View:
  H.array(U.code(Z.sub(s),1n,a,xs),other(s,a,xs),N.ready(R.owner(a,xs),i,ls),ys,m)

def paths(k: Nat,sign: Cmp,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,d: Nat,+ls: W.Locals,+m: Nat) -> U.View:
  +p = R.owner(a,xs)
  H.select(k,sign,U.LiveLoop{p,W.Long{i},W.Long{d},W.Flag{False{}},R.state(ys)},applied(s,a,xs,ys,i,ls,m),
    V.view(U.Fields{},s,a,xs,ys,i,ls,m),V.view(U.Variants{},s,a,xs,ys,i,ls,m),V.view(U.Items{},s,a,xs,ys,i,ls,m))

def ArrayPath(+k: Nat,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+d: Nat,+ls: W.Locals,+m: Nat) -> Type:
  @ok: {Nat.is_ne(k,5n) == False{} : Bool} ->
    {applied(s,a,xs,ys,i,ls,m) == U.goal(R.owner(a,xs),i,d,array(s,xs,ys,i,d,m)) : U.View}

# Exactly one optimized branch is taken. A negative declaration skips
# its loop entirely, while tuples load the inline first link.
def choose(+k: Nat,+sign: Cmp,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+ls: W.Locals,+m: Nat,arr: ArrayPath(k,s,a,xs,ys,i,d,ls,m),
           loop: @+b: U.Scan ->
             {V.view(b,s,a,xs,ys,i,ls,m) == U.goal(R.owner(a,xs),i,d,V.result(b,s,xs,ys,i,d,m)) : U.View}) ->
  {paths(k,sign,s,a,xs,ys,i,d,ls,m) == U.goal(R.owner(a,xs),i,d,expected(k,sign,s,xs,ys,i,d,m)) : U.View}:
  match k sign:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: arr({==})
    case 6n _: {==}
    case 7n _: {==}
    case 8n LT{}: {==}
    case 8n EQ{}: loop(U.Fields{})
    case 8n GT{}: loop(U.Fields{})
    case 9n LT{}: {==}
    case 9n EQ{}: loop(U.Variants{})
    case 9n GT{}: loop(U.Variants{})
    case 10n _: {==}
    case 11n _: {==}
    case 12n _: {==}
    case 13n _: loop(U.Items{})
    case 14n+_ _: {==}

def cases(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.cases(U.code(Z.sub(s),1n,a,xs),U.code(s,0n,a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs))

def select(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+m: Nat,+ls: W.Locals,arr: ArrayPath(S.cell(S.row_at(ys,i),0n),s,a,xs,ys,i,d,ls,m),
           ih: U.Loops(s,a,xs,m),+owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           +key: {W.get(ls,1n) == W.Long{i} : W.Slot},+depth: {W.get(ls,2n) == W.Long{d} : W.Slot},
           inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},+length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {U.look(N.run(cases(s,a,xs),N.ready(R.owner(a,xs),i,ls),ys,m)) ==
    U.goal(R.owner(a,xs),i,d,Z.choose(S.Modulo{m},xs,ys,i,d,
      +zs => +j => +e => Z.run(Z.sub(s),S.Modulo{m},1n,xs,zs,D.At{j},e),
      +mode => +zs => +at => Z.run(s,S.Modulo{m},mode,xs,zs,at,d))) : U.View}:
  +p = R.owner(a,xs)
  +r = S.row_at(ys,i)
  +k = S.cell(r,0n)
  +sign = Y.compare(S.cell(r,3n),0n)
  +end = expected(k,sign,s,xs,ys,i,d,m)
  +child = U.code(Z.sub(s),1n,a,xs)
  +f = U.code(s,0n,a,xs)
  +g = U.code(s,1n,a,xs)
  +h = U.code(s,2n,a,xs)
  +base = N.ready(p,i,ls)
  +v = U.look(N.run(cases(s,a,xs),base,ys,m))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {v == U.goal(p,i,d,Bool.pick(X.Reply,_,end,X.Failed{})) : U.View}
  %Equal.sym(U.View,v,H.raw(child,f,g,h,base,ys,i,m,W.get(ls,0n),W.get(ls,1n),W.get(ls,2n)),
    H.evaluate(a,xs,ys,ls,i,m,child,f,g,h)) : {_ == U.goal(p,i,d,end) : U.View}
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {H.raw(child,f,g,h,base,ys,i,m,_,W.get(ls,1n),W.get(ls,2n)) == U.goal(p,i,d,end) : U.View}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {H.raw(child,f,g,h,base,ys,i,m,p,_,W.get(ls,2n)) == U.goal(p,i,d,end) : U.View}
  %Equal.sym(W.Slot,W.get(ls,2n),W.Long{d},depth) :
    {H.raw(child,f,g,h,base,ys,i,m,p,W.Long{i},_) == U.goal(p,i,d,end) : U.View}
  choose(k,sign,s,a,xs,ys,i,d,ls,m,arr,+b => V.execute(b,s,a,xs,ys,i,d,ls,m,ih,owner,key,depth,length))
