import Base
import ./SizeClass.bend as T
import ./Signed.bend as Z
import ./RegionCases.bend as H
import ./RegionCache.bend as E
import ./RegionEnter.bend as N
import ./RegionStart.bend as V
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./RegionRule.bend as D
import ./SizeReturn.bend as R
import ./SizeLive.bend as L
import ./CodeSplit.bend as A

def body(+fields: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) -> W.Code:
  A.after(1n,C.branch(C.image(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    U.code(fields,0n,a,xs),U.code(fields,1n,a,xs),U.code(fields,2n,a,xs)))

# Compare the tests chosen by the optimizer with the direct query.
# The array test stops at the first matching representation.
def array(+n: Nat,+p: W.Slot,+i: Nat,+ys: List<&2,List<&2,Nat>>) ->
  {H.array(n,L.LiveSize{p,W.Long{i},W.Long{0n},R.state(ys)},L.LiveSize{p,W.Long{i},W.Long{1n},R.state(ys)}) ==
   U.goal(p,i,E.Width{D.array(n),ys}) : L.View}:
  match n:
    case 0n: {==}
    case 1n: {==}
    case 2n: {==}
    case 3n+_: {==}

def expected(+k: Nat,+sign: Cmp,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +i: Nat,+m: Nat) -> E.Reply:
  +row = S.row_at(ys,i)
  +d = S.cell(row,3n)
  +positive = Cmp.is_ge(sign)
  +record = Nat.is_eq(k,8n)
  +enum = Nat.is_eq(k,9n)
  +tuple = Nat.is_eq(k,13n)
  +container = Bool.or(Bool.and(record,positive),Bool.or(tuple,Bool.and(enum,positive)))
  +j = Bool.pick(T.Cursor,Bool.and(Bool.or(record,enum),positive),
    Bool.pick(T.Cursor,Nat.is_lt(d,S.rows(xs)),T.At{T.wide(S.row_at(xs,d),4n)},T.Outside{}),T.NoFields{})
  +first = Bool.pick(T.Cursor,tuple,T.At{S.cell(row,4n)},j)
  Bool.pick(E.Reply,Nat.is_eq(k,5n),E.Width{D.array(S.cell(row,9n)),ys},
    Bool.pick(E.Reply,container,D.run(s,S.Modulo{m},D.mode(k),xs,ys,first,0n),E.Width{0n,ys}))

def paths(k: Nat,sign: Cmp,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat) -> L.View:
  +p = R.owner(a,xs)
  +zero : L.View = L.LiveSize{p,W.Long{i},W.Long{0n},R.state(ys)}
  +one : L.View = L.LiveSize{p,W.Long{i},W.Long{1n},R.state(ys)}
  H.select(k,sign,zero,H.array(S.cell(S.row_at(ys,i),9n),zero,one),
    V.view(U.Fields{},s,a,xs,ys,i,ls,m),V.view(U.Items{},s,a,xs,ys,i,ls,m),V.view(U.Variants{},s,a,xs,ys,i,ls,m))

def choose(+k: Nat,+sign: Cmp,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+ls: W.Locals,+m: Nat,loop: @+b: U.Scan ->
             {V.view(b,s,a,xs,ys,i,ls,m) == U.goal(R.owner(a,xs),i,V.result(b,s,xs,ys,i,m)) : L.View}) ->
  {paths(k,sign,s,a,xs,ys,i,ls,m) == U.goal(R.owner(a,xs),i,expected(k,sign,s,xs,ys,i,m)) : L.View}:
  match k sign:
    case 0n _: {==}
    case 1n _: {==}
    case 2n _: {==}
    case 3n _: {==}
    case 4n _: {==}
    case 5n _: array(S.cell(S.row_at(ys,i),9n),R.owner(a,xs),i,ys)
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

def select(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+m: Nat,+ls: W.Locals,ih: U.Loops(s,a,xs,m),
           +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +zero: {W.get(ls,3n) == W.Long{0n} : W.Slot},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {L.look(N.run(C.cases(U.code(s,0n,a,xs),U.code(s,1n,a,xs),U.code(s,2n,a,xs)),N.ready(R.owner(a,xs),i,ls),ys,m)) ==
    U.goal(R.owner(a,xs),i,D.choose(xs,ys,i,+mode => +zs => +at => D.run(s,S.Modulo{m},mode,xs,zs,at,0n))) : L.View}:
  +p = R.owner(a,xs)
  +r = S.row_at(ys,i)
  +k = S.cell(r,0n)
  +sign = Z.compare(S.cell(r,3n),0n)
  +end = expected(k,sign,s,xs,ys,i,m)
  +f = U.code(s,0n,a,xs)
  +g = U.code(s,1n,a,xs)
  +h = U.code(s,2n,a,xs)
  +base = N.ready(p,i,ls)
  +v = L.look(N.run(C.cases(f,g,h),base,ys,m))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},inside) :
    {v == U.goal(p,i,Bool.pick(E.Reply,_,end,E.Failed{})) : L.View}
  %Equal.sym(L.View,v,H.raw(f,g,h,base,ys,i,m,W.get(ls,0n),W.get(ls,1n),W.get(ls,3n)),
    H.evaluate(a,xs,ys,ls,i,m,f,g,h)) : {_ == U.goal(p,i,end) : L.View}
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) :
    {H.raw(f,g,h,base,ys,i,m,_,W.get(ls,1n),W.get(ls,3n)) == U.goal(p,i,end) : L.View}
  %Equal.sym(W.Slot,W.get(ls,1n),W.Long{i},key) :
    {H.raw(f,g,h,base,ys,i,m,p,_,W.get(ls,3n)) == U.goal(p,i,end) : L.View}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Long{0n},zero) :
    {H.raw(f,g,h,base,ys,i,m,p,W.Long{i},_) == U.goal(p,i,end) : L.View}
  choose(k,sign,s,a,xs,ys,i,ls,m,+b => V.execute(b,s,a,xs,ys,i,ls,m,ih,owner,key,zero,length))

law execute:
  for +fields: S.Schedule
  for +a: R.ABI
  for +xs: List<&2,List<&2,Nat>>
  for +ys: List<&2,List<&2,Nat>>
  for +i: Nat
  for +m: Nat
  for +ls: W.Locals
  for ih: U.Loops(fields,a,xs,m)
  for +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}
  for +key: {W.get(ls,1n) == W.Long{i} : W.Slot}
  for +zero: {W.get(ls,3n) == W.Long{0n} : W.Slot}
  for +inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}
  for +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}
  {L.look(W.leave(W.exec(body(fields,a,xs),R.start(ls,ys),m))) ==
    U.goal(R.owner(a,xs),i,D.choose(xs,ys,i,+mode => +zs => +at => D.run(fields,S.Modulo{m},mode,xs,zs,at,0n))) : L.View}

def execute(fields,a,xs,ys,i,m,ls,ih,owner,key,zero,inside,length):
  +c = C.cases(U.code(fields,0n,a,xs),U.code(fields,1n,a,xs),U.code(fields,2n,a,xs))
  +p = R.owner(a,xs)
  +result = D.choose(xs,ys,i,+mode => +zs => +at => D.run(fields,S.Modulo{m},mode,xs,zs,at,0n))
  +ok : {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} =
    %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),length) : {Nat.is_lt(i,_) == True{} : Bool} inside
  L.use(W.leave(W.exec(body(fields,a,xs),R.start(ls,ys),m)),N.run(c,N.ready(p,i,ls),ys,m),U.goal(p,i,result),
    N.prepare(a,xs,ys,ls,m,c,i,owner,key,inside),
    select(fields,a,xs,ys,i,m,ls,ih,owner,key,zero,ok,length))
