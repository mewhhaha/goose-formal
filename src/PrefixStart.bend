import Base
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as N
import ./PrefixCode.bend as C
import ./PrefixLoop.bend as U
import ./PrefixOpen.bend as O
import ./PrefixRule.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# What the setter sees once the block of the query is left.
def seen(f: W.Flow) -> L.View:
  L.look(W.leave(f))

def kept(+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+p: W.Slot,+i: Nat,+b: Bool,
         rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         bit: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {L.live(ls,R.state(ys)) == N.goal(p,i,X.Flagged{b,ys}) : L.View}:
  +st = R.state(ys)
  %rec : {L.live(ls,st) == L.LiveSize{_,W.Long{i},W.Flag{b},st} : L.View}
  %key : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),_,W.Flag{b},st} : L.View}
  %bit : {L.live(ls,st) == L.LiveSize{W.get(ls,0n),W.get(ls,1n),_,st} : L.View}
  {==}

# A finished scan is not a jump, so leaving more blocks keeps it.
def left(+p: W.Slot,+i: Nat,+r: X.Reply,+f: W.Flow,ok: L.Holds(N.goal(p,i,r),f)) ->
  {seen(F.path(W.leave(f))) == N.goal(p,i,r) : L.View}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {seen(F.path(W.leave(_))) == L.SizeStop{} : L.View}
      {==}
    case X.Flagged{+b,+ys}:
      (same,rec,key,bit) = ok
      +out = N.goal(p,i,X.Flagged{b,ys})
      %Equal.sym(W.Flow,f,R.start(L.frame(f),ys),same) : {seen(F.path(W.leave(_))) == out : L.View}
      kept(L.frame(f),ys,p,i,b,rec,key,bit)

def body(+ys: List<&2,List<&2,Nat>>,order: Cmp,struct: Bool,enum: Bool,decl: Cmp,
         r: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,Cmp.is_lt(order),
    Bool.pick(X.Reply,Bool.or(struct,enum),Bool.pick(X.Reply,Cmp.is_lt(decl),r,X.Failed{}),X.Flagged{False{},ys}),X.Failed{})

def choose(+p: W.Slot,+i: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+order: Cmp,+struct: Bool,+enum: Bool,+decl: Cmp,
           +f: W.Flow,+r: X.Reply,rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},ok: L.Holds(N.goal(p,i,r),f)) ->
  {seen(O.within(order,O.kinds(struct,enum,R.start(O.typed(p,i,ls),ys),F.path(W.leave(O.within(decl,f)))))) ==
    N.goal(p,i,body(ys,order,struct,enum,decl,r)) : L.View}:
  match order struct enum decl:
    case EQ{} _ _ _: {==}
    case GT{} _ _ _: {==}
    case LT{} False{} False{} _: kept(O.typed(p,i,ls),ys,p,i,False{},rec,key,bit)
    case LT{} True{} _ LT{}: left(p,i,r,f,ok)
    case LT{} True{} _ EQ{}: {==}
    case LT{} True{} _ GT{}: {==}
    case LT{} False{} True{} LT{}: left(p,i,r,f,ok)
    case LT{} False{} True{} EQ{}: {==}
    case LT{} False{} True{} GT{}: {==}

# The scan starts at the first member, with the locals set up for it.
def scanned(+ops: W.Code,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
            count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},walk: U.Walks(ops,s,a,xs,m)) ->
  {L.look(W.exec(C.scan(ops),R.start(O.noded(R.owner(a,xs),i,O.declaration(ys,i),O.link(xs,O.declaration(ys,i)),ls),ys),m)) ==
    N.goal(R.owner(a,xs),i,P.run(s,S.Modulo{m},xs,ys,D.At{S.link(True{},O.link(xs,O.declaration(ys,i)))})) : L.View}:
  +d = O.declaration(ys,i)
  +j = O.link(xs,d)
  +base = O.noded(R.owner(a,xs),i,d,j,ls)
  +f = W.exec(ops,R.start(base,ys),m)
  Equal.trans(L.View,L.look(W.exec(C.scan(ops),R.start(base,ys),m)),U.view(f),
    N.goal(R.owner(a,xs),i,P.run(s,S.Modulo{m},xs,ys,D.At{S.link(True{},j)})),
    U.labels(f,m),walk(ys,i,j,base,count,rec,key,bit,{==},{==}))

def look(+f: W.Flow) -> {seen(f) == seen(F.path(f)) : L.View}:
  match f:
    case W.Fork{True{},l,r}: look(l)
    case W.Fork{False{},l,r}: look(r)
    case W.Run{ls,s,st}: {==}
    case W.Trap{}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{v,st}: {==}

def opened(+ops: W.Code,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+ls: W.Locals,+m: Nat,
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           +rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},walk: U.Walks(ops,s,a,xs,m)) ->
  {seen(F.path(W.exec(O.code(ops),R.start(ls,ys),m))) ==
    N.goal(R.owner(a,xs),i,body(ys,Nat.cmp(i,S.rows(R.initial(a))),
      Nat.is_eq(O.kind(ys,i),8n),Nat.is_eq(O.kind(ys,i),9n),Nat.cmp(O.declaration(ys,i),S.rows(xs)),
      P.run(s,S.Modulo{m},xs,ys,D.At{S.link(True{},O.link(xs,O.declaration(ys,i)))}))) : L.View}:
  +p = R.owner(a,xs)
  +order = Nat.cmp(i,S.rows(R.initial(a)))
  +k = Nat.is_eq(O.kind(ys,i),8n)
  +e = Nat.is_eq(O.kind(ys,i),9n)
  +d = O.declaration(ys,i)
  +decl = Nat.cmp(d,S.rows(xs))
  +r = P.run(s,S.Modulo{m},xs,ys,D.At{S.link(True{},O.link(xs,d))})
  +out = N.goal(p,i,body(ys,order,k,e,decl,r))
  +none = R.start(O.typed(p,i,ls),ys)
  +rest = O.record(ops,p,i,ls,ys,p,m)
  +f = W.exec(C.scan(ops),R.start(O.noded(p,i,d,O.link(xs,d),ls),ys),m)
  +u = O.within(decl,F.path(f))
  %Equal.sym(W.Flow,F.path(W.exec(O.code(ops),R.start(ls,ys),m)),O.within(order,O.kinds(k,e,none,F.path(W.leave(rest)))),
    O.load(ops,a,xs,ys,i,ls,m,rec,key)) : {seen(_) == out : L.View}
  %Equal.sym(W.Flow,F.path(W.leave(rest)),F.path(W.leave(u)),F.leave(rest,u,O.first(ops,a,xs,ys,i,ls,m))) :
    {seen(O.within(order,O.kinds(k,e,none,_))) == out : L.View}
  choose(p,i,ls,ys,order,k,e,decl,F.path(f),r,rec,key,bit,
    L.evidence(f,N.goal(p,i,r),scanned(ops,s,a,xs,ys,i,ls,m,count,rec,key,bit,walk)))
