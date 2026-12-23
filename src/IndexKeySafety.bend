import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./Guard.bend as G
import ./GuardedPath.bend as H
import ./ChildWalk.bend as U
import ./WideCast.bend as L
import ./IndexKey.bend as K

# A node on the checked chain stays on the chain. Both walks stop at
# such a node, so the caller may read the row and follow its link.
def Keep(n: Nat, xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, v: S.Value) -> Type:
  match v:
    case S.Good{S.Word{j}}: A.Truth(U.valid(n,xs,ys,j))
    case _: Empty

def more(+neg: Bool, +inside: Bool, +typed: Bool, +r: Bool, +s: Bool,
         ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(typed,r)))), f: A.Truth(r) -> A.Truth(s)) ->
  A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(typed,s)))):
  match neg inside typed:
    case True{} _ _: Unit{}
    case False{} False{} _: match ok:
    case False{} True{} False{}: match ok:
    case False{} True{} True{}: f(ok)

def child(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  S.child_valid(S.DirectChild{},ys,D.wide(D.value(xs,i,10n)))

def longer(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, ok: A.Truth(U.valid(n,xs,ys,i))) ->
  A.Truth(U.valid(1n+n,xs,ys,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = L.link(xs,i)
      more(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),child(xs,ys,i),U.valid(k,xs,ys,j),U.valid(1n+k,xs,ys,j),
        ok,rest => longer(k,xs,ys,j,rest))

def raised(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, v: S.Value, ok: Keep(n,xs,ys,v)) -> Keep(1n+n,xs,ys,v):
  match v:
    case S.Fault{}: match ok:
    case S.Good{S.Word{j}}: longer(n,xs,ys,j,ok)
    case S.Good{S.Bit{_}}: match ok:
    case S.Good{S.Limit{_,_}}: match ok:
    case S.Good{S.Power{_}}: match ok:
    case S.Good{S.Flags{_}}: match ok:
    case S.Good{S.Int{_,_}}: match ok:
    case S.Good{S.Float{_,_}}: match ok:
    case S.Good{S.View{_,_,_}}: match ok:
    case S.Good{S.Pair{_,_}}: match ok:
    case S.Good{S.Buffer{_,_}}: match ok:
    case S.Good{S.Table{_}}: match ok:
    case S.Good{S.Row{_}}: match ok:
    case S.Good{S.PendingRow{_}}: match ok:
    case S.Good{S.EmptyRecord{}}: match ok:
    case S.Good{S.Field{_,_,_}}: match ok:

def decided(+dn: Bool, +sn: Bool, +di: Bool, +si: Bool, +a: Bool, +b: Bool, +wide: Bool, +i: Nat, +v: S.Value,
            +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            dst: A.Truth(Bool.or(dn,di)), src: A.Truth(Bool.or(sn,si)), here: Keep(n,xs,ys,S.word(i)), next: Keep(n,xs,ys,v)) ->
  Keep(n,xs,ys,L.decide(dn,sn,di,si,a,b,wide,i,v)):
  match dn sn di si a b wide:
    case True{} _ _ _ _ _ _: here
    case False{} True{} _ _ _ _ _: here
    case False{} False{} False{} _ _ _ _: match dst:
    case False{} False{} True{} False{} _ _ _: match src:
    case False{} False{} True{} True{} False{} _ _: here
    case False{} False{} True{} True{} True{} False{} _: here
    case False{} False{} True{} True{} True{} True{} False{}: here
    case False{} False{} True{} True{} True{} True{} True{}: next

def descend(+cast: Bool, +neg: Bool, +inside: Bool, +dst: Nat, +src: Nat, +i: Nat, +v: S.Value,
            +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            allow: A.Truth(U.known(ys,dst)), ok: A.Truth(Bool.or(neg,Bool.and(inside,U.known(ys,src)))),
            here: Keep(n,xs,ys,S.word(i)), next: Keep(n,xs,ys,v)) ->
  Keep(n,xs,ys,L.step(False{},True{},cast,neg,inside,i,L.types(ys,dst,src,i,v))):
  match cast neg inside:
    case False{} _ _: here
    case True{} True{} _: here
    case True{} False{} False{}: match ok:
    case True{} False{} True{}:
      +d = D.wide(dst)
      +s = D.wide(src)
      decided(Cmp.is_lt(Z.compare32(dst,0n)),Cmp.is_lt(Z.compare32(src,0n)),Nat.is_lt(d,S.rows(ys)),Nat.is_lt(s,S.rows(ys)),
        Nat.is_eq(D.value(ys,d,0n),3n),Nat.is_eq(D.value(ys,s,0n),3n),L.cast(ys,d,s),i,v,n,xs,ys,allow,ok,here,next)

def advance(+neg: Bool, +inside: Bool, +typed: Bool, +rest: Bool, +i: Nat, +v: S.Value,
            +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
            ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(typed,rest)))), here: Keep(n,xs,ys,S.word(i)),
            go: A.Truth(typed) -> A.Truth(rest) -> A.Truth(rest) -> Keep(n,xs,ys,S.word(i)) -> Keep(n,xs,ys,v)) ->
  Keep(n,xs,ys,Bool.pick(S.Value,neg,S.word(i),S.within(inside,v))):
  match neg inside typed:
    case True{} _ _: here
    case False{} False{} _: match ok:
    case False{} True{} False{}: match ok:
    case False{} True{} True{}: U.fork(rest,Keep(n,xs,ys,v),ok,a => b => go(Unit{},a,b,here))

def cast(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, ok: A.Truth(U.valid(n,xs,ys,i))) ->
  Keep(n,xs,ys,L.scan(n,xs,ys,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +left = D.value(xs,i,7n)
      +j = D.wide(left)
      +dst = D.value(xs,i,10n)
      +src = D.value(xs,j,10n)
      +wide = Nat.is_eq(D.wide(D.value(xs,i,2n)),45n)
      +neg = Cmp.is_lt(Z.compare32(left,0n))
      +inside = Nat.is_lt(j,S.rows(xs))
      +v = L.scan(k,xs,ys,j)
      +out = L.step(False{},True{},wide,neg,inside,i,L.types(ys,dst,src,i,v))
      U.fork(U.valid(1n+k,xs,ys,i),Keep(1n+k,xs,ys,L.scan(1n+k,xs,ys,i)),ok,one => two =>
        advance(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),child(xs,ys,i),U.valid(k,xs,ys,j),i,out,1n+k,xs,ys,one,two,
          allow => path => tail => here => descend(wide,neg,inside,dst,src,i,v,1n+k,xs,ys,U.typed(ys,dst,allow),
            U.child(k,xs,ys,left,path),here,raised(k,xs,ys,v,cast(k,xs,ys,j,tail)))))

def pick(+go: Bool, +i: Nat, +v: S.Value, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         here: Keep(n,xs,ys,S.word(i)), next: Keep(n,xs,ys,v)) -> Keep(n,xs,ys,Bool.pick(S.Value,go,v,S.word(i))):
  match go:
    case True{}: next
    case False{}: here

def deref(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, ok: A.Truth(U.valid(n,xs,ys,i))) ->
  Keep(n,xs,ys,K.unwrap(n,xs,i)):
  match n:
    case 0n: match ok:
    case 1n+ +k:
      +j = L.link(xs,i)
      +v = K.unwrap(k,xs,j)
      +go = Bool.and(Nat.is_eq(D.wide(D.value(xs,i,2n)),18n),Nat.is_eq(D.value(xs,i,0n),23n))
      +out = Bool.pick(S.Value,go,v,S.word(i))
      U.fork(U.valid(1n+k,xs,ys,i),Keep(1n+k,xs,ys,K.unwrap(1n+k,xs,i)),ok,one => two =>
        advance(Cmp.is_lt(Z.compare(i,0n)),Nat.is_lt(i,S.rows(xs)),child(xs,ys,i),U.valid(k,xs,ys,j),i,out,1n+k,xs,ys,one,two,
          allow => path => tail => here => pick(go,i,v,1n+k,xs,ys,here,raised(k,xs,ys,v,deref(k,xs,ys,j,tail)))))

# Each accepted symbol has a row, and each such row has a readable type.
def owner(+lo: Cmp, +hi: Cmp, +a: Bool, +local: Bool, +below: Bool, +stable: Bool, p: G.Covered(a,lo,hi),
          ok: A.Truth(K.accepted(Cmp.is_lt(lo),Cmp.is_ge(hi),local,below,stable))) -> A.Truth(a):
  match lo hi a:
    case LT{} _ _: match ok:
    case EQ{} EQ{} _: match ok:
    case EQ{} GT{} _: match ok:
    case GT{} EQ{} _: match ok:
    case GT{} GT{} _: match ok:
    case EQ{} LT{} False{}: match p:
    case GT{} LT{} False{}: match p:
    case EQ{} LT{} True{}: Unit{}
    case GT{} LT{} True{}: Unit{}

def reaches(+u: Nat, +limit: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(u,0n)),Nat.is_lt(u,limit))

def located(xs: List<&2,List<&2,Nat>>, +key: Nat, +limit: Nat, s: Nat,
            ok: A.Truth(S.targets(xs,key,False{},limit)), lt: A.Truth(Nat.is_lt(s,S.rows(xs)))) ->
  A.Truth(reaches(S.cell(S.row_at(xs,s),key),limit)):
  match xs s:
    case Nil{} 0n: match lt:
    case Nil{} 1n+_: match lt:
    case +row <> +rest 0n: U.first(reaches(S.cell(row,key),limit),S.targets(rest,key,False{},limit),ok)
    case +row <> +rest 1n+k: located(rest,key,limit,k,U.rest(reaches(S.cell(row,key),limit),S.targets(rest,key,False{},limit),ok),lt)

def missed(+b: Nat, +c: Bool) -> H.Total(True{},K.miss(b,c)):
  (S.Pair{S.Bit{False{}},S.Field{41n,S.Limit{True{},0n},S.Field{42n,S.Word{b},S.Field{43n,S.Bit{c},S.EmptyRecord{}}}}},{==})

def referred(+neg: Bool, +inside: Bool, +ref: Bool, +s: Nat, +f: Nat, ok: A.Truth(Bool.or(neg,inside))) ->
  H.Total(True{},K.reference(neg,inside,ref,s,f)):
  match neg inside:
    case True{} _: (S.Pair{S.Bit{True{}},S.Field{41n,S.Word{s},S.Field{42n,S.Word{f},S.Field{43n,S.Bit{False{}},S.EmptyRecord{}}}}},{==})
    case False{} False{}: match ok:
    case False{} True{}: (S.Pair{S.Bit{True{}},S.Field{41n,S.Word{s},S.Field{42n,S.Word{f},S.Field{43n,S.Bit{ref},S.EmptyRecord{}}}}},{==})

def when(+b: Bool, +x: S.Value, +y: S.Value, p: A.Truth(b) -> H.Total(True{},x), q: H.Total(True{},y)) ->
  H.Total(True{},Bool.pick(S.Value,b,x,y)):
  match b:
    case True{}: p(Unit{})
    case False{}: q

def reads(+neg: Bool, +inside: Bool, +typed: Bool, +rest: Bool, +x: S.Value, +y: S.Value,
          ok: A.Truth(Bool.or(neg,Bool.and(inside,Bool.and(typed,rest)))), p: H.Total(True{},x), q: A.Truth(rest) -> H.Total(True{},y)) ->
  H.Total(True{},Bool.pick(S.Value,neg,x,S.within(inside,y))):
  match neg inside typed:
    case True{} _ _: p
    case False{} False{} _: match ok:
    case False{} True{} False{}: match ok:
    case False{} True{} True{}: q(ok)

def base(+k: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
         +b: Nat, +c: Bool, +f: Nat, +t: Nat, ok: A.Truth(U.valid(1n+k,xs,ys,t)), types: A.Truth(S.targets(zs,1n,False{},S.rows(ys)))) ->
  H.Total(True{},K.base(xs,ys,zs,fs,b,c,f,t)):
  +sym = D.value(xs,t,11n)
  +s = D.wide(sym)
  +u = D.value(zs,s,1n)
  +name = Bool.and(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Bool.not(Cmp.is_lt(Z.compare32(sym,0n))))
  +clear = K.clear(32n,D.value(fs,s,0n),2n)
  +safe = K.safe(zs,fs,s)
  +fixed = Bool.and(safe,clear)
  reads(Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),child(xs,ys,t),U.valid(k,xs,ys,L.link(xs,t)),K.miss(b,c),
    Bool.pick(S.Value,Bool.and(name,fixed),K.typed(ys,u,s,f),K.miss(b,c)),ok,missed(b,c),
    path => when(Bool.and(name,fixed),K.typed(ys,u,s,f),K.miss(b,c),
      yes => referred(Cmp.is_lt(Z.compare(u,0n)),Nat.is_lt(u,S.rows(ys)),Nat.is_eq(D.value(ys,u,0n),7n),s,f,
        located(zs,1n,S.rows(ys),s,types,
          owner(Z.compare(s,0n),Z.compare(s,S.rows(zs)),Nat.is_lt(s,S.rows(zs)),K.clear(64n,D.value(zs,s,5n),130n),
            Cmp.is_lt(Z.compare(s,S.rows(fs))),K.clear(32n,D.value(fs,s,0n),4n),G.covered(s,S.rows(zs)),
            U.first(safe,clear,U.rest(name,fixed,yes))))),missed(b,c)))

def after(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, v: S.Value, g: @+i:Nat -> S.Value, ok: Keep(n,xs,ys,v),
          p: @+i:Nat -> A.Truth(U.valid(n,xs,ys,i)) -> H.Total(True{},g(i))) -> H.Total(True{},K.then(v,g)):
  match v:
    case S.Fault{}: match ok:
    case S.Good{S.Word{j}}: p(j,ok)
    case S.Good{S.Bit{_}}: match ok:
    case S.Good{S.Limit{_,_}}: match ok:
    case S.Good{S.Power{_}}: match ok:
    case S.Good{S.Flags{_}}: match ok:
    case S.Good{S.Int{_,_}}: match ok:
    case S.Good{S.Float{_,_}}: match ok:
    case S.Good{S.View{_,_,_}}: match ok:
    case S.Good{S.Pair{_,_}}: match ok:
    case S.Good{S.Buffer{_,_}}: match ok:
    case S.Good{S.Table{_}}: match ok:
    case S.Good{S.Row{_}}: match ok:
    case S.Good{S.PendingRow{_}}: match ok:
    case S.Good{S.EmptyRecord{}}: match ok:
    case S.Good{S.Field{_,_,_}}: match ok:

def key(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
        +b: Nat, +c: Bool, +j: Nat, ok: A.Truth(U.valid(S.visits(S.table(xs)),xs,ys,j)), types: A.Truth(S.targets(zs,1n,False{},S.rows(ys)))) ->
  H.Total(True{},K.key(xs,ys,zs,fs,b,c,j)):
  +k = S.rows(xs)
  +n = S.visits(S.table(xs))
  +kind = D.wide(D.value(xs,j,2n))
  +sym = D.value(xs,j,11n)
  +s = D.wide(sym)
  +t = L.link(xs,j)
  +symbol = Bool.not(Cmp.is_lt(Z.compare32(sym,0n)))
  +child = Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))
  +one = Bool.and(Nat.is_eq(kind,17n),Bool.and(symbol,K.safe(zs,fs,s)))
  +two = Bool.and(Nat.is_eq(kind,21n),Bool.and(symbol,child))
  +walk = K.then(K.unwrap(n,xs,t),+u => K.base(xs,ys,zs,fs,b,c,s,u))
  +rest = Bool.pick(S.Value,two,walk,K.miss(b,c))
  +name = K.hit(s,S.boundary(True{},0n),S.bit(False{}))
  reads(Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,k),S.child_valid(S.DirectChild{},ys,D.wide(D.value(xs,j,10n))),U.valid(k,xs,ys,t),K.miss(b,c),
    Bool.pick(S.Value,one,name,rest),ok,missed(b,c),
    path => when(one,name,rest,
      yes => (S.Pair{S.Bit{True{}},S.Field{41n,S.Word{s},S.Field{42n,S.Limit{True{},0n},S.Field{43n,S.Bit{False{}},S.EmptyRecord{}}}}},{==}),
      when(two,walk,K.miss(b,c),
        yes => after(n,xs,ys,K.unwrap(n,xs,t),+u => K.base(xs,ys,zs,fs,b,c,s,u),deref(n,xs,ys,t,longer(k,xs,ys,t,path)),
          +u => fine => base(k,xs,ys,zs,fs,b,c,s,u,fine,types)),missed(b,c))))

def total(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>,
          +b: Nat, +c: Bool, +i: Nat, ok: A.Truth(U.valid(S.visits(S.table(xs)),xs,ys,i)), types: A.Truth(S.targets(zs,1n,False{},S.rows(ys)))) ->
  H.Total(True{},K.result(xs,ys,zs,fs,b,c,i)):
  +n = S.visits(S.table(xs))
  after(n,xs,ys,L.scan(n,xs,ys,i),+j => K.key(xs,ys,zs,fs,b,c,j),cast(n,xs,ys,i,ok),
    +j => fine => key(xs,ys,zs,fs,b,c,j,fine,types))
