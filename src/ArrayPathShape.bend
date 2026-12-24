import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./WideCast.bend as L
import ./IndexKey.bend as K
import ./ArrayPath.bend as A

# Every result is a failure or a flag with a record. It is never a table.
def Clean(v: S.Value) -> Type:
  match v:
    case S.Good{S.Table{_}}: Empty
    case _: Unit

def pick(+q: Bool, +x: S.Value, +y: S.Value, p: Clean(x), r: Clean(y)) -> Clean(Bool.pick(S.Value,q,x,y)):
  match q:
    case True{}: p
    case False{}: r

def within(+q: Bool, +x: S.Value, p: Clean(x)) -> Clean(S.within(q,x)):
  match q:
    case True{}: p
    case False{}: Unit{}

def then(v: S.Value, f: @+i:Nat -> S.Value, ok: @+i:Nat -> Clean(f(i))) -> Clean(K.then(v,f)):
  match v:
    case S.Fault{}: Unit{}
    case S.Good{S.Word{+i}}: ok(i)
    case S.Good{S.Bit{_}}: Unit{}
    case S.Good{S.Limit{_,_}}: Unit{}
    case S.Good{S.Power{_}}: Unit{}
    case S.Good{S.Flags{_}}: Unit{}
    case S.Good{S.Int{_,_}}: Unit{}
    case S.Good{S.Float{_,_}}: Unit{}
    case S.Good{S.View{_,_,_}}: Unit{}
    case S.Good{S.Pair{_,_}}: Unit{}
    case S.Good{S.Buffer{_,_}}: Unit{}
    case S.Good{S.Table{_}}: Unit{}
    case S.Good{S.Row{_}}: Unit{}
    case S.Good{S.PendingRow{_}}: Unit{}
    case S.Good{S.EmptyRecord{}}: Unit{}
    case S.Good{S.Field{_,_,_}}: Unit{}

def constant(+slice: Bool, +below: Bool, +fact: Bool, +stable: Bool, +s: Nat) -> Clean(A.constant(slice,below,fact,stable,s)):
  pick(Bool.and(slice,below),S.within(fact,A.whole(s,stable)),A.whole(s,False{}),within(fact,A.whole(s,stable),Unit{}),Unit{})

def name(+ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat) -> Clean(A.name(ys,zs,fs,s)):
  +u = D.value(zs,s,1n)
  +slice = Nat.is_eq(D.value(ys,u,0n),6n)
  +below = Cmp.is_lt(Z.compare(s,S.rows(fs)))
  +fact = Nat.is_lt(s,S.rows(fs))
  +stable = K.clear(32n,D.value(fs,s,0n),6n)
  +fixed = Bool.and(K.clear(64n,D.value(zs,s,5n),10n),Bool.not(Cmp.is_lt(Z.compare(u,0n))))
  +inner = A.constant(slice,below,fact,stable,s)
  +mid = S.within(Nat.is_lt(u,S.rows(ys)),inner)
  within(Nat.is_lt(s,S.rows(zs)),Bool.pick(S.Value,fixed,mid,A.whole(s,False{})),
    pick(fixed,mid,A.whole(s,False{}),within(Nat.is_lt(u,S.rows(ys)),inner,constant(slice,below,fact,stable,s)),Unit{}))

def symbol(+zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +s: Nat, +f: Nat, +b: Nat, +c: Bool) -> Clean(A.symbol(zs,fs,s,f,b,c)):
  +no = A.miss(b,c)
  +fine = Bool.and(K.clear(64n,D.value(zs,s,5n),2n),Bool.not(Cmp.is_lt(Z.compare(D.value(zs,s,1n),0n))))
  +hit = A.hit(s,S.word(f),False{})
  +own = Bool.pick(S.Value,fine,hit,no)
  +one = S.within(Nat.is_lt(s,S.rows(zs)),own)
  +stable = K.clear(32n,D.value(fs,s,0n),6n)
  +two = Bool.pick(S.Value,stable,one,no)
  +fact = Nat.is_lt(s,S.rows(fs))
  pick(Cmp.is_lt(Z.compare(s,S.rows(fs))),S.within(fact,two),no,
    within(fact,two,pick(stable,one,no,within(Nat.is_lt(s,S.rows(zs)),own,pick(fine,hit,no,Unit{},Unit{})),Unit{})),Unit{})

def base(+xs: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +f: Nat, +b: Nat, +c: Bool, +t: Nat) -> Clean(A.base(xs,zs,fs,f,b,c,t)):
  +no = A.miss(b,c)
  +sym = D.value(xs,t,11n)
  +named = A.named(Nat.is_eq(D.wide(D.value(xs,t,2n)),17n),Z.compare32(sym,0n))
  +hit = A.symbol(zs,fs,D.wide(sym),f,b,c)
  +one = Bool.pick(S.Value,named,hit,no)
  pick(Cmp.is_lt(Z.compare(t,0n)),no,S.within(Nat.is_lt(t,S.rows(xs)),one),Unit{},
    within(Nat.is_lt(t,S.rows(xs)),one,pick(named,hit,no,symbol(zs,fs,D.wide(sym),f,b,c),Unit{})))

def path(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +j: Nat) -> Clean(A.path(xs,ys,zs,fs,b,c,j)):
  +kind = D.wide(D.value(xs,j,2n))
  +sym = Z.compare32(D.value(xs,j,11n),0n)
  +s = D.wide(D.value(xs,j,11n))
  +child = Bool.not(Cmp.is_lt(Z.compare32(D.value(xs,j,7n),0n)))
  +no = A.miss(b,c)
  +walk = K.unwrap(1n+S.rows(xs),xs,L.link(xs,j))
  +below = K.then(walk,+t => A.base(xs,zs,fs,s,b,c,t))
  +member = Bool.and(A.named(Nat.is_eq(kind,21n),sym),child)
  +other = Bool.pick(S.Value,member,below,no)
  +named = A.named(Nat.is_eq(kind,17n),sym)
  +one = Bool.pick(S.Value,named,A.name(ys,zs,fs,s),other)
  pick(Cmp.is_lt(Z.compare(j,0n)),no,S.within(Nat.is_lt(j,S.rows(xs)),one),Unit{},
    within(Nat.is_lt(j,S.rows(xs)),one,pick(named,A.name(ys,zs,fs,s),other,name(ys,zs,fs,s),
      pick(member,below,no,then(walk,+t => A.base(xs,zs,fs,s,b,c,t),+t => base(xs,zs,fs,s,b,c,t)),Unit{}))))

def result(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +fs: List<&2,List<&2,Nat>>, +b: Nat, +c: Bool, +i: Nat) -> Clean(A.result(xs,ys,zs,fs,b,c,i)):
  then(K.unwrap(1n+S.rows(xs),xs,i),+j => A.path(xs,ys,zs,fs,b,c,j),+j => path(xs,ys,zs,fs,b,c,j))
