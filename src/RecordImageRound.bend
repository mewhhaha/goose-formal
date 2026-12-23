import Base
import ./Bits.bend as B
import ./ByteCallCode.bend as C
import ./ByteCallFlow.bend as F
import ./ByteCallTurn.bend as T
import ./ByteClass.bend as D
import ./ByteGuard.bend as Y
import ./ByteShape.bend as H
import ./FrameOwner.bend as M
import ./ImageMemo.bend as I
import ./Memo.bend as P
import ./RecordImage.bend as X
import ./RecordImageArray.bend as R
import ./RecordImageCache.bend as L
import ./RecordImageCode.bend as O
import ./RecordImageDeep.bend as J
import ./RecordImageHead.bend as E
import ./RecordImageMachine.bend as V
import ./RecordImageStore.bend as K
import ./SelectedFlow.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as Q
import ./Wasm.bend as W

def loaded(-q: W.Flow -> S.Value,+o: Cmp,+x: W.Flow,+v: S.Value,trap: {q(W.Trap{}) == S.Fault{} : S.Value},ok: {q(x) == v : S.Value}) ->
  {q(E.load(o,x)) == S.within(Cmp.is_lt(o),v) : S.Value}:
  match o:
    case LT{}: ok
    case EQ{}: trap
    case GT{}: trap

def picked(-q: W.Flow -> S.Value,+b: Bool,+x: W.Flow,+y: W.Flow,+u: S.Value,+v: S.Value,a: {q(x) == u : S.Value},c: {q(y) == v : S.Value}) ->
  {q(Bool.pick(W.Flow,b,x,y)) == S.choose(S.bit(b),u,v) : S.Value}:
  match b:
    case True{}: a
    case False{}: c

# The tests on the type of the tail field.
def array(negative: Bool,past: Bool,inside: Bool,k: Nat) -> S.Value:
  S.binary(S.Eq{},S.Exact{},Q.lookup(negative,past,inside,k),S.word(5n))

def grows(+inside: Bool,+kind: Nat,count: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(1n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},S.within(inside,S.word(kind)),S.word(2n)),
      S.binary(S.SignedLt{},S.Exact{},S.within(inside,S.word(count)),S.word(0n))))

def limits(+b: Bool,+yes: S.Value,+no: S.Value,-v: Bool -> S.Value,y: {v(True{}) == yes : S.Value},n: {v(False{}) == no : S.Value}) ->
  {v(b) == S.choose(S.bit(b),yes,no) : S.Value}:
  match b:
    case True{}: y
    case False{}: n

def counted(-q: W.Flow -> S.Value,+one: Bool,+two: Bool,+fixed: Bool,+yes: W.Flow,+limited: W.Flow,+no: W.Flow,+y: S.Value,+n: S.Value,
            a: {q(yes) == y : S.Value},b: {q(limited) == S.choose(S.bit(fixed),y,n) : S.Value},c: {q(no) == n : S.Value}) ->
  {q(Bool.pick(W.Flow,one,yes,Bool.pick(W.Flow,two,limited,no))) ==
   S.choose(S.binary(S.Or{},S.Exact{},S.bit(one),S.binary(S.And{},S.Exact{},S.bit(two),S.bit(fixed))),y,n) : S.Value}:
  match one two:
    case True{} _: a
    case False{} True{}: b
    case False{} False{}: c

def listed(-q: W.Flow -> S.Value,+b: Bool,+kind: Nat,+count: Nat,+yes: W.Flow,+limited: W.Flow,+no: W.Flow,+other: W.Flow,
           +y: S.Value,+n: S.Value,+v: S.Value,a: {q(yes) == y : S.Value},
           l: {q(limited) == S.choose(S.bit(Cmp.is_lt(Z.compare(count,0n))),y,n) : S.Value},c: {q(no) == n : S.Value},
           o: {q(other) == v : S.Value}) ->
  {q(Bool.pick(W.Flow,Bool.not(b),other,R.grows(LT{},Nat.is_eq(kind,1n),Nat.is_eq(kind,2n),yes,limited,no))) ==
   S.choose(S.bit(b),S.choose(grows(True{},kind,count),y,n),v) : S.Value}:
  match b:
    case True{}: counted(q,Nat.is_eq(kind,1n),Nat.is_eq(kind,2n),Cmp.is_lt(Z.compare(count,0n)),yes,limited,no,y,n,a,l,c)
    case False{}: o

def kinds(-q: W.Flow -> S.Value,+negative: Bool,+past: Bool,+o: Cmp,+k: Nat,+kind: Nat,+count: Nat,+below: W.Flow,+above: W.Flow,
          +yes: W.Flow,+limited: W.Flow,+no: W.Flow,+other: W.Flow,+y: S.Value,+n: S.Value,+v: S.Value,
          trap: {q(W.Trap{}) == S.Fault{} : S.Value},low: {q(below) == v : S.Value},high: {q(above) == v : S.Value},
          a: {q(yes) == y : S.Value},l: {q(limited) == S.choose(S.bit(Cmp.is_lt(Z.compare(count,0n))),y,n) : S.Value},
          c: {q(no) == n : S.Value},e: {q(other) == v : S.Value}) ->
  {q(R.kinds(negative,past,Cmp.is_lt(o),Nat.is_eq(k,5n),below,above,R.grows(o,Nat.is_eq(kind,1n),Nat.is_eq(kind,2n),yes,limited,no),other)) ==
   S.choose(array(negative,past,Cmp.is_lt(o),k),S.choose(grows(Cmp.is_lt(o),kind,count),y,n),v) : S.Value}:
  match negative past o:
    case True{} _ _: low
    case False{} True{} _: high
    case False{} False{} LT{}: listed(q,Nat.is_eq(k,5n),kind,count,yes,limited,no,other,y,n,v,a,l,c,e)
    case False{} False{} EQ{}: trap
    case False{} False{} GT{}: trap

def deeper(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat,deep: S.Value) -> S.Value:
  X.rest(V.rule(m),xs,ys,j,f,M.after(xs,ys,j),deep)

def next(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+m: Nat,+n: Nat,deep: S.Value) -> S.Value:
  S.within(Nat.is_lt(j,n),S.within(Nat.is_lt(M.tail(ys,j),S.rows(xs)),deeper(xs,ys,j,f,m,deep)))

# From the read of the tail field on.
def sorted(+root: Bool,+a: T.Site,+q: L.Miss,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
           +f: Bool,+m: Nat,+c: W.Code,+deep: S.Value,+length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
           +shown: {deep == H.value(xs,M.reply(deep)) : S.Value},
           +size: {J.rows(S.rows(T.initial(a)),M.reply(deep)) == S.rows(T.initial(a)) : Nat},
           +ok: {C.observe(xs,K.called(c,T.owner(a,xs),ys,M.after(xs,ys,j),f,m)) == deep : S.Value}) ->
  {O.sorted(xs,O.setter(),c,C.start(L.after(q,T.owner(a,xs),ys,j,E.open(root,T.owner(a,xs),j,k,f)),ys),m) ==
   next(xs,ys,j,f,m,S.rows(T.initial(a)),deep) : S.Value}:
  +s = O.setter()
  +p = T.owner(a,xs)
  +t = M.after(xs,ys,j)
  +n = S.rows(T.initial(a))
  +kind = D.cell(ys,t,9n)
  +count = D.cell(ys,t,2n)
  +neg = Cmp.is_lt(Z.compare(t,0n))
  +past = Cmp.is_ge(Z.compare(t,n))
  +one = R.one(root,a,q,R.Other{},xs,ys,j,k,f)
  +r1 = R.fetched(p,t,one)
  +r2 = R.fetched(p,t,r1)
  +r3 = R.fetched(p,t,r2)
  +fixed = Cmp.is_lt(Z.compare(count,0n))
  +yes = G.path(R.back(V.write(a,xs,ys,j,f,True{},m,r1),m))
  +limited = G.path(R.back(V.write(a,xs,ys,j,f,fixed,m,r3),m))
  +no = G.path(R.back(V.write(a,xs,ys,j,f,False{},m,r2),m))
  +below = C.start(R.one(root,a,q,R.Below{},xs,ys,j,k,f),ys)
  +above = C.start(R.one(root,a,q,R.Above{},xs,ys,j,k,f),ys)
  +other = C.start(one,ys)
  +tree = R.kinds(neg,past,Nat.is_lt(t,n),Nat.is_eq(D.cell(ys,t,0n),5n),below,above,
    R.grows(Nat.cmp(t,n),Nat.is_eq(kind,1n),Nat.is_eq(kind,2n),yes,limited,no),other)
  +x = W.exec(O.array(s),C.start(L.after(q,p,ys,j,E.open(root,p,j,k,f)),ys),m)
  +y = E.load(Nat.cmp(j,n),E.load(Nat.cmp(M.tail(ys,j),S.rows(xs)),tree))
  +y1 = V.store(xs,ys,j,f,True{},m)
  +n1 = V.store(xs,ys,j,f,False{},m)
  +v = J.put(xs,j,f,m,S.choose(X.enum(ys,t),S.Good{D.keep(xs,ys,True{})},deep))
  +inner : {O.imaged(xs,s,c,tree,m) == deeper(xs,ys,j,f,m,deep) : S.Value} =
    %Equal.sym(Nat,S.rows(ys),n,length) :
      {O.imaged(xs,s,c,tree,m) ==
       S.choose(array(neg,Cmp.is_ge(Z.compare(t,_)),Nat.is_lt(t,_),D.cell(ys,t,0n)),S.choose(grows(Nat.is_lt(t,_),kind,count),y1,n1),v) : S.Value}
    kinds(e => O.imaged(xs,s,c,e,m),neg,past,Nat.cmp(t,n),D.cell(ys,t,0n),kind,count,below,above,yes,limited,no,other,y1,n1,v,{==},
      J.imaged(root,a,q,R.Below{},xs,ys,j,k,f,m,c,deep,length,shown,size,ok),J.imaged(root,a,q,R.Above{},xs,ys,j,k,f,m,c,deep,length,shown,size,ok),V.early(c,a,xs,ys,j,f,True{},m,r1,length),
      Equal.trans(S.Value,O.imaged(xs,s,c,limited,m),V.store(xs,ys,j,f,fixed,m),S.choose(S.bit(fixed),y1,n1),
        V.early(c,a,xs,ys,j,f,fixed,m,r3,length),limits(fixed,y1,n1,e => V.store(xs,ys,j,f,e,m),{==},{==})),
      V.early(c,a,xs,ys,j,f,False{},m,r2,length),J.imaged(root,a,q,R.Other{},xs,ys,j,k,f,m,c,deep,length,shown,size,ok))
  %Equal.sym(S.Value,O.imaged(xs,s,c,x,m),O.imaged(xs,s,c,y,m),
    O.imaging(xs,s,c,x,y,m,V.again(x,y,R.sorting(s,root,a,q,xs,ys,j,k,f,m)))) :
    {_ == next(xs,ys,j,f,m,n,deep) : S.Value}
  loaded(e => O.imaged(xs,s,c,e,m),Nat.cmp(j,n),E.load(Nat.cmp(M.tail(ys,j),S.rows(xs)),tree),
    S.within(Nat.is_lt(M.tail(ys,j),S.rows(xs)),deeper(xs,ys,j,f,m,deep)),{==},
    loaded(e => O.imaged(xs,s,c,e,m),Nat.cmp(M.tail(ys,j),S.rows(xs)),tree,deeper(xs,ys,j,f,m,deep),{==},inner))

def missed(-q: W.Flow -> S.Value,+same: Bool,+empty: Bool,+b: Nat,+record: S.Atom,+x: W.Flow,+y: W.Flow,+z: W.Flow,+hit: W.Flow,
           +v: S.Value,a: {q(x) == v : S.Value},b1: {q(y) == v : S.Value},c: {q(z) == v : S.Value},
           h: {q(hit) == S.Good{S.Pair{S.Bit{Nat.is_eq(b,1n)},record}} : S.Value}) ->
  {q(Bool.pick(W.Flow,same,Bool.pick(W.Flow,Bool.not(empty),Bool.pick(W.Flow,Cmp.is_lt(Z.compare(b,0n)),x,hit),y),z)) ==
   Y.cache(record,same,empty,b,v,v,v) : S.Value}:
  match same empty:
    case False{} _: c
    case True{} True{}: b1
    case True{} False{}: picked(q,Cmp.is_lt(Z.compare(b,0n)),x,hit,v,S.Good{S.Pair{S.Bit{Nat.is_eq(b,1n)},record}},a,h)

# A cached answer is used as it is. Otherwise the tail type decides.
def cached(+root: Bool,+a: T.Site,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+k: Nat,
           +f: Bool,+m: Nat,+c: W.Code,+deep: S.Value,+length: {S.rows(ys) == S.rows(T.initial(a)) : Nat},
           +shown: {deep == H.value(xs,M.reply(deep)) : S.Value},
           +size: {J.rows(S.rows(T.initial(a)),M.reply(deep)) == S.rows(T.initial(a)) : Nat},
           +ok: {C.observe(xs,K.called(c,T.owner(a,xs),ys,M.after(xs,ys,j),f,m)) == deep : S.Value}) ->
  {O.cached(xs,O.setter(),c,C.start(E.open(root,T.owner(a,xs),j,k,f),ys),m) ==
   S.within(Nat.is_lt(j,S.rows(T.initial(a))),Y.prior(D.record(xs,ys),
     P.decode(S.choose(S.bit(Bool.not(Nat.is_eq(S.signed_shift(D.cell(ys,j,23n),16n),S.sum(64n,j,1n)))),S.word(0n),S.word(L.bits(ys,j)))),
     next(xs,ys,j,f,m,S.rows(T.initial(a)),deep))) : S.Value}:
  +s = O.setter()
  +p = T.owner(a,xs)
  +n = S.rows(T.initial(a))
  +regs = E.open(root,p,j,k,f)
  +same = Nat.is_eq(S.signed_shift(D.cell(ys,j,23n),16n),S.sum(64n,j,1n))
  +bits = L.bits(ys,j)
  +empty = Nat.is_eq(B.masked(64n,bits,1n),0n)
  +b = L.value(ys,j)
  +x = C.start(L.after(L.Kept{},p,ys,j,regs),ys)
  +y = C.start(L.after(L.Blank{},p,ys,j,regs),ys)
  +z = C.start(L.after(L.Foreign{},p,ys,j,regs),ys)
  +hit = L.held(b,L.after(L.Kept{},p,ys,j,regs),ys)
  +v = next(xs,ys,j,f,m,n,deep)
  +record = D.record(xs,ys)
  +flow = W.exec(O.cache(),C.start(regs,ys),m)
  +tree = L.found(Nat.cmp(j,n),same,empty,Cmp.is_lt(Z.compare(b,0n)),x,y,z,hit)
  +all = O.cached(xs,s,c,C.start(regs,ys),m)
  %Y.decision_bits(same,bits,record,v) : {all == S.within(Nat.is_lt(j,n),_) : S.Value}
  %Equal.sym(S.Value,O.sorted(xs,s,c,flow,m),O.sorted(xs,s,c,tree,m),
    O.sorting(xs,s,c,flow,tree,m,V.again(flow,tree,L.reading(root,a,xs,ys,j,k,f,m)))) :
    {_ == S.within(Nat.is_lt(j,n),Y.cache(record,same,empty,b,v,v,v)) : S.Value}
  loaded(e => O.sorted(xs,s,c,e,m),Nat.cmp(j,n),
    Bool.pick(W.Flow,same,Bool.pick(W.Flow,Bool.not(empty),Bool.pick(W.Flow,Cmp.is_lt(Z.compare(b,0n)),x,hit),y),z),
    Y.cache(record,same,empty,b,v,v,v),{==},
    missed(e => O.sorted(xs,s,c,e,m),same,empty,b,record,x,y,z,hit,v,
      sorted(root,a,L.Kept{},xs,ys,j,k,f,m,c,deep,length,shown,size,ok),
      sorted(root,a,L.Blank{},xs,ys,j,k,f,m,c,deep,length,shown,size,ok),
      sorted(root,a,L.Foreign{},xs,ys,j,k,f,m,c,deep,length,shown,size,ok),{==}))
