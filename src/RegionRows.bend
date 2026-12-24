import Base
import ./Bits.bend as B
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./RegionCacheFrame.bend as E
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./TwoBits.bend as U

# The nested image query and the recursive width query share the same
# table. A successful return preserves its length and each cell outside
# the corresponding cache columns. Faults never supply a receiver.
def ImageHeld(q: H.Probe,old: Nat,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{_,ys}: {H.read(q,ys) == old : Nat}

def Held(q: H.Probe,old: Nat,r: C.Reply) -> Type:
  match r:
    case C.Failed{}: Unit
    case C.Width{_,ys}: {H.read(q,ys) == old : Nat}

def pick(+q: H.Probe,+old: Nat,+test: Bool,+yes: X.Reply,+no: X.Reply,l: ImageHeld(q,old,yes),r: ImageHeld(q,old,no)) ->
  ImageHeld(q,old,Bool.pick(X.Reply,test,yes,no)):
  match test:
    case True{}: l
    case False{}: r

def small(+b: Bool) -> {B.half(B.half(X.code(b))) == 0n : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def answered(+q: H.Probe,+old: Nat,+b: Bool) -> H.Needs(q,B.value(U.patch(32n,2n,old,X.code(b))),old):
  match q:
    case H.Count{}: Unit{}
    case H.Cell{_,_}: Unit{}
    case H.Width{_}: H.outer_bit(2n,16n,11n,old,X.code(b),small(b))
    case H.Frame{_}: H.outer_bit(2n,17n,10n,old,X.code(b),small(b))
    case H.Tail{_}: H.outer_bit(2n,21n,6n,old,X.code(b),small(b))

def publish(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: Maybe<&2,Bool>,
            +safe: {H.observable(q) == True{} : Bool}) ->
  ImageHeld(q,H.read(q,ys),X.write(ys,i,r)):
  match r:
    case None{}: Unit{}
    case Some{+b}:
      +key = B.low(32n,i)
      +old = M.bits(M.clean(ys,i,key),i)
      +value = B.value(U.patch(32n,2n,old,X.code(b)))
      pick(q,H.read(q,ys),Nat.is_lt(i,S.rows(ys)),X.Flagged{b,X.changed(ys,i,b)},X.Failed{},
        H.update(q,ys,i,value,safe,answered(q,old,b)),Unit{})

def classified(+q: H.Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+en: Bool,+r: D.Reply,
               safe: {H.observable(q) == True{} : Bool},held: H.Held(q,old,r)) ->
  ImageHeld(q,old,X.after(xs,i,en,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +a = I.pick(Nat.is_eq(D.size(c),1n),I.pick(en,Some{True{}},I.result(xs,ys,i)),Some{False{}})
      %held : ImageHeld(q,_,X.write(ys,i,a))
      publish(q,ys,i,a,safe)

def select(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+h: Maybe<&2,D.Class>,+r: X.Reply,
           ok: ImageHeld(q,H.read(q,ys),r)) ->
  ImageHeld(q,H.read(q,ys),X.select(ys,h,r)):
  match h:
    case Some{_}: {==}
    case None{}: ok

def observe(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +safe: {H.observable(q) == True{} : Bool}) ->
  ImageHeld(q,H.read(q,ys),X.run(p,xs,ys,i)):
  +old = H.read(q,ys)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +en = Nat.is_eq(k,9n)
  +aggregate = Bool.or(Nat.is_eq(k,8n),en)
  +array : Maybe<&2,Bool> = Some{I.open(S.cell(row,9n),S.cell(row,2n))}
  +other = X.write(ys,i,Some{False{}})
  +computed = X.after(xs,i,en,X.classify(xs,ys,i,p))
  +miss = X.miss(xs,ys,i,p,row)
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  +answer = X.select(ys,X.lookup(ys,i),miss)
  pick(q,old,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,valid,answer,X.Failed{}),{==},
    pick(q,old,valid,answer,X.Failed{},
      select(q,ys,X.lookup(ys,i),miss,
        pick(q,old,Nat.is_eq(k,5n),X.write(ys,i,array),Bool.pick(X.Reply,aggregate,computed,other),
          publish(q,ys,i,array,safe),pick(q,old,aggregate,computed,other,
            classified(q,old,xs,i,en,X.classify(xs,ys,i,p),safe,
              H.observe(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),q,p,xs,ys,D.At{i},D.Class0{},safe)),
            publish(q,ys,i,Some{False{}},safe)))),Unit{}))

def image(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +safe: {H.stable(q) == True{} : Bool}) ->
  ImageHeld(q,H.read(q,ys),X.run(p,xs,ys,i)):
  observe(q,p,xs,ys,i,H.accepted(q,safe))

def keep(+q: H.Probe,+old: Nat,+test: Bool,+yes: C.Reply,+no: C.Reply,l: Held(q,old,yes),r: Held(q,old,no)) ->
  Held(q,old,Bool.pick(C.Reply,test,yes,no)):
  match test:
    case True{}: l
    case False{}: r

def save(+q: H.Probe,+old: Nat,+p: S.Policy,+i: Nat,+r: C.Reply,safe: {E.stable(q) == True{} : Bool},
         held: Held(q,old,r)) -> Held(q,old,C.write(p,i,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+ys}:
      +out = C.changed(ys,i,w)
      keep(q,old,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,w)),C.Width{w,out},C.Failed{},
        Equal.trans(Nat,H.read(q,out),H.read(q,ys),old,E.changed(q,ys,i,w,safe),held),Unit{})

def Traversals(+q: H.Probe,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+m: Nat -> @+ys: List<&2,List<&2,Nat>> -> @+j: D.Cursor -> Held(q,H.read(q,ys),R.run(s,p,m,xs,ys,j,0n))

def choose(+q: H.Probe,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ih: Traversals(q,s,p,xs)) ->
  Held(q,H.read(q,ys),R.choose(xs,ys,i,+m => +zs => +j => R.run(s,p,m,xs,zs,j,0n))):
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +old = H.read(q,ys)
  +a : C.Reply = C.Width{R.array(S.cell(row,9n)),ys}
  +t = R.container(k,S.cell(row,3n))
  +f = R.run(s,p,R.mode(k),xs,ys,R.first(xs,row),0n)
  +z : C.Reply = C.Width{0n,ys}
  +r = Bool.pick(C.Reply,t,f,z)
  keep(q,old,Nat.is_lt(i,S.rows(ys)),Bool.pick(C.Reply,Nat.is_eq(k,5n),a,r),C.Failed{},
    keep(q,old,Nat.is_eq(k,5n),a,r,{==},keep(q,old,t,f,z,ih(R.mode(k),ys,R.first(xs,row)),{==})),Unit{})

def after(+q: H.Probe,+old: Nat,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply,
          held: ImageHeld(q,old,r),ih: Traversals(q,s,p,xs)) ->
  Held(q,old,R.after(xs,i,r,+m => +zs => +j => R.run(s,p,m,xs,zs,j,0n))):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},ys}: held
    case X.Flagged{False{},+ys}:
      %held : Held(q,_,R.choose(xs,ys,i,+m => +zs => +j => R.run(s,p,m,xs,zs,j,0n)))
      choose(q,s,p,xs,ys,i,ih)

def query(+q: H.Probe,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +safe: {E.stable(q) == True{} : Bool},ih: Traversals(q,s,p,xs)) ->
  Held(q,H.read(q,ys),R.query(p,xs,ys,i,+m => +zs => +j => R.run(s,p,m,xs,zs,j,0n))):
  +old = H.read(q,ys)
  +r = X.run(p,xs,ys,i)
  +v = R.after(xs,i,r,+m => +zs => +j => R.run(s,p,m,xs,zs,j,0n))
  +h : C.Reply = C.Width{C.cached(ys,i),ys}
  +answer = Bool.pick(C.Reply,C.hit(ys,i),h,C.write(p,i,v))
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  keep(q,old,X.outside(i,ys),C.Width{0n,ys},Bool.pick(C.Reply,valid,answer,C.Failed{}),{==},
    keep(q,old,valid,answer,C.Failed{},keep(q,old,C.hit(ys,i),h,C.write(p,i,v),{==},
      save(q,old,p,i,v,safe,after(q,old,s,p,xs,i,r,
        image(q,p,xs,ys,i,E.first(H.stable(q),E.unaltered(q),safe)),ih))),Unit{}))

def add(+q: H.Probe,+old: Nat,+p: S.Policy,+ok: Bool,+w: Nat,+ys: List<&2,List<&2,Nat>>,
        same: {H.read(q,ys) == old : Nat}) ->
  Held(q,old,R.add(S.decide(False{},p,ok,w),ys)):
  match p ok:
    case S.Exact{} False{}: Unit{}
    case S.Exact{} True{}: same
    case S.Modulo{_} _: same

def combine(+q: H.Probe,+old: Nat,+p: S.Policy,+m: Nat,+acc: Nat,+r: C.Reply,held: Held(q,old,r)) ->
  Held(q,old,R.combine(p,m,acc,r)):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+ys}:
      +v = S.calculate(S.Plus{},False{},p,S.word(acc),S.word(w))
      %held : Held(q,_,R.combine(p,m,acc,C.Width{w,ys}))
      keep(q,H.read(q,ys),Nat.is_eq(m,2n),C.Width{R.maximum(acc,w),ys},R.add(v,ys),{==},
        add(q,H.read(q,ys),p,S.safe(S.Plus{},63n,acc,w),S.sum(64n,acc,w),ys,{==}))

def Tail(+q: H.Probe,+s: S.Schedule,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: D.Cursor -> @+a: Nat -> Held(q,H.read(q,ys),R.run(s,p,m,xs,ys,j,a))

def onward(+q: H.Probe,+old: Nat,+s: S.Schedule,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,
           +row: List<&2,Nat>,+r: C.Reply,held: Held(q,old,r),ih: Tail(q,s,p,m,xs)) ->
  Held(q,old,R.onward(r,row,+ys => +j => +a => R.run(s,p,m,xs,ys,j,a))):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{+w,+ys}:
      +j : D.Cursor = D.At{D.wide(row,6n)}
      %held : Held(q,_,R.run(s,p,m,xs,ys,j,w))
      ih(ys,j,w)

def visit(+q: H.Probe,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+acc: Nat,
          ih: @+i: Nat -> Held(q,H.read(q,ys),R.run(sub,p,1n,xs,ys,D.At{i},0n)),
          next: Tail(q,rest,p,m,xs)) ->
  Held(q,H.read(q,ys),R.run(S.Visit{sub,rest},p,m,xs,ys,at,acc)):
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: Unit{}
    case D.At{+i}:
      +old = H.read(q,ys)
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +child = R.run(sub,p,1n,xs,ys,D.At{k},0n)
      +skip : C.Reply = C.Width{acc,ys}
      +test = R.active(m,row)
      +change = Bool.pick(C.Reply,test,R.combine(p,m,acc,child),skip)
      +r = R.onward(change,row,+zs => +j => +a => R.run(rest,p,m,xs,zs,j,a))
      +inside = Nat.is_lt(i,S.rows(xs))
      keep(q,old,D.nonnegative(i),Bool.pick(C.Reply,inside,r,C.Failed{}),skip,
        keep(q,old,inside,r,C.Failed{},onward(q,old,rest,p,m,xs,row,change,
          keep(q,old,test,R.combine(p,m,acc,child),skip,combine(q,old,p,m,acc,child,ih(k)),{==}),next),Unit{}),{==})

def frame(+s: S.Schedule,+q: H.Probe,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+acc: Nat,+safe: {E.stable(q) == True{} : Bool}) ->
  Held(q,H.read(q,ys),R.run(s,p,m,xs,ys,at,acc)):
  match s:
    case S.NoChild{}: Unit{}
    case S.Exhausted{}: Unit{}
    case S.Query{+fields}:
      match at:
        case D.At{+i}: query(q,fields,p,xs,ys,i,safe,+kind => +zs => +j => frame(fields,q,p,kind,xs,zs,j,0n,safe))
        case D.NoFields{}: Unit{}
        case D.Outside{}: Unit{}
    case S.Visit{+sub,+rest}:
      visit(q,sub,rest,p,m,xs,ys,at,acc,+i => frame(sub,q,p,1n,xs,ys,D.At{i},0n,safe),
        +out => +j => +a => frame(rest,q,p,m,xs,out,j,a,safe))
