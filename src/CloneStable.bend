import Base
import ./Bits.bend as B
import ./CloneDepth.bend as L
import ./CloneRule.bend as R
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./MemoRows.bend as M
import ./MemoInsert.bend as U
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as H
import ./TwoBits.bend as T

# A successful image or clone query preserves the table length and
# every cell outside the two memo columns, under either policy.
def Frame(+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>) -> Type:
  @+q: H.Probe -> @valid: {H.stable(q) == True{} : Bool} -> {H.read(q,zs) == H.read(q,ys) : Nat}

def Held(q: H.Probe,old: Nat,r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Unit
    case X.Flagged{_,ys}: {H.read(q,ys) == old : Nat}

def update(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,+b: Bool,
           +safe: {H.stable(q) == True{} : Bool}) ->
  {H.read(q,U.replace(M.clean(ys,i,B.low(32n,i)),i,n,X.code(b))) == H.read(q,ys) : Nat}:
  +key = B.low(32n,i)
  +a = S.replaced(ys,i,24n,key)
  +z = M.clean(ys,i,key)
  +out = U.replace(z,i,n,X.code(b))
  +old = H.read(q,ys)
  +bits = B.value(T.patch(32n,B.low(5n,n),M.bits(z,i),X.code(b)))
  Equal.trans(Nat,H.read(q,out),H.read(q,z),old,
    H.bits(q,z,i,bits,H.convert(q,safe)),
    H.choose(q,ys,M.reset(ys,i,key),Nat.is_ne(M.tag(ys,i),key),
      Equal.trans(Nat,H.read(q,M.reset(ys,i,key)),H.read(q,a),old,
        H.bits(q,a,i,0n,H.convert(q,safe)),H.tag(q,ys,i,key,H.convert(q,safe)))))

def pick(+q: H.Probe,+old: Nat,+test: Bool,+yes: X.Reply,+no: X.Reply,l: Held(q,old,yes),r: Held(q,old,no)) ->
  Held(q,old,Bool.pick(X.Reply,test,yes,no)):
  match test:
    case True{}: l
    case False{}: r

def publish(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: Maybe<&2,Bool>,
            +safe: {H.stable(q) == True{} : Bool}) ->
  Held(q,H.read(q,ys),X.write(ys,i,r)):
  match r:
    case None{}: Unit{}
    case Some{+b}:
      pick(q,H.read(q,ys),Nat.is_lt(i,S.rows(ys)),X.Flagged{b,X.changed(ys,i,b)},X.Failed{},
        update(q,ys,i,2n,b,safe),Unit{})

def classified(+q: H.Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+en: Bool,+r: D.Reply,
               safe: {H.stable(q) == True{} : Bool},held: H.Held(q,old,r)) ->
  Held(q,old,X.after(xs,i,en,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +a = I.pick(Nat.is_eq(D.size(c),1n),I.pick(en,Some{True{}},I.result(xs,ys,i)),Some{False{}})
      %held : Held(q,_,X.write(ys,i,a))
      publish(q,ys,i,a,safe)

def select(+q: H.Probe,+ys: List<&2,List<&2,Nat>>,+h: Maybe<&2,D.Class>,+r: X.Reply,
           ok: Held(q,H.read(q,ys),r)) ->
  Held(q,H.read(q,ys),X.select(ys,h,r)):
  match h:
    case Some{_}: {==}
    case None{}: ok

def observe(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +safe: {H.stable(q) == True{} : Bool}) ->
  Held(q,H.read(q,ys),X.run(p,xs,ys,i)):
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
              H.frame(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),q,p,xs,ys,D.At{i},D.Class0{},safe)),
            publish(q,ys,i,Some{False{}},safe)))),Unit{}))

def image(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +zs: List<&2,List<&2,Nat>>,+b: Bool,same: {X.run(p,xs,ys,i) == X.Flagged{b,zs} : X.Reply}) ->
  Frame(ys,zs):
  +q => valid =>
    %same : Held(q,H.read(q,ys),_)
    observe(q,p,xs,ys,i,valid)

# Clone updates have a different bit offset, and only the depth-zero
# path can publish. A hit or a signed cutoff keeps the previous table.
def commit(+q: H.Probe,+old: Nat,+i: Nat,+d: Nat,+r: X.Reply,safe: {H.stable(q) == True{} : Bool},
           held: Held(q,old,r)) -> Held(q,old,R.commit(i,d,r)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{+b,+ys}:
      +held : {H.read(q,ys) == old : Nat} = held
      +out = R.changed(ys,i,b)
      +next : X.Reply = X.Flagged{b,out}
      +valid = Nat.is_lt(i,S.rows(ys))
      pick(q,old,Nat.is_eq(d,0n),Bool.pick(X.Reply,valid,next,X.Failed{}),X.Flagged{b,ys},
        pick(q,old,valid,next,X.Failed{},
          Equal.trans(Nat,H.read(q,out),H.read(q,ys),old,update(q,ys,i,18n,b,safe),held),Unit{}),held)

def increment(+q: H.Probe,+old: Nat,+p: S.Policy,+d: Nat,+r: X.Reply,held: Held(q,old,r)) ->
  Held(q,old,R.increment(p,d,r)):
  match p:
    case S.Exact{}: pick(q,old,L.safe(d),r,X.Failed{},held,Unit{})
    case S.Modulo{_}: held

def child(+sub: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>) -> R.Child():
  +ys => +k => +next => R.run(sub,p,1n,xs,ys,D.At{k},next)

def fields(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+d: Nat) -> R.Fields():
  +m => +ys => +j => R.run(S.Visit{sub,tail},p,m,xs,ys,j,d)

def Child(+q: H.Probe,child: R.Child()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+d: Nat -> Held(q,H.read(q,ys),child(ys,i,d))

def Fields(+q: H.Probe,fields: R.Fields()) -> Type:
  @+m: Nat -> @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> Held(q,H.read(q,ys),fields(m,ys,at))

def choose(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +d: Nat,+sub: S.Schedule,+tail: S.Schedule,
           ih: Child(q,child(sub,p,xs)),walk: Fields(q,fields(sub,tail,p,xs,d))) ->
  Held(q,H.read(q,ys),R.choose(p,xs,ys,i,d,child(sub,p,xs),fields(sub,tail,p,xs,d))):
  +old = H.read(q,ys)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +key = S.cell(row,1n)
  +item = R.run(sub,p,1n,xs,ys,D.At{key},L.next(d))
  +array = R.array(p,ys,row,d,child(sub,p,xs))
  +start = R.first(xs,row)
  +scan = R.run(S.Visit{sub,tail},p,R.mode(k),xs,ys,start,d)
  +test = R.container(k,S.cell(row,3n))
  +fallback = Bool.pick(X.Reply,test,scan,X.Flagged{False{},ys})
  pick(q,old,Nat.is_lt(i,S.rows(ys)),Bool.pick(X.Reply,Nat.is_eq(k,5n),array,fallback),X.Failed{},
    pick(q,old,Nat.is_eq(k,5n),array,fallback,
      pick(q,old,R.owner(S.cell(row,9n)),X.Flagged{True{},ys},R.increment(p,d,item),{==},
        increment(q,old,p,d,item,ih(ys,key,L.next(d)))),
      pick(q,old,test,scan,X.Flagged{False{},ys},walk(R.mode(k),ys,start),{==})),Unit{})

def after(+q: H.Probe,+old: Nat,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+r: X.Reply,
          +sub: S.Schedule,+tail: S.Schedule,safe: {H.stable(q) == True{} : Bool},held: Held(q,old,r),
          ih: Child(q,child(sub,p,xs)),walk: Fields(q,fields(sub,tail,p,xs,d))) ->
  Held(q,old,R.after(p,xs,i,d,r,child(sub,p,xs),fields(sub,tail,p,xs,d))):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},+ys}: commit(q,old,i,d,X.Flagged{True{},ys},safe,held)
    case X.Flagged{False{},+ys}:
      +selected = R.choose(p,xs,ys,i,d,child(sub,p,xs),fields(sub,tail,p,xs,d))
      +out = R.commit(i,d,selected)
      %held : Held(q,_,Bool.pick(X.Reply,L.cut(d),X.Flagged{True{},ys},out))
      pick(q,H.read(q,ys),L.cut(d),X.Flagged{True{},ys},out,{==},
        commit(q,H.read(q,ys),i,d,selected,safe,choose(q,p,xs,ys,i,d,sub,tail,ih,walk)))

def query(+q: H.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +d: Nat,+sub: S.Schedule,+tail: S.Schedule,+safe: {H.stable(q) == True{} : Bool},
          ih: Child(q,child(sub,p,xs)),walk: Fields(q,fields(sub,tail,p,xs,d))) ->
  Held(q,H.read(q,ys),R.query(p,xs,ys,i,d,child(sub,p,xs),fields(sub,tail,p,xs,d))):
  +old = H.read(q,ys)
  +r = X.run(p,xs,ys,i)
  +miss = R.after(p,xs,i,d,r,child(sub,p,xs),fields(sub,tail,p,xs,d))
  +stored = R.lookup(ys,i)
  +v = X.select(ys,stored,miss)
  +ok = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  pick(q,old,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,ok,v,X.Failed{}),{==},
    pick(q,old,ok,v,X.Failed{},select(q,ys,stored,miss,
      after(q,old,p,xs,i,d,r,sub,tail,safe,observe(q,p,xs,ys,i,safe),ih,walk)),Unit{}))

def rest(+tail: S.Schedule,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,+d: Nat) -> R.Rest():
  +zs => +j => R.run(tail,p,m,xs,zs,j,d)

def Rest(+q: H.Probe,rest: R.Rest()) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> Held(q,H.read(q,ys),rest(ys,at))

def onward(+q: H.Probe,+old: Nat,+r: X.Reply,+row: List<&2,Nat>,
           +tail: S.Schedule,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,+d: Nat,
           held: Held(q,old,r),next: Rest(q,rest(tail,p,m,xs,d))) ->
  Held(q,old,R.onward(r,row,rest(tail,p,m,xs,d))):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},zs}: held
    case X.Flagged{False{},+zs}:
      +at : D.Cursor = D.At{D.wide(row,6n)}
      %held : Held(q,_,R.run(tail,p,m,xs,zs,at,d))
      next(zs,at)

def visit(+q: H.Probe,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +at: D.Cursor,+d: Nat,+sub: S.Schedule,+tail: S.Schedule,
          ih: @+k: Nat -> @+depth: Nat -> Held(q,H.read(q,ys),R.run(sub,p,1n,xs,ys,D.At{k},depth)),
          next: Rest(q,rest(tail,p,m,xs,d))) ->
  Held(q,H.read(q,ys),R.visit(p,m,xs,ys,at,d,child(sub,p,xs,ys),rest(tail,p,m,xs,d))):
  match at:
    case D.NoFields{}: {==}
    case D.Outside{}: Unit{}
    case D.At{+j}:
      +old = H.read(q,ys)
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +item = R.run(sub,p,1n,xs,ys,D.At{k},L.next(d))
      +chosen = R.increment(p,d,item)
      +skip : X.Reply = X.Flagged{False{},ys}
      +hit = R.active(m,row)
      +out = Bool.pick(X.Reply,hit,chosen,skip)
      +later = R.onward(out,row,rest(tail,p,m,xs,d))
      +ok = Nat.is_lt(j,S.rows(xs))
      +r = Bool.pick(X.Reply,ok,later,X.Failed{})
      pick(q,old,D.nonnegative(j),r,skip,
        pick(q,old,ok,later,X.Failed{},onward(q,old,out,row,tail,p,m,xs,d,
          pick(q,old,hit,chosen,skip,increment(q,old,p,d,item,ih(k,L.next(d))),{==}),next),Unit{}),{==})

def frame(+s: S.Schedule,+q: H.Probe,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+d: Nat,+safe: {H.stable(q) == True{} : Bool}) ->
  Held(q,H.read(q,ys),R.run(s,p,m,xs,ys,at,d)):
  match s at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      query(q,p,xs,ys,i,d,sub,tail,safe,
        +zs => +k => +n => frame(sub,q,p,1n,xs,zs,D.At{k},n,safe),
        +mode => +zs => +j => frame(S.Visit{sub,tail},q,p,mode,xs,zs,j,d,safe))
    case S.Visit{+sub,+tail} +cursor:
      visit(q,p,m,xs,ys,cursor,d,sub,tail,
        +k => +n => frame(sub,q,p,1n,xs,ys,D.At{k},n,safe),
        +zs => +j => frame(tail,q,p,m,xs,zs,j,d,safe))
    case S.Query{S.Visit{_,_}} D.Outside{}: Unit{}
    case S.Query{S.Visit{_,_}} D.NoFields{}: Unit{}
    case S.Query{S.Query{_}} _: Unit{}
    case S.Query{S.NoChild{}} _: Unit{}
    case S.Query{S.Exhausted{}} _: Unit{}
    case S.NoChild{} _: Unit{}
    case S.Exhausted{} _: Unit{}

def stable(+s: S.Schedule,+p: S.Policy,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +at: D.Cursor,+d: Nat,+zs: List<&2,List<&2,Nat>>,+b: Bool,
           same: {R.run(s,p,m,xs,ys,at,d) == X.Flagged{b,zs} : X.Reply}) ->
  Frame(ys,zs):
  +q => valid =>
    %same : Held(q,H.read(q,ys),_)
    frame(s,q,p,m,xs,ys,at,d,valid)
