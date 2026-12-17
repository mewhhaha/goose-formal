import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./MemoRows.bend as M
import ./MemoInsert.bend as I
import ./SizeClass.bend as D
import ./TwoBits.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z

# Observe the number of types or any cell outside the two memo columns.
type Probe is Data:
  Count{}
  Cell{row: Nat,key: Nat}

def read(q: Probe,ys: List<&2,List<&2,Nat>>) -> Nat:
  match q:
    case Count{}: S.rows(ys)
    case Cell{i,k}: S.cell(S.row_at(ys,i),k)

def Apart(j: Nat,k: Nat) -> Type:
  A.Truth(Nat.is_ne(j,k))

def Stable(q: Probe) -> Type:
  match q:
    case Count{}: Unit
    case Cell{i,+k}: Apart(k,24n) & Apart(k,25n)

def Held(q: Probe,old: Nat,r: D.Reply) -> Type:
  match r:
    case D.Failed{}: Unit
    case D.Sized{c,ys}: {read(q,ys) == old : Nat}

def preserve(+j: Nat,+k: Nat,+row: List<&2,Nat>,+v: Nat,apart: Apart(j,k)) ->
  {S.cell(S.set_cell(row,k,v),j) == S.cell(row,j) : Nat}:
  match j k row:
    case 0n 0n _: match apart:
    case 0n 1n+n Nil{}: {==}
    case 0n 1n+n h <> t: {==}
    case 1n+n 0n Nil{}: {==}
    case 1n+n 0n h <> t: {==}
    case 1n+n 1n+m Nil{}: preserve(n,m,Nil{},v,apart)
    case 1n+n 1n+m h <> t: preserve(n,m,t,v,apart)

def field(+ys: List<&2,List<&2,Nat>>,+i: Nat,+n: Nat,+j: Nat,+k: Nat,+v: Nat,apart: Apart(j,k)) ->
  {S.cell(S.row_at(S.replaced(ys,i,k,v),n),j) == S.cell(S.row_at(ys,n),j) : Nat}:
  match ys i n:
    case Nil{} _ _: {==}
    case h <> t 0n 0n: preserve(j,k,h,v,apart)
    case h <> t 0n 1n+m: {==}
    case h <> t 1n+l 0n: {==}
    case h <> t 1n+l 1n+m: field(t,l,m,j,k,v,apart)

def tag(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,safe: Stable(q)) ->
  {read(q,S.replaced(ys,i,24n,v)) == read(q,ys) : Nat}:
  match q:
    case Count{}: M.length(ys,i,24n,v)
    case Cell{n,k}:
      (a,b) = safe
      field(ys,i,n,k,24n,v,a)

def bits(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,safe: Stable(q)) ->
  {read(q,S.replaced(ys,i,25n,v)) == read(q,ys) : Nat}:
  match q:
    case Count{}: M.length(ys,i,25n,v)
    case Cell{n,k}:
      (a,b) = safe
      field(ys,i,n,k,25n,v,b)

def stable(q: Probe) -> Bool:
  match q:
    case Count{}: True{}
    case Cell{i,+k}: Bool.and(Nat.is_ne(k,24n),Nat.is_ne(k,25n))

def pair(a: Bool,b: Bool,yes: A.Truth(Bool.and(a,b))) -> A.Truth(a) & A.Truth(b):
  match a:
    case True{}: (Unit{},yes)
    case False{}: match yes:

def convert(+q: Probe,ok: {stable(q) == True{} : Bool}) -> Stable(q):
  match q:
    case Count{}: Unit{}
    case Cell{i,+k}:
      pair(Nat.is_ne(k,24n),Nat.is_ne(k,25n),
        (%Equal.sym(Bool,stable(Cell{i,k}),True{},ok) : A.Truth(_) Unit{}))

def choose(+q: Probe,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+miss: Bool,
           same: {read(q,zs) == read(q,ys) : Nat}) ->
  {read(q,Bool.pick(List<&2,List<&2,Nat>>,miss,zs,ys)) == read(q,ys) : Nat}:
  match miss:
    case True{}: same
    case False{}: {==}

def changed(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+c: D.Class,
            +safe: {stable(q) == True{} : Bool}) ->
  {read(q,D.changed(ys,i,c)) == read(q,ys) : Nat}:
  +key = B.low(32n,i)
  +a = S.replaced(ys,i,24n,key)
  +b = M.reset(ys,i,key)
  +z = M.clean(ys,i,key)
  +v = B.value(U.patch(32n,0n,M.bits(z,i),1n+D.size(c)))
  Equal.trans(Nat,read(q,D.changed(ys,i,c)),read(q,z),read(q,ys),bits(q,z,i,v,convert(q,safe)),
    choose(q,ys,b,Nat.is_ne(M.tag(ys,i),key),
      Equal.trans(Nat,read(q,b),read(q,a),read(q,ys),bits(q,a,i,0n,convert(q,safe)),tag(q,ys,i,key,convert(q,safe)))))

def keep(+q: Probe,+old: Nat,+test: Bool,+yes: D.Reply,+no: D.Reply,l: Held(q,old,yes),r: Held(q,old,no)) ->
  Held(q,old,Bool.pick(D.Reply,test,yes,no)):
  match test:
    case True{}: l
    case False{}: r

def write(+q: Probe,+old: Nat,+i: Nat,+r: D.Reply,safe: {stable(q) == True{} : Bool},held: Held(q,old,r)) ->
  Held(q,old,D.write(i,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +z = D.changed(ys,i,c)
      keep(q,old,Nat.is_lt(i,S.rows(ys)),D.Sized{c,z},D.Failed{},
        Equal.trans(Nat,read(q,z),read(q,ys),old,changed(q,ys,i,c,safe),held),Unit{})

def override(+q: Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,held: Held(q,old,r)) ->
  Held(q,old,D.override(xs,i,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +held : {read(q,ys) == old : Nat} = held
      +row = S.row_at(ys,i)
      +d = S.cell(row,3n)
      +active = Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d))
      +promoted = Bool.pick(D.Class,D.root(S.row_at(xs,d)),D.Class2{},c)
      +in_range = Nat.is_lt(d,S.rows(xs))
      +inside = Nat.is_lt(i,S.rows(ys))
      +changed = Bool.pick(D.Reply,in_range,D.Sized{promoted,ys},D.Failed{})
      +simple : D.Reply = D.Sized{c,ys}
      +branch = Bool.pick(D.Reply,active,changed,simple)
      keep(q,old,Nat.is_eq(D.size(c),0n),simple,Bool.pick(D.Reply,inside,branch,D.Failed{}),held,
        keep(q,old,inside,branch,D.Failed{},
          keep(q,old,active,changed,simple,
            keep(q,old,in_range,D.Sized{promoted,ys},D.Failed{},held,Unit{}),held),Unit{}))

def hit(+q: Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,+hit: Maybe<&2,D.Class>,
        safe: {stable(q) == True{} : Bool},held: Held(q,read(q,ys),r)) ->
  Held(q,read(q,ys),D.select(hit,ys,i,r)):
  match hit:
    case Some{c}: {==}
    case None{}: write(q,read(q,ys),i,r,safe,held)

def decide(+q: Probe,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+action: D.Decision,
           ih: @+j: D.Cursor -> @+a: D.Class -> Held(q,read(q,ys),D.run(s,p,xs,ys,j,a))) ->
  Held(q,read(q,ys),D.decide(xs,ys,i,action,+j => +a => D.run(s,p,xs,ys,j,a))):
  match action:
    case D.Direct{c}: {==}
    case D.Fields{+j,+a}:
      override(q,read(q,ys),xs,i,D.run(s,p,xs,ys,j,a),ih(j,a))

def query(+q: Probe,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,safe: {stable(q) == True{} : Bool},
          ih: @+j: D.Cursor -> @+a: D.Class -> Held(q,read(q,ys),D.run(s,p,xs,ys,j,a))) ->
  Held(q,read(q,ys),D.query(p,xs,ys,i,+j => +a => D.run(s,p,xs,ys,j,a))):
  +kind = D.choose(xs,S.row_at(ys,i))
  +old = read(q,ys)
  +stored = D.lookup(ys,i)
  +answer = D.decide(xs,ys,i,kind,+j => +a => D.run(s,p,xs,ys,j,a))
  +r = D.select(stored,ys,i,answer)
  +test = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  keep(q,old,Cmp.is_lt(Z.compare(i,0n)),D.Sized{D.Class0{},ys},Bool.pick(D.Reply,test,r,D.Failed{}),{==},
    keep(q,old,test,r,D.Failed{},hit(q,ys,i,answer,stored,safe,decide(q,s,p,xs,ys,i,kind,ih)),Unit{}))

def join(+q: Probe,+old: Nat,+a: D.Class,+r: D.Reply,ok: Held(q,old,r)) ->
  Held(q,old,D.join(a,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{c,ys}: ok

def onward(+q: Probe,+old: Nat,+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           +row: List<&2,Nat>,+r: D.Reply,ok: Held(q,old,r),
           ih: @+ys: List<&2,List<&2,Nat>> -> @+j: D.Cursor -> @+a: D.Class ->
             Held(q,read(q,ys),D.run(s,p,xs,ys,j,a))) ->
  Held(q,old,D.onward(r,row,+ys => +j => +a => D.run(s,p,xs,ys,j,a))):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +j : D.Cursor = D.At{D.wide(row,6n)}
      %ok : Held(q,_,D.run(s,p,xs,ys,j,c))
      ih(ys,j,c)

def visit(+q: Probe,+sub: S.Schedule,+rest: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,
          ih: @+i: Nat -> Held(q,read(q,ys),D.run(sub,p,xs,ys,D.At{i},D.Class0{})),
          next: @+zs: List<&2,List<&2,Nat>> -> @+j: D.Cursor -> @+level: D.Class ->
            Held(q,read(q,zs),D.run(rest,p,xs,zs,j,level))) ->
  Held(q,read(q,ys),D.run(S.Visit{sub,rest},p,xs,ys,at,a)):
  match at:
    case D.Outside{}: Unit{}
    case D.NoFields{}: {==}
    case D.At{+i}:
      +old = read(q,ys)
      +row = S.row_at(xs,i)
      +k = D.wide(row,10n)
      +child = D.run(sub,p,xs,ys,D.At{k},D.Class0{})
      +skip : D.Reply = D.Sized{a,ys}
      +test = D.active(row)
      +change = Bool.pick(D.Reply,test,D.join(a,child),skip)
      +r = D.onward(change,row,+zs => +j => +level => D.run(rest,p,xs,zs,j,level))
      +inside = Nat.is_lt(i,S.rows(xs))
      keep(q,old,D.nonnegative(i),Bool.pick(D.Reply,inside,r,D.Failed{}),skip,
        keep(q,old,inside,r,D.Failed{},
          onward(q,old,rest,p,xs,row,change,
            keep(q,old,test,D.join(a,child),skip,join(q,old,a,child,ih(k)),{==}),next),Unit{}),{==})

def frame(+s: S.Schedule,+q: Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,+safe: {stable(q) == True{} : Bool}) ->
  Held(q,read(q,ys),D.run(s,p,xs,ys,at,a)):
  match s:
    case S.NoChild{}: Unit{}
    case S.Exhausted{}: Unit{}
    case S.Query{+fields}:
      match at:
        case D.At{+i}: query(q,fields,p,xs,ys,i,safe,+j => +seed => frame(fields,q,p,xs,ys,j,seed,safe))
        case D.NoFields{}: Unit{}
        case D.Outside{}: Unit{}
    case S.Visit{+sub,+rest}:
      visit(q,sub,rest,p,xs,ys,at,a,+i => frame(sub,q,p,xs,ys,D.At{i},D.Class0{},safe),
        +out => +j => +level => frame(rest,q,p,xs,out,j,level,safe))
