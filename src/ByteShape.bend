import Base
import ./Bits.bend as B
import ./ByteClass.bend as D
import ./ByteTests.bend as T
import ./ConstantRow.bend as C
import ./FieldMemo.bend as F
import ./ListLinks.bend as L
import ./MemoRows.bend as R
import ./PackedMemo.bend as P
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z

# Every outcome of the byte-record query is a fault or a flag beside
# the two tables. The type table keeps its number of rows. This holds
# for every input and policy, with or without the entry checks.
type Reply is Data:
  Failed{}
  Flagged{answer: Bool,types: List<&2,List<&2,Nat>>}

def value(xs: List<&2,List<&2,Nat>>,r: Reply) -> S.Value:
  match r:
    case Failed{}: S.Fault{}
    case Flagged{b,ys}: S.Good{D.keep(xs,ys,b)}

def Sized(n: Nat,r: Reply) -> Type:
  match r:
    case Failed{}: Unit
    case Flagged{b,ys}: {S.rows(ys) == n : Nat}

def Proper(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value) -> Type:
  (&r:Reply -> {v == value(xs,r) : S.Value} & Sized(n,r))

def fault(+xs: List<&2,List<&2,Nat>>,+n: Nat) -> Proper(xs,n,S.Fault{}):
  (Failed{},{==},Unit{})

def good(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+b: Bool,length: {S.rows(ys) == n : Nat}) ->
  Proper(xs,n,S.Good{D.keep(xs,ys,b)}):
  (Flagged{b,ys},{==},length)

# A choice between two results, on a condition that may itself fail or
# be no flag at all.
def pick(-P: S.Value -> Type,+c: S.Value,+x: S.Value,+y: S.Value,none: P(S.Fault{}),yes: P(x),no: P(y)) ->
  P(S.choose(c,x,y)):
  match c:
    case S.Fault{}: none
    case S.Good{S.Bit{True{}}}: yes
    case S.Good{S.Bit{False{}}}: no
    case S.Good{S.Word{_}}: none
    case S.Good{S.Limit{_,_}}: none
    case S.Good{S.Power{_}}: none
    case S.Good{S.Flags{_}}: none
    case S.Good{S.Int{_,_}}: none
    case S.Good{S.Float{_,_}}: none
    case S.Good{S.View{_,_,_}}: none
    case S.Good{S.Pair{_,_}}: none
    case S.Good{S.Buffer{_,_}}: none
    case S.Good{S.Table{_}}: none
    case S.Good{S.Row{_}}: none
    case S.Good{S.PendingRow{_}}: none
    case S.Good{S.EmptyRecord{}}: none
    case S.Good{S.Field{_,_,_}}: none

def choose(+xs: List<&2,List<&2,Nat>>,+n: Nat,+c: S.Value,+x: S.Value,+y: S.Value,
           yes: Proper(xs,n,x),no: Proper(xs,n,y)) -> Proper(xs,n,S.choose(c,x,y)):
  pick(v => Proper(xs,n,v),c,x,y,fault(xs,n),yes,no)

def after(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,+x: S.Value,next: Proper(xs,n,x)) ->
  Proper(xs,n,S.seq(v,x)):
  match v:
    case S.Fault{}: fault(xs,n)
    case S.Good{_}: next

def within(+xs: List<&2,List<&2,Nat>>,+n: Nat,+b: Bool,+x: S.Value,next: Proper(xs,n,x)) ->
  Proper(xs,n,S.within(b,x)):
  match b:
    case True{}: next
    case False{}: fault(xs,n)

def bit(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

# The stored bit is a comparison with one, whatever was decoded.
def stored(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,
           length: {S.rows(ys) == n : Nat}) ->
  Proper(xs,n,S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},v,S.word(1n)),S.Good{D.record(xs,ys)})):
  match v:
    case S.Fault{}: fault(xs,n)
    case S.Good{S.Bit{_}}: fault(xs,n)
    case S.Good{S.Word{+k}}: good(xs,ys,n,Nat.is_eq(k,1n),length)
    case S.Good{S.Limit{True{},+k}}: good(xs,ys,n,bit(S.binary(S.Eq{},S.Exact{},S.Good{S.Limit{True{},k}},S.word(1n))),length)
    case S.Good{S.Limit{False{},+k}}: fault(xs,n)
    case S.Good{S.Power{+k}}: good(xs,ys,n,bit(S.binary(S.Eq{},S.Exact{},S.power(k),S.word(1n))),length)
    case S.Good{S.Flags{+bs}}: good(xs,ys,n,bit(S.binary(S.Eq{},S.Exact{},S.Good{S.Flags{bs}},S.word(1n))),length)
    case S.Good{S.Int{_,_}}: fault(xs,n)
    case S.Good{S.Float{_,_}}: fault(xs,n)
    case S.Good{S.View{_,_,_}}: fault(xs,n)
    case S.Good{S.Pair{_,_}}: fault(xs,n)
    case S.Good{S.Buffer{_,_}}: fault(xs,n)
    case S.Good{S.Table{_}}: fault(xs,n)
    case S.Good{S.Row{_}}: fault(xs,n)
    case S.Good{S.PendingRow{_}}: fault(xs,n)
    case S.Good{S.EmptyRecord{}}: fault(xs,n)
    case S.Good{S.Field{_,_,_}}: fault(xs,n)

# The setter: any value it is asked to store, in any row.
def revised(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+b: Bool,+x: Nat,+hit: Bool,
            length: {S.rows(ys) == n : Nat}) ->
  Proper(xs,n,P.pair(b,S.update(S.within(hit,S.table(S.replaced(ys,i,23n,x))),S.Good{D.record(xs,ys)},5n))):
  match hit:
    case False{}: fault(xs,n)
    case True{}:
      +zs = S.replaced(ys,i,23n,x)
      good(xs,zs,n,b,Equal.trans(Nat,S.rows(zs),S.rows(ys),n,R.length(ys,i,23n,x),length))

def set(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+b: Bool,+x: Nat,
        length: {S.rows(ys) == n : Nat}) ->
  Proper(xs,n,P.pair(b,S.update(S.set_row(ys,i,23n,x),S.Good{D.record(xs,ys)},5n))):
  %Equal.sym(S.Value,S.set_row(ys,i,23n,x),S.within(Nat.is_lt(i,S.rows(ys)),S.table(S.replaced(ys,i,23n,x))),
    L.edit(ys,i,23n,x)) : Proper(xs,n,P.pair(b,S.update(_,S.Good{D.record(xs,ys)},5n)))
  revised(xs,ys,n,i,b,x,Nat.is_lt(i,S.rows(ys)),length)

def assigned(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+b: Bool,+v: S.Value,
             length: {S.rows(ys) == n : Nat}) ->
  Proper(xs,n,P.pair(b,S.update(S.apply(~S.revise,S.table(ys),S.apply(~S.pair,S.word(i),
    S.apply(~S.pair,S.word(23n),v))),S.Good{D.record(xs,ys)},5n))):
  match v:
    case S.Fault{}: fault(xs,n)
    case S.Good{S.Bit{_}}: fault(xs,n)
    case S.Good{S.Word{+k}}: set(xs,ys,n,i,b,k,length)
    case S.Good{S.Limit{True{},0n}}: set(xs,ys,n,i,b,S.all_ones(ys),length)
    case S.Good{S.Limit{True{},1n+ +k}}: set(xs,ys,n,i,b,B.boundary(True{},1n+k),length)
    case S.Good{S.Limit{False{},+k}}: set(xs,ys,n,i,b,B.boundary(False{},k),length)
    case S.Good{S.Power{+k}}: set(xs,ys,n,i,b,Z.weight(k),length)
    case S.Good{S.Flags{+bs}}: set(xs,ys,n,i,b,B.value(bs),length)
    case S.Good{S.Int{_,_}}: fault(xs,n)
    case S.Good{S.Float{_,_}}: fault(xs,n)
    case S.Good{S.View{_,_,_}}: fault(xs,n)
    case S.Good{S.Pair{p,q}}:
      C.pair(w => Proper(xs,n,P.pair(b,S.update(w,S.Good{D.record(xs,ys)},5n))),ys,i,23n,p,q,fault(xs,n),
        x => set(xs,ys,n,i,b,x,length))
    case S.Good{S.Buffer{_,_}}: fault(xs,n)
    case S.Good{S.Table{_}}: fault(xs,n)
    case S.Good{S.Row{_}}: fault(xs,n)
    case S.Good{S.PendingRow{_}}: fault(xs,n)
    case S.Good{S.EmptyRecord{}}: fault(xs,n)
    case S.Good{S.Field{_,_,_}}: fault(xs,n)

def skip(+xs: List<&2,List<&2,Nat>>,+n: Nat,+b: Bool,+v: S.Value,+x: S.Value,next: Proper(xs,n,P.pair(b,x))) ->
  Proper(xs,n,P.pair(b,S.seq(v,x))):
  match v:
    case S.Fault{}: fault(xs,n)
    case S.Good{_}: next

def saving(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+b: Bool,+old: S.Value,
           +tag: S.Value,+bits: Nat,length: {S.rows(ys) == n : Nat}) ->
  Proper(xs,n,P.pair(b,F.save(xs,ys,i,old,tag,bits))):
  +cur = S.choose(S.binary(S.Ne{},S.Exact{},S.apply(~S.shr_signed,old,S.word(16n)),tag),
    S.binary(S.ShiftLeft{64n},S.Exact{},tag,S.word(16n)),old)
  +set = F.assign(xs,ys,i,cur,bits)
  +keep = S.binary(S.AndNot64{},S.Exact{},cur,S.word(3n))
  +value = S.binary(S.BitOr{64n},S.Exact{},keep,S.binary(S.ShiftLeft{64n},S.Exact{},S.word(bits),S.word(0n)))
  skip(xs,n,b,old,S.seq(cur,set),skip(xs,n,b,cur,set,assigned(xs,ys,n,i,b,value,length)))

def setter(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+f: Bool,+v: Bool,+test: Bool,
           +p: S.Policy,+length: {S.rows(ys) == n : Nat}) -> Proper(xs,n,F.source(xs,ys,i,f,v,test,p)):
  +guard = F.check(test,ys,i,f)
  +old = S.within(Nat.is_lt(i,S.rows(ys)),S.word(P.prior(ys,i)))
  +rec : S.Value = S.Good{D.record(xs,ys)}
  +save = F.save(xs,ys,i,old,F.tag(i,p),P.payload(v))
  +value = S.choose(S.bit(f),rec,save)
  choose(xs,n,guard,P.pair(v,S.choose(guard,value,S.Fault{})),S.Fault{},
    pick(w => Proper(xs,n,P.pair(v,w)),guard,value,S.Fault{},fault(xs,n),
      pick(w => Proper(xs,n,P.pair(v,w)),S.bit(f),rec,save,fault(xs,n),good(xs,ys,n,v,length),
        saving(xs,ys,n,i,v,old,F.tag(i,p),P.payload(v),length)),fault(xs,n)),fault(xs,n))

def stepped(+xs: List<&2,List<&2,Nat>>,+n: Nat,+stop: Bool,+inside: Bool,+hit: Bool,+yes: S.Value,+no: S.Value,+tail: S.Value,
            a: Proper(xs,n,yes),b: Proper(xs,n,no),c: Proper(xs,n,tail)) ->
  Proper(xs,n,N.step(stop,inside,hit,yes,no,tail)):
  match stop inside hit:
    case True{} _ _: b
    case False{} False{} _: fault(xs,n)
    case False{} True{} True{}: a
    case False{} True{} False{}: c

def scanned(k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+i: Nat,+j: Nat,+f: Bool,+test: Bool,
            +p: S.Policy,+length: {S.rows(ys) == n : Nat}) ->
  Proper(xs,n,D.scan(k,xs,ys,j,F.source(xs,ys,i,f,True{},test,p),F.source(xs,ys,i,f,False{},test,p))):
  match k:
    case 0n: fault(xs,n)
    case 1n+ +k:
      +row = S.row_at(xs,j)
      +next = S.link(True{},S.cell(row,6n))
      +yes = F.source(xs,ys,i,f,True{},test,p)
      +no = F.source(xs,ys,i,f,False{},test,p)
      stepped(xs,n,Cmp.is_lt(Z.compare(j,0n)),Nat.is_lt(j,S.rows(xs)),D.field(ys,row),yes,no,D.scan(k,xs,ys,next,yes,no),
        setter(xs,ys,n,i,f,True{},test,p,length),setter(xs,ys,n,i,f,False{},test,p,length),
        scanned(k,xs,ys,n,i,next,f,test,p,length))

def source(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+f: Bool,+test: Bool,+p: S.Policy) ->
  Proper(xs,S.rows(ys),T.source(xs,ys,i,f,test,p)):
  +n = S.rows(ys)
  +yes = F.source(xs,ys,i,f,True{},test,p)
  +no = F.source(xs,ys,i,f,False{},test,p)
  +tail = T.rest(xs,ys,i,yes,no)
  +known = T.known(ys,i,test,p)
  +root = T.root(xs,ys,i,test)
  +rec : S.Value = S.Good{D.record(xs,ys)}
  +hit = S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},known,S.word(1n)),rec)
  +miss = S.choose(root,no,tail)
  +old = S.binary(S.SignedGe{},S.Exact{},known,S.word(0n))
  choose(xs,n,T.ignore(ys,i),S.apply(~S.pair,S.bit(False{}),rec),S.seq(known,S.choose(old,hit,miss)),
    good(xs,ys,n,False{},{==}),
    after(xs,n,known,S.choose(old,hit,miss),choose(xs,n,old,hit,miss,stored(xs,ys,n,known,{==}),
      choose(xs,n,root,no,tail,setter(xs,ys,n,i,f,False{},test,p,{==}),
        within(xs,n,Nat.is_lt(i,S.rows(ys)),D.scan(1n+S.rows(xs),xs,ys,D.cell(ys,i,4n),yes,no),
          scanned(1n+S.rows(xs),xs,ys,n,i,D.cell(ys,i,4n),f,test,p,{==}))))))
