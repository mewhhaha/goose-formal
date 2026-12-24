import Base
import ./GuardEntry.bend as E
import ./ImageTypeRule.bend as X
import ./RegionGraph.bend as A
import ./Semantics.bend as S
import ./SizeBounds.bend as B
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./StageRule.bend as K
import ./StorageGraph.bend as H
import ./TailRule.bend as U

# The checked rule only adds failures. Whenever it answers, the plain
# rule gives the same answer and the same rows.
def Below(a: X.Reply,b: X.Reply) -> Data:
  match a:
    case X.Failed{}: Unit
    case X.Flagged{x,zs}: {b == X.Flagged{x,zs} : X.Reply}

def self(+r: X.Reply) -> Below(r,r):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{x,zs}: {==}

def Under(-f: @+zs: U.Rows() -> X.Reply,-g: @+zs: U.Rows() -> X.Reply) -> Type:
  @+zs: U.Rows() -> Below(f(zs),g(zs))

def also(+a: X.Reply,+b: X.Reply,-f: @+zs: U.Rows() -> X.Reply,-g: @+zs: U.Rows() -> X.Reply,
         -h: @+zs: U.Rows() -> X.Reply,-k: @+zs: U.Rows() -> X.Reply,
         le: Below(a,b),yes: Under(f,g),no: Under(h,k)) -> Below(U.also(a,f,h),U.also(b,g,k)):
  match a:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},+zs}:
      %Equal.sym(X.Reply,b,X.Flagged{True{},zs},le) : Below(f(zs),U.also(_,g,k))
      yes(zs)
    case X.Flagged{False{},+zs}:
      %Equal.sym(X.Reply,b,X.Flagged{False{},zs},le) : Below(h(zs),U.also(_,g,k))
      no(zs)

def keep(+b: Bool) -> Under(U.keep(b),U.keep(b)):
  +zs => {==}

def pick(+t: Bool,+a: X.Reply,+b: X.Reply,+c: X.Reply,+d: X.Reply,yes: Below(a,b),no: Below(c,d)) ->
  Below(Bool.pick(X.Reply,t,a,c),Bool.pick(X.Reply,t,b,d)):
  match t:
    case True{}: yes
    case False{}: no

def allow(+ok: Bool,+r: X.Reply) -> Below(U.allow(U.Checked{},ok,r),r):
  match ok:
    case True{}: self(r)
    case False{}: Unit{}

def permit(+v: S.Value,+r: X.Reply) -> Below(U.permit(v,r),r):
  allow(U.holds(v),r)

def flip(+a: X.Reply,+b: X.Reply,le: Below(a,b)) -> Below(U.flip(a),U.flip(b)):
  also(a,b,U.keep(False{}),U.keep(False{}),U.keep(True{}),U.keep(True{}),le,keep(False{}),keep(True{}))

def fixed(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Below(U.fixed(U.Checked{},xs,ys,k),U.fixed(U.Plain{S.Exact{}},xs,ys,k)):
  allow(H.allowed(xs,ys,k),U.fixed(U.Plain{S.Exact{}},xs,ys,k))

def relative(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Below(U.relative(U.Checked{},xs,ys,k),U.relative(U.Plain{S.Exact{}},xs,ys,k)):
  allow(H.allowed(xs,ys,k),U.relative(U.Plain{S.Exact{}},xs,ys,k))

def width(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Below(U.width(U.Checked{},xs,ys,k),U.width(U.Plain{S.Exact{}},xs,ys,k)):
  allow(A.allowed(xs,ys,k),U.width(U.Plain{S.Exact{}},xs,ys,k))

def size(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Below(U.size(U.Checked{},xs,ys,k),U.size(U.Plain{S.Exact{}},xs,ys,k)):
  allow(J.allowed(xs,ys,k),U.size(U.Plain{S.Exact{}},xs,ys,k))

def item(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Below(U.item(U.Checked{},xs,ys,k),U.item(U.Plain{S.Exact{}},xs,ys,k)):
  also(U.fixed(U.Checked{},xs,ys,k),U.fixed(U.Plain{S.Exact{}},xs,ys,k),+zs => U.width(U.Checked{},xs,zs,k),+zs => U.width(U.Plain{S.Exact{}},xs,zs,k),
    U.keep(False{}),U.keep(False{}),fixed(xs,ys,k),+zs => width(xs,zs,k),keep(False{}))

def here(check: U.Mode,+xs: U.Rows(),+ys: U.Rows(),+j: Nat) -> X.Reply:
  Bool.pick(X.Reply,D.active(S.row_at(xs,j)),U.item(check,xs,ys,D.wide(S.row_at(xs,j),10n)),X.Flagged{True{},ys})

def scan(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat) -> Below(U.scan(n,U.Checked{},i,xs,ys,j),U.scan(n,U.Plain{S.Exact{}},i,xs,ys,j)):
  match n:
    case 0n: Unit{}
    case 1n+ +m:
      +row = S.row_at(xs,j)
      +key = D.wide(row,10n)
      +next = D.wide(row,6n)
      +yes : X.Reply = X.Flagged{True{},ys}
      +stop = S.cell(S.row_at(ys,i),16n)
      +a = U.also(here(U.Checked{},xs,ys,j),+zs => U.scan(m,U.Checked{},i,xs,zs,next),U.keep(False{}))
      +b = U.also(here(U.Plain{S.Exact{}},xs,ys,j),+zs => U.scan(m,U.Plain{S.Exact{}},i,xs,zs,next),U.keep(False{}))
      +c = Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),a,X.Failed{})
      +d = Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),b,X.Failed{})
      +e = Bool.pick(X.Reply,Nat.is_ne(j,stop),c,yes)
      +f = Bool.pick(X.Reply,Nat.is_ne(j,stop),d,yes)
      pick(D.nonnegative(j),U.cell(ys,i,16n,+v => Bool.pick(X.Reply,Nat.is_ne(j,v),c,yes)),
        U.cell(ys,i,16n,+v => Bool.pick(X.Reply,Nat.is_ne(j,v),d,yes)),yes,yes,
        pick(Nat.is_lt(i,S.rows(ys)),e,f,X.Failed{},X.Failed{},
          pick(Nat.is_ne(j,stop),c,d,yes,yes,
            pick(Nat.is_lt(j,S.rows(xs)),a,b,X.Failed{},X.Failed{},
              also(here(U.Checked{},xs,ys,j),here(U.Plain{S.Exact{}},xs,ys,j),+zs => U.scan(m,U.Checked{},i,xs,zs,next),
                +zs => U.scan(m,U.Plain{S.Exact{}},i,xs,zs,next),U.keep(False{}),U.keep(False{}),
                pick(D.active(row),U.item(U.Checked{},xs,ys,key),U.item(U.Plain{S.Exact{}},xs,ys,key),yes,yes,item(xs,ys,key),{==}),
                +zs => scan(m,xs,zs,i,next),keep(False{})),Unit{}),{==}),Unit{}),{==})

def prefix(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Below(U.prefix(U.Checked{},xs,ys,i),U.prefix(U.Plain{S.Exact{}},xs,ys,i)):
  +decl = S.cell(S.row_at(ys,i),3n)
  +j = D.wide(S.row_at(xs,decl),4n)
  +n : Nat = 1n+S.rows(xs)
  pick(Nat.is_lt(i,S.rows(ys)),U.node(xs,decl,4n,+k => U.scan(n,U.Checked{},i,xs,ys,k)),
    U.node(xs,decl,4n,+k => U.scan(n,U.Plain{S.Exact{}},i,xs,ys,k)),X.Failed{},X.Failed{},
    pick(Nat.is_lt(decl,S.rows(xs)),U.scan(n,U.Checked{},i,xs,ys,j),U.scan(n,U.Plain{S.Exact{}},i,xs,ys,j),X.Failed{},X.Failed{},
      scan(n,xs,ys,i,j),Unit{}),Unit{})

def linked(+xs: U.Rows(),+i: Nat,+a: X.Reply,+b: X.Reply,le: Below(a,b)) ->
  Below(U.linked(U.Checked{},xs,i,a),U.linked(U.Plain{S.Exact{}},xs,i,b)):
  also(a,b,+zs => U.also(U.relative(U.Checked{},xs,zs,i),U.keep(True{}),U.keep(True{})),
    +zs => U.also(U.relative(U.Plain{S.Exact{}},xs,zs,i),U.keep(True{}),U.keep(True{})),
    +zs => U.relative(U.Checked{},xs,zs,i),+zs => U.relative(U.Plain{S.Exact{}},xs,zs,i),le,
    +zs => also(U.relative(U.Checked{},xs,zs,i),U.relative(U.Plain{S.Exact{}},xs,zs,i),U.keep(True{}),U.keep(True{}),
      U.keep(True{}),U.keep(True{}),relative(xs,zs,i),keep(True{}),keep(True{})),+zs => relative(xs,zs,i))

def element(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Below(U.element(U.Checked{},xs,ys,k),U.element(U.Plain{S.Exact{}},xs,ys,k)):
  +e = S.cell(S.row_at(ys,k),1n)
  pick(Nat.is_lt(k,S.rows(ys)),U.relative(U.Checked{},xs,ys,e),U.relative(U.Plain{S.Exact{}},xs,ys,e),X.Failed{},X.Failed{},relative(xs,ys,e),Unit{})

# The tail of the current record is either already answered or an array
# element that is asked now.
def ending(check: U.Mode,t: Maybe<&2,Nat>,+xs: U.Rows(),+zs: U.Rows()) -> X.Reply:
  match t:
    case None{}: X.Flagged{True{},zs}
    case Some{k}: U.element(check,xs,zs,k)

def last(+t: Maybe<&2,Nat>,+xs: U.Rows(),+zs: U.Rows()) -> Below(ending(U.Checked{},t,xs,zs),ending(U.Plain{S.Exact{}},t,xs,zs)):
  match t:
    case None{}: {==}
    case Some{k}: element(xs,zs,k)

def after(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+t: Maybe<&2,Nat>) ->
  Below(U.after(U.Checked{},xs,ys,i,+zs => ending(U.Checked{},t,xs,zs)),U.after(U.Plain{S.Exact{}},xs,ys,i,+zs => ending(U.Plain{S.Exact{}},t,xs,zs))):
  also(U.prefix(U.Checked{},xs,ys,i),U.prefix(U.Plain{S.Exact{}},xs,ys,i),+zs => U.linked(U.Checked{},xs,i,ending(U.Checked{},t,xs,zs)),
    +zs => U.linked(U.Plain{S.Exact{}},xs,i,ending(U.Plain{S.Exact{}},t,xs,zs)),U.keep(False{}),U.keep(False{}),prefix(xs,ys,i),
    +zs => linked(xs,i,ending(U.Checked{},t,xs,zs),ending(U.Plain{S.Exact{}},t,xs,zs),last(t,xs,zs)),keep(False{}))

def growing(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Below(U.growing(U.Checked{},xs,ys,k),U.growing(U.Plain{S.Exact{}},xs,ys,k)):
  +no : X.Reply = X.Flagged{False{},ys}
  +a = U.flip(U.self(U.Checked{},xs,ys,k))
  +b = U.flip(U.self(U.Plain{S.Exact{}},xs,ys,k))
  +t = K.growing(S.row_at(ys,k))
  pick(D.nonnegative(k),Bool.pick(X.Reply,Nat.is_lt(k,S.rows(ys)),Bool.pick(X.Reply,t,a,no),X.Failed{}),
    Bool.pick(X.Reply,Nat.is_lt(k,S.rows(ys)),Bool.pick(X.Reply,t,b,no),X.Failed{}),no,no,
    pick(Nat.is_lt(k,S.rows(ys)),Bool.pick(X.Reply,t,a,no),Bool.pick(X.Reply,t,b,no),X.Failed{},X.Failed{},
      pick(t,a,b,no,no,flip(U.self(U.Checked{},xs,ys,k),U.self(U.Plain{S.Exact{}},xs,ys,k),permit(U.admits(xs,ys,k),U.self(U.Plain{S.Exact{}},xs,ys,k))),{==}),
      Unit{}),{==})

def Child(+n: Nat,+xs: U.Rows()) -> Type:
  @+zs: U.Rows() -> @+k: Nat -> Below(U.run(n,U.Checked{},xs,zs,k),U.run(n,U.Plain{S.Exact{}},xs,zs,k))

def child(+n: Nat,check: U.Mode,+xs: U.Rows()) -> U.Child():
  +check = check
  +zs => +k => U.run(n,check,xs,zs,k)

def follow(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+k: Nat,run: Child(n,xs)) ->
  Below(U.follow(U.Checked{},xs,ys,i,k,child(n,U.Checked{},xs)),U.follow(U.Plain{S.Exact{}},xs,ys,i,k,child(n,U.Plain{S.Exact{}},xs))):
  also(U.growing(U.Checked{},xs,ys,k),U.growing(U.Plain{S.Exact{}},xs,ys,k),
    +zs => U.after(U.Checked{},xs,zs,i,+ts => U.element(U.Checked{},xs,ts,k)),+zs => U.after(U.Plain{S.Exact{}},xs,zs,i,+ts => U.element(U.Plain{S.Exact{}},xs,ts,k)),
    +zs => U.also(U.run(n,U.Checked{},xs,zs,k),+ts => U.after(U.Checked{},xs,ts,i,U.keep(True{})),U.keep(False{})),
    +zs => U.also(U.run(n,U.Plain{S.Exact{}},xs,zs,k),+ts => U.after(U.Plain{S.Exact{}},xs,ts,i,U.keep(True{})),U.keep(False{})),
    growing(xs,ys,k),+zs => after(xs,zs,i,Some{k}),
    +zs => also(U.run(n,U.Checked{},xs,zs,k),U.run(n,U.Plain{S.Exact{}},xs,zs,k),+ts => U.after(U.Checked{},xs,ts,i,U.keep(True{})),
      +ts => U.after(U.Plain{S.Exact{}},xs,ts,i,U.keep(True{})),U.keep(False{}),U.keep(False{}),run(zs,k),
      +ts => after(xs,ts,i,None{}),keep(False{})))

def record(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,run: Child(n,xs)) ->
  Below(U.record(U.Checked{},xs,ys,i,child(n,U.Checked{},xs)),U.record(U.Plain{S.Exact{}},xs,ys,i,child(n,U.Plain{S.Exact{}},xs))):
  +stop = S.cell(S.row_at(ys,i),16n)
  +k = D.wide(S.row_at(xs,stop),10n)
  +a = U.follow(U.Checked{},xs,ys,i,k,child(n,U.Checked{},xs))
  +b = U.follow(U.Plain{S.Exact{}},xs,ys,i,k,child(n,U.Plain{S.Exact{}},xs))
  pick(Nat.is_lt(i,S.rows(ys)),Bool.pick(X.Reply,Nat.is_lt(stop,S.rows(xs)),a,X.Failed{}),
    Bool.pick(X.Reply,Nat.is_lt(stop,S.rows(xs)),b,X.Failed{}),X.Failed{},X.Failed{},
    pick(Nat.is_lt(stop,S.rows(xs)),a,b,X.Failed{},X.Failed{},follow(n,xs,ys,i,k,run),Unit{}),Unit{})

def inspect(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,run: Child(n,xs)) ->
  Below(U.inspect(U.Checked{},xs,ys,i,child(n,U.Checked{},xs)),U.inspect(U.Plain{S.Exact{}},xs,ys,i,child(n,U.Plain{S.Exact{}},xs))):
  also(U.size(U.Checked{},xs,ys,i),U.size(U.Plain{S.Exact{}},xs,ys,i),+zs => U.record(U.Checked{},xs,zs,i,child(n,U.Checked{},xs)),
    +zs => U.record(U.Plain{S.Exact{}},xs,zs,i,child(n,U.Plain{S.Exact{}},xs)),U.keep(False{}),U.keep(False{}),size(xs,ys,i),
    +zs => record(n,xs,zs,i,run),keep(False{}))

def choose(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,run: Child(n,xs)) ->
  Below(U.choose(U.Checked{},xs,ys,i,child(n,U.Checked{},xs)),U.choose(U.Plain{S.Exact{}},xs,ys,i,child(n,U.Plain{S.Exact{}},xs))):
  +row = S.row_at(ys,i)
  +decl = S.cell(row,3n)
  +no : X.Reply = X.Flagged{False{},ys}
  +a = U.inspect(U.Checked{},xs,ys,i,child(n,U.Checked{},xs))
  +b = U.inspect(U.Plain{S.Exact{}},xs,ys,i,child(n,U.Plain{S.Exact{}},xs))
  +c = Bool.pick(X.Reply,U.candidate(xs,row),a,no)
  +d = Bool.pick(X.Reply,U.candidate(xs,row),b,no)
  pick(Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(decl)),Bool.pick(X.Reply,Nat.is_lt(decl,S.rows(xs)),c,X.Failed{}),
    Bool.pick(X.Reply,Nat.is_lt(decl,S.rows(xs)),d,X.Failed{}),no,no,
    pick(Nat.is_lt(decl,S.rows(xs)),c,d,X.Failed{},X.Failed{},
      pick(U.candidate(xs,row),a,b,no,no,inspect(n,xs,ys,i,run),{==}),Unit{}),{==})

def commit(+i: Nat,+a: X.Reply,+b: X.Reply,le: Below(a,b)) -> Below(U.commit(i,a),U.commit(i,b)):
  match a:
    case X.Failed{}: Unit{}
    case X.Flagged{+x,+zs}:
      %Equal.sym(X.Reply,b,X.Flagged{x,zs},le) : Below(U.commit(i,X.Flagged{x,zs}),U.commit(i,_))
      self(U.commit(i,X.Flagged{x,zs}))

def select(+ys: U.Rows(),+h: Maybe<&2,D.Class>,+a: X.Reply,+b: X.Reply,le: Below(a,b)) -> Below(X.select(ys,h,a),X.select(ys,h,b)):
  match h:
    case Some{c}: self(X.select(ys,Some{c},b))
    case None{}: le

# The checked rule stops at a key that the plain one still accepts.
def guarded(+live: Bool,+s: Bool,+t: Bool,+a: X.Reply,+b: X.Reply,fits: @+ok: {s == True{} : Bool} -> {t == True{} : Bool},
            le: Below(a,b)) -> Below(Bool.pick(X.Reply,Bool.and(live,s),a,X.Failed{}),Bool.pick(X.Reply,Bool.and(live,t),b,X.Failed{})):
  match live s:
    case False{} _: Unit{}
    case True{} False{}: Unit{}
    case True{} True{}:
      %Equal.sym(Bool,t,True{},fits({==})) : Below(a,Bool.pick(X.Reply,_,b,X.Failed{}))
      le

def query(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,run: Child(n,xs)) -> Below(U.run(1n+n,U.Checked{},xs,ys,i),U.run(1n+n,U.Plain{S.Exact{}},xs,ys,i)):
  +no : X.Reply = X.Flagged{False{},ys}
  +live = Nat.is_lt(i,S.rows(ys))
  +t = Bool.and(live,B.small(i))
  +u = Bool.and(live,D.valid_key(S.Exact{},i))
  +c = U.choose(U.Checked{},xs,ys,i,child(n,U.Checked{},xs))
  +d = U.choose(U.Plain{S.Exact{}},xs,ys,i,child(n,U.Plain{S.Exact{}},xs))
  +a = X.select(ys,U.lookup(ys,i),U.commit(i,c))
  +b = X.select(ys,U.lookup(ys,i),U.commit(i,d))
  pick(X.outside(i,ys),no,no,Bool.pick(X.Reply,t,a,X.Failed{}),Bool.pick(X.Reply,u,b,X.Failed{}),{==},
    guarded(live,B.small(i),D.valid_key(S.Exact{},i),a,b,+ok => B.width(i,ok),select(ys,U.lookup(ys,i),U.commit(i,c),U.commit(i,d),
      commit(i,c,d,choose(n,xs,ys,i,run)))))

def run(+n: Nat,+xs: U.Rows()) -> Child(n,xs):
  match n:
    case 0n: +ys => +i => Unit{}
    case 1n+ +m: +ys => +i => query(m,xs,ys,i,run(m,xs))
