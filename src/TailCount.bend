import Base
import ./CloneStable.bend as Q
import ./ImageTypeRule.bend as X
import ./MemoStable.bend as M
import ./RegionCache.bend as C
import ./RegionGraph.bend as A
import ./RegionRows.bend as W
import ./RegionRule.bend as B
import ./RelativeRule.bend as V
import ./RelativeStable.bend as R
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./RunRule.bend as E
import ./SizeFrame.bend as F
import ./SizeGraph.bend as J
import ./StageFrame.bend as K
import ./StorageRule.bend as P
import ./StageRule.bend as Y
import ./StorageGraph.bend as G
import ./StorageStable.bend as H
import ./TailRule.bend as U

# No query adds or removes a row. The source fixes its budgets from the
# rows at the entry, and every nested query starts from the same count.
def Count(n: Nat,r: X.Reply) -> Data:
  match r:
    case X.Failed{}: {0n == 0n : Nat}
    case X.Flagged{_,zs}: {S.rows(zs) == n : Nat}

def Counts(+n: Nat,-f: @+zs: U.Rows() -> X.Reply) -> Type:
  @+zs: U.Rows() -> @+size: {S.rows(zs) == n : Nat} -> Count(n,f(zs))

def also(+n: Nat,+r: X.Reply,-yes: @+zs: U.Rows() -> X.Reply,-no: @+zs: U.Rows() -> X.Reply,
         size: Count(n,r),one: Counts(n,yes),two: Counts(n,no)) -> Count(n,U.also(r,yes,no)):
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: one(zs,size)
    case X.Flagged{False{},zs}: two(zs,size)

def keep(+n: Nat,+b: Bool) -> Counts(n,U.keep(b)):
  +zs => +size => size

def pick(+n: Nat,+t: Bool,+a: X.Reply,+b: X.Reply,one: Count(n,a),two: Count(n,b)) -> Count(n,Bool.pick(X.Reply,t,a,b)):
  match t:
    case True{}: one
    case False{}: two

def allow(+n: Nat,+check: U.Mode,+ok: Bool,+r: X.Reply,+size: Count(n,r)) -> Count(n,U.allow(check,ok,r)):
  match check ok:
    case U.Plain{+p} _: size
    case U.Checked{} True{}: size
    case U.Checked{} False{}: {==}

def held(+old: Nat,+n: Nat,+r: X.Reply,size: {old == n : Nat},ok: Q.Held(F.Count{},old,r)) -> Count(n,r):
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,zs}: Equal.trans(Nat,S.rows(zs),old,n,ok,size)

def fixed(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.fixed(check,xs,zs,k)):
  +zs => +size =>
    +r = P.run(P.plan(xs,zs),U.policy(check),xs,zs,D.At{k})
    allow(n,check,G.allowed(xs,zs,k),r,held(S.rows(zs),n,r,size,H.frame(P.plan(xs,zs),F.Count{},U.policy(check),xs,zs,D.At{k},{==})))

def relative(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.relative(check,xs,zs,k)):
  +zs => +size =>
    +r = V.run(P.plan(xs,zs),True{},U.policy(check),False{},xs,zs,D.At{k})
    allow(n,check,G.allowed(xs,zs,k),r,held(S.rows(zs),n,r,size,
      R.frame(P.plan(xs,zs),F.Count{},True{},U.policy(check),False{},xs,zs,D.At{k},{==})))

def zero(+old: Nat,+n: Nat,+r: C.Reply,size: {old == n : Nat},ok: W.Held(F.Count{},old,r)) -> Count(n,U.zero(r)):
  match r:
    case C.Failed{}: {==}
    case C.Width{_,zs}: Equal.trans(Nat,S.rows(zs),old,n,ok,size)

def width(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.width(check,xs,zs,k)):
  +zs => +size =>
    +r = B.run(P.plan(xs,zs),U.policy(check),1n,xs,zs,D.At{k},0n)
    allow(n,check,A.allowed(xs,zs,k),U.zero(r),zero(S.rows(zs),n,r,size,
      W.frame(P.plan(xs,zs),F.Count{},U.policy(check),1n,xs,zs,D.At{k},0n,{==})))

def heavy(+old: Nat,+n: Nat,+r: D.Reply,size: {old == n : Nat},ok: F.Held(F.Count{},old,r)) -> Count(n,U.heavy(r)):
  match r:
    case D.Failed{}: {==}
    case D.Sized{_,zs}: Equal.trans(Nat,S.rows(zs),old,n,ok,size)

def size(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.size(check,xs,zs,k)):
  +zs => +count =>
    +r = X.classify(xs,zs,k,U.policy(check))
    allow(n,check,J.allowed(xs,zs,k),U.heavy(r),heavy(S.rows(zs),n,r,count,
      F.observe(P.plan(xs,zs),F.Count{},U.policy(check),xs,zs,D.At{k},D.Class0{},{==})))

def self(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.self(check,xs,zs,k)):
  +zs => +size =>
    +r = E.run(U.policy(check),xs,zs,k)
    allow(n,check,U.holds(U.admits(xs,zs,k)),r,held(S.rows(zs),n,r,size,K.observe(F.Count{},U.policy(check),xs,zs,k,{==})))

def item(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.item(check,xs,zs,k)):
  +zs => +size => also(n,U.fixed(check,xs,zs,k),+ws => U.width(check,xs,ws,k),U.keep(False{}),
    fixed(n,check,xs,k)(zs,size),width(n,check,xs,k),keep(n,False{}))

def fields(+links: Nat,+n: Nat,+check: U.Mode,+i: Nat,+xs: U.Rows(),+j: Nat) -> Counts(n,+zs => U.scan(links,check,i,xs,zs,j)):
  match links:
    case 0n: +zs => +size => {==}
    case 1n+ +m:
      +zs => +size =>
        +row = S.row_at(xs,j)
        +k = D.wide(row,10n)
        +next = D.wide(row,6n)
        +end : X.Reply = X.Flagged{True{},zs}
        +here = Bool.pick(X.Reply,D.active(row),U.item(check,xs,zs,k),end)
        +rest = U.also(here,+ws => U.scan(m,check,i,xs,ws,next),U.keep(False{}))
        +inner = Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),rest,X.Failed{})
        +turn = Bool.pick(X.Reply,Nat.is_ne(j,S.cell(S.row_at(zs,i),16n)),inner,end)
        pick(n,D.nonnegative(j),Bool.pick(X.Reply,Nat.is_lt(i,S.rows(zs)),turn,X.Failed{}),end,
          pick(n,Nat.is_lt(i,S.rows(zs)),turn,X.Failed{},
            pick(n,Nat.is_ne(j,S.cell(S.row_at(zs,i),16n)),inner,end,
              pick(n,Nat.is_lt(j,S.rows(xs)),rest,X.Failed{},
                also(n,here,+ws => U.scan(m,check,i,xs,ws,next),U.keep(False{}),
                  pick(n,D.active(row),U.item(check,xs,zs,k),end,item(n,check,xs,k)(zs,size),size),
                  fields(m,n,check,i,xs,next),keep(n,False{})),{==}),size),{==}),size)

# Failure at a missing row keeps the count for free.
def only(+n: Nat,+t: Bool,-r: X.Reply,go: Count(n,r)) -> Count(n,Bool.pick(X.Reply,t,r,X.Failed{})):
  match t:
    case True{}: go
    case False{}: {==}

def cell(+n: Nat,+zs: U.Rows(),+i: Nat,+c: Nat,-next: @+v: Nat -> X.Reply,go: Count(n,next(S.cell(S.row_at(zs,i),c)))) -> Count(n,U.cell(zs,i,c,next)):
  only(n,Nat.is_lt(i,S.rows(zs)),next(S.cell(S.row_at(zs,i),c)),go)

def element(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.element(check,xs,zs,k)):
  +zs => +size => cell(n,zs,k,1n,+e => U.relative(check,xs,zs,e),relative(n,check,xs,S.cell(S.row_at(zs,k),1n))(zs,size))

def prefix(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat) -> Counts(n,+zs => U.prefix(check,xs,zs,i)):
  +zs => +size =>
    +decl = S.cell(S.row_at(zs,i),3n)
    +j = D.wide(S.row_at(xs,decl),4n)
    cell(n,zs,i,3n,+d => U.node(xs,d,4n,+j => U.scan(1n+S.rows(xs),check,i,xs,zs,j)),
      only(n,Nat.is_lt(decl,S.rows(xs)),U.scan(1n+S.rows(xs),check,i,xs,zs,j),fields(1n+S.rows(xs),n,check,i,xs,j)(zs,size)))

def linked(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+r: X.Reply,size: Count(n,r)) -> Count(n,U.linked(check,xs,i,r)):
  also(n,r,+zs => U.also(U.relative(check,xs,zs,i),U.keep(True{}),U.keep(True{})),+zs => U.relative(check,xs,zs,i),size,
    +zs => +size => also(n,U.relative(check,xs,zs,i),U.keep(True{}),U.keep(True{}),relative(n,check,xs,i)(zs,size),
      keep(n,True{}),keep(n,True{})),
    relative(n,check,xs,i))

def after(+n: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+k: Nat,+rec: Bool) ->
  Counts(n,+zs => U.after(check,xs,zs,i,+ws => Bool.pick(X.Reply,rec,X.Flagged{True{},ws},U.element(check,xs,ws,k)))):
  +zs => +size => also(n,U.prefix(check,xs,zs,i),
    +ws => U.linked(check,xs,i,Bool.pick(X.Reply,rec,X.Flagged{True{},ws},U.element(check,xs,ws,k))),U.keep(False{}),
    prefix(n,check,xs,i)(zs,size),
    +ws => +size => linked(n,check,xs,i,Bool.pick(X.Reply,rec,X.Flagged{True{},ws},U.element(check,xs,ws,k)),
      pick(n,rec,X.Flagged{True{},ws},U.element(check,xs,ws,k),size,element(n,check,xs,k)(ws,size))),keep(n,False{}))

def growing(+n: Nat,+check: U.Mode,+xs: U.Rows(),+k: Nat) -> Counts(n,+zs => U.growing(check,xs,zs,k)):
  +zs => +size =>
    +no : X.Reply = X.Flagged{False{},zs}
    +yes = U.flip(U.self(check,xs,zs,k))
    +here = Bool.pick(X.Reply,Y.growing(S.row_at(zs,k)),yes,no)
    pick(n,D.nonnegative(k),Bool.pick(X.Reply,Nat.is_lt(k,S.rows(zs)),here,X.Failed{}),no,
      only(n,Nat.is_lt(k,S.rows(zs)),here,pick(n,Y.growing(S.row_at(zs,k)),yes,no,
        also(n,U.self(check,xs,zs,k),U.keep(False{}),U.keep(True{}),self(n,check,xs,k)(zs,size),keep(n,False{}),keep(n,True{})),size)),size)

def follow(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,+k: Nat,down: Counts(n,+zs => U.run(m,check,xs,zs,k))) ->
  Counts(n,+zs => U.follow(check,xs,zs,i,k,+ws => +k => U.run(m,check,xs,ws,k))):
  +zs => +size => also(n,U.growing(check,xs,zs,k),+ws => U.after(check,xs,ws,i,+ts => U.element(check,xs,ts,k)),
    +ws => U.also(U.run(m,check,xs,ws,k),+ts => U.after(check,xs,ts,i,U.keep(True{})),U.keep(False{})),
    growing(n,check,xs,k)(zs,size),after(n,check,xs,i,k,False{}),
    +ws => +size => also(n,U.run(m,check,xs,ws,k),+ts => U.after(check,xs,ts,i,U.keep(True{})),U.keep(False{}),
      down(ws,size),after(n,check,xs,i,k,True{}),keep(n,False{})))

def Every(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows()) -> Type:
  @+k: Nat -> Counts(n,+zs => U.run(m,check,xs,zs,k))

def record(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,down: Every(n,m,check,xs)) ->
  Counts(n,+zs => U.record(check,xs,zs,i,+ws => +k => U.run(m,check,xs,ws,k))):
  +zs => +size =>
    +stop = S.cell(S.row_at(zs,i),16n)
    +k = D.wide(S.row_at(xs,stop),10n)
    cell(n,zs,i,16n,+v => U.node(xs,v,10n,+k => U.follow(check,xs,zs,i,k,+ws => +k => U.run(m,check,xs,ws,k))),
      only(n,Nat.is_lt(stop,S.rows(xs)),U.follow(check,xs,zs,i,k,+ws => +k => U.run(m,check,xs,ws,k)),
        follow(n,m,check,xs,i,k,down(k))(zs,size)))

def choose(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows(),+i: Nat,down: Every(n,m,check,xs)) ->
  Counts(n,+zs => U.choose(check,xs,zs,i,+ws => +k => U.run(m,check,xs,ws,k))):
  +zs => +count =>
    +row = S.row_at(zs,i)
    +decl = S.cell(row,3n)
    +no : X.Reply = X.Flagged{False{},zs}
    +yes = U.inspect(check,xs,zs,i,+ws => +k => U.run(m,check,xs,ws,k))
    +here = Bool.pick(X.Reply,U.candidate(xs,row),yes,no)
    pick(n,Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(decl)),Bool.pick(X.Reply,Nat.is_lt(decl,S.rows(xs)),here,X.Failed{}),no,
      only(n,Nat.is_lt(decl,S.rows(xs)),here,pick(n,U.candidate(xs,row),yes,no,
        also(n,U.size(check,xs,zs,i),+ws => U.record(check,xs,ws,i,+ts => +k => U.run(m,check,xs,ts,k)),U.keep(False{}),
          size(n,check,xs,i)(zs,count),record(n,m,check,xs,i,down),keep(n,False{})),count)),count)

def commit(+n: Nat,+i: Nat,+r: X.Reply,size: Count(n,r)) -> Count(n,U.commit(i,r)):
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+zs}:
      only(n,Nat.is_lt(i,S.rows(zs)),X.Flagged{b,U.changed(zs,i,b)},
        Equal.trans(Nat,S.rows(U.changed(zs,i,b)),S.rows(zs),n,M.update(F.Count{},zs,i,24n,b,{==},M.tail()),size))

def select(+n: Nat,+zs: U.Rows(),+h: Maybe<&2,D.Class>,-r: X.Reply,size: {S.rows(zs) == n : Nat},go: Count(n,r)) ->
  Count(n,X.select(zs,h,r)):
  match h:
    case Some{_}: size
    case None{}: go

def run(+n: Nat,+m: Nat,+check: U.Mode,+xs: U.Rows()) -> Every(n,m,check,xs):
  match m:
    case 0n: +i => +zs => +size => {==}
    case 1n+ +d:
      +i => +zs => +size =>
        +r = U.choose(check,xs,zs,i,+ws => +k => U.run(d,check,xs,ws,k))
        +ok = Bool.and(Nat.is_lt(i,S.rows(zs)),U.fits(check,i))
        +hit = U.lookup(zs,i)
        pick(n,X.outside(i,zs),X.Flagged{False{},zs},Bool.pick(X.Reply,ok,X.select(zs,hit,U.commit(i,r)),X.Failed{}),size,
          only(n,ok,X.select(zs,hit,U.commit(i,r)),select(n,zs,hit,U.commit(i,r),size,
            commit(n,i,r,choose(n,d,check,xs,i,run(n,d,check,xs))(zs,size)))))
