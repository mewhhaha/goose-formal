import Base
import ./Bits.bend as B
import ./FrameGraph.bend as G
import ./FrameRule.bend as H
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as J
import ./TailRule.bend as T

# An independent rule for cc_flat_relative_image. A cursor is the 32-bit
# next column, sign-extended only when used as a table index. A break
# keeps the advanced cursor, the old relative flag and the updated rows.
type Action is Data:
  Fault{}
  More{cursor: Nat,relative: Bool,rows: T.Rows()}
  Finished{cursor: Nat,relative: Bool,ok: Bool,rows: T.Rows()}

type Route is Data:
  Invalid{}
  EndScan{}
  Skip{}
  Stop{}
  Reference{}

def kind(+t: List<&2,Nat>) -> Route:
  +ref = Bool.and(Nat.is_eq(S.cell(t,0n),7n),
    Bool.and(D.nonnegative(S.cell(t,11n)),D.nonnegative(S.cell(t,13n))))
  +scalar = Bool.or(Nat.is_eq(S.cell(t,0n),3n),Nat.is_eq(S.cell(t,0n),2n))
  Bool.pick(Route,ref,Reference{},Bool.pick(Route,scalar,Skip{},Stop{}))

def row(xs: T.Rows(),j: Nat) -> List<&2,Nat>:
  S.row_at(xs,S.link(True{},j))

def route(+xs: T.Rows(),+ys: T.Rows(),+j: Nat) -> Route:
  +n = row(xs,j)
  +k = D.wide(n,10n)
  +index = S.link(True{},j)
  Bool.pick(Route,D.nonnegative(index),Bool.pick(Route,Nat.is_lt(index,S.rows(xs)),
    Bool.pick(Route,D.active(n),Bool.pick(Route,Nat.is_lt(k,S.rows(ys)),
      kind(S.row_at(ys,k)),Invalid{}),Skip{}),Invalid{}),EndScan{})

# Record just the selected calls. Every reply includes the rows returned
# by that call. Re-read t.element before every subsequent query.
type Calls is Data:
  Failed{}
  Image{a: T.Rows()}
  Unfixed{a: T.Rows(),b: T.Rows()}
  Region{a: T.Rows(),b: T.Rows(),width: Nat,c: T.Rows()}
  Frame{a: T.Rows(),b: T.Rows(),c: T.Rows(),size: Nat,d: T.Rows()}

def element(ys: T.Rows(),k: Nat) -> Nat:
  S.cell(S.row_at(ys,k),1n)

def frame(+check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+i: Nat) -> C.Reply:
  H.allow(check,G.allowed(xs,ys,i),H.run(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),check,H.Owner{},xs,ys,D.At{i},0n))

def framed(a: T.Rows(),b: T.Rows(),c: T.Rows(),r: C.Reply) -> Calls:
  match r:
    case C.Failed{}: Failed{}
    case C.Width{v,d}: Frame{a,b,c,v,d}

def width(check: T.Mode,xs: T.Rows(),k: Nat,+a: T.Rows(),+b: T.Rows(),r: C.Reply) -> Calls:
  match r:
    case C.Failed{}: Failed{}
    case C.Width{0n,+c}: framed(a,b,c,frame(check,xs,c,element(c,k)))
    case C.Width{1n+w,c}: Region{a,b,1n+w,c}

def fixed(+check: T.Mode,+xs: T.Rows(),+k: Nat,a: T.Rows(),r: X.Reply) -> Calls:
  match r:
    case X.Failed{}: Failed{}
    case X.Flagged{False{},b}: Unfixed{a,b}
    case X.Flagged{True{},+b}: width(check,xs,k,a,b,H.width(check,xs,b,element(b,k)))

def image(+check: T.Mode,+xs: T.Rows(),+k: Nat,r: X.Reply) -> Calls:
  match r:
    case X.Failed{}: Failed{}
    case X.Flagged{True{},a}: Image{a}
    case X.Flagged{False{},+a}: fixed(check,xs,k,a,T.fixed(check,xs,a,element(a,k)))

def calls(+check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+k: Nat) -> Calls:
  image(check,xs,k,H.imaged(check,xs,ys,element(ys,k)))

def compare(+j: Nat,b: Bool,+zs: T.Rows(),k: Nat,w: Nat) -> Action:
  +e = element(zs,k)
  Bool.pick(Action,Nat.is_lt(e,S.rows(zs)),Bool.pick(Action,Nat.is_eq(w,S.cell(S.row_at(zs,e),7n)),
    More{j,True{},zs},Finished{j,b,False{},zs}),Fault{})

def decide(k: Nat,j: Nat,b: Bool,r: Calls) -> Action:
  match r:
    case Failed{}: Fault{}
    case Image{a}: More{j,True{},a}
    case Unfixed{a,zs}: Finished{j,b,False{},zs}
    case Region{a,c,w,zs}: Finished{j,b,False{},zs}
    case Frame{a,c,d,w,zs}: compare(j,b,zs,k,w)

def select(check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+j: Nat,b: Bool,r: Route) -> Action:
  match r:
    case Invalid{}: Fault{}
    case EndScan{}: Finished{j,b,True{},ys}
    case Skip{}: More{S.cell(row(xs,j),6n),b,ys}
    case Stop{}: Finished{S.cell(row(xs,j),6n),b,False{},ys}
    case Reference{}:
      +k = D.wide(row(xs,j),10n)
      decide(k,S.cell(row(xs,j),6n),b,calls(check,xs,ys,k))

def step(check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+j: Nat,b: Bool) -> Action:
  select(check,xs,ys,j,b,route(xs,ys,j))

def resume(a: Action,rest: @+ys: T.Rows() -> @+j: Nat -> @+b: Bool -> Action) -> Action:
  match a:
    case More{j,b,ys}: rest(ys,j,b)
    case other: other

def walk(n: Nat,+check: T.Mode,+xs: T.Rows(),ys: T.Rows(),j: Nat,b: Bool) -> Action:
  match n:
    case 0n: Fault{}
    case 1n+k: resume(step(check,xs,ys,j,b),+zs => +l => +r => walk(k,check,xs,zs,l,r))

# The final write uses the table from the last selected query, even on a
# break. Memo codes other than two are false on a hit (including three).
def write(+ys: T.Rows(),+i: Nat,+v: Bool) -> X.Reply:
  +zs = I.replace(M.clean(ys,i,B.low(32n,i)),i,6n,X.code(v))
  Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),X.Flagged{v,zs},X.Failed{})

def finish(i: Nat,a: Action) -> X.Reply:
  match a:
    case Finished{j,b,ok,zs}: write(zs,i,Bool.and(ok,b))
    case _: X.Failed{}

def scan(check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+i: Nat) -> X.Reply:
  +decl = S.cell(S.row_at(ys,i),3n)
  +j = S.cell(S.row_at(xs,decl),4n)
  Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),Nat.is_lt(decl,S.rows(xs))),
    finish(i,walk(1n+S.rows(xs),check,xs,ys,j,False{})),X.Failed{})

def after(check: T.Mode,xs: T.Rows(),+i: Nat,r: D.Reply) -> X.Reply:
  match r:
    case D.Failed{}: X.Failed{}
    case D.Sized{c,+zs}: Bool.pick(X.Reply,Nat.is_eq(D.size(c),1n),scan(check,xs,zs,i),write(zs,i,False{}))

def miss(+check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+i: Nat) -> X.Reply:
  +r = after(check,xs,i,X.classify(xs,ys,i,T.policy(check)))
  Bool.pick(X.Reply,Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n),
    T.allow(check,J.allowed(xs,ys,i),r),write(ys,i,False{}))

def run(+check: T.Mode,+xs: T.Rows(),+ys: T.Rows(),+i: Nat) -> X.Reply:
  +old = B.high(6n,M.bits(ys,i))
  +hit = D.cached(Nat.is_ne(M.tag(ys,i),B.low(32n,i)),B.odd(old),B.odd(B.half(old)))
  Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(T.policy(check),i)),
      X.select(ys,hit,miss(check,xs,ys,i)),X.Failed{}))
