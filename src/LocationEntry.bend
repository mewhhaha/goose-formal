import Base
import ./Bits.bend as B
import ./Bounds.bend as A
import ./Capture.bend as Ca
import ./Goose.bend as G
import ./Grid.bend as Gr
import ./LocationCases.bend as X
import ./LocationExact.bend as Ex
import ./LocationFuel.bend as Fu
import ./LocationRest.bend as K
import ./LocationText.bend as T
import ./LocationTotal.bend as To
import ./LocationTree.bend as Tr
import ./Positive.bend as Po
import ./Residue.bend as R
import ./RowRange.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SignedOrder.bend as O
import ./Token.bend as Tk

def and(x: S.Value,y: S.Value) -> S.Value: S.binary_with(S.And{},S.Exact{},x,y)
def or(x: S.Value,y: S.Value) -> S.Value: S.binary_with(S.Or{},S.Exact{},x,y)

def cell(+p: X.Program,file: S.Value,j: Nat) -> S.Value: S.apply(~S.column,S.table(X.sources(p)),S.apply(~S.pair,file,S.word(j)))

# The entry condition. Its first part admits every unknown token, its
# second part every unknown file, and its third part a file whose path and
# whose first byte are inside the text, before the token.
def admits(+a: Bool,+b: Bool,+p: X.Program,+file: S.Value,+place: S.Value) -> S.Value:
  +size = S.word(S.count(X.bytes(p)))
  or(or(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),
      and(S.binary_with(S.Le{},S.Exact{},file,S.boundary(False{},16n)),S.binary_with(S.Ge{},S.Exact{},file,S.word(S.rows(X.sources(p)))))),
    and(S.binary_with(S.SignedGe{},S.Exact{},size,S.word(0n)),
      and(S.binary_with(S.Le{},S.Exact{},S.apply(~S.endpoint,cell(p,file,0n),cell(p,file,1n)),size),
        and(S.binary_with(S.SignedGe{},S.Exact{},cell(p,file,2n),S.word(0n)),
          and(S.binary_with(S.SignedLe{},S.Exact{},cell(p,file,2n),place),S.binary_with(S.Le{},S.Exact{},place,size))))))

def file(+i: Bool,+p: X.Program,+t: Nat) -> S.Value: S.within(i,S.word(S.cell(S.row_at(X.tokens(p),t),6n)))
def spot(+i: Bool,+p: X.Program,+t: Nat) -> S.Value: S.widen32(S.within(i,S.word(S.cell(S.row_at(X.tokens(p),t),1n))))
def entry(+a: Bool,+b: Bool,+i: Bool,+p: X.Program,+t: Nat) -> S.Value: admits(a,b,p,file(i,p,t),spot(i,p,t))

def bits(+k: Bool,+u: Bool,+z: Bool,+x: Bool,+y: Bool,+v: Bool,+w: Bool) -> S.Value:
  or(and(S.bit(k),S.bit(u)),and(S.bit(z),and(S.bit(x),and(S.bit(y),and(S.bit(v),S.bit(w))))))

# The second and the third part for a known token. Every column is read
# inside the table of files or not at all.
def known(+k: Bool,+u: Bool,+z: Bool,+g: Bool,+r: List<&2,Nat>,+e: Nat,+c: Nat) -> S.Value:
  or(and(S.bit(k),S.bit(u)),and(S.bit(z),
    and(S.binary_with(S.Le{},S.Exact{},S.apply(~S.endpoint,S.within(g,S.word(S.cell(r,0n))),S.within(g,S.word(S.cell(r,1n)))),S.word(c)),
      and(S.binary_with(S.SignedGe{},S.Exact{},S.within(g,S.word(S.cell(r,2n))),S.word(0n)),
        and(S.binary_with(S.SignedLe{},S.Exact{},S.within(g,S.word(S.cell(r,2n))),S.word(e)),S.bit(Nat.is_le(e,c)))))))

def from_zero(+x: Nat) -> Bool: Cmp.is_ge(Z.order(Z.high(63n,x),False{},x,0n))

def token(+p: X.Program,+t: Nat) -> List<&2,Nat>: S.row_at(X.tokens(p),t)
def number(+p: X.Program,+t: Nat) -> Nat: S.cell(token(p,t),6n)
def source(+p: X.Program,+t: Nat) -> List<&2,Nat>: S.row_at(X.sources(p),number(p,t))

def knows(+p: X.Program,+t: Nat) ->
  {entry(False{},False{},True{},p,t) ==
   known(Bool.not(Z.high(16n,number(p,t))),Nat.is_ge(number(p,t),S.rows(X.sources(p))),from_zero(S.count(X.bytes(p))),
     Nat.is_lt(number(p,t),S.rows(X.sources(p))),source(p,t),To.spot(token(p,t)),S.count(X.bytes(p))) : S.Value}: {==}

def Yes(+b: Bool) -> Data: {b == True{} : Bool}
def Admitted(+v: S.Value) -> Type: {v == S.bit(True{}) : S.Value}

def never(-P: Type,ok: Admitted(S.bit(False{}))) -> P: Empty.absurd(P,Tk.yes(S.bit(False{}),ok))
def broken(-P: Type,ok: Admitted(S.Fault{})) -> P: Empty.absurd(P,Tk.yes(S.Fault{},ok))

# A file outside the table is admitted only if its number is small and
# at least the number of files.
def beyond(+k: Bool,+u: Bool,+z: Bool,+r: List<&2,Nat>,+e: Nat,+c: Nat,ok: Admitted(known(k,u,z,False{},r,e,c))) -> Yes(k) & Yes(u):
  match k u z:
    case True{} True{} _: ({==},{==})
    case True{} False{} True{}: broken(Yes(True{}) & Yes(False{}),ok)
    case True{} False{} False{}: never(Yes(True{}) & Yes(False{}),ok)
    case False{} _ True{}: broken(Yes(False{}) & Yes(u),ok)
    case False{} _ False{}: never(Yes(False{}) & Yes(u),ok)

def All(+z: Bool,+x: Bool,+y: Bool,+v: Bool,+w: Bool) -> Type: Yes(z) & Yes(x) & Yes(y) & Yes(v) & Yes(w)

def every(+z: Bool,+x: Bool,+y: Bool,+v: Bool,+w: Bool,ok: Admitted(and(S.bit(z),and(S.bit(x),and(S.bit(y),and(S.bit(v),S.bit(w))))))) -> All(z,x,y,v,w):
  match z x y v w:
    case True{} True{} True{} True{} True{}: ({==},({==},({==},({==},{==}))))
    case False{} _ _ _ _: never(All(False{},x,y,v,w),ok)
    case True{} False{} _ _ _: never(All(True{},False{},y,v,w),ok)
    case True{} True{} False{} _ _: never(All(True{},True{},False{},v,w),ok)
    case True{} True{} True{} False{} _: never(All(True{},True{},True{},False{},w),ok)
    case True{} True{} True{} True{} False{}: never(All(True{},True{},True{},True{},False{}),ok)

def inside(+k: Bool,+u: Bool,+z: Bool,+x: Bool,+y: Bool,+v: Bool,+w: Bool,off: {u == False{} : Bool},ok: Admitted(bits(k,u,z,x,y,v,w))) -> All(z,x,y,v,w):
  match k u:
    case _ True{}: Empty.absurd(All(z,x,y,v,w),%off : A.Truth(_) Unit{})
    case True{} False{}: every(z,x,y,v,w,ok)
    case False{} False{}: every(z,x,y,v,w,ok)

def Fits(+c: Nat,+r: List<&2,Nat>,+e: Nat) -> Type:
  All(from_zero(c),Nat.is_le(Nat.add(S.cell(r,0n),S.cell(r,1n)),c),from_zero(S.cell(r,2n)),Cmp.is_le(Z.compare(S.cell(r,2n),e)),Nat.is_le(e,c))

# The sign bit is clear.
def upper(h: Bool,+x: Nat,yes: Yes(Cmp.is_ge(Z.order(h,False{},x,0n)))) -> {h == False{} : Bool}:
  match h:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},%yes : A.Truth(Bool.not(_)) Unit{})

def few(+extra: Nat,+k: Nat,+w: Nat,+x: Nat,size: {Nat.add(extra,k) == w : Nat},+clear: To.Clear(k,x)) -> Ex.Less(x,Z.weight(w)):
  %size : Ex.Less(x,Z.weight(_))
  Ex.fact(x,Z.weight(Nat.add(extra,k)),Po.widen(extra,k,x,To.small(k,x,clear)))

def low(+w: Nat,+x: Nat,+n: Nat,le: Gr.Le(x,n),+fit: Ex.Less(n,w)) -> Ex.Less(x,w): Ex.fact(x,w,To.held(w,x,n,le,Ex.less(n,w,fit)))

def under(c: Cmp,yes: Yes(Cmp.is_ge(c))) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}: Empty.absurd({True{} == False{} : Bool},%yes : A.Truth(Bool.not(_)) Unit{})
    case EQ{}: {==}
    case GT{}: {==}

def negated(b: Bool,yes: Yes(Bool.not(b))) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: Empty.absurd({True{} == False{} : Bool},%yes : A.Truth(Bool.not(_)) Unit{})

# Then the source also takes it for unknown.
def refused(+n: Nat,+m: Nat,+fn: Ex.Less(n,Z.weight(63n)),+fm: Ex.Less(m,Z.weight(63n)),+u: Yes(Nat.is_ge(n,m)),+l: Yes(X.lower(n,m))) -> Empty:
  %under(Nat.cmp(n,m),u) : A.Truth(_)
  %Ex.compared(n,m,Ex.less(n,Z.weight(63n),fn),Ex.less(m,Z.weight(63n),fm)) : A.Truth(Cmp.is_lt(_))
  %Equal.sym(Bool,X.lower(n,m),True{},l) : A.Truth(_)
  Unit{}

def opened(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+z: Yes(from_zero(S.count(X.bytes(p)))),
           +path: To.Path(X.bytes(p),r),+ends: To.Ends(X.bytes(p),q),
           place: To.Clear(63n,To.spot(q)) & To.Starts(r,q)) ->
  {G.execute(Tr.file(1n+S.count(X.bytes(p))),Tr.rows(p,t,xs,r,q),S.Exact{}) == S.Good{S.Buffer{xs,T.written(X.bytes(p),r,q)}} : S.Value}:
  (+high,+starts) = place
  +x = S.cell(q,1n)
  +clear = Equal.trans(Bool,Z.high(31n,x),Z.high(63n,To.spot(q)),False{},Equal.sym(Bool,Z.high(63n,To.spot(q)),Z.high(31n,x),A.extension_sign(31n,32n,x)),high)
  To.placed(p,t,xs,r,q,upper(Z.high(63n,S.count(X.bytes(p))),S.count(X.bytes(p)),z),path,starts,ends,
    Ex.moved_limit(Z.weight(63n),To.spot(q),x,To.plain(x,clear),To.raised(31n,31n,63n,x,{==},clear)))

def limited(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,+z: Yes(from_zero(S.count(X.bytes(p)))),
            +path: To.Path(X.bytes(p),r),+y: Yes(from_zero(S.cell(r,2n))),
            place: Yes(Cmp.is_le(Z.compare(S.cell(r,2n),To.spot(q)))) & To.Ends(X.bytes(p),q)) ->
  {G.execute(Tr.file(1n+S.count(X.bytes(p))),Tr.rows(p,t,xs,r,q),S.Exact{}) == S.Good{S.Buffer{xs,T.written(X.bytes(p),r,q)}} : S.Value}:
  (+le,+ends) = place
  opened(p,t,xs,r,q,z,path,ends,
    To.positive(Z.high(63n,To.spot(q)),S.cell(r,2n),To.spot(q),{==},upper(Z.high(63n,S.cell(r,2n)),S.cell(r,2n),y),le))

# A known file, from what its row satisfies.
def shown(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+r: List<&2,Nat>,+q: List<&2,Nat>,ok: Fits(S.count(X.bytes(p)),r,To.spot(q))) ->
  {G.execute(Tr.file(1n+S.count(X.bytes(p))),Tr.rows(p,t,xs,r,q),S.Exact{}) == S.Good{S.Buffer{xs,T.written(X.bytes(p),r,q)}} : S.Value}:
  (+z,rest) = ok
  (+path,rest1) = rest
  (+y,rest2) = rest1
  limited(p,t,xs,r,q,z,path,y,rest2)

def reached(c: Cmp,yes: Yes(Cmp.is_lt(c))) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({True{} == False{} : Bool},%yes : A.Truth(Bool.not(_)) Unit{})
    case GT{}: Empty.absurd({True{} == False{} : Bool},%yes : A.Truth(Bool.not(_)) Unit{})

def least(+n: Nat,+m: Nat,+u: Yes(Nat.is_ge(n,m))) -> Gr.Le(m,n): Fu.floor(n,m,under(Nat.cmp(n,m),u))

def missing(+n: Nat,+m: Nat,+l: Yes(X.lower(n,m)),both: Yes(Bool.not(Z.high(16n,n))) & Yes(Nat.is_ge(n,m))) -> Empty:
  (+k,+u) = both
  +fit = few(47n,16n,63n,n,{==},negated(Z.high(16n,n),k))
  refused(n,m,fit,low(Z.weight(63n),m,n,least(n,m,u),fit),u,l)

def split(+z: Bool,-P: Type,ok: Admitted(or(or(S.bit(False{}),S.Fault{}),and(S.bit(z),S.Fault{})))) -> P:
  broken(P,ok)

def outside(+p: X.Program,+t: Nat,-P: Type,ok: Admitted(entry(False{},False{},False{},p,t))) -> P: split(from_zero(S.count(X.bytes(p))),P,ok)

# The two answers for a known token.
def choices(+l: Bool,+g: Bool,+p: X.Program,+t: Nat,+xs: List<&2,Nat>,+el: {X.lower(number(p,t),S.rows(X.sources(p))) == l : Bool},
            +eg: {Nat.is_lt(number(p,t),S.rows(X.sources(p))) == g : Bool},
            ok: Admitted(known(Bool.not(Z.high(16n,number(p,t))),Nat.is_ge(number(p,t),S.rows(X.sources(p))),from_zero(S.count(X.bytes(p))),
              g,source(p,t),To.spot(token(p,t)),S.count(X.bytes(p))))) ->
  {S.choose(S.bit(l),Tr.filed(S.count(X.bytes(p)),p,t,xs,token(p,t),S.Exact{},Tr.loaded(g,source(p,t))),S.Good{S.Buffer{xs,X.SOURCE()}}) ==
   S.Good{S.Buffer{xs,Bool.pick(List<&2,Nat>,l,T.written(X.bytes(p),source(p,t),token(p,t)),T.SOURCE())}} : S.Value}:
  match l g:
    case False{} _: {==}
    case True{} True{}:
      shown(p,t,xs,source(p,t),token(p,t),
        inside(Bool.not(Z.high(16n,number(p,t))),Nat.is_ge(number(p,t),S.rows(X.sources(p))),from_zero(S.count(X.bytes(p))),
          Nat.is_le(Nat.add(S.cell(source(p,t),0n),S.cell(source(p,t),1n)),S.count(X.bytes(p))),from_zero(S.cell(source(p,t),2n)),
          Cmp.is_le(Z.compare(S.cell(source(p,t),2n),To.spot(token(p,t)))),Nat.is_le(To.spot(token(p,t)),S.count(X.bytes(p))),
          reached(Nat.cmp(number(p,t),S.rows(X.sources(p))),eg),ok))
    case True{} False{}:
      Empty.absurd({Tr.filed(S.count(X.bytes(p)),p,t,xs,token(p,t),S.Exact{},Tr.loaded(False{},source(p,t))) ==
          S.Good{S.Buffer{xs,T.written(X.bytes(p),source(p,t),token(p,t))}} : S.Value},
        missing(number(p,t),S.rows(X.sources(p)),el,beyond(Bool.not(Z.high(16n,number(p,t))),Nat.is_ge(number(p,t),S.rows(X.sources(p))),
          from_zero(S.count(X.bytes(p))),source(p,t),To.spot(token(p,t)),S.count(X.bytes(p)),ok)))

def looks(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,ok: Admitted(entry(False{},False{},True{},p,t))) ->
  {G.execute(Tr.token(1n+S.count(X.bytes(p))),G.Bind{3n,S.Good{S.Row{token(p,t)}},Tr.env(p,t,xs)},S.Exact{}) ==
   S.Good{S.Buffer{xs,Bool.pick(List<&2,Nat>,X.lower(number(p,t),S.rows(X.sources(p))),T.written(X.bytes(p),source(p,t),token(p,t)),T.SOURCE())}} : S.Value}:
  +k = S.count(X.bytes(p))
  +n = number(p,t)
  +m = S.rows(X.sources(p))
  +q = token(p,t)
  +y : S.Value = S.Good{S.Buffer{xs,X.SOURCE()}}
  Equal.trans(S.Value,G.execute(Tr.token(1n+k),G.Bind{3n,S.Good{S.Row{q}},Tr.env(p,t,xs)},S.Exact{}),
    S.choose(S.bit(X.lower(n,m)),Tr.filed(k,p,t,xs,q,S.Exact{},Tr.loaded(Nat.is_lt(n,m),source(p,t))),y),
    S.Good{S.Buffer{xs,Bool.pick(List<&2,Nat>,X.lower(n,m),T.written(X.bytes(p),source(p,t),q),T.SOURCE())}},
    Tr.tests(k,p,t,xs,q,S.Exact{}),
    choices(X.lower(n,m),Nat.is_lt(n,m),p,t,xs,{==},{==},%knows(p,t) : Admitted(_) ok))

def answers(+a: Bool,+b: Bool,+i: Bool,+p: X.Program,+t: Nat,+xs: List<&2,Nat>,ok: Admitted(entry(a,b,i,p,t))) ->
  {S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.Good{S.Buffer{xs,X.UNKNOWN()}},
     Tr.indexed(S.count(X.bytes(p)),p,t,xs,S.Exact{},Tr.loaded(i,token(p,t)))) ==
   S.Good{S.Buffer{xs,Bool.pick(List<&2,Nat>,Bool.or(a,b),T.UNKNOWN(),
     Bool.pick(List<&2,Nat>,X.lower(number(p,t),S.rows(X.sources(p))),T.written(X.bytes(p),source(p,t),token(p,t)),T.SOURCE()))}} : S.Value}:
  match a b i:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: looks(p,t,xs,ok)
    case False{} False{} False{}: outside(p,t,{S.Fault{} == S.Good{S.Buffer{xs,Bool.pick(List<&2,Nat>,X.lower(number(p,t),S.rows(X.sources(p))),T.written(X.bytes(p),source(p,t),token(p,t)),T.SOURCE())}} : S.Value},ok)

# For every admitted input, exact arithmetic gives the described text.
def exact(+p: X.Program,+t: Nat,+xs: List<&2,Nat>,
          ok: Admitted(entry(X.negative(t),X.beyond(t,S.rows(X.tokens(p))),Nat.is_lt(t,S.rows(X.tokens(p))),p,t))) ->
  {G.eval(Ca.tree(),Tr.env(p,t,xs),S.Exact{}) == S.Good{S.Buffer{xs,T.described(X.bytes(p),X.sources(p),X.tokens(p),t)}} : S.Value}:
  +k = S.count(X.bytes(p))
  +a = X.negative(t)
  +b = X.beyond(t,S.rows(X.tokens(p)))
  +i = Nat.is_lt(t,S.rows(X.tokens(p)))
  +run = G.execute(Tr.tree(1n+k),Tr.env(p,t,xs),S.Exact{})
  +want : S.Value = S.Good{S.Buffer{xs,T.described(X.bytes(p),X.sources(p),X.tokens(p),t)}}
  Equal.trans(S.Value,G.eval(Ca.tree(),Tr.env(p,t,xs),S.Exact{}),run,want,Tr.prepares(p,t,xs,S.Exact{}),
    Equal.trans(S.Value,run,S.choose(S.choose(S.bit(a),S.bit(True{}),S.bit(b)),S.Good{S.Buffer{xs,X.UNKNOWN()}},
      Tr.indexed(k,p,t,xs,S.Exact{},Tr.loaded(i,token(p,t)))),want,Tr.asks(k,p,t,xs,S.Exact{}),answers(a,b,i,p,t,xs,ok)))
