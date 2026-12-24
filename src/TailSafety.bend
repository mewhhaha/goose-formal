import Base
import ./FrameGraph.bend as FG
import ./ImageTypeRule.bend as X
import ./WidthEffect.bend as Q
import ./RegionGraphFrame.bend as T
import ./RegionGraphPreserve.bend as RP
import ./RunRule.bend as RR
import ./RegionCacheFrame.bend as CF
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as B
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as A
import ./SizeTotal.bend as K
import ./StageRule.bend as W
import ./StorageGraph.bend as H
import ./TailGraph.bend as G
import ./TailHistory.bend as P
import ./TailRule.bend as U
import ./TailTotal.bend as V

def live(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
         done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),
         ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) -> {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),P.count(xs,ys,zs,log,done,safe)) : {Nat.is_lt(i,_) == True{} : Bool}
  ok

# A column that no query revises still has its first value.
def read(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,+c: Nat,-next: @+v: Nat -> X.Reply,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
         stable: {F.stable(F.Cell{i,c}) == True{} : Bool},apart: {CF.unaltered(F.Cell{i,c}) == True{} : Bool},
         inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         good: V.Good(xs,ys,next(S.cell(S.row_at(ys,i),c)))) -> V.Good(xs,ys,U.cell(zs,i,c,next)):
  %Equal.sym(Nat,S.cell(S.row_at(zs,i),c),S.cell(S.row_at(ys,i),c),P.cell(xs,ys,zs,log,i,c,done,safe,stable,apart)) :
    V.Good(xs,ys,Bool.pick(X.Reply,Nat.is_lt(i,S.rows(zs)),next(_),X.Failed{}))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(zs)),True{},live(xs,ys,zs,log,i,done,safe,inside)) :
    V.Good(xs,ys,Bool.pick(X.Reply,_,next(S.cell(S.row_at(ys,i),c)),X.Failed{}))
  good

def item(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: {G.item(xs,ys,k) == True{} : Bool}) ->
  V.Good(xs,ys,U.item(U.Checked{},xs,zs,k)):
  +a = H.allowed(xs,ys,k)
  +b = G.width(xs,ys,k)
  V.also(xs,ys,U.fixed(U.Checked{},xs,zs,k),+ts => U.width(U.Checked{},xs,ts,k),U.keep(False{}),
    V.fixed(xs,ys,zs,log,k,done,safe,K.left(a,b,ok)),
    +ts => +more => +did => +kept => V.width(xs,ys,ts,more,k,did,kept,K.right(a,b,ok)),V.keep(xs,ys,False{}))

def both(+a: Bool,+b: Bool,x: {a == True{} : Bool},y: {b == True{} : Bool}) -> {Bool.and(a,b) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},x) : {Bool.and(_,b) == True{} : Bool}
  y

def chosen(+a: Bool,+x: Bool,+y: Bool,yes: {a == True{} : Bool},ok: {Bool.pick(Bool,a,x,y) == True{} : Bool}) ->
  {x == True{} : Bool}:
  %yes : {Bool.pick(Bool,_,x,y) == True{} : Bool} ok

def scan(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,+j: Nat,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +ok: {G.fields(n,S.cell(S.row_at(ys,i),16n),xs,ys,j) == True{} : Bool}) ->
  V.Good(xs,ys,U.scan(n,U.Checked{},i,xs,zs,j)):
  match n:
    case 0n: K.impossible(Empty,ok)
    case 1n+ +m:
      +stop = S.cell(S.row_at(ys,i),16n)
      +row = S.row_at(xs,j)
      +k = D.wide(row,10n)
      +next = D.wide(row,6n)
      +end : X.Reply = X.Flagged{True{},zs}
      +here = Bool.pick(X.Reply,D.active(row),U.item(U.Checked{},xs,zs,k),end)
      +rest = U.also(here,+ts => U.scan(m,U.Checked{},i,xs,ts,next),U.keep(False{}))
      +bound = Bool.pick(X.Reply,Nat.is_lt(j,S.rows(xs)),rest,X.Failed{})
      +c = Bool.pick(Bool,D.active(row),G.item(xs,ys,k),True{})
      +e = G.fields(m,stop,xs,ys,next)
      V.pick(xs,ys,D.nonnegative(j),
        U.cell(zs,i,16n,+v => Bool.pick(X.Reply,Nat.is_ne(j,v),bound,end)),end,
        +sign => read(xs,ys,zs,log,i,16n,+v => Bool.pick(X.Reply,Nat.is_ne(j,v),bound,end),done,safe,{==},{==},inside,
          V.pick(xs,ys,Nat.is_ne(j,stop),bound,end,
            +other =>
              +all = chosen(Bool.and(D.nonnegative(j),Nat.is_ne(j,stop)),Bool.and(Nat.is_lt(j,S.rows(xs)),Bool.and(c,e)),True{},
                both(D.nonnegative(j),Nat.is_ne(j,stop),sign,other),ok)
              +more = K.right(Nat.is_lt(j,S.rows(xs)),Bool.and(c,e),all)
              V.only(xs,ys,Nat.is_lt(j,S.rows(xs)),rest,K.left(Nat.is_lt(j,S.rows(xs)),Bool.and(c,e),all),
                V.also(xs,ys,here,+ts => U.scan(m,U.Checked{},i,xs,ts,next),U.keep(False{}),
                  V.pick(xs,ys,D.active(row),U.item(U.Checked{},xs,zs,k),end,
                    +on => item(xs,ys,zs,log,k,done,safe,chosen(D.active(row),G.item(xs,ys,k),True{},on,K.left(c,e,more))),
                    +off => (log,done,safe)),
                  +ts => +later => +did => +kept => scan(m,xs,ys,ts,later,i,next,did,kept,inside,K.right(c,e,more)),
                  V.keep(xs,ys,False{}))),
            +same => (log,done,safe))),
        +past => (log,done,safe))

def negative(+c: Cmp,ok: {Cmp.is_ge(c) == True{} : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}: K.impossible({True{} == False{} : Bool},ok)
    case EQ{}: {==}
    case GT{}: {==}

def grows(+k: Nat,+m: Nat) -> Bool:
  Bool.and(Nat.is_eq(k,5n),Bool.or(Nat.is_eq(m,3n),Nat.is_eq(m,4n)))

def tagged(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log)) ->
  {W.growing(S.row_at(zs,k)) == W.growing(S.row_at(ys,k)) : Bool}:
  +a = S.cell(S.row_at(zs,k),0n)
  +b = S.cell(S.row_at(ys,k),9n)
  %P.cell(xs,ys,zs,log,k,0n,done,safe,{==},{==}) : {W.growing(S.row_at(zs,k)) == grows(_,b) : Bool}
  %P.cell(xs,ys,zs,log,k,9n,done,safe,{==},{==}) : {W.growing(S.row_at(zs,k)) == grows(a,_) : Bool}
  {==}

def opens(+m: Nat,+b: Bool) -> Bool:
  Bool.or(Nat.is_ne(m,3n),b)

def reference(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
              +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),
              ok: {opens(S.cell(S.row_at(ys,k),9n),G.image(xs,ys,S.cell(S.row_at(ys,k),1n))) == True{} : Bool}) ->
  {opens(S.cell(S.row_at(zs,k),9n),G.image(xs,zs,S.cell(S.row_at(zs,k),1n))) == True{} : Bool}:
  +old = S.row_at(ys,k)
  +new = S.row_at(zs,k)
  +e = S.cell(old,1n)
  %Equal.sym(Nat,S.cell(new,9n),S.cell(old,9n),P.cell(xs,ys,zs,log,k,9n,done,safe,{==},{==})) :
    {opens(_,G.image(xs,zs,S.cell(new,1n))) == True{} : Bool}
  %Equal.sym(Nat,S.cell(new,1n),e,P.cell(xs,ys,zs,log,k,1n,done,safe,{==},{==})) :
    {opens(S.cell(old,9n),G.image(xs,zs,_)) == True{} : Bool}
  %Equal.sym(Bool,G.image(xs,zs,e),G.image(xs,ys,e),P.image(xs,ys,zs,log,e,done,safe)) :
    {opens(S.cell(old,9n),_) == True{} : Bool}
  ok

def Open(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Data:
  {Bool.and(opens(S.cell(S.row_at(ys,k),9n),G.image(xs,ys,S.cell(S.row_at(ys,k),1n))),
    H.allowed(xs,ys,S.cell(S.row_at(ys,k),1n))) == True{} : Bool}

def Tail(+xs: U.Rows(),+ys: U.Rows(),+k: Nat) -> Data:
  {Bool.or(Cmp.is_lt(Z.compare(k,0n)),G.array(xs,ys,k)) == True{} : Bool}

def Reached(+ys: U.Rows(),+k: Nat) -> Data:
  {G.inside(ys,k) == True{} : Bool}

def opened(+xs: U.Rows(),+ys: U.Rows(),+k: Nat,ok: Tail(xs,ys,k),sign: {D.nonnegative(k) == True{} : Bool},
           grow: {W.growing(S.row_at(ys,k)) == True{} : Bool}) -> Open(xs,ys,k):
  chosen(W.growing(S.row_at(ys,k)),
    Bool.and(opens(S.cell(S.row_at(ys,k),9n),G.image(xs,ys,S.cell(S.row_at(ys,k),1n))),H.allowed(xs,ys,S.cell(S.row_at(ys,k),1n))),
    True{},grow,V.either(Cmp.is_lt(Z.compare(k,0n)),G.array(xs,ys,k),ok,negative(Z.compare(k,0n),sign)))

def Growing(+xs: U.Rows(),+ys: U.Rows(),+k: Nat,-f: @+zs: U.Rows() -> X.Reply) -> Type:
  @+zs: U.Rows() -> @+log: T.Trace -> @+done: T.Done(xs,ys,zs,log) -> @+safe: T.Safe(xs,ys,log) ->
  @+inside: {Nat.is_lt(k,S.rows(ys)) == True{} : Bool} -> @+ok: Open(xs,ys,k) -> V.Good(xs,ys,f(zs))

def first(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,+a: Bool,+b: Bool,
          -f: @+zs: U.Rows() -> X.Reply,-g: @+zs: U.Rows() -> X.Reply,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: Reached(ys,k),+ok: Tail(xs,ys,k),
          +sign: {D.nonnegative(k) == a : Bool},+tag: {W.growing(S.row_at(zs,k)) == b : Bool},
          yes: Growing(xs,ys,k,f),no: V.Next(xs,ys,g)) ->
  V.Good(xs,ys,U.also(Bool.pick(X.Reply,a,Bool.pick(X.Reply,Nat.is_lt(k,S.rows(zs)),
    Bool.pick(X.Reply,b,U.flip(U.self(U.Checked{},xs,zs,k)),X.Flagged{False{},zs}),X.Failed{}),X.Flagged{False{},zs}),f,g)):
  match a b:
    case False{} _: no(zs,log,done,safe)
    case True{} False{}:
      +here = live(xs,ys,zs,log,k,done,safe,V.either(Cmp.is_lt(Z.compare(k,0n)),Nat.is_lt(k,S.rows(ys)),inside,negative(Z.compare(k,0n),sign)))
      %Equal.sym(Bool,Nat.is_lt(k,S.rows(zs)),True{},here) :
        V.Good(xs,ys,U.also(Bool.pick(X.Reply,_,X.Flagged{False{},zs},X.Failed{}),f,g))
      no(zs,log,done,safe)
    case True{} True{}:
      +row = V.either(Cmp.is_lt(Z.compare(k,0n)),Nat.is_lt(k,S.rows(ys)),inside,negative(Z.compare(k,0n),sign))
      +here = live(xs,ys,zs,log,k,done,safe,row)
      +r = RR.run(S.Exact{},xs,zs,k)
      +v = U.admits(xs,zs,k)
      +e = S.cell(S.row_at(ys,k),1n)
      +grow = Equal.trans(Bool,W.growing(S.row_at(ys,k)),W.growing(S.row_at(zs,k)),True{},
        Equal.sym(Bool,W.growing(S.row_at(zs,k)),W.growing(S.row_at(ys,k)),tagged(xs,ys,zs,log,k,done,safe)),tag)
      +both = opened(xs,ys,k,ok,sign,grow)
      %Equal.sym(Bool,Nat.is_lt(k,S.rows(zs)),True{},here) :
        V.Good(xs,ys,U.also(Bool.pick(X.Reply,_,U.flip(U.permit(v,r)),X.Failed{}),f,g))
      +open = reference(xs,ys,zs,log,k,done,safe,
        K.left(opens(S.cell(S.row_at(ys,k),9n),G.image(xs,ys,e)),H.allowed(xs,ys,e),both))
      V.also(xs,ys,U.flip(U.permit(v,r)),f,g,
        V.also(xs,ys,U.permit(v,r),U.keep(False{}),U.keep(True{}),
          V.permitted(xs,ys,v,r,V.admits(xs,zs,k,here,open),
            V.asked(xs,ys,zs,log,Q.Run{k},r,{==},{==},V.selfrun(xs,zs,k,here,open),done,safe)),
          V.keep(xs,ys,False{}),V.keep(xs,ys,True{})),
        +ts => +later => +did => +kept => yes(ts,later,did,kept,row,both),no)

# The array path may read the element of its row. The other path starts
# from an answer that says nothing about the row.
def growing(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+k: Nat,
            -f: @+zs: U.Rows() -> X.Reply,-g: @+zs: U.Rows() -> X.Reply,
            +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: Reached(ys,k),+ok: Tail(xs,ys,k),
            yes: Growing(xs,ys,k,f),no: V.Next(xs,ys,g)) ->
  V.Good(xs,ys,U.also(U.growing(U.Checked{},xs,zs,k),f,g)):
  first(xs,ys,zs,log,k,D.nonnegative(k),W.growing(S.row_at(zs,k)),f,g,done,safe,inside,ok,{==},{==},yes,no)

def Fields(+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Data:
  {G.fields(1n+S.rows(xs),S.cell(S.row_at(ys,i),16n),xs,ys,D.wide(S.row_at(xs,S.cell(S.row_at(ys,i),3n)),4n)) == True{} : Bool}

# The answer of the prefix scan never depends on the certificate, so the
# declaration and the tail are read once more from the current row.
def prefix(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           decl: {Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs)) == True{} : Bool},+ok: Fields(xs,ys,i)) ->
  V.Good(xs,ys,U.prefix(U.Checked{},xs,zs,i)):
  +d = S.cell(S.row_at(ys,i),3n)
  +j = D.wide(S.row_at(xs,d),4n)
  read(xs,ys,zs,log,i,3n,+v => U.node(xs,v,4n,+j => U.scan(1n+S.rows(xs),U.Checked{},i,xs,zs,j)),done,safe,{==},{==},inside,
    V.only(xs,ys,Nat.is_lt(d,S.rows(xs)),U.scan(1n+S.rows(xs),U.Checked{},i,xs,zs,j),decl,
      scan(1n+S.rows(xs),xs,ys,zs,log,i,j,done,safe,inside,ok)))

def linked(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,+ok: {H.allowed(xs,ys,i) == True{} : Bool},
           good: V.Good(xs,ys,r)) -> V.Good(xs,ys,U.linked(U.Checked{},xs,i,r)):
  V.also(xs,ys,r,+zs => U.also(U.relative(U.Checked{},xs,zs,i),U.keep(True{}),U.keep(True{})),
    +zs => U.relative(U.Checked{},xs,zs,i),good,
    +zs => +log => +done => +safe => V.also(xs,ys,U.relative(U.Checked{},xs,zs,i),U.keep(True{}),U.keep(True{}),
      V.relative(xs,ys,zs,log,i,done,safe,ok),V.keep(xs,ys,True{}),V.keep(xs,ys,True{})),
    +zs => +log => +done => +safe => V.relative(xs,ys,zs,log,i,done,safe,ok))

# A nested record has already answered for its own tail. An array asks its
# element once the prefix has passed.
def ending(t: Maybe<&2,Nat>,+xs: U.Rows(),+zs: U.Rows()) -> X.Reply:
  match t:
    case None{}: X.Flagged{True{},zs}
    case Some{k}: U.element(U.Checked{},xs,zs,k)

def Asks(t: Maybe<&2,Nat>,+xs: U.Rows(),+ys: U.Rows()) -> Data:
  match t:
    case None{}: Unit
    case Some{+k}: {Bool.and(Nat.is_lt(k,S.rows(ys)),H.allowed(xs,ys,S.cell(S.row_at(ys,k),1n))) == True{} : Bool}

def last(+t: Maybe<&2,Nat>,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,
         +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: Asks(t,xs,ys)) -> V.Good(xs,ys,ending(t,xs,zs)):
  match t:
    case None{}: (log,done,safe)
    case Some{+k}:
      +e = S.cell(S.row_at(ys,k),1n)
      +a = Nat.is_lt(k,S.rows(ys))
      +b = H.allowed(xs,ys,e)
      read(xs,ys,zs,log,k,1n,+v => U.relative(U.Checked{},xs,zs,v),done,safe,{==},{==},K.left(a,b,ok),
        V.relative(xs,ys,zs,log,e,done,safe,K.right(a,b,ok)))

def after(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,+t: Maybe<&2,Nat>,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          decl: {Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs)) == True{} : Bool},fields: Fields(xs,ys,i),
          +ok: {H.allowed(xs,ys,i) == True{} : Bool},+tail: Asks(t,xs,ys)) ->
  V.Good(xs,ys,U.after(U.Checked{},xs,zs,i,+ts => ending(t,xs,ts))):
  V.also(xs,ys,U.prefix(U.Checked{},xs,zs,i),+ts => U.linked(U.Checked{},xs,i,ending(t,xs,ts)),U.keep(False{}),
    prefix(xs,ys,zs,log,i,done,safe,inside,decl,fields),
    +ts => +later => +did => +kept => linked(xs,ys,i,ending(t,xs,ts),ok,last(t,xs,ys,ts,later,did,kept,tail)),
    V.keep(xs,ys,False{}))

# The nested record starts from the current rows, but its condition is the
# one that was checked for the starting table.
def Child(+n: Nat,+xs: U.Rows(),+ys: U.Rows()) -> Type:
  @+zs: U.Rows() -> @+log: T.Trace -> @+k: Nat -> @+done: T.Done(xs,ys,zs,log) -> @+safe: T.Safe(xs,ys,log) ->
  @+ok: G.Safe(n,xs,ys,k) -> V.Good(xs,ys,U.run(n,U.Checked{},xs,zs,k))

def child(+n: Nat,+xs: U.Rows()) -> U.Child():
  +zs => +k => U.run(n,U.Checked{},xs,zs,k)

def record(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           +decl: {Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs)) == True{} : Bool},
           +ok: {G.record(xs,ys,i,S.cell(S.row_at(ys,i),3n),S.cell(S.row_at(ys,i),16n),+k => G.valid(n,xs,ys,k)) == True{} : Bool},
           next: Child(n,xs,ys)) ->
  V.Good(xs,ys,U.record(U.Checked{},xs,zs,i,child(n,xs))):
  +row = S.row_at(ys,i)
  +stop = S.cell(row,16n)
  +k = D.wide(S.row_at(xs,stop),10n)
  +e = S.cell(S.row_at(ys,k),1n)
  +a = Nat.is_lt(stop,S.rows(xs))
  +b = G.inside(ys,k)
  +c = A.allowed(xs,ys,i)
  +d = H.allowed(xs,ys,i)
  +f = G.fields(1n+S.rows(xs),stop,xs,ys,D.wide(S.row_at(xs,S.cell(row,3n)),4n))
  +g = Bool.or(Cmp.is_lt(Z.compare(k,0n)),G.array(xs,ys,k))
  +h = G.valid(n,xs,ys,k)
  +ab = K.left(Bool.and(a,b),Bool.and(Bool.and(c,d),Bool.and(f,Bool.and(g,h))),ok)
  +ch = K.right(Bool.and(a,b),Bool.and(Bool.and(c,d),Bool.and(f,Bool.and(g,h))),ok)
  +fh = K.right(Bool.and(c,d),Bool.and(f,Bool.and(g,h)),ch)
  +gh = K.right(f,Bool.and(g,h),fh)
  +own = K.right(c,d,K.left(Bool.and(c,d),Bool.and(f,Bool.and(g,h)),ch))
  +fields = K.left(f,Bool.and(g,h),fh)
  read(xs,ys,zs,log,i,16n,+v => U.node(xs,v,10n,+j => U.follow(U.Checked{},xs,zs,i,j,child(n,xs))),done,safe,{==},{==},inside,
    V.only(xs,ys,a,U.follow(U.Checked{},xs,zs,i,k,child(n,xs)),K.left(a,b,ab),
      growing(xs,ys,zs,log,k,+ts => U.after(U.Checked{},xs,ts,i,+us => U.element(U.Checked{},xs,us,k)),
        +ts => U.also(U.run(n,U.Checked{},xs,ts,k),+us => U.after(U.Checked{},xs,us,i,U.keep(True{})),U.keep(False{})),
        done,safe,K.right(a,b,ab),K.left(g,h,gh),
        +ts => +later => +did => +kept => +here => +open =>
          after(xs,ys,ts,later,i,Some{k},did,kept,inside,decl,fields,own,
            both(Nat.is_lt(k,S.rows(ys)),H.allowed(xs,ys,e),here,
              K.right(opens(S.cell(S.row_at(ys,k),9n),G.image(xs,ys,e)),H.allowed(xs,ys,e),open))),
        +ts => +later => +did => +kept =>
          V.also(xs,ys,U.run(n,U.Checked{},xs,ts,k),+us => U.after(U.Checked{},xs,us,i,U.keep(True{})),U.keep(False{}),
            next(ts,later,k,did,kept,K.right(g,h,gh)),
            +us => +more => +last => +held => after(xs,ys,us,more,i,None{},last,held,inside,decl,fields,own,Unit{}),
            V.keep(xs,ys,False{})))))

def inspect(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
            +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
            +decl: {Nat.is_lt(S.cell(S.row_at(ys,i),3n),S.rows(xs)) == True{} : Bool},
            +ok: {G.record(xs,ys,i,S.cell(S.row_at(ys,i),3n),S.cell(S.row_at(ys,i),16n),+k => G.valid(n,xs,ys,k)) == True{} : Bool},
            next: Child(n,xs,ys)) ->
  V.Good(xs,ys,U.inspect(U.Checked{},xs,zs,i,child(n,xs))):
  +row = S.row_at(ys,i)
  +stop = S.cell(row,16n)
  +k = D.wide(S.row_at(xs,stop),10n)
  +a = Bool.and(Nat.is_lt(stop,S.rows(xs)),G.inside(ys,k))
  +c = A.allowed(xs,ys,i)
  +d = H.allowed(xs,ys,i)
  +r = Bool.and(G.fields(1n+S.rows(xs),stop,xs,ys,D.wide(S.row_at(xs,S.cell(row,3n)),4n)),
    Bool.and(Bool.or(Cmp.is_lt(Z.compare(k,0n)),G.array(xs,ys,k)),G.valid(n,xs,ys,k)))
  V.also(xs,ys,U.size(U.Checked{},xs,zs,i),+ts => U.record(U.Checked{},xs,ts,i,child(n,xs)),U.keep(False{}),
    V.size(xs,ys,zs,log,i,done,safe,K.left(c,d,K.left(Bool.and(c,d),r,K.right(a,Bool.and(Bool.and(c,d),r),ok)))),
    +ts => +later => +did => +kept => record(n,xs,ys,ts,later,i,did,kept,inside,decl,ok,next),V.keep(xs,ys,False{}))

def shaped(+xs: U.Rows(),+no: X.Reply,yes: X.Reply,k: Nat,+d: Nat,t: Nat) -> X.Reply:
  Bool.pick(X.Reply,Bool.and(Nat.is_eq(k,8n),D.nonnegative(d)),
    Bool.pick(X.Reply,Nat.is_lt(d,S.rows(xs)),
      Bool.pick(X.Reply,Bool.and(Bool.not(D.root(S.row_at(xs,d))),D.nonnegative(t)),yes,no),X.Failed{}),no)

def named(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat) -> Bool:
  +row = S.row_at(ys,i)
  +decl = S.cell(row,3n)
  +stop = S.cell(row,16n)
  Bool.pick(Bool,G.named(row),Bool.and(Nat.is_lt(decl,S.rows(xs)),Bool.pick(Bool,D.nonnegative(stop),
    G.record(xs,ys,i,decl,stop,+k => G.valid(n,xs,ys,k)),True{})),True{})

def choose(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
           +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           +ok: {named(n,xs,ys,i) == True{} : Bool},next: Child(n,xs,ys)) ->
  V.Good(xs,ys,U.choose(U.Checked{},xs,zs,i,child(n,xs))):
  +row = S.row_at(ys,i)
  +new = S.row_at(zs,i)
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  +t = S.cell(row,16n)
  +no : X.Reply = X.Flagged{False{},zs}
  +yes = U.inspect(U.Checked{},xs,zs,i,child(n,xs))
  +a = Nat.is_lt(d,S.rows(xs))
  +c = Bool.pick(Bool,D.nonnegative(t),G.record(xs,ys,i,d,t,+j => G.valid(n,xs,ys,j)),True{})
  +test = Bool.and(Bool.not(D.root(S.row_at(xs,d))),D.nonnegative(t))
  +body = Bool.pick(X.Reply,test,yes,no)
  %Equal.sym(Nat,S.cell(new,0n),k,P.cell(xs,ys,zs,log,i,0n,done,safe,{==},{==})) :
    V.Good(xs,ys,shaped(xs,no,yes,_,S.cell(new,3n),S.cell(new,16n)))
  %Equal.sym(Nat,S.cell(new,3n),d,P.cell(xs,ys,zs,log,i,3n,done,safe,{==},{==})) :
    V.Good(xs,ys,shaped(xs,no,yes,k,_,S.cell(new,16n)))
  %Equal.sym(Nat,S.cell(new,16n),t,P.cell(xs,ys,zs,log,i,16n,done,safe,{==},{==})) :
    V.Good(xs,ys,shaped(xs,no,yes,k,d,_))
  V.pick(xs,ys,G.named(row),Bool.pick(X.Reply,a,body,X.Failed{}),no,
    +tag =>
      +both = chosen(G.named(row),Bool.and(a,c),True{},tag,ok)
      +decl = K.left(a,c,both)
      V.only(xs,ys,a,body,decl,V.pick(xs,ys,test,yes,no,
        +open => inspect(n,xs,ys,zs,log,i,done,safe,inside,decl,
          chosen(D.nonnegative(t),G.record(xs,ys,i,d,t,+j => G.valid(n,xs,ys,j)),True{},
            K.right(Bool.not(D.root(S.row_at(xs,d))),D.nonnegative(t),open),K.right(a,c,both)),next),
        +shut => (log,done,safe))),
    +other => (log,done,safe))

# A positive answer comes from a record with a tail field. Later queries
# may read it from the cache, so the history records that fact.
def Truthful(+b: Bool,r: X.Reply) -> Data:
  match r:
    case X.Failed{}: {True{} == True{} : Bool}
    case X.Flagged{a,_}: {Bool.or(Bool.not(a),b) == True{} : Bool}

def certain(+r: X.Reply) -> Truthful(True{},r):
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+a,_}: V.later(Bool.not(a))

def truthful(+a: Bool,+l: Bool,+r: Bool,+t: Bool,+zs: U.Rows(),+yes: X.Reply) ->
  Truthful(Bool.and(Bool.and(a,Bool.not(Bool.and(a,r))),t),Bool.pick(X.Reply,a,Bool.pick(X.Reply,l,
    Bool.pick(X.Reply,Bool.and(Bool.not(r),t),yes,X.Flagged{False{},zs}),X.Failed{}),X.Flagged{False{},zs})):
  match a l r t:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} True{} _: {==}
    case True{} True{} False{} False{}: {==}
    case True{} True{} False{} True{}: certain(yes)

def sound(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,+done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+yes: X.Reply) ->
  Truthful(FG.ends(xs,S.row_at(ys,i)),shaped(xs,X.Flagged{False{},zs},yes,S.cell(S.row_at(zs,i),0n),S.cell(S.row_at(zs,i),3n),S.cell(S.row_at(zs,i),16n))):
  +row = S.row_at(ys,i)
  +new = S.row_at(zs,i)
  +no : X.Reply = X.Flagged{False{},zs}
  +d = S.cell(row,3n)
  +t = S.cell(row,16n)
  +e = FG.ends(xs,row)
  %Equal.sym(Nat,S.cell(new,0n),S.cell(row,0n),P.cell(xs,ys,zs,log,i,0n,done,safe,{==},{==})) :
    Truthful(e,shaped(xs,no,yes,_,S.cell(new,3n),S.cell(new,16n)))
  %Equal.sym(Nat,S.cell(new,3n),d,P.cell(xs,ys,zs,log,i,3n,done,safe,{==},{==})) :
    Truthful(e,shaped(xs,no,yes,S.cell(row,0n),_,S.cell(new,16n)))
  %Equal.sym(Nat,S.cell(new,16n),t,P.cell(xs,ys,zs,log,i,16n,done,safe,{==},{==})) :
    Truthful(e,shaped(xs,no,yes,S.cell(row,0n),d,_))
  truthful(G.named(row),Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)),D.nonnegative(t),zs,yes)

def commit(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+r: X.Reply,+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
           +sound: Truthful(FG.ends(xs,S.row_at(ys,i)),r),good: V.Good(xs,ys,r)) -> V.Good(xs,ys,U.commit(i,r)):
  match r:
    case X.Failed{}: good
    case X.Flagged{+b,+zs}:
      (+log,+done,+safe) = good
      V.only(xs,ys,Nat.is_lt(i,S.rows(zs)),X.Flagged{b,U.changed(zs,i,b)},live(xs,ys,zs,log,i,done,safe,inside),
        (T.Query{log,Q.Answer{i,b}},T.queried(xs,ys,zs,log,Q.Answer{i,b},done),both(Bool.or(Bool.not(b),FG.ends(xs,S.row_at(ys,i))),T.safe(xs,ys,log),sound,safe)))

def select(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+h: Maybe<&2,D.Class>,+r: X.Reply,
           done: T.Done(xs,ys,zs,log),safe: T.Safe(xs,ys,log),good: V.Good(xs,ys,r)) ->
  V.Good(xs,ys,X.select(zs,h,r)):
  match h:
    case Some{_}: (log,done,safe)
    case None{}: good

def query(+n: Nat,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+safe: T.Safe(xs,ys,log),+ok: G.Safe(1n+n,xs,ys,i),next: Child(n,xs,ys)) ->
  V.Good(xs,ys,U.run(1n+n,U.Checked{},xs,zs,i)):
  +r = U.choose(U.Checked{},xs,zs,i,child(n,xs))
  +v = X.select(zs,U.lookup(zs,i),U.commit(i,r))
  +a = Nat.is_lt(i,S.rows(zs))
  +b = B.small(i)
  +c = Bool.and(B.small(i),named(n,xs,ys,i))
  V.pick(xs,ys,X.outside(i,zs),X.Flagged{False{},zs},Bool.pick(X.Reply,Bool.and(a,b),v,X.Failed{}),
    +out => (log,done,safe),
    +out =>
      +old = Equal.trans(Bool,X.outside(i,ys),X.outside(i,zs),False{},
        Equal.sym(Bool,X.outside(i,zs),X.outside(i,ys),RP.outside(xs,ys,zs,log,i,done,safe)),out)
      +facts = V.either(X.outside(i,ys),c,(%G.unfold(n,xs,ys,i) : {_ == True{} : Bool} ok),old)
      +inside = H.inside(i,ys,old)
      V.only(xs,ys,Bool.and(a,b),v,both(a,b,live(xs,ys,zs,log,i,done,safe,inside),K.left(B.small(i),named(n,xs,ys,i),facts)),
        select(xs,ys,zs,log,U.lookup(zs,i),U.commit(i,r),done,safe,
          commit(xs,ys,i,r,inside,sound(xs,ys,zs,log,i,done,safe,U.inspect(U.Checked{},xs,zs,i,child(n,xs))),choose(n,xs,ys,zs,log,i,done,safe,inside,K.right(B.small(i),named(n,xs,ys,i),facts),next)))))

def run(+n: Nat,+xs: U.Rows(),+ys: U.Rows()) -> Child(n,xs,ys):
  match n:
    case 0n: +zs => +log => +k => +done => +safe => +ok => K.impossible(Empty,ok)
    case 1n+ +m: +zs => +log => +k => +done => +safe => +ok => query(m,xs,ys,zs,log,k,done,safe,ok,run(m,xs,ys))

def total(+xs: U.Rows(),+ys: U.Rows(),+i: Nat,ok: {G.allowed(xs,ys,i) == True{} : Bool}) ->
  V.Good(xs,ys,U.run(1n+S.rows(ys),U.Checked{},xs,ys,i)):
  run(1n+S.rows(ys),xs,ys)(ys,T.Start{},i,{==},{==},ok)
