import Base
import ./Bounds.bend as A
import ./ByteBound.bend as B
import ./ByteClass.bend as D
import ./ByteSafety.bend as V
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./FrameOwner.bend as M
import ./MemoRows.bend as R
import ./PackedMemo.bend as P
import ./Refine.bend as Q
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z
import ./SizeFrame.bend as C
import ./TypeQuery.bend as K

# The facts that one visit needs, as plain bits. None of them reads
# the cache column that the call may write.
def valid(j: Nat,+n: Nat) -> Bool:
  +j = j
  K.valid(Z.high(63n,j),Z.high(63n,n),Nat.is_lt(j,n))

def bounds(+xs: List<&2,List<&2,Nat>>,+j: Nat,n: Nat,decl: Nat,first: Nat) -> Bool:
  Bool.or(D.early(j),Bool.and(Nat.is_lt(j,n),Bool.and(S.safe(S.Plus{},63n,j,1n),
    Bool.and(B.decl(decl,S.rows(xs)),B.path(xs,first)))))

def visit(+xs: List<&2,List<&2,Nat>>,+j: Nat,+n: Nat,kind: Nat,decl: Nat,first: Nat,+t: Nat,rest: Bool) -> Bool:
  Bool.or(Bool.not(Bool.and(valid(j,n),Nat.is_eq(kind,8n))),Bool.and(bounds(xs,j,n,decl,first),
    Bool.or(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),rest))))

def ready(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+k:
      visit(xs,j,S.rows(ys),D.cell(ys,j,0n),D.cell(ys,j,3n),D.cell(ys,j,4n),M.tail(ys,j),ready(k,xs,ys,M.after(xs,ys,j)))

def stable(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+v: Nat,+j: Nat) ->
  {ready(n,xs,S.replaced(ys,i,23n,v),j) == ready(n,xs,ys,j) : Bool}:
  match n:
    case 0n: {==}
    case 1n+ +k:
      +zs = S.replaced(ys,i,23n,v)
      +out = ready(1n+k,xs,zs,j)
      +kind = D.cell(ys,j,0n)
      +decl = D.cell(ys,j,3n)
      +first = D.cell(ys,j,4n)
      +t = M.tail(ys,j)
      %stable(k,xs,ys,i,v,M.after(xs,ys,j)) : {out == visit(xs,j,S.rows(ys),kind,decl,first,t,_) : Bool}
      %C.field(ys,i,j,16n,23n,v,Unit{}) : {out == visit(xs,j,S.rows(ys),kind,decl,first,_,ready(k,xs,zs,S.link(True{},D.cell(xs,_,10n)))) : Bool}
      %C.field(ys,i,j,4n,23n,v,Unit{}) : {out == visit(xs,j,S.rows(ys),kind,decl,_,M.tail(zs,j),ready(k,xs,zs,M.after(xs,zs,j))) : Bool}
      %C.field(ys,i,j,3n,23n,v,Unit{}) :
        {out == visit(xs,j,S.rows(ys),kind,_,D.cell(zs,j,4n),M.tail(zs,j),ready(k,xs,zs,M.after(xs,zs,j))) : Bool}
      %C.field(ys,i,j,0n,23n,v,Unit{}) :
        {out == visit(xs,j,S.rows(ys),_,D.cell(zs,j,3n),D.cell(zs,j,4n),M.tail(zs,j),ready(k,xs,zs,M.after(xs,zs,j))) : Bool}
      %R.length(ys,i,23n,v) :
        {out == visit(xs,j,_,D.cell(zs,j,0n),D.cell(zs,j,3n),D.cell(zs,j,4n),M.tail(zs,j),ready(k,xs,zs,M.after(xs,zs,j))) : Bool}
      {==}

# What a permitted call returns: a flag beside the same table, or the
# same table with one new cache word.
def kept(ys: List<&2,List<&2,Nat>>,j: Nat,w: Bool,v: Nat) -> List<&2,List<&2,Nat>>:
  +ys = ys
  Bool.pick(List<&2,List<&2,Nat>>,w,S.replaced(ys,j,23n,v),ys)

def Answer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+v: S.Value) -> Type:
  (&b:Bool -> &w:Bool -> &x:Nat -> {v == S.Good{D.keep(xs,kept(ys,j,w,x),b)} : S.Value})

def pick(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+b: Bool,+x: S.Value,+y: S.Value,
         yes: Answer(xs,ys,j,x),no: Answer(xs,ys,j,y)) -> Answer(xs,ys,j,S.choose(S.bit(b),x,y)):
  match b:
    case True{}: yes
    case False{}: no

def same(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+b: Bool) -> Answer(xs,ys,j,S.Good{D.keep(xs,ys,b)}):
  (b,False{},0n,{==})

def written(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+b: Bool) ->
  Answer(xs,ys,j,S.Good{D.write(xs,ys,j,f,b)}):
  match f:
    case True{}: (b,False{},0n,{==})
    case False{}: (b,True{},P.packed(P.prior(ys,j),S.sum(64n,j,1n),0n,P.payload(b)),{==})

def scanned(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+end: S.Value,+tail: S.Value,+yes: S.Atom,+no: S.Atom,
            a: Answer(xs,ys,j,S.Good{yes}),b: Answer(xs,ys,j,S.Good{no}),
            proof: N.Together(end,tail,S.Good{yes},S.Good{no})) -> Answer(xs,ys,j,tail):
  (k,hit,neg,eq,out) = proof
  %Equal.sym(S.Value,tail,S.choose(S.bit(hit),S.Good{yes},S.Good{no}),out) : Answer(xs,ys,j,_)
  pick(xs,ys,j,hit,S.Good{yes},S.Good{no},a,b)

def full(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,ready: B.Ready(xs,ys,j)) ->
  Answer(xs,ys,j,D.result(xs,ys,j,f)):
  (inside,safe,ok,path) = ready
  +first = D.cell(ys,j,4n)
  +old = D.cell(ys,j,23n)
  +hit = D.hit(old,S.sum(64n,j,1n))
  +yes = D.write(xs,ys,j,f,True{})
  +no = D.write(xs,ys,j,f,False{})
  +tail = D.scan(1n+S.rows(xs),xs,ys,first,S.Good{yes},S.Good{no})
  pick(xs,ys,j,D.skip(ys,j),S.Good{D.keep(xs,ys,False{})},S.choose(S.bit(hit),S.Good{D.keep(xs,ys,D.saved(old))},D.miss(xs,ys,j,f)),
    same(xs,ys,j,False{}),pick(xs,ys,j,hit,S.Good{D.keep(xs,ys,D.saved(old))},D.miss(xs,ys,j,f),same(xs,ys,j,D.saved(old)),
      pick(xs,ys,j,D.root(xs,ys,j),S.Good{no},tail,written(xs,ys,j,f,False{}),
        scanned(xs,ys,j,S.follow(1n+S.rows(xs),xs,6n,True{},S.Always{},first),tail,yes,no,
          written(xs,ys,j,f,True{}),written(xs,ys,j,f,False{}),
          N.finite(~D.field,1n+S.rows(xs),xs,ys,6n,True{},Nil{},first,S.Good{yes},S.Good{no},path)))))

def truth(+b: Bool,ok: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_)
  Unit{}

def never(-T: Type,bad: Empty) -> T:
  match bad:

def impossible(-T: Type,bad: {False{} == True{} : Bool}) -> T:
  never(T,%Equal.sym(Bool,False{},True{},bad) : A.Truth(_) Unit{})

def yes(+b: Bool,ok: A.Truth(b)) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: match ok:

# The four outcomes that the entry condition leaves for one visit.
def decide(-P: Type,+r: Bool,+e: Bool,+neg: Bool,+here: Bool,+rest: Bool,
           ok: A.Truth(Bool.or(Bool.not(r),Bool.and(e,Bool.or(neg,Bool.and(here,rest))))),
           off: {r == False{} : Bool} -> P,
           leaf: {r == True{} : Bool} -> {e == True{} : Bool} -> {neg == True{} : Bool} -> P,
           more: {r == True{} : Bool} -> {e == True{} : Bool} -> {neg == False{} : Bool} -> {here == True{} : Bool} ->
             {rest == True{} : Bool} -> P) -> P:
  match r e neg here rest:
    case False{} _ _ _ _: off({==})
    case True{} False{} _ _ _: match ok:
    case True{} True{} True{} _ _: leaf({==},{==},{==})
    case True{} True{} False{} True{} True{}: more({==},{==},{==},{==},{==})
    case True{} True{} False{} False{} _: match ok:
    case True{} True{} False{} True{} False{}: match ok:

def record(+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Bool:
  Bool.and(valid(j,S.rows(ys)),Nat.is_eq(D.cell(ys,j,0n),8n))

def known(+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {T.kind(ys,j) == S.Good{Bool.pick(S.Atom,D.valid(ys,j),S.Word{D.cell(ys,j,0n)},S.Word{0n})} : S.Value}:
  +n = S.rows(ys)
  K.lookup_safe(Z.high(63n,j),Z.high(63n,n),j,n,D.cell(ys,j,0n),S.Word{0n})

def tagged(+ok: Bool,+kind: Nat) ->
  {S.binary(S.Eq{},S.Exact{},S.Good{Bool.pick(S.Atom,ok,S.Word{kind},S.Word{0n})},S.word(8n)) ==
   S.bit(Bool.and(ok,Nat.is_eq(kind,8n))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def recorded(+ys: List<&2,List<&2,Nat>>,+j: Nat) -> {M.record(ys,j) == S.bit(record(ys,j)) : S.Value}:
  %Equal.sym(S.Value,T.kind(ys,j),S.Good{Bool.pick(S.Atom,D.valid(ys,j),S.Word{D.cell(ys,j,0n)},S.Word{0n})},known(ys,j)) :
    {S.binary(S.Eq{},S.Exact{},_,S.word(8n)) == S.bit(record(ys,j)) : S.Value}
  tagged(D.valid(ys,j),D.cell(ys,j,0n))

def bounded(+neg: Bool,+below: Bool,+path: Bool,ok: A.Truth(Bool.and(Bool.or(neg,below),path))) ->
  {S.binary(S.And{},S.Exact{},S.choose(S.bit(neg),S.bit(True{}),S.bit(below)),S.bit(path)) == S.bit(True{}) : S.Value}:
  match neg below path:
    case True{} _ True{}: {==}
    case True{} _ False{}: match ok:
    case False{} True{} True{}: {==}
    case False{} True{} False{}: match ok:
    case False{} False{} _: match ok:

def condition(+early: Bool,+inside: Bool,+safe: Bool,+d: Nat,+first: Nat,+xs: List<&2,List<&2,Nat>>,
              ok: A.Truth(Bool.or(early,Bool.and(inside,Bool.and(safe,Bool.and(B.decl(d,S.rows(xs)),B.path(xs,first))))))) ->
  {B.condition(early,inside,safe,d,first,xs) == S.bit(True{}) : S.Value}:
  match early inside safe:
    case True{} _ _: {==}
    case False{} False{} _: match ok:
    case False{} True{} False{}: match ok:
    case False{} True{} True{}: bounded(Cmp.is_lt(Z.compare(d,0n)),Nat.is_lt(d,S.rows(xs)),B.path(xs,first),ok)

def permit(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
           ok: {bounds(xs,j,S.rows(ys),D.cell(ys,j,3n),D.cell(ys,j,4n)) == True{} : Bool}) ->
  {B.allowed(xs,ys,j) == S.bit(True{}) : S.Value}:
  condition(D.early(j),Nat.is_lt(j,S.rows(ys)),S.safe(S.Plus{},63n,j,1n),D.cell(ys,j,3n),D.cell(ys,j,4n),xs,
    truth(bounds(xs,j,S.rows(ys),D.cell(ys,j,3n),D.cell(ys,j,4n)),ok))

# Under its own condition the call gives the specified answer, with
# the checks or without them.
def plain(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,ok: {B.allowed(xs,ys,j) == S.bit(True{}) : S.Value}) ->
  {M.call(M.Plain{S.Exact{}},xs,ys,j,f) == D.result(xs,ys,j,f) : S.Value}:
  V.exact(xs,ys,j,f,False{},ok)

def checked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+ok: {B.allowed(xs,ys,j) == S.bit(True{}) : S.Value}) ->
  {M.call(M.Checked{},xs,ys,j,f) == D.result(xs,ys,j,f) : S.Value}:
  %Equal.sym(S.Value,B.allowed(xs,ys,j),S.bit(True{}),ok) :
    {S.choose(_,T.source(xs,ys,j,f,True{},S.Exact{}),S.Fault{}) == D.result(xs,ys,j,f) : S.Value}
  V.exact(xs,ys,j,f,True{},ok)

def result(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,ok: {B.allowed(xs,ys,j) == S.bit(True{}) : S.Value}) ->
  Answer(xs,ys,j,D.result(xs,ys,j,f)):
  B.admit(Answer(xs,ys,j,D.result(xs,ys,j,f)),xs,ys,j,ok,
    first => (False{},False{},0n,V.original(xs,ys,j,f,V.advance(ys,j,first))),
    ready => full(xs,ys,j,f,ready))

def within(+neg: Bool,+huge: Bool,+here: Bool,+kind: Bool,ok: A.Truth(Bool.and(K.valid(neg,huge,here),kind))) -> {here == True{} : Bool}:
  match neg huge here:
    case _ _ True{}: {==}
    case True{} _ False{}: match ok:
    case False{} True{} False{}: match ok:
    case False{} False{} False{}: match ok:

def inside(+ys: List<&2,List<&2,Nat>>,+j: Nat,ok: A.Truth(record(ys,j))) ->
  {Nat.is_lt(j,S.rows(ys)) == True{} : Bool}:
  within(Z.high(63n,j),Z.high(63n,S.rows(ys)),Nat.is_lt(j,S.rows(ys)),Nat.is_eq(D.cell(ys,j,0n),8n),ok)

def rows(+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat) -> {S.rows(kept(ys,j,w,v)) == S.rows(ys) : Nat}:
  match w:
    case True{}: R.length(ys,j,23n,v)
    case False{}: {==}

def tails(+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat) -> {M.tail(kept(ys,j,w,v),j) == M.tail(ys,j) : Nat}:
  match w:
    case True{}: C.field(ys,j,j,16n,23n,v,Unit{})
    case False{}: {==}

def again(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat,+i: Nat) ->
  {ready(k,xs,kept(ys,j,w,v),i) == ready(k,xs,ys,i) : Bool}:
  match w:
    case True{}: stable(k,xs,ys,j,v,i)
    case False{}: {==}

def next(xs: List<&2,List<&2,Nat>>,t: Nat) -> Nat:
  S.link(True{},D.cell(xs,t,10n))

def onward(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat,
           ok: {ready(k,xs,ys,M.after(xs,ys,j)) == True{} : Bool}) ->
  {ready(k,xs,kept(ys,j,w,v),M.after(xs,kept(ys,j,w,v),j)) == True{} : Bool}:
  +zs = kept(ys,j,w,v)
  %Equal.sym(Nat,M.tail(zs,j),M.tail(ys,j),tails(ys,j,w,v)) : {ready(k,xs,zs,next(xs,_)) == True{} : Bool}
  Equal.trans(Bool,ready(k,xs,zs,M.after(xs,ys,j)),ready(k,xs,ys,M.after(xs,ys,j)),True{},again(k,xs,ys,j,w,v,M.after(xs,ys,j)),ok)

def ended(+b: Bool,+here: Bool,+neg: Bool,+present: Bool,+stop: S.Value,-more: S.Value,
          a: {here == True{} : Bool},c: {neg == True{} : Bool}) ->
  {S.choose(S.bit(b),stop,S.within(here,S.choose(S.bit(neg),stop,S.within(present,more)))) == stop : S.Value}:
  match b here neg:
    case True{} _ _: {==}
    case False{} True{} True{}: {==}
    case False{} False{} _: impossible({S.Fault{} == stop : S.Value},a)
    case False{} True{} False{}: impossible({S.within(present,more) == stop : S.Value},c)

def passes(+b: Bool,+here: Bool,+neg: Bool,+present: Bool,+stop: S.Value,-more: S.Value,
           a: {here == True{} : Bool},c: {neg == False{} : Bool},d: {present == True{} : Bool}) ->
  {S.choose(S.bit(b),stop,S.within(here,S.choose(S.bit(neg),stop,S.within(present,more)))) ==
   S.choose(S.bit(b),stop,more) : S.Value}:
  match b here neg present:
    case True{} _ _ _: {==}
    case False{} True{} False{} True{}: {==}
    case False{} False{} _ _: impossible({S.Fault{} == more : S.Value},a)
    case False{} True{} False{} False{}: impossible({S.Fault{} == more : S.Value},d)
    case False{} True{} True{} _: impossible({stop == more : S.Value},Equal.sym(Bool,True{},False{},c))

def turned(b: Bool,+zs: List<&2,List<&2,Nat>>,+xs: List<&2,List<&2,Nat>>,+j: Nat,n: Nat,+t: Nat,next: S.Value) -> S.Value:
  M.step(b,Nat.is_lt(j,n),Z.compare(t,0n),Nat.is_lt(t,S.rows(xs)),M.no(xs,zs),next)

# The tail of the current type is missing, so the walk stops here.
def leaf(+b: Bool,+w: Bool,+v: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
         -go: @+zs:List<&2,List<&2,Nat>> -> S.Value,
         here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},neg: {Cmp.is_lt(Z.compare(M.tail(ys,j),0n)) == True{} : Bool}) ->
  {M.turn(H.Flagged{b,kept(ys,j,w,v)},xs,j,go) == M.no(xs,kept(ys,j,w,v)) : S.Value}:
  +zs = kept(ys,j,w,v)
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),rows(ys,j,w,v)) : {turned(b,zs,xs,j,_,M.tail(zs,j),go(zs)) == M.no(xs,zs) : S.Value}
  %Equal.sym(Nat,M.tail(zs,j),M.tail(ys,j),tails(ys,j,w,v)) : {turned(b,zs,xs,j,S.rows(ys),_,go(zs)) == M.no(xs,zs) : S.Value}
  ended(b,Nat.is_lt(j,S.rows(ys)),Cmp.is_lt(Z.compare(M.tail(ys,j),0n)),Nat.is_lt(M.tail(ys,j),S.rows(xs)),M.no(xs,zs),go(zs),here,neg)

def branch(+b: Bool,+w: Bool,+v: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
           -go: @+zs:List<&2,List<&2,Nat>> -> S.Value,
           here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},neg: {Cmp.is_lt(Z.compare(M.tail(ys,j),0n)) == False{} : Bool},
           at: {Nat.is_lt(M.tail(ys,j),S.rows(xs)) == True{} : Bool}) ->
  {M.turn(H.Flagged{b,kept(ys,j,w,v)},xs,j,go) ==
   S.choose(S.bit(b),M.no(xs,kept(ys,j,w,v)),go(kept(ys,j,w,v))) : S.Value}:
  +zs = kept(ys,j,w,v)
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),rows(ys,j,w,v)) : {turned(b,zs,xs,j,_,M.tail(zs,j),go(zs)) == S.choose(S.bit(b),M.no(xs,zs),go(zs)) : S.Value}
  %Equal.sym(Nat,M.tail(zs,j),M.tail(ys,j),tails(ys,j,w,v)) :
    {turned(b,zs,xs,j,S.rows(ys),_,go(zs)) == S.choose(S.bit(b),M.no(xs,zs),go(zs)) : S.Value}
  passes(b,Nat.is_lt(j,S.rows(ys)),Cmp.is_lt(Z.compare(M.tail(ys,j),0n)),Nat.is_lt(M.tail(ys,j),S.rows(xs)),M.no(xs,zs),go(zs),here,neg,at)

def go(m: Nat,k: M.Rule,xs: List<&2,List<&2,Nat>>,j: Nat,f: Bool,zs: List<&2,List<&2,Nat>>) -> S.Value:
  +xs = xs
  +zs = zs
  +j = j
  M.walk(m,k,xs,zs,M.after(xs,zs,j),f)

# One visit to a record type once its call is known.
def taken(+m: Nat,+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+b: Bool,
          +zs: List<&2,List<&2,Nat>>,rec: {record(ys,j) == True{} : Bool},
          call: {M.call(k,xs,ys,j,f) == S.Good{D.keep(xs,zs,b)} : S.Value}) ->
  {M.walk(1n+m,k,xs,ys,j,f) == M.turn(H.Flagged{b,zs},xs,j,+us => go(m,k,xs,j,f,us)) : S.Value}:
  +out = M.turn(H.Flagged{b,zs},xs,j,+us => go(m,k,xs,j,f,us))
  %Equal.sym(S.Value,M.record(ys,j),S.bit(record(ys,j)),recorded(ys,j)) :
    {S.choose(_,M.turn(M.reply(M.call(k,xs,ys,j,f)),xs,j,+us => go(m,k,xs,j,f,us)),M.last(xs,ys,j)) == out : S.Value}
  %Equal.sym(Bool,record(ys,j),True{},rec) :
    {S.choose(S.bit(_),M.turn(M.reply(M.call(k,xs,ys,j,f)),xs,j,+us => go(m,k,xs,j,f,us)),M.last(xs,ys,j)) == out : S.Value}
  %Equal.sym(S.Value,M.call(k,xs,ys,j,f),S.Good{D.keep(xs,zs,b)},call) :
    {M.turn(M.reply(_),xs,j,+us => go(m,k,xs,j,f,us)) == out : S.Value}
  {==}

def finished(+m: Nat,+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
             rec: {record(ys,j) == False{} : Bool}) ->
  {M.walk(1n+m,k,xs,ys,j,f) == M.last(xs,ys,j) : S.Value}:
  %Equal.sym(S.Value,M.record(ys,j),S.bit(record(ys,j)),recorded(ys,j)) :
    {S.choose(_,M.turn(M.reply(M.call(k,xs,ys,j,f)),xs,j,+us => go(m,k,xs,j,f,us)),M.last(xs,ys,j)) == M.last(xs,ys,j) : S.Value}
  %Equal.sym(Bool,record(ys,j),False{},rec) :
    {S.choose(S.bit(_),M.turn(M.reply(M.call(k,xs,ys,j,f)),xs,j,+us => go(m,k,xs,j,f,us)),M.last(xs,ys,j)) == M.last(xs,ys,j) : S.Value}
  {==}

# The final test reads the storage column only behind the kind test.
# That test fails for a type outside the table.
def tested(+a: Bool,+b: Bool,+c: Bool,+d: Bool,+neg: Bool,+rec: S.Atom) ->
  Q.Defined(S.apply(~S.pair,S.binary(S.And{},S.Exact{},
    S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),S.bit(c)),
      S.binary(S.And{},S.Exact{},S.bit(d),S.bit(neg))),S.binary(S.Or{},S.Exact{},S.bit(b),S.bit(c))),S.Good{rec})):
  match a b c d neg:
    case True{} True{} _ _ _: Unit{}
    case True{} False{} _ _ _: Unit{}
    case False{} True{} _ _ _: Unit{}
    case False{} False{} True{} _ _: Unit{}
    case False{} False{} False{} True{} True{}: Unit{}
    case False{} False{} False{} True{} False{}: Unit{}
    case False{} False{} False{} False{} _: Unit{}

def ownership(early: Bool,kind: S.Value,here: Bool,+c: Nat,d: Nat,rec: S.Atom) -> S.Value:
  +here = here
  +at = S.within(here,S.word(c))
  either = S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},at,S.word(1n)),S.binary(S.Eq{},S.Exact{},at,S.word(3n)))
  any = S.binary(S.Or{},S.Exact{},either,S.binary(S.Eq{},S.Exact{},at,S.word(4n)))
  fixed = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},at,S.word(2n)),
    S.binary(S.SignedLt{},S.Exact{},S.within(here,S.word(d)),S.word(0n)))
  owns = S.choose(S.choose(S.bit(early),S.bit(True{}),S.binary(S.Ne{},S.Exact{},kind,S.word(5n))),S.bit(False{}),
    S.seq(at,S.binary(S.Or{},S.Exact{},any,fixed)))
  S.apply(~S.pair,S.binary(S.And{},S.Exact{},owns,
    S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},at,S.word(3n)),S.binary(S.Eq{},S.Exact{},at,S.word(4n)))),S.Good{rec})

def owned(+neg: Bool,+huge: Bool,+here: Bool,+early: Bool,+kind: Nat,+five: Bool,+c: Nat,+d: Nat,+rec: S.Atom,
          same: {Nat.is_eq(kind,5n) == five : Bool}) ->
  Q.Defined(ownership(early,S.Good{Bool.pick(S.Atom,K.valid(neg,huge,here),S.Word{kind},S.Word{0n})},here,c,d,rec)):
  match neg huge here early five:
    case _ _ _ True{} _: Unit{}
    case True{} _ _ False{} _: Unit{}
    case False{} True{} _ False{} _: Unit{}
    case False{} False{} False{} False{} _: Unit{}
    case False{} False{} True{} False{} True{}:
      %Equal.sym(Bool,Nat.is_eq(kind,5n),True{},same) :
        Q.Defined(S.apply(~S.pair,S.binary(S.And{},S.Exact{},S.choose(S.bit(Bool.not(_)),S.bit(False{}),
          S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(c,1n)),S.bit(Nat.is_eq(c,3n))),
            S.bit(Nat.is_eq(c,4n))),S.binary(S.And{},S.Exact{},S.bit(Nat.is_eq(c,2n)),S.bit(Cmp.is_lt(Z.compare(d,0n)))))),
          S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(c,3n)),S.bit(Nat.is_eq(c,4n)))),S.Good{rec}))
      tested(Nat.is_eq(c,1n),Nat.is_eq(c,3n),Nat.is_eq(c,4n),Nat.is_eq(c,2n),Cmp.is_lt(Z.compare(d,0n)),rec)
    case False{} False{} True{} False{} False{}:
      %Equal.sym(Bool,Nat.is_eq(kind,5n),False{},same) :
        Q.Defined(S.apply(~S.pair,S.binary(S.And{},S.Exact{},S.choose(S.bit(Bool.not(_)),S.bit(False{}),
          S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(c,1n)),S.bit(Nat.is_eq(c,3n))),
            S.bit(Nat.is_eq(c,4n))),S.binary(S.And{},S.Exact{},S.bit(Nat.is_eq(c,2n)),S.bit(Cmp.is_lt(Z.compare(d,0n)))))),
          S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(c,3n)),S.bit(Nat.is_eq(c,4n)))),S.Good{rec}))
      Unit{}

def last(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Q.Defined(M.last(xs,ys,j)):
  +n = S.rows(ys)
  +kind = D.cell(ys,j,0n)
  %Equal.sym(S.Value,T.kind(ys,j),S.Good{Bool.pick(S.Atom,D.valid(ys,j),S.Word{kind},S.Word{0n})},known(ys,j)) :
    Q.Defined(ownership(D.early(j),_,Nat.is_lt(j,n),D.cell(ys,j,9n),D.cell(ys,j,2n),D.record(xs,ys)))
  owned(Z.high(63n,j),Z.high(63n,n),Nat.is_lt(j,n),D.early(j),kind,Nat.is_eq(kind,5n),D.cell(ys,j,9n),D.cell(ys,j,2n),D.record(xs,ys),{==})

def Same(m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) -> Type:
  +m = m
  {M.walk(m,M.Checked{},xs,ys,j,f) == M.walk(m,M.Plain{S.Exact{}},xs,ys,j,f) : S.Value}

def Goal(m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) -> Type:
  +m = m
  Q.Defined(M.walk(m,M.Plain{S.Exact{}},xs,ys,j,f)) & Same(m,xs,ys,j,f)

def joined(+a: S.Value,+b: S.Value,+v: S.Value,+w: S.Value,x: {a == v : S.Value},y: {b == w : S.Value},
           both: Q.Defined(v) & {w == v : S.Value}) -> Q.Defined(a) & {b == a : S.Value}:
  (d,same) = both
  %Equal.sym(S.Value,a,v,x) : Q.Defined(_) & {b == _ : S.Value}
  (d,Equal.trans(S.Value,b,w,v,y,same))

def choice(+b: Bool,+stop: S.Atom,+v: S.Value,+w: S.Value,both: Q.Defined(v) & {w == v : S.Value}) ->
  Q.Defined(S.choose(S.bit(b),S.Good{stop},v)) &
  {S.choose(S.bit(b),S.Good{stop},w) == S.choose(S.bit(b),S.Good{stop},v) : S.Value}:
  match b:
    case True{}: (Unit{},{==})
    case False{}: both

# One visit with a permitted call. The recursion supplies the walk for
# the table that the call returned.
def visited(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+b: Bool,+w: Bool,+v: Nat,
            +out: {D.result(xs,ys,j,f) == S.Good{D.keep(xs,kept(ys,j,w,v),b)} : S.Value},
            +rec: {record(ys,j) == True{} : Bool},+ok: {B.allowed(xs,ys,j) == S.bit(True{}) : S.Value},
            +end: S.Value,+more: S.Value,
            a: {M.turn(H.Flagged{b,kept(ys,j,w,v)},xs,j,+us => go(m,M.Plain{S.Exact{}},xs,j,f,us)) == end : S.Value},
            c: {M.turn(H.Flagged{b,kept(ys,j,w,v)},xs,j,+us => go(m,M.Checked{},xs,j,f,us)) == more : S.Value},
            both: Q.Defined(end) & {more == end : S.Value}) -> Goal(1n+m,xs,ys,j,f):
  +zs = kept(ys,j,w,v)
  +p : M.Rule = M.Plain{S.Exact{}}
  +q : M.Rule = M.Checked{}
  +good : S.Value = S.Good{D.keep(xs,zs,b)}
  joined(M.walk(1n+m,p,xs,ys,j,f),M.walk(1n+m,q,xs,ys,j,f),end,more,
    Equal.trans(S.Value,M.walk(1n+m,p,xs,ys,j,f),M.turn(H.Flagged{b,zs},xs,j,+us => go(m,p,xs,j,f,us)),end,
      taken(m,p,xs,ys,j,f,b,zs,rec,Equal.trans(S.Value,M.call(p,xs,ys,j,f),D.result(xs,ys,j,f),good,plain(xs,ys,j,f,ok),out)),a),
    Equal.trans(S.Value,M.walk(1n+m,q,xs,ys,j,f),M.turn(H.Flagged{b,zs},xs,j,+us => go(m,q,xs,j,f,us)),more,
      taken(m,q,xs,ys,j,f,b,zs,rec,Equal.trans(S.Value,M.call(q,xs,ys,j,f),D.result(xs,ys,j,f),good,checked(xs,ys,j,f,ok),out)),c),both)

def stopped(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
            +rec: {record(ys,j) == True{} : Bool},+ok: {B.allowed(xs,ys,j) == S.bit(True{}) : S.Value},
            +neg: {Cmp.is_lt(Z.compare(M.tail(ys,j),0n)) == True{} : Bool},proof: Answer(xs,ys,j,D.result(xs,ys,j,f))) ->
  Goal(1n+m,xs,ys,j,f):
  (b,w,v,out) = proof
  +b = b
  +w = w
  +v = v
  +end = M.no(xs,kept(ys,j,w,v))
  +here : {Nat.is_lt(j,S.rows(ys)) == True{} : Bool} = inside(ys,j,truth(record(ys,j),rec))
  visited(m,xs,ys,j,f,b,w,v,out,rec,ok,end,end,
    leaf(b,w,v,xs,ys,j,+us => go(m,M.Plain{S.Exact{}},xs,j,f,us),here,neg),
    leaf(b,w,v,xs,ys,j,+us => go(m,M.Checked{},xs,j,f,us),here,neg),(Unit{},{==}))

def continued(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
              +rec: {record(ys,j) == True{} : Bool},+ok: {B.allowed(xs,ys,j) == S.bit(True{}) : S.Value},
              +neg: {Cmp.is_lt(Z.compare(M.tail(ys,j),0n)) == False{} : Bool},
              +at: {Nat.is_lt(M.tail(ys,j),S.rows(xs)) == True{} : Bool},
              rest: {ready(m,xs,ys,M.after(xs,ys,j)) == True{} : Bool},
              walk: @+zs:List<&2,List<&2,Nat>> -> @+i:Nat -> {ready(m,xs,zs,i) == True{} : Bool} -> Goal(m,xs,zs,i,f),
              proof: Answer(xs,ys,j,D.result(xs,ys,j,f))) ->
  Goal(1n+m,xs,ys,j,f):
  (b,w,v,out) = proof
  +b = b
  +w = w
  +v = v
  +zs = kept(ys,j,w,v)
  +i = M.after(xs,zs,j)
  +one = go(m,M.Plain{S.Exact{}},xs,j,f,zs)
  +two = go(m,M.Checked{},xs,j,f,zs)
  +here : {Nat.is_lt(j,S.rows(ys)) == True{} : Bool} = inside(ys,j,truth(record(ys,j),rec))
  visited(m,xs,ys,j,f,b,w,v,out,rec,ok,S.choose(S.bit(b),M.no(xs,zs),one),S.choose(S.bit(b),M.no(xs,zs),two),
    branch(b,w,v,xs,ys,j,+us => go(m,M.Plain{S.Exact{}},xs,j,f,us),here,neg,at),
    branch(b,w,v,xs,ys,j,+us => go(m,M.Checked{},xs,j,f,us),here,neg,at),
    choice(b,D.keep(xs,zs,False{}),one,two,walk(zs,i,onward(m,xs,ys,j,w,v,rest))))

def ending(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
           +rec: {record(ys,j) == False{} : Bool}) -> Goal(1n+m,xs,ys,j,f):
  +end = M.last(xs,ys,j)
  joined(M.walk(1n+m,M.Plain{S.Exact{}},xs,ys,j,f),M.walk(1n+m,M.Checked{},xs,ys,j,f),end,end,
    finished(m,M.Plain{S.Exact{}},xs,ys,j,f,rec),finished(m,M.Checked{},xs,ys,j,f,rec),(last(xs,ys,j),{==}))

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
         ok: {ready(n,xs,ys,j) == True{} : Bool}) -> Goal(n,xs,ys,j,f):
  match n:
    case 0n: impossible(Goal(0n,xs,ys,j,f),ok)
    case 1n+ +m:
      +t = M.tail(ys,j)
      +e = bounds(xs,j,S.rows(ys),D.cell(ys,j,3n),D.cell(ys,j,4n))
      decide(Goal(1n+m,xs,ys,j,f),record(ys,j),e,Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),ready(m,xs,ys,M.after(xs,ys,j)),
        truth(ready(1n+m,xs,ys,j),ok),
        +rec => ending(m,xs,ys,j,f,rec),
        +rec => +a => +neg => stopped(m,xs,ys,j,f,rec,permit(xs,ys,j,a),neg,result(xs,ys,j,f,permit(xs,ys,j,a))),
        +rec => +a => +neg => +at => rest => continued(m,xs,ys,j,f,rec,permit(xs,ys,j,a),neg,at,rest,
          +zs => +i => go => walk(m,xs,zs,i,f,go),result(xs,ys,j,f,permit(xs,ys,j,a))))

def negated(+ok: Bool,+kind: Nat) ->
  {S.binary(S.Ne{},S.Exact{},S.Good{Bool.pick(S.Atom,ok,S.Word{kind},S.Word{0n})},S.word(8n)) ==
   S.bit(Bool.not(Bool.and(ok,Nat.is_eq(kind,8n)))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def rejected(+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {S.binary(S.Ne{},S.Exact{},T.kind(ys,j),S.word(8n)) == S.bit(Bool.not(record(ys,j))) : S.Value}:
  +ok = D.valid(ys,j)
  +kind = D.cell(ys,j,0n)
  %Equal.sym(S.Value,T.kind(ys,j),S.Good{Bool.pick(S.Atom,ok,S.Word{kind},S.Word{0n})},known(ys,j)) :
    {S.binary(S.Ne{},S.Exact{},_,S.word(8n)) == S.bit(Bool.not(record(ys,j))) : S.Value}
  negated(ok,kind)

def refused(+k: M.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
            plain: {record(ys,j) == False{} : Bool}) -> {M.run(k,xs,ys,j,f) == M.no(xs,ys) : S.Value}:
  %Equal.sym(S.Value,S.binary(S.Ne{},S.Exact{},T.kind(ys,j),S.word(8n)),S.bit(Bool.not(record(ys,j))),rejected(ys,j)) :
    {S.choose(_,M.no(xs,ys),M.walk(1n+S.rows(xs),k,xs,ys,j,f)) == M.no(xs,ys) : S.Value}
  %Equal.sym(Bool,record(ys,j),False{},plain) :
    {S.choose(S.bit(Bool.not(_)),M.no(xs,ys),M.walk(1n+S.rows(xs),k,xs,ys,j,f)) == M.no(xs,ys) : S.Value}
  {==}

def run(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
        ok: {ready(1n+S.rows(xs),xs,ys,j) == True{} : Bool}) ->
  Q.Defined(M.run(M.Plain{S.Exact{}},xs,ys,j,f)) &
  {M.run(M.Checked{},xs,ys,j,f) == M.run(M.Plain{S.Exact{}},xs,ys,j,f) : S.Value}:
  +n : Nat = 1n+S.rows(xs)
  +a = M.walk(n,M.Plain{S.Exact{}},xs,ys,j,f)
  +b = M.walk(n,M.Checked{},xs,ys,j,f)
  %Equal.sym(S.Value,S.binary(S.Ne{},S.Exact{},T.kind(ys,j),S.word(8n)),S.bit(Bool.not(record(ys,j))),rejected(ys,j)) :
    Q.Defined(S.choose(_,M.no(xs,ys),a)) & {S.choose(_,M.no(xs,ys),b) == S.choose(_,M.no(xs,ys),a) : S.Value}
  choice(Bool.not(record(ys,j)),D.keep(xs,ys,False{}),a,b,walk(n,xs,ys,j,f,ok))

def left(-v: S.Value,-w: S.Value,both: Q.Defined(v) & {w == v : S.Value}) -> Q.Defined(v):
  (a,b) = both
  a

def right(-v: S.Value,-w: S.Value,both: Q.Defined(v) & {w == v : S.Value}) -> {w == v : S.Value}:
  (a,b) = both
  b

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
          ok: {ready(1n+S.rows(xs),xs,ys,j) == True{} : Bool}) -> Q.Defined(M.run(M.Plain{S.Exact{}},xs,ys,j,f)):
  left(M.run(M.Plain{S.Exact{}},xs,ys,j,f),M.run(M.Checked{},xs,ys,j,f),run(xs,ys,j,f,ok))

def agreed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
           ok: {ready(1n+S.rows(xs),xs,ys,j) == True{} : Bool}) ->
  {M.run(M.Checked{},xs,ys,j,f) == M.run(M.Plain{S.Exact{}},xs,ys,j,f) : S.Value}:
  right(M.run(M.Plain{S.Exact{}},xs,ys,j,f),M.run(M.Checked{},xs,ys,j,f),run(xs,ys,j,f,ok))
