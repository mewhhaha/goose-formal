import Base
import ./Bits.bend as B
import ./ByteBound.bend as Y
import ./ByteClass.bend as D
import ./ByteShape.bend as H
import ./ByteTests.bend as T
import ./FieldMemo.bend as W
import ./FrameOwner.bend as O
import ./FrameOwnerSafety.bend as F
import ./ImageMemo.bend as I
import ./Memo.bend as M
import ./MemoRows.bend as R
import ./RecordImage.bend as X
import ./Refine.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeFrame.bend as C
import ./TypeQuery.bend as K

# The facts that one level needs. A type that is no record, or one of
# the first thirteen, needs none.
def bounds(+xs: List<&2,List<&2,Nat>>,+j: Nat,n: Nat,decl: Nat,first: Nat) -> Bool:
  Bool.and(Nat.is_lt(j,n),Bool.and(S.safe(S.Plus{},63n,j,1n),Bool.and(Y.decl(decl,S.rows(xs)),Y.path(xs,first))))

def ignored(+j: Nat,n: Nat,kind: Nat) -> Bool:
  Bool.or(D.early(j),Bool.or(Bool.not(F.valid(j,n)),Nat.is_ne(kind,8n)))

def visit(+xs: List<&2,List<&2,Nat>>,+j: Nat,+n: Nat,kind: Nat,decl: Nat,first: Nat,+t: Nat,rest: Bool) -> Bool:
  Bool.or(ignored(j,n,kind),Bool.and(bounds(xs,j,n,decl,first),
    Bool.or(Cmp.is_lt(Z.compare(t,0n)),Bool.and(Nat.is_lt(t,S.rows(xs)),rest))))

def ready(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> Bool:
  match n:
    case 0n: False{}
    case 1n+k:
      visit(xs,j,S.rows(ys),D.cell(ys,j,0n),D.cell(ys,j,3n),D.cell(ys,j,4n),O.tail(ys,j),ready(k,xs,ys,O.after(xs,ys,j)))

# The cache column takes no part in the condition.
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
      +t = O.tail(ys,j)
      %stable(k,xs,ys,i,v,O.after(xs,ys,j)) : {out == visit(xs,j,S.rows(ys),kind,decl,first,t,_) : Bool}
      %C.field(ys,i,j,16n,23n,v,Unit{}) : {out == visit(xs,j,S.rows(ys),kind,decl,first,_,ready(k,xs,zs,S.link(True{},D.cell(xs,_,10n)))) : Bool}
      %C.field(ys,i,j,4n,23n,v,Unit{}) : {out == visit(xs,j,S.rows(ys),kind,decl,_,O.tail(zs,j),ready(k,xs,zs,O.after(xs,zs,j))) : Bool}
      %C.field(ys,i,j,3n,23n,v,Unit{}) :
        {out == visit(xs,j,S.rows(ys),kind,_,D.cell(zs,j,4n),O.tail(zs,j),ready(k,xs,zs,O.after(xs,zs,j))) : Bool}
      %C.field(ys,i,j,0n,23n,v,Unit{}) :
        {out == visit(xs,j,S.rows(ys),_,D.cell(zs,j,3n),D.cell(zs,j,4n),O.tail(zs,j),ready(k,xs,zs,O.after(xs,zs,j))) : Bool}
      %R.length(ys,i,23n,v) :
        {out == visit(xs,j,_,D.cell(zs,j,0n),D.cell(zs,j,3n),D.cell(zs,j,4n),O.tail(zs,j),ready(k,xs,zs,O.after(xs,zs,j))) : Bool}
      {==}

def again(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat,+i: Nat) ->
  {ready(k,xs,F.kept(ys,j,w,v),i) == ready(k,xs,ys,i) : Bool}:
  match w:
    case True{}: stable(k,xs,ys,j,v,i)
    case False{}: {==}

def onward(+k: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat,
           ok: {ready(k,xs,ys,O.after(xs,ys,j)) == True{} : Bool}) ->
  {ready(k,xs,F.kept(ys,j,w,v),O.after(xs,F.kept(ys,j,w,v),j)) == True{} : Bool}:
  +zs = F.kept(ys,j,w,v)
  %Equal.sym(Nat,O.tail(zs,j),O.tail(ys,j),F.tails(ys,j,w,v)) : {ready(k,xs,zs,F.next(xs,_)) == True{} : Bool}
  Equal.trans(Bool,ready(k,xs,zs,O.after(xs,ys,j)),ready(k,xs,ys,O.after(xs,ys,j)),True{},again(k,xs,ys,j,w,v,O.after(xs,ys,j)),ok)

# Two evaluations, one without the entry checks and one with them,
# give the same flag and the same table.
def Fine(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,+w: S.Value) -> Type:
  (&b:Bool -> &ys:List<&2,List<&2,Nat>> -> {v == S.Good{D.keep(xs,ys,b)} : S.Value} & {w == S.Good{D.keep(xs,ys,b)} : S.Value} &
    {S.rows(ys) == n : Nat})

def settled(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+b: Bool,fits: {S.rows(ys) == n : Nat}) ->
  Fine(xs,n,S.Good{D.keep(xs,ys,b)},S.Good{D.keep(xs,ys,b)}):
  (b,ys,{==},{==},fits)

def choice(+xs: List<&2,List<&2,Nat>>,+n: Nat,+b: Bool,+v: S.Value,+w: S.Value,+x: S.Value,+y: S.Value,
           yes: Fine(xs,n,v,w),no: Fine(xs,n,x,y)) -> Fine(xs,n,S.choose(S.bit(b),v,x),S.choose(S.bit(b),w,y)):
  match b:
    case True{}: yes
    case False{}: no

def plain() -> O.Rule:
  O.Plain{S.Exact{}}

def sizes(+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+x: Nat) ->
  {S.rows(Bool.pick(List<&2,List<&2,Nat>>,f,ys,S.replaced(ys,j,23n,x))) == S.rows(ys) : Nat}:
  match f:
    case True{}: {==}
    case False{}: R.length(ys,j,23n,x)

def stored(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+f: Bool,+b: Bool,
           +fits: {S.rows(ys) == n : Nat},here: {Nat.is_lt(j,n) == True{} : Bool},+safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool}) ->
  Fine(xs,n,X.store(plain(),xs,ys,j,f,b),X.store(O.Checked{},xs,ys,j,f,b)):
  +inside : {Nat.is_lt(j,S.rows(ys)) == True{} : Bool} = %Equal.sym(Nat,S.rows(ys),n,fits) : {Nat.is_lt(j,_) == True{} : Bool} here
  +x = I.word(ys,j,b)
  +zs = Bool.pick(List<&2,List<&2,Nat>>,f,ys,S.replaced(ys,j,23n,x))
  (b,zs,I.exact(xs,ys,j,f,b,False{},inside,safe),I.exact(xs,ys,j,f,b,True{},inside,safe),
    Equal.trans(Nat,S.rows(zs),S.rows(ys),n,sizes(ys,j,f,x),fits))

def put(+xs: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+f: Bool,+v: S.Value,+w: S.Value,deep: Fine(xs,n,v,w),
        here: {Nat.is_lt(j,n) == True{} : Bool},+safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool}) ->
  Fine(xs,n,X.put(plain(),xs,j,f,O.reply(v)),X.put(O.Checked{},xs,j,f,O.reply(w))):
  (b,ys,a,c,fits) = deep
  +b = b
  +ys = ys
  %Equal.sym(S.Value,v,S.Good{D.keep(xs,ys,b)},a) :
    Fine(xs,n,X.put(plain(),xs,j,f,O.reply(_)),X.put(O.Checked{},xs,j,f,O.reply(w)))
  %Equal.sym(S.Value,w,S.Good{D.keep(xs,ys,b)},c) :
    Fine(xs,n,X.store(plain(),xs,ys,j,f,b),X.put(O.Checked{},xs,j,f,O.reply(_)))
  stored(xs,ys,n,j,f,b,fits,here,safe)

def tagged(+ok: Bool,+kind: Nat,+d: Nat) ->
  {S.binary(S.Eq{},S.Exact{},S.Good{Bool.pick(S.Atom,ok,S.Word{kind},S.Word{0n})},S.word(1n+d)) ==
   S.bit(Bool.and(ok,Nat.is_eq(kind,1n+d))) : S.Value}:
  match ok:
    case True{}: {==}
    case False{}: {==}

def kinded(+ys: List<&2,List<&2,Nat>>,+t: Nat,+d: Nat) ->
  {S.binary(S.Eq{},S.Exact{},T.kind(ys,t),S.word(1n+d)) == S.bit(Bool.and(D.valid(ys,t),Nat.is_eq(D.cell(ys,t,0n),1n+d))) : S.Value}:
  %Equal.sym(S.Value,T.kind(ys,t),S.Good{Bool.pick(S.Atom,D.valid(ys,t),S.Word{D.cell(ys,t,0n)},S.Word{0n})},F.known(ys,t)) :
    {S.binary(S.Eq{},S.Exact{},_,S.word(1n+d)) == S.bit(Bool.and(D.valid(ys,t),Nat.is_eq(D.cell(ys,t,0n),1n+d))) : S.Value}
  tagged(D.valid(ys,t),D.cell(ys,t,0n),d)

def Flag(v: S.Value) -> Type:
  (&b:Bool -> {v == S.bit(b) : S.Value})

# The storage columns are read only behind a kind test, which fails
# for a type outside the table.
def counted(+one: Bool,+two: Bool,+neg: Bool) ->
  Flag(S.binary(S.Or{},S.Exact{},S.bit(one),S.binary(S.And{},S.Exact{},S.bit(two),S.bit(neg)))):
  match one two neg:
    case True{} _ _: (True{},{==})
    case False{} True{} True{}: (True{},{==})
    case False{} True{} False{}: (False{},{==})
    case False{} False{} _: (False{},{==})

def growing(here: Bool,+c: Nat,+d: Nat) -> S.Value:
  +here = here
  +at = S.within(here,S.word(c))
  S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},at,S.word(1n)),
    S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},at,S.word(2n)),S.binary(S.SignedLt{},S.Exact{},S.within(here,S.word(d)),S.word(0n))))

def grown(+ys: List<&2,List<&2,Nat>>,+t: Nat,here: {Nat.is_lt(t,S.rows(ys)) == True{} : Bool}) -> Flag(X.grows(ys,t)):
  +c = D.cell(ys,t,9n)
  +d = D.cell(ys,t,2n)
  %Equal.sym(Bool,Nat.is_lt(t,S.rows(ys)),True{},here) : Flag(growing(_,c,d))
  counted(Nat.is_eq(c,1n),Nat.is_eq(c,2n),Cmp.is_lt(Z.compare(d,0n)))

def boxed(nine: Bool,here: Bool,+x: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(nine),S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.within(here,S.word(x)),S.power(31n)),S.word(0n)))

def boxing(+neg: Bool,+huge: Bool,+here: Bool,+nine: Bool,+x: Nat) -> Flag(boxed(Bool.and(K.valid(neg,huge,here),nine),here,x)):
  match neg huge here nine:
    case True{} _ _ _: (False{},{==})
    case False{} True{} _ _: (False{},{==})
    case False{} False{} False{} _: (False{},{==})
    case False{} False{} True{} False{}: (False{},{==})
    case False{} False{} True{} True{}: (Bool.not(Nat.is_eq(B.single(31n,x),0n)),{==})

def enum(+ys: List<&2,List<&2,Nat>>,+t: Nat) -> Flag(X.enum(ys,t)):
  +n = S.rows(ys)
  +nine = Nat.is_eq(D.cell(ys,t,0n),9n)
  +flag = S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},T.fetch(S.table(ys),S.word(t),5n),S.power(31n)),S.word(0n))
  %Equal.sym(S.Value,S.binary(S.Eq{},S.Exact{},T.kind(ys,t),S.word(9n)),S.bit(Bool.and(D.valid(ys,t),nine)),kinded(ys,t,8n)) :
    Flag(S.binary(S.And{},S.Exact{},_,flag))
  boxing(Z.high(63n,t),Z.high(63n,n),Nat.is_lt(t,n),nine,D.cell(ys,t,5n))

# The decoded cache entry is a missing mark or a word, never a fault.
def entry(in: Bool,+safe: Bool,test: Bool,+c: Nat,+tag: Nat) -> S.Value:
  +in = in
  guard = Bool.pick(S.Value,test,M.permitted(in,safe,True{},4n),S.bit(True{}))
  T.guarded(guard,M.read(S.within(in,S.word(c)),S.checked(safe,tag),S.word(4n)))

def decoded(+test: Bool,+c: Nat,+tag: Nat) ->
  {entry(True{},True{},test,c,tag) == S.Good{M.answer(M.pair(c,tag,4n))} : S.Value}:
  match test:
    case True{}: M.use(M.read(S.word(c),S.word(tag),S.word(4n)),M.pair(c,tag,4n),M.select(Nat.is_ne(S.signed_shift(c,16n),tag),M.extract(c,4n)))
    case False{}: M.use(M.read(S.word(c),S.word(tag),S.word(4n)),M.pair(c,tag,4n),M.select(Nat.is_ne(S.signed_shift(c,16n),tag),M.extract(c,4n)))

def recalled(+ys: List<&2,List<&2,Nat>>,+j: Nat,+test: Bool,here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},
             safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool}) ->
  {I.known(ys,j,test,S.Exact{}) == S.Good{M.answer(M.pair(D.cell(ys,j,23n),S.sum(64n,j,1n),4n))} : S.Value}:
  +c = D.cell(ys,j,23n)
  +tag = S.sum(64n,j,1n)
  +out : S.Value = S.Good{M.answer(M.pair(c,tag,4n))}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(ys)),True{},here) : {entry(_,S.safe(S.Plus{},63n,j,1n),test,c,tag) == out : S.Value}
  %Equal.sym(Bool,S.safe(S.Plus{},63n,j,1n),True{},safe) : {entry(True{},_,test,c,tag) == out : S.Value}
  decoded(test,c,tag)

def cached(+empty: Bool,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+size: Nat,+v: S.Value,+w: S.Value,
           fits: {S.rows(ys) == size : Nat},next: Fine(xs,size,v,w)) ->
  Fine(xs,size,X.prior(D.record(xs,ys),S.Good{Bool.pick(S.Atom,empty,S.Limit{True{},0n},S.Word{n})},v),
    X.prior(D.record(xs,ys),S.Good{Bool.pick(S.Atom,empty,S.Limit{True{},0n},S.Word{n})},w)):
  match empty:
    case True{}: next
    case False{}:
      +old : S.Value = S.Good{D.keep(xs,ys,Nat.is_eq(n,1n))}
      choice(xs,size,Cmp.is_ge(Z.compare(n,0n)),old,old,v,w,settled(xs,ys,size,Nat.is_eq(n,1n),fits),next)

def remembered(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+v: S.Value,+w: S.Value,
               fits: {S.rows(ys) == n : Nat},+here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},
               +safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool},next: Fine(xs,n,v,w)) ->
  Fine(xs,n,X.prior(D.record(xs,ys),I.known(ys,j,False{},S.Exact{}),v),X.prior(D.record(xs,ys),I.known(ys,j,True{},S.Exact{}),w)):
  +bits = M.pair(D.cell(ys,j,23n),S.sum(64n,j,1n),4n)
  +out : S.Value = S.Good{M.answer(bits)}
  %Equal.sym(S.Value,I.known(ys,j,False{},S.Exact{}),out,recalled(ys,j,False{},here,safe)) :
    Fine(xs,n,X.prior(D.record(xs,ys),_,v),X.prior(D.record(xs,ys),I.known(ys,j,True{},S.Exact{}),w))
  %Equal.sym(S.Value,I.known(ys,j,True{},S.Exact{}),out,recalled(ys,j,True{},here,safe)) :
    Fine(xs,n,X.prior(D.record(xs,ys),out,v),X.prior(D.record(xs,ys),_,w))
  cached(Nat.is_eq(B.masked(64n,bits,1n),0n),S.signed_shift(bits,1n),xs,ys,n,v,w,fits,next)

# The tail type decides, or passes the question on.
def growth(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+f: Bool,+grows: S.Value,flag: Flag(grows),
           +fits: {S.rows(ys) == n : Nat},+here: {Nat.is_lt(j,n) == True{} : Bool},+safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool}) ->
  Fine(xs,n,S.choose(grows,X.store(plain(),xs,ys,j,f,True{}),X.store(plain(),xs,ys,j,f,False{})),
    S.choose(grows,X.store(O.Checked{},xs,ys,j,f,True{}),X.store(O.Checked{},xs,ys,j,f,False{}))):
  (b,same) = flag
  +b = b
  %Equal.sym(S.Value,grows,S.bit(b),same) :
    Fine(xs,n,S.choose(_,X.store(plain(),xs,ys,j,f,True{}),X.store(plain(),xs,ys,j,f,False{})),
      S.choose(_,X.store(O.Checked{},xs,ys,j,f,True{}),X.store(O.Checked{},xs,ys,j,f,False{})))
  choice(xs,n,b,X.store(plain(),xs,ys,j,f,True{}),X.store(O.Checked{},xs,ys,j,f,True{}),
    X.store(plain(),xs,ys,j,f,False{}),X.store(O.Checked{},xs,ys,j,f,False{}),
    stored(xs,ys,n,j,f,True{},fits,here,safe),stored(xs,ys,n,j,f,False{},fits,here,safe))

def passed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+enum: S.Value,flag: Flag(enum),+v: S.Value,+w: S.Value,
           fits: {S.rows(ys) == n : Nat},deep: Fine(xs,n,v,w)) ->
  Fine(xs,n,S.choose(enum,S.Good{D.keep(xs,ys,True{})},v),S.choose(enum,S.Good{D.keep(xs,ys,True{})},w)):
  (b,same) = flag
  +b = b
  +one : S.Value = S.Good{D.keep(xs,ys,True{})}
  %Equal.sym(S.Value,enum,S.bit(b),same) : Fine(xs,n,S.choose(_,one,v),S.choose(_,one,w))
  choice(xs,n,b,one,one,v,w,settled(xs,ys,n,True{},fits),deep)

def both(+xs: List<&2,List<&2,Nat>>,+n: Nat,+b: Bool,+v: S.Value,+w: S.Value,+x: S.Value,+y: S.Value,
         yes: {b == True{} : Bool} -> Fine(xs,n,v,w),no: Fine(xs,n,x,y)) -> Fine(xs,n,S.choose(S.bit(b),v,x),S.choose(S.bit(b),w,y)):
  match b:
    case True{}: yes({==})
    case False{}: no

def located(+neg: Bool,+huge: Bool,+here: Bool,+kind: Bool,ok: {Bool.and(K.valid(neg,huge,here),kind) == True{} : Bool}) ->
  {here == True{} : Bool}:
  F.within(neg,huge,here,kind,F.truth(Bool.and(K.valid(neg,huge,here),kind),ok))

def rest(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+f: Bool,+t: Nat,+v: S.Value,+w: S.Value,
         +fits: {S.rows(ys) == n : Nat},+here: {Nat.is_lt(j,n) == True{} : Bool},+safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool},
         deep: Fine(xs,n,v,w)) -> Fine(xs,n,X.rest(plain(),xs,ys,j,f,t,v),X.rest(O.Checked{},xs,ys,j,f,t,w)):
  +kind = Bool.and(D.valid(ys,t),Nat.is_eq(D.cell(ys,t,0n),5n))
  +one : S.Value = S.Good{D.keep(xs,ys,True{})}
  +a = S.choose(X.grows(ys,t),X.store(plain(),xs,ys,j,f,True{}),X.store(plain(),xs,ys,j,f,False{}))
  +b = S.choose(X.grows(ys,t),X.store(O.Checked{},xs,ys,j,f,True{}),X.store(O.Checked{},xs,ys,j,f,False{}))
  +c = X.put(plain(),xs,j,f,O.reply(S.choose(X.enum(ys,t),one,v)))
  +d = X.put(O.Checked{},xs,j,f,O.reply(S.choose(X.enum(ys,t),one,w)))
  %Equal.sym(S.Value,X.array(ys,t),S.bit(kind),kinded(ys,t,4n)) : Fine(xs,n,S.choose(_,a,c),S.choose(_,b,d))
  both(xs,n,kind,a,b,c,d,
    at => growth(xs,ys,n,j,f,X.grows(ys,t),
      grown(ys,t,located(Z.high(63n,t),Z.high(63n,S.rows(ys)),Nat.is_lt(t,S.rows(ys)),Nat.is_eq(D.cell(ys,t,0n),5n),at)),fits,here,safe),
    put(xs,n,j,f,S.choose(X.enum(ys,t),one,v),S.choose(X.enum(ys,t),one,w),passed(xs,ys,n,X.enum(ys,t),enum(ys,t),v,w,fits,deep),here,safe))

def shown(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,b: Bool,here: Bool,neg: Bool,present: Bool,known: S.Value,next: S.Value) -> S.Value:
  S.choose(S.bit(b),O.no(xs,zs),S.within(here,S.choose(S.bit(neg),O.no(xs,zs),
    X.prior(D.record(xs,zs),known,S.within(present,next)))))

# One level whose call is known. A missing tail ends it; otherwise the
# deeper level supplies the answer for the tail type.
def leaf(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+b: Bool,-x: S.Value,-y: S.Value,
         +fits: {S.rows(zs) == n : Nat},here: {Nat.is_lt(j,S.rows(zs)) == True{} : Bool},
         neg: {Cmp.is_lt(Z.compare(O.tail(zs,j),0n)) == True{} : Bool}) ->
  Fine(xs,n,X.turn(plain(),H.Flagged{b,zs},xs,j,+us => x),X.turn(O.Checked{},H.Flagged{b,zs},xs,j,+us => y)):
  +no = O.no(xs,zs)
  +at = Nat.is_lt(O.tail(zs,j),S.rows(xs))
  +p = I.known(zs,j,False{},S.Exact{})
  +q = I.known(zs,j,True{},S.Exact{})
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(zs)),True{},here) :
    Fine(xs,n,shown(xs,zs,b,_,Cmp.is_lt(Z.compare(O.tail(zs,j),0n)),at,p,x),shown(xs,zs,b,_,Cmp.is_lt(Z.compare(O.tail(zs,j),0n)),at,q,y))
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(O.tail(zs,j),0n)),True{},neg) :
    Fine(xs,n,shown(xs,zs,b,True{},_,at,p,x),shown(xs,zs,b,True{},_,at,q,y))
  choice(xs,n,b,no,no,no,no,settled(xs,zs,n,False{},fits),settled(xs,zs,n,False{},fits))

def branch(+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+n: Nat,+j: Nat,+b: Bool,+x: S.Value,+y: S.Value,
           +fits: {S.rows(zs) == n : Nat},+here: {Nat.is_lt(j,S.rows(zs)) == True{} : Bool},
           +safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool},neg: {Cmp.is_lt(Z.compare(O.tail(zs,j),0n)) == False{} : Bool},
           at: {Nat.is_lt(O.tail(zs,j),S.rows(xs)) == True{} : Bool},next: Fine(xs,n,x,y)) ->
  Fine(xs,n,X.turn(plain(),H.Flagged{b,zs},xs,j,+us => x),X.turn(O.Checked{},H.Flagged{b,zs},xs,j,+us => y)):
  +no = O.no(xs,zs)
  +t = O.tail(zs,j)
  +p = I.known(zs,j,False{},S.Exact{})
  +q = I.known(zs,j,True{},S.Exact{})
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(zs)),True{},here) :
    Fine(xs,n,shown(xs,zs,b,_,Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),p,x),
      shown(xs,zs,b,_,Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),q,y))
  %Equal.sym(Bool,Cmp.is_lt(Z.compare(t,0n)),False{},neg) :
    Fine(xs,n,shown(xs,zs,b,True{},_,Nat.is_lt(t,S.rows(xs)),p,x),shown(xs,zs,b,True{},_,Nat.is_lt(t,S.rows(xs)),q,y))
  %Equal.sym(Bool,Nat.is_lt(t,S.rows(xs)),True{},at) :
    Fine(xs,n,shown(xs,zs,b,True{},False{},_,p,x),shown(xs,zs,b,True{},False{},_,q,y))
  choice(xs,n,b,no,no,X.prior(D.record(xs,zs),p,x),X.prior(D.record(xs,zs),q,y),settled(xs,zs,n,False{},fits),
    remembered(xs,zs,n,j,x,y,fits,here,safe,next))

# A level with a permitted call takes the turn for its result.
def taken(+m: Nat,+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+b: Bool,
          +zs: List<&2,List<&2,Nat>>,go: {D.skip(ys,j) == False{} : Bool},
          call: {O.call(k,xs,ys,j,f) == S.Good{D.keep(xs,zs,b)} : S.Value}) ->
  {X.look(1n+m,k,xs,ys,j,f) == X.turn(k,H.Flagged{b,zs},xs,j,+us => X.go(m,k,xs,j,f,us)) : S.Value}:
  +out = X.turn(k,H.Flagged{b,zs},xs,j,+us => X.go(m,k,xs,j,f,us))
  %Equal.sym(S.Value,T.ignore(ys,j),S.bit(D.skip(ys,j)),Y.ignore(ys,j)) :
    {S.choose(_,O.no(xs,ys),X.turn(k,O.reply(O.call(k,xs,ys,j,f)),xs,j,+us => X.go(m,k,xs,j,f,us))) == out : S.Value}
  %Equal.sym(Bool,D.skip(ys,j),False{},go) :
    {S.choose(S.bit(_),O.no(xs,ys),X.turn(k,O.reply(O.call(k,xs,ys,j,f)),xs,j,+us => X.go(m,k,xs,j,f,us))) == out : S.Value}
  %Equal.sym(S.Value,O.call(k,xs,ys,j,f),S.Good{D.keep(xs,zs,b)},call) :
    {X.turn(k,O.reply(_),xs,j,+us => X.go(m,k,xs,j,f,us)) == out : S.Value}
  {==}

def passing(+m: Nat,+k: O.Rule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,
            skip: {D.skip(ys,j) == True{} : Bool}) -> {X.look(1n+m,k,xs,ys,j,f) == O.no(xs,ys) : S.Value}:
  %Equal.sym(S.Value,T.ignore(ys,j),S.bit(D.skip(ys,j)),Y.ignore(ys,j)) :
    {S.choose(_,O.no(xs,ys),X.turn(k,O.reply(O.call(k,xs,ys,j,f)),xs,j,+us => X.go(m,k,xs,j,f,us))) == O.no(xs,ys) : S.Value}
  %Equal.sym(Bool,D.skip(ys,j),True{},skip) :
    {S.choose(S.bit(_),O.no(xs,ys),X.turn(k,O.reply(O.call(k,xs,ys,j,f)),xs,j,+us => X.go(m,k,xs,j,f,us))) == O.no(xs,ys) : S.Value}
  {==}

def Goal(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool) -> Type:
  +n = n
  Fine(xs,S.rows(ys),X.look(n,plain(),xs,ys,j,f),X.look(n,O.Checked{},xs,ys,j,f))

def joined(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,+w: S.Value,+x: S.Value,+y: S.Value,
           a: {v == x : S.Value},b: {w == y : S.Value},ok: Fine(xs,n,x,y)) -> Fine(xs,n,v,w):
  %Equal.sym(S.Value,v,x,a) : Fine(xs,n,_,w)
  %Equal.sym(S.Value,w,y,b) : Fine(xs,n,x,_)
  ok

def resized(+xs: List<&2,List<&2,Nat>>,+a: Nat,+b: Nat,+v: S.Value,+w: S.Value,same: {a == b : Nat},ok: Fine(xs,a,v,w)) -> Fine(xs,b,v,w):
  %same : Fine(xs,_,v,w)
  ok

def allowed(+e: Bool,+b: Bool,ok: {b == True{} : Bool}) -> {Bool.or(e,b) == True{} : Bool}:
  match e:
    case True{}: {==}
    case False{}: ok

def first(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def second(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: F.impossible({b == True{} : Bool},ok)

def decide(-P: Type,+skip: Bool,+e: Bool,+neg: Bool,+at: Bool,+rest: Bool,
           ok: {Bool.or(skip,Bool.and(e,Bool.or(neg,Bool.and(at,rest)))) == True{} : Bool},
           off: {skip == True{} : Bool} -> P,
           leaf: {skip == False{} : Bool} -> {e == True{} : Bool} -> {neg == True{} : Bool} -> P,
           more: {skip == False{} : Bool} -> {e == True{} : Bool} -> {neg == False{} : Bool} -> {at == True{} : Bool} ->
             {rest == True{} : Bool} -> P) -> P:
  match skip e neg at:
    case True{} _ _ _: off({==})
    case False{} False{} _ _: F.impossible(P,ok)
    case False{} True{} True{} _: leaf({==},{==},{==})
    case False{} True{} False{} True{}: more({==},{==},{==},{==},ok)
    case False{} True{} False{} False{}: F.impossible(P,ok)

# One permitted level, for the table that the call returned.
def level(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+b: Bool,+w: Bool,+v: Nat,
          +out: {D.result(xs,ys,j,f) == S.Good{D.keep(xs,F.kept(ys,j,w,v),b)} : S.Value},
          +go: {D.skip(ys,j) == False{} : Bool},+ok: {Y.allowed(xs,ys,j) == S.bit(True{}) : S.Value},
          next: Fine(xs,S.rows(ys),X.turn(plain(),H.Flagged{b,F.kept(ys,j,w,v)},xs,j,+us => X.go(m,plain(),xs,j,f,us)),
            X.turn(O.Checked{},H.Flagged{b,F.kept(ys,j,w,v)},xs,j,+us => X.go(m,O.Checked{},xs,j,f,us)))) -> Goal(1n+m,xs,ys,j,f):
  +zs = F.kept(ys,j,w,v)
  +p = plain()
  +q : O.Rule = O.Checked{}
  +good : S.Value = S.Good{D.keep(xs,zs,b)}
  joined(xs,S.rows(ys),X.look(1n+m,p,xs,ys,j,f),X.look(1n+m,q,xs,ys,j,f),
    X.turn(p,H.Flagged{b,zs},xs,j,+us => X.go(m,p,xs,j,f,us)),X.turn(q,H.Flagged{b,zs},xs,j,+us => X.go(m,q,xs,j,f,us)),
    taken(m,p,xs,ys,j,f,b,zs,go,Equal.trans(S.Value,O.call(p,xs,ys,j,f),D.result(xs,ys,j,f),good,F.plain(xs,ys,j,f,ok),out)),
    taken(m,q,xs,ys,j,f,b,zs,go,Equal.trans(S.Value,O.call(q,xs,ys,j,f),D.result(xs,ys,j,f),good,F.checked(xs,ys,j,f,ok),out)),next)

def placed(+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat,here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool}) ->
  {Nat.is_lt(j,S.rows(F.kept(ys,j,w,v))) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(F.kept(ys,j,w,v)),S.rows(ys),F.rows(ys,j,w,v)) : {Nat.is_lt(j,_) == True{} : Bool}
  here

def signed(+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat,+b: Bool,neg: {Cmp.is_lt(Z.compare(O.tail(ys,j),0n)) == b : Bool}) ->
  {Cmp.is_lt(Z.compare(O.tail(F.kept(ys,j,w,v),j),0n)) == b : Bool}:
  %Equal.sym(Nat,O.tail(F.kept(ys,j,w,v),j),O.tail(ys,j),F.tails(ys,j,w,v)) : {Cmp.is_lt(Z.compare(_,0n)) == b : Bool}
  neg

def linked(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+w: Bool,+v: Nat,
           at: {Nat.is_lt(O.tail(ys,j),S.rows(xs)) == True{} : Bool}) ->
  {Nat.is_lt(O.tail(F.kept(ys,j,w,v),j),S.rows(xs)) == True{} : Bool}:
  %Equal.sym(Nat,O.tail(F.kept(ys,j,w,v),j),O.tail(ys,j),F.tails(ys,j,w,v)) : {Nat.is_lt(_,S.rows(xs)) == True{} : Bool}
  at

def stopped(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+go: {D.skip(ys,j) == False{} : Bool},
            +here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},+ok: {Y.allowed(xs,ys,j) == S.bit(True{}) : S.Value},
            +neg: {Cmp.is_lt(Z.compare(O.tail(ys,j),0n)) == True{} : Bool},proof: F.Answer(xs,ys,j,D.result(xs,ys,j,f))) ->
  Goal(1n+m,xs,ys,j,f):
  (b,w,v,out) = proof
  +b = b
  +w = w
  +v = v
  +zs = F.kept(ys,j,w,v)
  level(m,xs,ys,j,f,b,w,v,out,go,ok,leaf(xs,zs,S.rows(ys),j,b,X.go(m,plain(),xs,j,f,zs),X.go(m,O.Checked{},xs,j,f,zs),
    F.rows(ys,j,w,v),placed(ys,j,w,v,here),signed(ys,j,w,v,True{},neg)))

def continued(+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,+go: {D.skip(ys,j) == False{} : Bool},
              +here: {Nat.is_lt(j,S.rows(ys)) == True{} : Bool},+safe: {S.safe(S.Plus{},63n,j,1n) == True{} : Bool},
              +ok: {Y.allowed(xs,ys,j) == S.bit(True{}) : S.Value},
              +neg: {Cmp.is_lt(Z.compare(O.tail(ys,j),0n)) == False{} : Bool},
              +at: {Nat.is_lt(O.tail(ys,j),S.rows(xs)) == True{} : Bool},
              more: {ready(m,xs,ys,O.after(xs,ys,j)) == True{} : Bool},
              deep: @+zs:List<&2,List<&2,Nat>> -> @+i:Nat -> {ready(m,xs,zs,i) == True{} : Bool} -> Goal(m,xs,zs,i,f),
              proof: F.Answer(xs,ys,j,D.result(xs,ys,j,f))) -> Goal(1n+m,xs,ys,j,f):
  (b,w,v,out) = proof
  +b = b
  +w = w
  +v = v
  +zs = F.kept(ys,j,w,v)
  +n = S.rows(ys)
  +i = O.after(xs,zs,j)
  +fits : {S.rows(zs) == n : Nat} = F.rows(ys,j,w,v)
  +x = X.look(m,plain(),xs,zs,i,f)
  +y = X.look(m,O.Checked{},xs,zs,i,f)
  level(m,xs,ys,j,f,b,w,v,out,go,ok,branch(xs,zs,n,j,b,X.go(m,plain(),xs,j,f,zs),X.go(m,O.Checked{},xs,j,f,zs),
    fits,placed(ys,j,w,v,here),safe,signed(ys,j,w,v,False{},neg),linked(xs,ys,j,w,v,at),
    rest(xs,zs,n,j,f,i,x,y,fits,here,safe,resized(xs,S.rows(zs),n,x,y,fits,deep(zs,i,onward(m,xs,ys,j,w,v,more))))))

def walk(n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+f: Bool,ok: {ready(n,xs,ys,j) == True{} : Bool}) ->
  Goal(n,xs,ys,j,f):
  match n:
    case 0n: F.impossible(Goal(0n,xs,ys,j,f),ok)
    case 1n+ +m:
      +t = O.tail(ys,j)
      +size = S.rows(ys)
      +d = D.cell(ys,j,3n)
      +h = D.cell(ys,j,4n)
      +here = Nat.is_lt(j,size)
      +safe = S.safe(S.Plus{},63n,j,1n)
      +path = Bool.and(Y.decl(d,S.rows(xs)),Y.path(xs,h))
      +e = Bool.and(here,Bool.and(safe,path))
      decide(Goal(1n+m,xs,ys,j,f),D.skip(ys,j),e,Cmp.is_lt(Z.compare(t,0n)),Nat.is_lt(t,S.rows(xs)),ready(m,xs,ys,O.after(xs,ys,j)),ok,
        +skip => joined(xs,size,X.look(1n+m,plain(),xs,ys,j,f),X.look(1n+m,O.Checked{},xs,ys,j,f),O.no(xs,ys),O.no(xs,ys),
          passing(m,plain(),xs,ys,j,f,skip),passing(m,O.Checked{},xs,ys,j,f,skip),settled(xs,ys,size,False{},{==})),
        +go => +a => +neg =>
          +fine : {Y.allowed(xs,ys,j) == S.bit(True{}) : S.Value} = F.permit(xs,ys,j,allowed(D.early(j),e,a))
          stopped(m,xs,ys,j,f,go,first(here,Bool.and(safe,path),a),fine,neg,F.result(xs,ys,j,f,fine)),
        +go => +a => +neg => +at => more =>
          +fine : {Y.allowed(xs,ys,j) == S.bit(True{}) : S.Value} = F.permit(xs,ys,j,allowed(D.early(j),e,a))
          continued(m,xs,ys,j,f,go,first(here,Bool.and(safe,path),a),first(safe,path,second(here,Bool.and(safe,path),a)),fine,neg,at,more,
            +zs => +i => go => walk(m,xs,zs,i,f,go),F.result(xs,ys,j,f,fine)))

def total(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,+w: S.Value,ok: Fine(xs,n,v,w)) -> Q.Defined(v):
  (b,ys,a,c,fits) = ok
  %Equal.sym(S.Value,v,S.Good{D.keep(xs,ys,b)},a) : Q.Defined(_)
  Unit{}

def agreed(+xs: List<&2,List<&2,Nat>>,+n: Nat,+v: S.Value,+w: S.Value,ok: Fine(xs,n,v,w)) -> {w == v : S.Value}:
  (b,ys,a,c,fits) = ok
  +good : S.Value = S.Good{D.keep(xs,ys,b)}
  Equal.trans(S.Value,w,good,v,c,Equal.sym(S.Value,v,good,a))
