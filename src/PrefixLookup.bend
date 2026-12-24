import Base
import ./ImageTypeRule.bend as X
import ./PrefixCache.bend as K
import ./PrefixMember.bend as A
import ./PrefixRule.bend as R
import ./RegionCacheSource.bend as Y
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeTotal.bend as U

def late(+a: Bool) -> {True{} == Bool.or(a,True{}) : Bool}:
  match a:
    case True{}: {==}
    case False{}: {==}

def clear(+a: Bool,+b: Bool,out: {Bool.or(a,b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}: U.impossible({b == False{} : Bool},Equal.sym(Bool,True{},False{},out))
    case False{}: out

# The rank certifies bit 31, and the two signed tests bound the rest.
def order(+c: Cmp,out: {Cmp.is_ge(c) == False{} : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: U.impossible({False{} == True{} : Bool},Equal.sym(Bool,True{},False{},out))
    case GT{}: U.impossible({False{} == True{} : Bool},Equal.sym(Bool,True{},False{},out))

def bound(+a: Bool,+b: Bool,+i: Nat,+n: Nat,
          out: {Bool.or(Cmp.is_lt(Z.order(a,False{},i,0n)),Cmp.is_ge(Z.order(a,b,i,n))) == False{} : Bool}) ->
  {Nat.is_lt(i,n) == True{} : Bool}:
  match a b:
    case True{} _: U.impossible({Nat.is_lt(i,n) == True{} : Bool},Equal.sym(Bool,True{},False{},out))
    case False{} True{}: U.impossible({Nat.is_lt(i,n) == True{} : Bool},Equal.sym(Bool,True{},False{},
      Equal.trans(Bool,True{},Bool.or(Cmp.is_lt(Nat.cmp(i,0n)),True{}),False{},late(Cmp.is_lt(Nat.cmp(i,0n))),out)))
    case False{} False{}: order(Nat.cmp(i,n),clear(Cmp.is_lt(Nat.cmp(i,0n)),Cmp.is_ge(Nat.cmp(i,n)),out))

def inside(+i: Nat,+ys: List<&2,List<&2,Nat>>,out: {X.outside(i,ys) == False{} : Bool}) ->
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  bound(Z.high(63n,i),Z.high(63n,S.rows(ys)),i,S.rows(ys),out)

def positive(+a: Bool,+b: Bool,out: {Bool.or(a,b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}: U.impossible({True{} == False{} : Bool},Equal.sym(Bool,True{},False{},out))
    case False{}: {==}

# The work after a cache miss stays open. It receives the cached code,
# because the source keeps it in scope.
def Scope() -> Type:
  @+hit: S.Value -> S.Value

def pick(check: Bool,p: S.Policy,+i: Nat,k: Nat,+r: S.Value,body: Scope(),+hit: S.Value) -> S.Value:
  S.choose(S.binary(S.Ne{},S.Exact{},hit,S.word(0n)),S.apply(~S.pair,A.eq(hit,2n),r),K.commit(check,p,i,k,body(hit)))

def inspect(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
            body: Scope()) -> S.Value:
  +r = Y.input(xs,ys)
  S.choose(Y.guard(i,ys),A.answer(False{},r),S.bind(K.read(check,p,ys,i,k),+hit => pick(check,p,i,k,r,body,hit)))

def either(+a: Bool,+b: Bool) -> {S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(Bool.or(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def within(+check: Bool,+ys: List<&2,List<&2,Nat>>,+i: Nat,inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  K.Inside(check,ys,i):
  match check:
    case False{}: {==}
    case True{}: inside

def found(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          -body: Scope(),+old: Maybe<&2,D.Class>,+r: X.Reply,
          valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},small: K.Small(check,i),
          miss: {body(S.word(0n)) == X.value(xs,r) : S.Value}) ->
  {S.bind(K.encode(old),+hit => pick(check,K.policy(check,p),i,14n,Y.input(xs,ys),body,hit)) ==
   X.value(xs,X.select(ys,old,R.commit(i,r))) : S.Value}:
  match old:
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}
    case None{}:
      %Equal.sym(S.Value,body(S.word(0n)),X.value(xs,r),miss) :
        {K.commit(check,K.policy(check,p),i,14n,_) == X.value(xs,R.commit(i,r)) : S.Value}
      K.written(check,p,xs,i,r,valid,small)

def probed(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           -body: Scope(),+r: X.Reply,+fits: Bool,
           valid: {D.valid_key(K.policy(check,p),i) == fits : Bool},small: K.Small(check,i),
           miss: {body(S.word(0n)) == X.value(xs,r) : S.Value}) ->
  {S.bind(S.within(fits,K.encode(R.lookup(ys,i))),+hit => pick(check,K.policy(check,p),i,14n,Y.input(xs,ys),body,hit)) ==
   X.value(xs,Bool.pick(X.Reply,fits,X.select(ys,R.lookup(ys,i),R.commit(i,r)),X.Failed{})) : S.Value}:
  match fits:
    case False{}: {==}
    case True{}: found(check,p,xs,ys,i,body,R.lookup(ys,i),r,valid,small,miss)

def routed(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           -body: Scope(),+r: X.Reply,+skip: Bool,out: {X.outside(i,ys) == skip : Bool},
           small: @no: {X.outside(i,ys) == False{} : Bool} -> K.Small(check,i),
           miss: @no: {X.outside(i,ys) == False{} : Bool} ->
             {body(S.word(0n)) == X.value(xs,r) : S.Value}) ->
  {S.choose(S.bit(skip),A.answer(False{},Y.input(xs,ys)),
     S.bind(K.read(check,K.policy(check,p),ys,i,14n),+hit => pick(check,K.policy(check,p),i,14n,Y.input(xs,ys),body,hit))) ==
   X.value(xs,Bool.pick(X.Reply,skip,X.Flagged{False{},ys},
     Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check,p),i)),
       X.select(ys,R.lookup(ys,i),R.commit(i,r)),X.Failed{}))) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}:
      +out = out
      +q = K.policy(check,p)
      +fits = D.valid_key(q,i)
      +here = inside(i,ys,out)
      +small = small(out)
      +goal = X.value(xs,Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),fits),X.select(ys,R.lookup(ys,i),R.commit(i,r)),X.Failed{}))
      %Equal.sym(S.Value,K.read(check,q,ys,i,14n),S.within(Bool.and(Nat.is_lt(i,S.rows(ys)),fits),K.encode(R.lookup(ys,i))),
        K.loaded(check,q,ys,i,within(check,ys,i,here),small)) :
        {S.bind(_,+hit => pick(check,q,i,14n,Y.input(xs,ys),body,hit)) == goal : S.Value}
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},here) :
        {S.bind(S.within(Bool.and(_,fits),K.encode(R.lookup(ys,i))),+hit => pick(check,q,i,14n,Y.input(xs,ys),body,hit)) ==
         X.value(xs,Bool.pick(X.Reply,Bool.and(_,fits),X.select(ys,R.lookup(ys,i),R.commit(i,r)),X.Failed{})) : S.Value}
      probed(check,p,xs,ys,i,body,r,fits,{==},small,miss(out))

def looked(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,-body: Scope(),+r: X.Reply,
           small: @no: {X.outside(i,ys) == False{} : Bool} -> K.Small(check,i),
           miss: @no: {X.outside(i,ys) == False{} : Bool} -> {body(S.word(0n)) == X.value(xs,r) : S.Value}) ->
  {inspect(check,K.policy(check,p),xs,ys,i,14n,body) ==
   X.value(xs,Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
     Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check,p),i)),
       X.select(ys,R.lookup(ys,i),R.commit(i,r)),X.Failed{}))) : S.Value}:
  +q = K.policy(check,p)
  %Equal.sym(S.Value,Y.guard(i,ys),S.bit(X.outside(i,ys)),either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
    {S.choose(_,A.answer(False{},Y.input(xs,ys)),S.bind(K.read(check,q,ys,i,14n),+hit => pick(check,q,i,14n,Y.input(xs,ys),body,hit))) ==
     X.value(xs,Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},
       Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(q,i)),
         X.select(ys,R.lookup(ys,i),R.commit(i,r)),X.Failed{}))) : S.Value}
  routed(check,p,xs,ys,i,body,r,X.outside(i,ys),{==},small,miss)
