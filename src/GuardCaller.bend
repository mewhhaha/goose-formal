import Base
import ./GuardCache.bend as K
import ./GuardRule.bend as R
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeDecision.bend as J
import ./SizePlan.bend as P
import ./SizeQuery.bend as C

def value(answer: Maybe<&2,Bool>) -> S.Value:
  K.value(answer)

def Scan() -> Type:
  @+pair: S.Value -> @+r: S.Value -> S.Value

def Good(+xs: List<&2,List<&2,Nat>>,+i: Nat,scan: Scan()) -> Type:
  @+zs: List<&2,List<&2,Nat>> ->
    {scan(S.Good{S.Pair{S.Bit{True{}},D.record(xs,zs)}},P.input(xs,zs)) == value(R.scan(xs,zs,i)) : S.Value}

def guard(+i: Nat,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(Cmp.is_ge(Z.compare(i,S.rows(ys)))))

def grade(child: S.Value) -> S.Value:
  S.chain(child,+v => S.bind(S.second(v),+r => S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},S.first(v),S.word(1n)),r)))

def apply(check: Bool,p: S.Policy,i: Nat,pair: S.Value,scan: Scan()) -> S.Value:
  S.chain(pair,+v => S.bind(S.second(v),+r => K.save(check,p,i,r,S.choose(S.first(v),scan(v,r),S.bit(False{})))))

def decide(check: Bool,p: S.Policy,i: Nat,r: S.Value,kind: S.Value,child: S.Value,scan: Scan()) -> S.Value:
  apply(check,p,i,S.choose(S.binary(S.Eq{},S.Exact{},kind,S.word(8n)),grade(child),
    S.apply(~S.pair,S.bit(False{}),r)),scan)

def select(check: Bool,p: S.Policy,i: Nat,+r: S.Value,hit: S.Value,kind: S.Value,child: S.Value,scan: Scan()) -> S.Value:
  S.bind(hit,+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},v,S.word(2n)),r),decide(check,p,i,r,kind,child,scan)))

def kind(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> S.Value:
  S.within(Nat.is_lt(i,S.rows(ys)),S.word(S.cell(S.row_at(ys,i),0n)))

def run(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        size: S.Value,scan: Scan()) -> S.Value:
  +r = P.input(xs,ys)
  S.choose(guard(i,ys),S.apply(~S.pair,S.bit(False{}),r),
    select(check,p,i,r,K.read(check,K.policy(check,p),ys,i),kind(ys,i),size,scan))

def after(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,scan: Scan(),
          valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},small: K.Small(check,i),ok: Good(xs,i,scan)) ->
  {apply(check,p,i,grade(D.value(xs,r)),scan) == X.value(xs,R.after(xs,i,r)) : S.Value}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},ys}: K.write(check,p,xs,ys,i,Some{False{}},valid,small)
    case D.Sized{D.Class2{},ys}: K.write(check,p,xs,ys,i,Some{False{}},valid,small)
    case D.Sized{D.Class1{},+ys}:
      +out = R.scan(xs,ys,i)
      +v : S.Value = S.Good{S.Pair{S.Bit{True{}},D.record(xs,ys)}}
      %Equal.sym(S.Value,scan(v,P.input(xs,ys)),value(out),ok(ys)) :
        {K.save(check,p,i,P.input(xs,ys),_) == X.value(xs,R.write(ys,i,out)) : S.Value}
      K.write(check,p,xs,ys,i,out,valid,small)

def miss(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+record: Bool,+r: D.Reply,scan: Scan(),valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},
         small: K.Small(check,i),ok: Good(xs,i,scan)) ->
  {apply(check,p,i,S.choose(S.bit(record),grade(D.value(xs,r)),S.apply(~S.pair,S.bit(False{}),P.input(xs,ys))),scan) ==
   X.value(xs,Bool.pick(X.Reply,record,R.after(xs,i,r),R.write(ys,i,Some{False{}}))) : S.Value}:
  match record:
    case True{}: after(check,p,xs,i,r,scan,valid,small,ok)
    case False{}: K.write(check,p,xs,ys,i,Some{False{}},valid,small)

def hit(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        +h: Maybe<&2,D.Class>,scan: Scan(),valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},
        small: K.Small(check,i),ok: Good(xs,i,scan)) ->
  {select(check,p,i,P.input(xs,ys),C.encode(h),S.word(S.cell(S.row_at(ys,i),0n)),
     D.result(K.policy(check,p),xs,ys,i),scan) ==
    X.value(xs,X.select(ys,h,R.miss(xs,ys,i,K.policy(check,p),S.row_at(ys,i)))) : S.Value}:
  match h:
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}
    case None{}:
      miss(check,p,xs,ys,i,Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n),X.classify(xs,ys,i,K.policy(check,p)),scan,valid,small,ok)

def split(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +inside: Bool,+fits: Bool,scan: Scan(),bound: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},
          valid: {D.valid_key(K.policy(check,p),i) == fits : Bool},small: K.Small(check,i),ok: Good(xs,i,scan)) ->
  {select(check,p,i,P.input(xs,ys),S.within(Bool.and(inside,fits),C.encode(R.lookup(ys,i))),
     kind(ys,i),D.result(K.policy(check,p),xs,ys,i),scan) ==
   X.value(xs,Bool.pick(X.Reply,Bool.and(inside,fits),
     X.select(ys,R.lookup(ys,i),R.miss(xs,ys,i,K.policy(check,p),S.row_at(ys,i))),X.Failed{})) : S.Value}:
  match inside fits:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}:
      +q = K.policy(check,p)
      +h = R.lookup(ys,i)
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},bound) :
        {select(check,p,i,P.input(xs,ys),C.encode(h),S.within(_,S.word(S.cell(S.row_at(ys,i),0n))),
          D.result(q,xs,ys,i),scan) == X.value(xs,X.select(ys,h,R.miss(xs,ys,i,q,S.row_at(ys,i)))) : S.Value}
      hit(check,p,xs,ys,i,h,scan,valid,small,ok)

def Ready(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+size: S.Value) -> Type:
  @out: {X.outside(i,ys) == False{} : Bool} ->
    K.Inside(check,ys,i) & K.Small(check,i) & {size == D.result(K.policy(check,p),xs,ys,i) : S.Value}

def inside(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +size: S.Value,scan: Scan(),
           ready: K.Inside(check,ys,i) & K.Small(check,i) & {size == D.result(K.policy(check,p),xs,ys,i) : S.Value},
           ok: Good(xs,i,scan)) ->
  {select(check,p,i,P.input(xs,ys),K.read(check,K.policy(check,p),ys,i),kind(ys,i),size,scan) ==
   X.value(xs,Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check,p),i)),
     X.select(ys,R.lookup(ys,i),R.miss(xs,ys,i,K.policy(check,p),S.row_at(ys,i))),X.Failed{})) : S.Value}:
  (bound,small,same) = ready
  +small = small
  +q = K.policy(check,p)
  +a = Nat.is_lt(i,S.rows(ys))
  +b = D.valid_key(q,i)
  +r = P.input(xs,ys)
  +target = X.value(xs,Bool.pick(X.Reply,Bool.and(a,b),X.select(ys,R.lookup(ys,i),R.miss(xs,ys,i,q,S.row_at(ys,i))),X.Failed{}))
  %Equal.sym(S.Value,size,D.result(q,xs,ys,i),same) :
    {select(check,p,i,r,K.read(check,q,ys,i),kind(ys,i),_,scan) == target : S.Value}
  %Equal.sym(S.Value,K.read(check,q,ys,i),S.within(Bool.and(a,b),C.encode(R.lookup(ys,i))),
    K.unpack(check,q,ys,i,bound,small)) :
    {select(check,p,i,r,_,kind(ys,i),D.result(q,xs,ys,i),scan) == target : S.Value}
  split(check,p,xs,ys,i,a,b,scan,{==},{==},small,ok)

def route(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +size: S.Value,scan: Scan(),+skip: Bool,out: {X.outside(i,ys) == skip : Bool},
          ready: Ready(check,p,xs,ys,i,size),ok: Good(xs,i,scan)) ->
  {S.choose(S.bit(skip),S.apply(~S.pair,S.bit(False{}),P.input(xs,ys)),
      select(check,p,i,P.input(xs,ys),K.read(check,K.policy(check,p),ys,i),kind(ys,i),size,scan)) ==
   X.value(xs,Bool.pick(X.Reply,skip,X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check,p),i)),
      X.select(ys,R.lookup(ys,i),R.miss(xs,ys,i,K.policy(check,p),S.row_at(ys,i))),X.Failed{}))) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}: inside(check,p,xs,ys,i,size,scan,ready(out),ok)

def dispatch(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +size: S.Value,scan: Scan(),ready: Ready(check,p,xs,ys,i,size),ok: Good(xs,i,scan)) ->
  {run(check,p,xs,ys,i,size,scan) == R.result(K.policy(check,p),xs,ys,i) : S.Value}:
  +q = K.policy(check,p)
  +r = P.input(xs,ys)
  +goal = R.result(q,xs,ys,i)
  %Equal.sym(S.Value,guard(i,ys),S.bit(X.outside(i,ys)),
    J.either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
    {S.choose(_,S.apply(~S.pair,S.bit(False{}),r),select(check,p,i,r,K.read(check,q,ys,i),kind(ys,i),size,scan)) == goal : S.Value}
  route(check,p,xs,ys,i,size,scan,X.outside(i,ys),{==},ready,ok)

def normal(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +size: S.Value,scan: Scan(),same: {size == D.result(p,xs,ys,i) : S.Value},ok: Good(xs,i,scan)) ->
  {run(False{},p,xs,ys,i,size,scan) == R.result(p,xs,ys,i) : S.Value}:
  dispatch(False{},p,xs,ys,i,size,scan,out => ({==},{==},same),ok)
