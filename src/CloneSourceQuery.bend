import Base
import ./CloneDepth.bend as L
import ./CloneModelBranch.bend as A
import ./CloneRule.bend as R
import ./CloneSourceCache.bend as K
import ./ImageTypeRule.bend as X
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeDecision.bend as J
import ./SizePlan.bend as P
import ./SizeQuery.bend as C

# The branch receives both the saved call pair and its new record.
# Its third argument is the checked index borrowed from that record.
def Branch() -> Type:
  @+pair: S.Value -> @+r: S.Value -> @+at: S.Value -> S.Value

def Good(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,branch: Branch()) -> Type:
  @+zs: List<&2,List<&2,Nat>> ->
  @outside: {X.outside(i,ys) == False{} : Bool} ->
  @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  @reached: {X.run(p,xs,ys,i) == X.Flagged{False{},zs} : X.Reply} ->
  @open: {L.cut(d) == False{} : Bool} ->
    {branch(X.value(xs,X.Flagged{False{},zs}),P.input(xs,zs),S.word(i)) ==
     X.value(xs,A.choose(sub,tail,p,xs,zs,i,d)) : S.Value}

def guard(+i: Nat,ys: List<&2,List<&2,Nat>>) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.bit(Cmp.is_lt(Z.compare(i,0n))),S.bit(Cmp.is_ge(Z.compare(i,S.rows(ys)))))

def borrow(+i: Nat,r: S.Value) -> S.Value:
  S.second(S.apply(~S.pair,S.apply(~S.index,S.member(r,5n),S.word(i)),S.word(i)))

def inspect_at(+check: Bool,+p: S.Policy,+i: Nat,+d: Nat,+k: Nat,+cut: Bool,image: S.Value,branch: Branch()) -> S.Value:
  S.chain(image,+pair => S.bind(S.second(pair),+r => S.choose(S.first(pair),K.early_at(check,p,i,d,k,r),
    S.choose(S.bit(cut),S.apply(~S.pair,S.bit(True{}),r),
      S.bind(borrow(i,r),+at => K.commit_at(check,p,i,d,k,branch(pair,r,at)))))))

def select_at(check: Bool,p: S.Policy,i: Nat,d: Nat,k: Nat,r: S.Value,hit: S.Value,image: S.Value,branch: Branch()) -> S.Value:
  +d = d
  S.bind(hit,+v => S.choose(S.binary(S.Ne{},S.Exact{},v,S.word(0n)),
    S.apply(~S.pair,S.binary(S.Eq{},S.Exact{},v,S.word(2n)),r),inspect_at(check,p,i,d,k,L.cut(d),image,branch)))

def run_at(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
        +d: Nat,+k: Nat,image: S.Value,branch: Branch()) -> S.Value:
  +r = P.input(xs,ys)
  S.choose(guard(i,ys),S.apply(~S.pair,S.bit(False{}),r),
    select_at(check,p,i,d,k,r,K.read_at(check,K.policy(check,p),ys,i,k),image,branch))

def inspect(check: Bool,p: S.Policy,i: Nat,d: Nat,cut: Bool,image: S.Value,branch: Branch()) -> S.Value:
  inspect_at(check,p,i,d,18n,cut,image,branch)

def select(check: Bool,p: S.Policy,i: Nat,d: Nat,r: S.Value,hit: S.Value,image: S.Value,branch: Branch()) -> S.Value:
  select_at(check,p,i,d,18n,r,hit,image,branch)

def run(check: Bool,p: S.Policy,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,
        d: Nat,image: S.Value,branch: Branch()) -> S.Value:
  run_at(check,p,xs,ys,i,d,18n,image,branch)

def after(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,r: X.Reply) -> X.Reply:
  R.after(p,xs,i,d,r,+zs => +k => +n => R.run(sub,p,1n,xs,zs,D.At{k},n),
    +m => +zs => +j => R.run(S.Visit{sub,tail},p,m,xs,zs,j,d))

def checked(+i: Nat,+row: List<&2,Nat>,+live: Bool) ->
  {S.second(S.apply(~S.pair,S.within(live,S.Good{S.Row{row}}),S.word(i))) == S.within(live,S.word(i)) : S.Value}:
  match live:
    case True{}: {==}
    case False{}: {==}

def borrowed(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
             +i: Nat,+d: Nat,+live: Bool,branch: Branch(),+r: X.Reply,
             ok: {branch(X.value(xs,X.Flagged{False{},ys}),P.input(xs,ys),S.word(i)) == X.value(xs,r) : S.Value},
             bad: @b: {live == False{} : Bool} -> {r == X.Failed{} : X.Reply},
             valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},small: K.Small(check,i)) ->
  {S.bind(S.within(live,S.word(i)),+at => K.commit(check,p,i,d,branch(X.value(xs,X.Flagged{False{},ys}),P.input(xs,ys),at))) ==
   X.value(xs,R.commit(i,d,r)) : S.Value}:
  match live:
    case False{}:
      %Equal.sym(X.Reply,r,X.Failed{},bad({==})) : {S.Fault{} == X.value(xs,R.commit(i,d,_)) : S.Value}
      {==}
    case True{}:
      +v = branch(X.value(xs,X.Flagged{False{},ys}),P.input(xs,ys),S.word(i))
      %Equal.sym(S.Value,v,X.value(xs,r),ok) : {K.commit(check,p,i,d,_) == X.value(xs,R.commit(i,d,r)) : S.Value}
      K.written(check,p,xs,i,d,r,valid,small)

def absent(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,bad: {Nat.is_lt(i,S.rows(ys)) == False{} : Bool}) ->
  {A.choose(sub,tail,p,xs,ys,i,d) == X.Failed{} : X.Reply}:
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +a = R.array(p,ys,row,d,+zs => +key => +n => R.run(sub,p,1n,xs,zs,D.At{key},n))
  +b = R.run(S.Visit{sub,tail},p,R.mode(k),xs,ys,R.first(xs,row),d)
  +c = Bool.pick(X.Reply,Nat.is_eq(k,5n),a,Bool.pick(X.Reply,R.container(k,S.cell(row,3n)),b,X.Flagged{False{},ys}))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),False{},bad) : {Bool.pick(X.Reply,_,c,X.Failed{}) == X.Failed{} : X.Reply}
  {==}

def inspect_false(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
                  +ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+cut: Bool,branch: Branch(),
                  out: {X.outside(i,ys) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
                  reached: {X.run(K.policy(check,p),xs,ys,i) == X.Flagged{False{},zs} : X.Reply},
                  open: {L.cut(d) == cut : Bool},valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},
                  small: K.Small(check,i),ok: Good(sub,tail,K.policy(check,p),xs,ys,i,d,branch)) ->
  {inspect(check,p,i,d,cut,X.value(xs,X.Flagged{False{},zs}),branch) ==
   X.value(xs,Bool.pick(X.Reply,cut,X.Flagged{True{},zs},
     R.commit(i,d,A.choose(sub,tail,K.policy(check,p),xs,zs,i,d)))) : S.Value}:
  match cut:
    case True{}: {==}
    case False{}:
      +q = K.policy(check,p)
      +live = Nat.is_lt(i,S.rows(zs))
      +r = A.choose(sub,tail,q,xs,zs,i,d)
      +v = X.value(xs,X.Flagged{False{},zs})
      +o = P.input(xs,zs)
      %Equal.sym(S.Value,borrow(i,o),S.within(live,S.word(i)),checked(i,S.row_at(zs,i),live)) :
        {S.bind(_,+at => K.commit(check,p,i,d,branch(v,o,at))) == X.value(xs,R.commit(i,d,r)) : S.Value}
      borrowed(check,p,xs,zs,i,d,live,branch,r,ok(zs,out,inside,reached,open),
        bad => absent(sub,tail,q,xs,zs,i,d,bad),valid,small)

def miss(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
         +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+r: X.Reply,branch: Branch(),
         out: {X.outside(i,ys) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         reached: {X.run(K.policy(check,p),xs,ys,i) == r : X.Reply},
         valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},small: K.Small(check,i),
         ok: Good(sub,tail,K.policy(check,p),xs,ys,i,d,branch)) ->
  {inspect(check,p,i,d,L.cut(d),X.value(xs,r),branch) == X.value(xs,after(sub,tail,K.policy(check,p),xs,i,d,r)) : S.Value}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: K.positive(check,p,xs,zs,i,d,valid,small)
    case X.Flagged{False{},+zs}:
      inspect_false(check,sub,tail,p,xs,ys,zs,i,d,L.cut(d),branch,out,inside,reached,{==},valid,small,ok)

def hit(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
        +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+h: Maybe<&2,D.Class>,branch: Branch(),
        out: {X.outside(i,ys) == False{} : Bool},inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
        valid: {D.valid_key(K.policy(check,p),i) == True{} : Bool},small: K.Small(check,i),
        ok: Good(sub,tail,K.policy(check,p),xs,ys,i,d,branch)) ->
  {select(check,p,i,d,P.input(xs,ys),C.encode(h),X.result(K.policy(check,p),xs,ys,i),branch) ==
    X.value(xs,X.select(ys,h,after(sub,tail,K.policy(check,p),xs,i,d,X.run(K.policy(check,p),xs,ys,i)))) : S.Value}:
  match h:
    case Some{D.Class0{}}: {==}
    case Some{D.Class1{}}: {==}
    case Some{D.Class2{}}: {==}
    case None{}:
      miss(check,sub,tail,p,xs,ys,i,d,X.run(K.policy(check,p),xs,ys,i),branch,out,inside,{==},valid,small,ok)

def split(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+inside: Bool,+fits: Bool,branch: Branch(),
          out: {X.outside(i,ys) == False{} : Bool},bound: {Nat.is_lt(i,S.rows(ys)) == inside : Bool},
          valid: {D.valid_key(K.policy(check,p),i) == fits : Bool},small: K.Small(check,i),
          ok: Good(sub,tail,K.policy(check,p),xs,ys,i,d,branch)) ->
  {select(check,p,i,d,P.input(xs,ys),S.within(Bool.and(inside,fits),C.encode(R.lookup(ys,i))),
     X.result(K.policy(check,p),xs,ys,i),branch) ==
   X.value(xs,Bool.pick(X.Reply,Bool.and(inside,fits),
     X.select(ys,R.lookup(ys,i),after(sub,tail,K.policy(check,p),xs,i,d,X.run(K.policy(check,p),xs,ys,i))),X.Failed{})) : S.Value}:
  match inside fits:
    case False{} _: {==}
    case True{} False{}: {==}
    case True{} True{}: hit(check,sub,tail,p,xs,ys,i,d,R.lookup(ys,i),branch,out,bound,valid,small,ok)

def Ready(+check: Bool,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+image: S.Value) -> Type:
  @out: {X.outside(i,ys) == False{} : Bool} ->
    K.Inside(check,ys,i) & K.Small(check,i) & {image == X.result(K.policy(check,p),xs,ys,i) : S.Value}

def inside(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+image: S.Value,branch: Branch(),
           out: {X.outside(i,ys) == False{} : Bool},
           ready: K.Inside(check,ys,i) & K.Small(check,i) & {image == X.result(K.policy(check,p),xs,ys,i) : S.Value},
           ok: Good(sub,tail,K.policy(check,p),xs,ys,i,d,branch)) ->
  {select(check,p,i,d,P.input(xs,ys),K.read(check,K.policy(check,p),ys,i),image,branch) ==
   X.value(xs,Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check,p),i)),
      X.select(ys,R.lookup(ys,i),after(sub,tail,K.policy(check,p),xs,i,d,X.run(K.policy(check,p),xs,ys,i))),X.Failed{})) : S.Value}:
  (bound,small,same) = ready
  +small = small
  +q = K.policy(check,p)
  +a = Nat.is_lt(i,S.rows(ys))
  +b = D.valid_key(q,i)
  +r = P.input(xs,ys)
  +t = after(sub,tail,q,xs,i,d,X.run(q,xs,ys,i))
  +target = X.value(xs,Bool.pick(X.Reply,Bool.and(a,b),X.select(ys,R.lookup(ys,i),t),X.Failed{}))
  %Equal.sym(S.Value,image,X.result(q,xs,ys,i),same) :
    {select(check,p,i,d,r,K.read(check,q,ys,i),_,branch) == target : S.Value}
  %Equal.sym(S.Value,K.read(check,q,ys,i),S.within(Bool.and(a,b),C.encode(R.lookup(ys,i))),
    K.unpack(check,q,ys,i,bound,small)) :
    {select(check,p,i,d,r,_,X.result(q,xs,ys,i),branch) == target : S.Value}
  split(check,sub,tail,p,xs,ys,i,d,a,b,branch,out,{==},{==},small,ok)

def route(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
          +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+image: S.Value,branch: Branch(),+skip: Bool,
          out: {X.outside(i,ys) == skip : Bool},ready: Ready(check,p,xs,ys,i,image),
          ok: Good(sub,tail,K.policy(check,p),xs,ys,i,d,branch)) ->
  {S.choose(S.bit(skip),S.apply(~S.pair,S.bit(False{}),P.input(xs,ys)),
      select(check,p,i,d,P.input(xs,ys),K.read(check,K.policy(check,p),ys,i),image,branch)) ==
   X.value(xs,Bool.pick(X.Reply,skip,X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(K.policy(check,p),i)),
      X.select(ys,R.lookup(ys,i),after(sub,tail,K.policy(check,p),xs,i,d,X.run(K.policy(check,p),xs,ys,i))),X.Failed{}))) : S.Value}:
  match skip:
    case True{}: {==}
    case False{}:
      +out = out
      inside(check,sub,tail,p,xs,ys,i,d,image,branch,out,ready(out),ok)

def dispatch(+check: Bool,+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,
             +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+image: S.Value,branch: Branch(),
             ready: Ready(check,p,xs,ys,i,image),ok: Good(sub,tail,K.policy(check,p),xs,ys,i,d,branch)) ->
  {run(check,p,xs,ys,i,d,image,branch) ==
   X.value(xs,R.run(S.Query{S.Visit{sub,tail}},K.policy(check,p),1n,xs,ys,D.At{i},d)) : S.Value}:
  +q = K.policy(check,p)
  +r = P.input(xs,ys)
  +goal = X.value(xs,R.run(S.Query{S.Visit{sub,tail}},q,1n,xs,ys,D.At{i},d))
  %Equal.sym(S.Value,guard(i,ys),S.bit(X.outside(i,ys)),
    J.either(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))))) :
    {S.choose(_,S.apply(~S.pair,S.bit(False{}),r),select(check,p,i,d,r,K.read(check,q,ys,i),image,branch)) == goal : S.Value}
  route(check,sub,tail,p,xs,ys,i,d,image,branch,X.outside(i,ys),{==},ready,ok)

def specialize(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+q: S.Policy,+xs: List<&2,List<&2,Nat>>,
               +ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+image: S.Value,eq: {q == p : S.Policy},
               done: @branch: Branch() -> @same: {image == X.result(q,xs,ys,i) : S.Value} -> @ok: Good(sub,tail,q,xs,ys,i,d,branch) ->
                 {run(False{},p,xs,ys,i,d,image,branch) == X.value(xs,R.run(S.Query{S.Visit{sub,tail}},q,1n,xs,ys,D.At{i},d)) : S.Value}) ->
  @branch: Branch() -> @same: {image == X.result(p,xs,ys,i) : S.Value} -> @ok: Good(sub,tail,p,xs,ys,i,d,branch) ->
    {run(False{},p,xs,ys,i,d,image,branch) == X.value(xs,R.run(S.Query{S.Visit{sub,tail}},p,1n,xs,ys,D.At{i},d)) : S.Value}:
  %eq : @branch: Branch() -> @same: {image == X.result(_,xs,ys,i) : S.Value} -> @ok: Good(sub,tail,_,xs,ys,i,d,branch) ->
    {run(False{},p,xs,ys,i,d,image,branch) == X.value(xs,R.run(S.Query{S.Visit{sub,tail}},_,1n,xs,ys,D.At{i},d)) : S.Value}
  done

def normal(+sub: S.Schedule,+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+d: Nat,+image: S.Value,branch: Branch(),same: {image == X.result(p,xs,ys,i) : S.Value},
           ok: Good(sub,tail,p,xs,ys,i,d,branch)) ->
  {run(False{},p,xs,ys,i,d,image,branch) == X.value(xs,R.run(S.Query{S.Visit{sub,tail}},p,1n,xs,ys,D.At{i},d)) : S.Value}:
  specialize(sub,tail,p,K.policy(False{},p),xs,ys,i,d,image,{==},
    f => v => proof => dispatch(False{},sub,tail,p,xs,ys,i,d,image,f,out => ({==},{==},v),proof),branch,same,ok)
