import Base
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./MemoFlag.bend as N
import ./PrefixCode.bend as C
import ./PrefixFlow.bend as V
import ./PrefixLeft.bend as L
import ./PrefixRight.bend as H
import ./PrefixRoute.bend as Q
import ./PrefixStep.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeLive.bend as K
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# Each entry supplies two potential Boolean replies. Only reached calls
# must have proofs. The length is the field-visit budget, even when
# negative termination or a successful branch skips the remaining visits.
type Trace is Data:
  PrefixEmpty{}
  PrefixVisit{image: X.Reply,child: X.Reply,tail: Trace}

def budget(t: Trace) -> Nat:
  match t:
    case PrefixEmpty{}: 0n
    case PrefixVisit{_,_,tail}: 1n+budget(tail)

type Action is Data:
  PrefixTrap{}
  PrefixStop{}
  PrefixFound{ys: List<&2,List<&2,Nat>>}
  PrefixNext{ys: List<&2,List<&2,Nat>>}

def choose(sign: Cmp,order: Cmp,skip: Bool,ys: List<&2,List<&2,Nat>>,v: X.Reply) -> Action:
  match sign:
    case LT{}: PrefixStop{}
    case _:
      match order:
        case LT{}:
          match skip:
            case True{}: PrefixNext{ys}
            case False{}:
              match v:
                case X.Failed{}: PrefixTrap{}
                case X.Flagged{True{},zs}: PrefixFound{zs}
                case X.Flagged{False{},zs}: PrefixNext{zs}
        case _: PrefixTrap{}

def act(d: Nat,n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,m: Nat,h: X.Reply,u: X.Reply) -> Action:
  v = H.either(L.first(P.result(d,n,xs,ys,j,m),h),u)
  choose(Z.compare32(j,0n),Nat.cmp(S.link(True{},j),S.rows(xs)),Q.skip(xs,j),ys,v)

def flow(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,j: Nat,ls: W.Locals,base: W.Locals,v: Action) -> W.Flow:
  match v:
    case PrefixTrap{}: W.Trap{}
    case PrefixStop{}: W.Jump{1n,ls,R.state(ys)}
    case PrefixFound{zs}: V.success(base,zs)
    case PrefixNext{zs}: V.advance(xs,j,base,zs)

def branch(+sign: Cmp,+order: Cmp,+skip: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +j: Nat,+ls: W.Locals,+base: W.Locals,+v: X.Reply) ->
  {Q.outcome(sign,order,skip,W.Jump{1n,ls,R.state(ys)},V.advance(xs,j,base,ys),H.exit(xs,j,base,v)) ==
    flow(xs,ys,j,ls,base,choose(sign,order,skip,ys,v)) : W.Flow}:
  match sign order skip v:
    case LT{} _ _ _: {==}
    case EQ{} LT{} True{} _: {==}
    case GT{} LT{} True{} _: {==}
    case EQ{} LT{} False{} X.Failed{}: {==}
    case GT{} LT{} False{} X.Failed{}: {==}
    case EQ{} LT{} False{} X.Flagged{True{},zs}: {==}
    case GT{} LT{} False{} X.Flagged{True{},zs}: {==}
    case EQ{} LT{} False{} X.Flagged{False{},zs}: {==}
    case GT{} LT{} False{} X.Flagged{False{},zs}: {==}
    case EQ{} EQ{} _ _: {==}
    case EQ{} GT{} _ _: {==}
    case GT{} EQ{} _ _: {==}
    case GT{} GT{} _ _: {==}

def next(xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  S.cell(S.row_at(xs,S.link(True{},j)),6n)

def advance(base: W.Locals,j: Nat) -> W.Locals:
  W.SetAt{5n,W.Full32{j},base}

def end(ys: List<&2,List<&2,Nat>>,v: Action,rest: @+zs: List<&2,List<&2,Nat>> -> X.Reply) -> X.Reply:
  match v:
    case PrefixTrap{}: X.Failed{}
    case PrefixStop{}: X.Flagged{False{},ys}
    case PrefixFound{zs}: X.Flagged{True{},zs}
    case PrefixNext{zs}: rest(zs)

def scan(t: Trace,+d: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) -> X.Reply:
  match t:
    case PrefixEmpty{}: X.Failed{}
    case PrefixVisit{h,u,tail}:
      end(ys,act(d,n,xs,ys,j,m,h,u),+zs => scan(tail,d,n,xs,zs,next(xs,j),m))

# The next size-class replay needs the original ABI length. In each
# continuing case the next table was either skipped or returned by the
# recursive child. No child is assumed to leave its input unchanged.
def more(+a: R.ABI,v: Action,rest: @+zs: List<&2,List<&2,Nat>> -> Type) -> Type:
  match v:
    case PrefixNext{+zs}: {S.rows(zs) == S.rows(R.initial(a)) : Nat} & rest(zs)
    case _: Unit

def Checks(t: Trace,+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat) -> Type:
  match t:
    case PrefixEmpty{}: Unit
    case PrefixVisit{+h,+u,tail}:
      +k = next(xs,j)
      +frame = advance(V.ready(R.owner(a,xs),j,ls),k)
      Q.Checks(a,xs,j,ls,C.image(d,n),C.child(d,n,depth,visits),m,P.result(d,n,xs,ys,j,m),h,u) &
      more(a,act(d,n,xs,ys,j,m,h,u),+zs => Checks(tail,d,n,depth,visits,a,xs,zs,k,frame,m))

def view(f: W.Flow) -> K.View:
  K.look(W.leave(W.leave(F.path(f))))

def failure(+c: W.Code,+m: Nat) ->
  {view(W.exec(c,W.Trap{},m)) == K.SizeStop{} : K.View}:
  %J.stop(c,m) : {view(_) == K.SizeStop{} : K.View}
  {==}

def hit(+c: W.Code,+m: Nat,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+p: W.Slot,+i: Nat,+b: Bool,
        rec: {W.get(ls,0n) == p : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
        bit: {W.get(ls,3n) == W.Flag{b} : W.Slot}) ->
  {view(W.exec(c,W.Jump{1n,ls,R.state(ys)},m)) == N.goal(p,i,X.Flagged{b,ys}) : K.View}:
  +out : K.View = K.LiveSize{p,W.Long{i},W.Flag{b},R.state(ys)}
  %J.jump(c,m,1n,ls,R.state(ys)) : {view(_) == out : K.View}
  %rec : {K.live(ls,R.state(ys)) == K.LiveSize{_,W.Long{i},W.Flag{b},R.state(ys)} : K.View}
  %key : {K.live(ls,R.state(ys)) == K.LiveSize{W.get(ls,0n),_,W.Flag{b},R.state(ys)} : K.View}
  %bit : {K.live(ls,R.state(ys)) == K.LiveSize{W.get(ls,0n),W.get(ls,1n),_,R.state(ys)} : K.View}
  {==}

def code(t: Trace,d: Nat,n: Nat,depth: Nat,visits: Nat) -> W.Code:
  W.unroll(budget(t),C.linked(d,n,depth,visits))

def Rest(+t: Trace,+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+j: Nat -> @+ls: W.Locals ->
  @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  @owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot} ->
  @cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot} ->
  @alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot} ->
  @calls: Checks(t,d,n,depth,visits,a,xs,ys,j,ls,m) ->
  {view(W.exec(code(t,d,n,depth,visits),R.start(ls,ys),m)) ==
    N.goal(R.owner(a,xs),i,scan(t,d,n,xs,ys,j,m)) : K.View}

def resume(+t: Trace,+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,+v: Action,
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
           alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
           checks: more(a,v,+zs => Checks(t,d,n,depth,visits,a,xs,zs,next(xs,j),advance(V.ready(R.owner(a,xs),j,ls),next(xs,j)),m)),
           ih: Rest(t,d,n,depth,visits,a,xs,i,m)) ->
  {view(W.exec(code(t,d,n,depth,visits),flow(xs,ys,j,ls,V.ready(R.owner(a,xs),j,ls),v),m)) ==
    N.goal(R.owner(a,xs),i,end(ys,v,+zs => scan(t,d,n,xs,zs,next(xs,j),m))) : K.View}:
  match v:
    case PrefixTrap{}: failure(code(t,d,n,depth,visits),m)
    case PrefixStop{}: hit(code(t,d,n,depth,visits),m,ls,ys,R.owner(a,xs),i,False{},owner,key,bit)
    case PrefixFound{zs}:
      +p = R.owner(a,xs)
      +base = V.ready(p,j,ls)
      hit(code(t,d,n,depth,visits),m,W.SetAt{3n,W.Flag{True{}},base},zs,p,i,True{},owner,key,{==})
    case PrefixNext{zs}:
      (count,valid) = checks
      +k = next(xs,j)
      +base = V.ready(R.owner(a,xs),j,ls)
      ih(zs,k,advance(base,k),count,owner,key,bit,{==},alias,valid)

def unroll(+t: Trace,+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
           +i: Nat,+m: Nat,+h: X.Reply,+u: X.Reply,ih: Rest(t,d,n,depth,visits,a,xs,i,m),
           +ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           +key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           +bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
           cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot},
           +alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
           calls: Checks(PrefixVisit{h,u,t},d,n,depth,visits,a,xs,ys,j,ls,m)) ->
  {view(W.exec(code(PrefixVisit{h,u,t},d,n,depth,visits),R.start(ls,ys),m)) ==
    N.goal(R.owner(a,xs),i,scan(PrefixVisit{h,u,t},d,n,xs,ys,j,m)) : K.View}:
  (reached,remaining) = calls
  +p = R.owner(a,xs)
  +base = V.ready(p,j,ls)
  +c = code(t,d,n,depth,visits)
  +r = P.result(d,n,xs,ys,j,m)
  +op = act(d,n,xs,ys,j,m,h,u)
  +out = N.goal(p,i,end(ys,op,+zs => scan(t,d,n,xs,zs,next(xs,j),m)))
  +head = W.exec(code(PrefixVisit{h,u,t},d,n,depth,visits),R.start(ls,ys),m)
  +after = Q.expected(a,xs,ys,j,ls,r,h,u)
  %Equal.sym(W.Flow,F.path(head),F.path(W.exec(c,after,m)),
    P.iteration(d,n,depth,visits,c,a,xs,ys,j,ls,m,h,u,count,owner,cursor,alias,reached)) :
    {K.look(W.leave(W.leave(_))) == out : K.View}
  %Equal.sym(W.Flow,after,flow(xs,ys,j,ls,base,op),
    branch(Z.compare32(j,0n),Nat.cmp(S.link(True{},j),S.rows(xs)),Q.skip(xs,j),xs,ys,j,ls,base,H.either(L.first(r,h),u))) :
    {view(W.exec(c,_,m)) == out : K.View}
  resume(t,d,n,depth,visits,a,xs,ys,i,j,ls,m,op,owner,key,bit,alias,remaining,ih)

def induction(+t: Trace,+d: Nat,+n: Nat,+depth: Nat,+visits: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) ->
  Rest(t,d,n,depth,visits,a,xs,i,m):
  match t:
    case PrefixEmpty{}:
      +ys => +j => +ls => count => owner => key => bit => cursor => alias => calls => {==}
    case PrefixVisit{+h,+u,+tail}:
      +ys => +j => +ls => count => +owner => +key => +bit => cursor => +alias => calls =>
        unroll(tail,d,n,depth,visits,a,xs,i,m,h,u,induction(tail,d,n,depth,visits,a,xs,i,m),
          ys,j,ls,count,owner,key,bit,cursor,alias,calls)


def selected(+f: W.Flow) ->
  {K.look(W.leave(W.leave(f))) == view(f) : K.View}:
  match f:
    case W.Fork{True{},x,y}: selected(x)
    case W.Fork{False{},x,y}: selected(y)
    case W.Jump{d,ls,st}: {==}
    case W.Run{ls,s,st}: {==}
    case W.Trap{}: {==}
    case W.Exited{v,st}: {==}

def labels(+f: W.Flow,+m: Nat) ->
  {K.look(W.exec(W.End{},W.leave(W.exec(W.End{},W.leave(f),m)),m)) == view(f) : K.View}:
  +g = W.leave(W.exec(W.End{},W.leave(f),m))
  %Equal.sym(W.Flow,W.exec(W.End{},g,m),g,F.end_in(g,m,W.scratch())) :
    {K.look(_) == view(f) : K.View}
  %Equal.sym(W.Flow,W.exec(W.End{},W.leave(f),m),W.leave(f),F.end_in(W.leave(f),m,W.scratch())) :
    {K.look(W.leave(_)) == view(f) : K.View}
  selected(f)

# Only the loop slice. Child calls are the linked bodies at the same
# fixed visit budget throughout the induction. The two labels around the
# field walk are left before inspecting owner, key, result and state.
def execute(+t: Trace,+d: Nat,+n: Nat,+depth: Nat,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,
            count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
            cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot},
            alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
            calls: Checks(t,d,n,depth,budget(t),a,xs,ys,j,ls,m)) ->
  {K.look(W.exec(C.loop(C.caller(d,n,depth,budget(t))),R.start(ls,ys),m)) ==
    N.goal(R.owner(a,xs),i,scan(t,d,n,xs,ys,j,m)) : K.View}:
  +v = budget(t)
  +f = W.exec(C.fields(C.caller(d,n,depth,v)),R.start(ls,ys),m)
  +out = N.goal(R.owner(a,xs),i,scan(t,d,n,xs,ys,j,m))
  %Equal.sym(K.View,K.look(W.exec(W.End{},W.leave(W.exec(W.End{},W.leave(f),m)),m)),view(f),labels(f,m)) :
    {_ == out : K.View}
  %Equal.sym(W.Code,C.fields(C.caller(d,n,depth,v)),code(t,d,n,depth,v),C.schedule(d,n,depth,v)) :
    {view(W.exec(_,R.start(ls,ys),m)) == N.goal(R.owner(a,xs),i,scan(t,d,n,xs,ys,j,m)) : K.View}
  induction(t,d,n,depth,v,a,xs,i,m)(ys,j,ls,count,owner,key,bit,cursor,alias,calls)
