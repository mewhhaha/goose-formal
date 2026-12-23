import Base
import ./Bits.bend as B
import ./CloneStable.bend as H
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as P
import ./RelativeAdvance.bend as G
import ./RelativeCode.bend as C
import ./RelativeDispatch.bend as V
import ./RelativeEnter.bend as N
import ./RelativeLoop.bend as U
import ./RelativeProbe.bend as K
import ./RelativeRule.bend as Q
import ./RelativeStable.bend as L
import ./RelativeStore.bend as Y
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeFrame.bend as I
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# One query is the memo read, the search of a type row and the write.
def entire(c: W.Code) -> W.Code:
  A.swap(53n,C.main(),c)

def parts(c: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(Y.code(),W.exec(N.source(c),W.exec(K.body(),f,m),m),m)

def join(+c: W.Code,+f: W.Flow,+m: Nat) -> {W.exec(entire(c),f,m) == parts(c,f,m) : W.Flow}:
  +a = K.body()
  +b = N.source(c)
  +d = Y.code()
  +rest = J.emit(J.prefix(b),d)
  +g = W.exec(a,f,m)
  Equal.trans(W.Flow,W.exec(entire(c),f,m),W.exec(rest,g,m),W.exec(d,W.exec(b,g,m),m),
    J.compose(J.prefix(a),rest,f,m),J.compose(J.prefix(b),d,g,m))

# The memo read ends in one of three ways. Only a miss runs the rest.
def follow(c: W.Code,f: W.Flow,+m: Nat) -> W.Flow:
  W.exec(Y.code(),W.exec(N.source(c),f,m),m)

def chosen(+c: W.Code,+f: W.Flow,+g: W.Flow,+m: Nat,ok: {F.path(f) == g : W.Flow}) ->
  {F.path(follow(c,f,m)) == F.path(follow(c,g,m)) : W.Flow}:
  +b = N.source(c)
  +d = Y.code()
  +x = W.exec(b,f,m)
  +y = W.exec(b,g,m)
  Equal.trans(W.Flow,F.path(W.exec(d,x,m)),F.path(W.exec(d,F.path(y),m)),F.path(W.exec(d,y,m)),
    F.exec(d,x,m,F.path(y),F.exec(b,f,m,g,ok)),
    Equal.sym(W.Flow,F.path(W.exec(d,y,m)),F.path(W.exec(d,F.path(y),m)),F.through(d,y,m)))

def trapped(+c: W.Code,+m: Nat) -> {W.Trap{} == follow(c,W.Trap{},m) : W.Flow}:
  %J.stop(N.source(c),m) : {W.Trap{} == W.exec(Y.code(),_,m) : W.Flow}
  J.stop(Y.code(),m)

def jumped(+c: W.Code,+m: Nat,+ls: W.Locals,+st: W.State) -> {W.Jump{0n,ls,st} == follow(c,W.Jump{0n,ls,st},m) : W.Flow}:
  %J.jump(N.source(c),m,0n,ls,st) : {W.Jump{0n,ls,st} == W.exec(Y.code(),_,m) : W.Flow}
  J.jump(Y.code(),m,0n,ls,st)

def abort(+c: W.Code,+f: W.Flow,+m: Nat,ok: {K.read(f) == K.AbortLink{} : K.Read}) ->
  {K.read(follow(c,f,m)) == K.AbortLink{} : K.Read}:
  K.use(follow(c,f,m),follow(c,W.Trap{},m),K.AbortLink{},chosen(c,f,W.Trap{},m,K.evidence(f,K.AbortLink{},ok)),
    (%trapped(c,m) : {K.read(_) == K.AbortLink{} : K.Read} {==}))

def early(+c: W.Code,+f: W.Flow,+m: Nat,+v: W.Slot,+st: W.State,ok: K.Holds(K.FoundLink{v,st},F.path(f))) ->
  {K.read(follow(c,f,m)) == K.FoundLink{v,st} : K.Read}:
  (same,slot) = ok
  +ls = K.frame(F.path(f))
  +g : W.Flow = W.Jump{0n,ls,st}
  K.use(follow(c,f,m),follow(c,g,m),K.FoundLink{v,st},chosen(c,f,g,m,same),
    (%jumped(c,m,ls,st) : {K.read(_) == K.FoundLink{v,st} : K.Read}
      (%slot : {K.FoundLink{W.get(ls,3n),st} == K.FoundLink{_,st} : K.Read} {==})))

# The value that leaves the function, with its locals discarded.
def Done(r: K.Read,out: W.Flow) -> Type:
  match r:
    case K.FoundLink{v,st}: @+b: Bool -> @same: {v == W.Flag{b} : W.Slot} ->
      {out == W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},st} : W.Flow}
    case K.AbortLink{}: {out == W.Trap{} : W.Flow}
    case _: Unit

def last(+v: W.Slot,+ls: W.Locals,+st: W.State,+m: Nat) ->
  Done(K.FoundLink{v,st},R.finish(W.exec(W.End{},W.push(v,ls,W.EmptyStack{},st),m))):
  +b => same =>
    %Equal.sym(W.Slot,v,W.Flag{b},same) : {R.finish(W.exec(W.End{},W.push(_,ls,W.EmptyStack{},st),m)) ==
      W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},st} : W.Flow}
    {==}

def leaves(+f: W.Flow,+m: Nat) -> Done(K.read(f),K.finish(f,m)):
  match f:
    case W.Fork{True{},x,y}: leaves(x,m)
    case W.Fork{False{},x,y}: leaves(y,m)
    case W.Jump{0n,+ls,st}: last(W.get(ls,3n),ls,st,m)
    case W.Trap{}: {==}
    case W.Jump{1n+_,_,_}: Unit{}
    case W.Run{_,W.EmptyStack{},_}: Unit{}
    case W.Run{_,W.Push{_,_},_}: Unit{}
    case W.Exited{_,_}: Unit{}

def finish(+f: W.Flow,+m: Nat,+r: X.Reply,ok: {K.read(f) == Y.goal(r) : K.Read}) -> {K.finish(f,m) == U.end(r) : W.Flow}:
  match r:
    case X.Failed{}:
      %ok : Done(_,K.finish(f,m))
      leaves(f,m)
    case X.Flagged{+b,+ys}:
      +out = K.finish(f,m)
      proof : Done(Y.goal(X.Flagged{b,ys}),out) = (%ok : Done(_,out) leaves(f,m))
      proof(b,{==})

# A search that succeeds is written before its answer is returned.
def write(+f: W.Flow,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+r: X.Reply,
          ok: U.Holds(U.goal(R.owner(a,xs),i,Q.shift(own),r),f),
          count: H.Held(I.Count{},S.rows(R.initial(a)),r)) ->
  {K.read(W.exec(Y.code(),f,m)) == Y.goal(Q.commit(own,i,r)) : K.Read}:
  match r:
    case X.Failed{}:
      %Equal.sym(W.Flow,f,W.Trap{},ok) : {K.read(W.exec(Y.code(),_,m)) == K.AbortLink{} : K.Read}
      %J.stop(Y.code(),m) : {K.read(_) == K.AbortLink{} : K.Read}
      {==}
    case X.Flagged{+b,+ys}:
      (same,rec,key,shift,flag) = ok
      +ls = U.frame(f)
      %Equal.sym(W.Flow,f,R.start(ls,ys),same) : {K.read(W.exec(Y.code(),_,m)) == Y.goal(Q.commit(own,i,X.Flagged{b,ys})) : K.Read}
      Y.commit(own,a,xs,i,ys,b,ls,m,rec,key,shift,flag,count)

def store(+f: W.Flow,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+r: X.Reply,
          ok: {U.look(f) == U.goal(R.owner(a,xs),i,Q.shift(own),r) : U.View},
          count: H.Held(I.Count{},S.rows(R.initial(a)),r)) ->
  {K.read(W.exec(Y.code(),f,m)) == Y.goal(Q.commit(own,i,r)) : K.Read}:
  +d = Y.code()
  K.use(W.exec(d,f,m),W.exec(d,F.path(f),m),Y.goal(Q.commit(own,i,r)),F.through(d,f,m),
    write(F.path(f),a,own,xs,i,m,r,U.evidence(f,U.goal(R.owner(a,xs),i,Q.shift(own),r),ok),count))

def kept(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
         length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  H.Held(I.Count{},S.rows(R.initial(a)),V.result(sub,tail,own,xs,ys,i,m)):
  %length : H.Held(I.Count{},_,V.result(sub,tail,own,xs,ys,i,m))
  L.choose(I.Count{},own,xs,ys,S.row_at(ys,i),sub,tail,S.Modulo{m},
    +zs => +k => L.frame(sub,I.Count{},own,S.Modulo{m},False{},xs,zs,D.At{k},{==}),
    +t => +zs => +j => L.frame(S.Visit{sub,tail},I.Count{},own,S.Modulo{m},t,xs,zs,j,{==}))

def search(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+f: W.Flow,+m: Nat,ih: U.Query(sub,a,own,xs,m),loops: U.Loops(S.Visit{sub,tail},a,own,xs,m),
           ok: K.Holds(K.need(R.owner(a,xs),i,own,R.state(ys)),F.path(f)),
           inside: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(follow(V.cases(sub,tail),f,m)) == Y.goal(Q.commit(own,i,V.result(sub,tail,own,xs,ys,i,m))) : K.Read}:
  (same,rec,key,mode,shift) = ok
  +c = V.cases(sub,tail)
  +ls = K.frame(F.path(f))
  +g = R.start(ls,ys)
  +r = V.result(sub,tail,own,xs,ys,i,m)
  K.use(follow(c,f,m),follow(c,g,m),Y.goal(Q.commit(own,i,r)),chosen(c,f,g,m,same),
    store(W.exec(N.source(c),g,m),a,own,xs,i,m,r,
      V.execute(sub,tail,a,own,xs,ys,i,Q.shift(own),ls,m,ih,loops,rec,key,mode,shift,inside,length),
      kept(sub,tail,a,own,xs,ys,i,m,length)))

# The memo read decides which of the three ways the query ends.
def answer(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           +i: Nat,+f: W.Flow,+m: Nat,+out: Bool,+live: Bool,+hit: Maybe<&2,D.Class>,
           ih: U.Query(sub,a,own,xs,m),loops: U.Loops(S.Visit{sub,tail},a,own,xs,m),
           ok: {K.read(f) == K.answer(R.owner(a,xs),i,own,R.state(ys),out,live,hit) : K.Read},
           inside: {Nat.is_lt(i,S.rows(R.initial(a))) == live : Bool},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {K.read(follow(V.cases(sub,tail),f,m)) ==
    Y.goal(Bool.pick(X.Reply,out,X.Flagged{False{},ys},Bool.pick(X.Reply,live,
      X.select(ys,hit,Q.commit(own,i,V.result(sub,tail,own,xs,ys,i,m))),X.Failed{}))) : K.Read}:
  match out live hit:
    case True{} _ _: early(V.cases(sub,tail),f,m,W.Flag{False{}},R.state(ys),K.evidence(f,K.FoundLink{W.Flag{False{}},R.state(ys)},ok))
    case False{} False{} _: abort(V.cases(sub,tail),f,m,ok)
    case False{} True{} Some{+c}:
      early(V.cases(sub,tail),f,m,W.Flag{Nat.is_eq(D.size(c),1n)},R.state(ys),
        K.evidence(f,K.FoundLink{W.Flag{Nat.is_eq(D.size(c),1n)},R.state(ys)},ok))
    case False{} True{} None{}:
      search(sub,tail,a,own,xs,ys,i,f,m,ih,loops,K.evidence(f,K.need(R.owner(a,xs),i,own,R.state(ys)),ok),inside,length)

def plain(b: Bool) -> {Bool.and(b,True{}) == b : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

# Both argument orders reach the same query.
def Asks(+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+top: Bool -> @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(C.code(s),R.start(K.params(top,R.owner(a,xs),i,own,ls),ys),m)) ==
    U.end(Q.run(s,own,S.Modulo{m},False{},xs,ys,D.At{i})) : W.Flow}

def nested(+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat,ih: Asks(s,a,own,xs,m)) -> U.Query(s,a,own,xs,m):
  +ys => +i => +ls => length => ih(False{},ys,i,ls,length)

def ask(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          ih: Asks(sub,a,own,xs,m),loops: U.Loops(S.Visit{sub,tail},a,own,xs,m)) -> Asks(S.Query{S.Visit{sub,tail}},a,own,xs,m):
  +top => +ys => +i => +ls => +length =>
    +c = V.cases(sub,tail)
    +e = R.start(K.params(top,R.owner(a,xs),i,own,ls),ys)
    +live = Nat.is_lt(i,S.rows(ys))
    +r = Q.run(S.Query{S.Visit{sub,tail}},own,S.Modulo{m},False{},xs,ys,D.At{i})
    finish(W.exec(entire(c),e,m),m,r,
      (%Equal.sym(W.Flow,W.exec(entire(c),e,m),parts(c,e,m),join(c,e,m)) : {K.read(_) == Y.goal(r) : K.Read}
        (%Equal.sym(Bool,Bool.and(live,True{}),live,plain(live)) :
            {K.read(parts(c,e,m)) == Y.goal(Bool.pick(X.Reply,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,_,
              X.select(ys,Q.lookup(own,ys,i),Q.commit(own,i,V.result(sub,tail,own,xs,ys,i,m))),X.Failed{}))) : K.Read}
          answer(sub,tail,a,own,xs,ys,i,W.exec(K.body(),e,m),m,X.outside(i,ys),live,Q.lookup(own,ys,i),
            nested(sub,a,own,xs,m,ih),loops,K.simulate(top,own,a,xs,ys,i,ls,m,length),
            (%length : {Nat.is_lt(i,_) == live : Bool} {==}),length))))

# Every query has a visit. A schedule with an empty one would let the
# compiled memo read answer where the rule runs out of steps.
def valid(s: S.Schedule,query: Bool) -> Bool:
  match s query:
    case S.NoChild{} True{}: True{}
    case S.Exhausted{} False{}: True{}
    case S.Query{S.Visit{sub,tail}} True{}: Bool.and(valid(sub,True{}),valid(tail,False{}))
    case S.Visit{sub,tail} False{}: Bool.and(valid(sub,True{}),valid(tail,False{}))
    case _ _: False{}

def passes(n: Nat,+child: S.Schedule,+ok: {valid(child,True{}) == True{} : Bool}) ->
  {valid(S.passes(n,child),False{}) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n++n:
      %Equal.sym(Bool,valid(child,True{}),True{},ok) :
        {Bool.and(_,valid(S.passes(n,child),False{})) == True{} : Bool}
      passes(n,child,ok)

def scheduled(depth: Nat,+n: Nat) -> {valid(S.schedule(depth,1n+n),True{}) == True{} : Bool}:
  match depth:
    case 0n: {==}
    case 1n++d: passes(1n+n,S.schedule(d,1n+n),scheduled(d,n))

def Goal(query: Bool,+s: S.Schedule,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  match query:
    case True{}: Asks(s,a,own,xs,m)
    case False{}: U.Loops(s,a,own,xs,m)

# A query needs both the first child of its schedule, for the array
# arm, and the whole schedule, for the field scan.
def induction(+s: S.Schedule,+query: Bool,+a: R.ABI,+own: Bool,+xs: List<&2,List<&2,Nat>>,+m: Nat,
              +ok: {valid(s,query) == True{} : Bool}) -> Goal(query,s,a,own,xs,m):
  match s query:
    case S.NoChild{} True{}: +top => +ys => +i => +ls => length => {==}
    case S.Exhausted{} False{}: G.empty(a,own,xs,m)
    case S.Query{S.Visit{+sub,+tail}} True{}:
      +u = valid(sub,True{})
      +v = valid(tail,False{})
      +one = P.head(u,v,P.both(u,v,ok))
      ask(sub,tail,a,own,xs,m,induction(sub,True{},a,own,xs,m,one),
        G.visit(sub,tail,a,own,xs,m,nested(sub,a,own,xs,m,induction(sub,True{},a,own,xs,m,one)),
          induction(tail,False{},a,own,xs,m,P.tail(u,v,P.both(u,v,ok)))))
    case S.Query{S.Exhausted{}} True{}: P.absurd(Goal(True{},S.Query{S.Exhausted{}},a,own,xs,m),P.impossible(ok))
    case S.Visit{+sub,+rest} False{}:
      +u = valid(sub,True{})
      +v = valid(rest,False{})
      G.visit(sub,rest,a,own,xs,m,nested(sub,a,own,xs,m,induction(sub,True{},a,own,xs,m,P.head(u,v,P.both(u,v,ok)))),
        induction(rest,False{},a,own,xs,m,P.tail(u,v,P.both(u,v,ok))))
    case S.Query{S.Query{t}} True{}: P.absurd(Goal(True{},S.Query{S.Query{t}},a,own,xs,m),P.impossible(ok))
    case S.Query{S.NoChild{}} True{}: P.absurd(Goal(True{},S.Query{S.NoChild{}},a,own,xs,m),P.impossible(ok))
    case S.NoChild{} False{}: P.absurd(Goal(False{},S.NoChild{},a,own,xs,m),P.impossible(ok))
    case S.Exhausted{} True{}: P.absurd(Goal(True{},S.Exhausted{},a,own,xs,m),P.impossible(ok))
    case S.Query{t} False{}: P.absurd(Goal(False{},S.Query{t},a,own,xs,m),P.impossible(ok))
    case S.Visit{sub,rest} True{}: P.absurd(Goal(True{},S.Visit{sub,rest},a,own,xs,m),P.impossible(ok))
