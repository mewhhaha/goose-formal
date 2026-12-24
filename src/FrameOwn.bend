import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FrameMeets.bend as M
import ./FrameRule.bend as Q
import ./FrameSteps.bend as Y
import ./FrameText.bend as X
import ./FrameTurns.bend as T
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./RegionRule.bend as RR
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Target.bend as G
import ./Wasm.bend as W

# The fields of a root. The helper answers for each field type.
def answer(+sub: S.Schedule,+m: Nat,+xs: U.Rows()) -> T.Rule():
  +zs => +j => Q.component(zs,j,T.child(sub,m,xs)(zs,j))

def turned(+s: Cmp,+b: Bool,+act: Bool,+c: C.Reply,+w: Nat,+ys: U.Rows(),+row: List<&2,Nat>,+m: Nat,-rest: Q.Rest()) ->
  {Bool.pick(C.Reply,Cmp.is_ge(s),Bool.pick(C.Reply,b,RR.onward(Bool.pick(C.Reply,act,Q.add(U.policy(K.mode(m)),w,c),C.Width{w,ys}),row,rest),C.Failed{}),C.Width{w,ys}) ==
   Bool.pick(C.Reply,Cmp.is_lt(s),C.Width{w,ys},Bool.pick(C.Reply,b,Bool.pick(C.Reply,act,
     M.bind(c,+u => +zs => rest(zs,D.At{D.wide(row,6n)},S.sum(64n,w,u))),rest(ys,D.At{D.wide(row,6n)},w)),C.Failed{})) : C.Reply}:
  match s b act c:
    case LT{} _ _ _: {==}
    case EQ{} False{} _ _: {==}
    case GT{} False{} _ _: {==}
    case EQ{} True{} False{} _: {==}
    case GT{} True{} False{} _: {==}
    case EQ{} True{} True{} C.Failed{}: {==}
    case GT{} True{} True{} C.Failed{}: {==}
    case EQ{} True{} True{} C.Width{u,zs}: {==}
    case GT{} True{} True{} C.Width{u,zs}: {==}

def line() -> W.Immediate:
  W.Groups{61n,2n}

def scanned(+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,Y.grid(X.Nodes{},p),Y.tabled(X.Nodes{},X.Nine{},p,ls)}

def ready(+p: W.Slot,+l: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{Y.wide(l)},scanned(p,ls)}

def bound(+l: Nat,xs: U.Rows()) -> Bool:
  Nat.is_lt(Y.wide(l),S.rows(xs))

# The next link replaces local 8.
def onward(+o: M.Outer,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
           +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+length: K.Count(a,ys),+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},+ok: {bound(l,xs) == True{} : Bool},
           go: M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,ls)},ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.after_owned(X.onward(next)),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  +step = X.set(8n,X.onward(next))
  +load = X.half(X.Nodes{},32n,step)
  +code = X.linked(X.Nodes{},4n,5n,8n,line(),load)
  Y.table(o,X.Nodes{},X.Nine{},line(),X.set(4n,code),a,xs,ys,ls,Y.Bare{},m,n,i,r,own,
    Y.passed(o,code,M.run(scanned(p,ls),ys,W.EmptyStack{}),m,n,p,i,r,bound(l,xs),ok,
      Y.linked(o,X.Nodes{},4n,5n,8n,line(),load,a,xs,ys,l,scanned(p,ls),Y.Bare{},m,n,i,r,length,cur,{==},{==},
        +ok => Y.half(o,Y.Next{},step,a,xs,ys,Y.wide(l),ready(p,l,ls),Y.Bare{},m,n,i,r,go))))

def stored(+l: Nat,xs: U.Rows()) -> Nat:
  D.wide(S.row_at(xs,Y.wide(l)),10n)

def outcome(+l: Nat,+w: Nat,+p: W.Slot,+u: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{S.sum(64n,w,u)},ready(p,l,ls)}

# The helper runs on the type of the field, and its answer is added.
def asked(+o: M.Outer,+t: W.Code,+help: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,r: T.Rule(),-k: T.More(),
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},+ok: {bound(l,xs) == True{} : Bool},
          count: T.Counts(a,r),reply: T.Answers(help,a,xs,m,r),
          next: @+u: Nat -> @+zs: U.Rows() -> @+length: K.Count(a,zs) ->
            M.Meets(o,t,M.run(outcome(l,w,R.owner(a,xs),u,ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,k(u,zs))) ->
  M.Meets(M.Inside{t,o},X.asks(help),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,M.bind(r(ys,stored(l,xs)),k)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e : M.Outer = M.Inside{t,o}
  +j = stored(l,xs)
  -c = r(ys,j)
  -v = M.bind(c,k)
  +one : W.Stack = W.Push{W.Long{w},W.EmptyStack{}}
  +two : W.Stack = W.Push{p,one}
  +call = X.ask(G.cc_root_component_size_index(),help,X.keep())
  +load = X.half(X.Nodes{},48n,X.widen(call))
  +code = X.linked(X.Nodes{},4n,5n,8n,line(),load)
  +all = X.table(X.Nodes{},X.Nine{},line(),X.set(4n,code))
  +ws = ready(p,l,ls)
  Y.got(e,3n,X.get(0n,all),ls,ys,W.EmptyStack{},W.Long{w},m,n,p,i,v,T.is_acc(a,xs,i,w,3n,ls,kept),{==},
    Y.got(e,0n,all,ls,ys,one,p,m,n,p,i,v,T.is_own(a,xs,i,w,3n,ls,kept),{==},
      Y.table(e,X.Nodes{},X.Nine{},line(),X.set(4n,code),a,xs,ys,ls,Y.Pair{w},m,n,i,v,T.is_own(a,xs,i,w,3n,ls,kept),
        Y.passed(e,code,M.run(scanned(p,ls),ys,two),m,n,p,i,v,bound(l,xs),ok,
          Y.linked(e,X.Nodes{},4n,5n,8n,line(),load,a,xs,ys,l,scanned(p,ls),Y.Pair{w},m,n,i,v,length,cur,{==},{==},
            +ok => Y.half(e,Y.Typed{},X.widen(call),a,xs,ys,Y.wide(l),ws,Y.Pair{w},m,n,i,v,
              M.asked(e,G.cc_root_component_size_index(),help,X.keep(),a,xs,ys,j,ws,one,r(ys,j),k,m,n,i,count(ys,j,length),
                reply(ys,j,W.shared(ws),T.alone(ws,T.is_base(a,xs,i,w,3n,ls,kept)),length),
                +u => +zs => +length => M.then(e,J.prefix(X.keep()),W.End{},M.run(ws,zs,T.pair(u,w)),M.run(outcome(l,w,p,u,ls),zs,W.EmptyStack{}),m,n,p,i,k(u,zs),
                  T.summed(a,xs,zs,u,w,ws,m,n,T.is_own(a,xs,i,w,3n,ls,kept)),
                  M.ends(o,t,outcome(l,w,p,u,ls),zs,m,n,p,i,k(u,zs),next(u,zs,length))))))))))

# Padding between the fields has no size.
def flag() -> W.Code:
  X.flagged(W.Step{W.Eq64{},X.unless(W.End{})})

def padded(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(flag(),M.run(ls,ys,W.Push{W.Long{Y.value(Y.Flags{},xs,ys,j)},W.EmptyStack{}}),m,n)) ==
   M.leave(Bool.not(D.active(S.row_at(xs,j))),ls,ys) : W.Flow}:
  {==}

# One field, from its bound test to the next link.
def field(+o: M.Outer,+next: W.Code,+help: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,r: T.Rule(),-k: T.More(),-v: C.Reply,
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},
          count: T.Counts(a,r),reply: T.Answers(help,a,xs,m,r),
          more: @+u: Nat -> @+zs: U.Rows() -> @+length: K.Count(a,zs) ->
            M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,outcome(l,w,R.owner(a,xs),u,ready(R.owner(a,xs),l,ls)))},zs,W.EmptyStack{}),
              m,1n+S.rows(xs),R.owner(a,xs),i,k(u,zs)),
          skips: M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,ready(R.owner(a,xs),l,ls))},ys,W.EmptyStack{}),
              m,1n+S.rows(xs),R.owner(a,xs),i,v)) ->
  M.Meets(o,W.Block{X.owned(help),X.after_owned(X.onward(next))},M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,bound(l,xs),Bool.pick(C.Reply,D.active(S.row_at(xs,Y.wide(l))),M.bind(r(ys,stored(l,xs)),k),v),C.Failed{})):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +t = X.after_owned(X.onward(next))
  +e : M.Outer = M.Inside{t,o}
  +act = D.active(S.row_at(xs,Y.wide(l)))
  -mid = Bool.pick(C.Reply,act,M.bind(r(ys,stored(l,xs)),k),v)
  -all = Bool.pick(C.Reply,bound(l,xs),mid,C.Failed{})
  +tests = X.flagged(W.Step{W.Eq64{},X.unless(X.asks(help))})
  +load = X.word(X.Nodes{},8n,tests)
  +ws = ready(p,l,ls)
  +own = T.is_own(a,xs,i,w,3n,ls,kept)
  M.enter(o,X.owned(help),t,ls,ys,m,n,p,i,all,
    Y.table(e,X.Nodes{},X.Nine{},line(),X.set(4n,X.linked(X.Nodes{},4n,5n,8n,line(),load)),a,xs,ys,ls,Y.Bare{},m,n,i,all,own,
      Y.linked(e,X.Nodes{},4n,5n,8n,line(),load,a,xs,ys,l,scanned(p,ls),Y.Bare{},m,n,i,mid,length,cur,{==},{==},
        +ok => Y.word(e,Y.Flags{},tests,a,xs,ys,Y.wide(l),ws,Y.Bare{},m,n,i,mid,
          M.then(e,J.prefix(flag()),X.asks(help),M.run(ws,ys,W.Push{W.Long{Y.value(Y.Flags{},xs,ys,Y.wide(l))},W.EmptyStack{}}),M.leave(Bool.not(act),ws,ys),m,n,p,i,mid,
            padded(a,xs,ys,Y.wide(l),ws,m,n),
            T.skip(act,o,t,X.asks(help),ws,ys,m,n,p,i,M.bind(r(ys,stored(l,xs)),k),v,
              asked(o,t,help,a,xs,ys,i,l,w,ws,m,r,k,length,kept,cur,ok,count,reply,
                +u => +zs => +length => onward(o,next,a,xs,zs,i,l,outcome(l,w,p,u,ws),m,n,k(u,zs),own,length,cur,ok,more(u,zs,length))),
              onward(o,next,a,xs,ys,i,l,ws,m,n,v,own,length,cur,ok,skips)))))))

# A whole visit: a negative link ends the loop, every other one is a field.
def turn(+o: M.Outer,+next: W.Code,+help: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,r: T.Rule(),-k: T.More(),-v: C.Reply,
         +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},
         count: T.Counts(a,r),reply: T.Answers(help,a,xs,m,r),
         quits: M.Meets(o,W.Block{X.owned(help),X.after_owned(X.onward(next))},W.Jump{1n,ls,R.state(ys)},m,1n+S.rows(xs),R.owner(a,xs),i,C.Width{w,ys}),
         more: @+u: Nat -> @+zs: U.Rows() -> @+length: K.Count(a,zs) ->
           M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,outcome(l,w,R.owner(a,xs),u,ready(R.owner(a,xs),l,ls)))},zs,W.EmptyStack{}),
             m,1n+S.rows(xs),R.owner(a,xs),i,k(u,zs)),
         skips: M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,ready(R.owner(a,xs),l,ls))},ys,W.EmptyStack{}),
             m,1n+S.rows(xs),R.owner(a,xs),i,v)) ->
  M.Meets(o,X.owner_turn(help,X.onward(next)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,Cmp.is_lt(Z.compare(Y.wide(l),0n)),C.Width{w,ys},
      Bool.pick(C.Reply,bound(l,xs),Bool.pick(C.Reply,D.active(S.row_at(xs,Y.wide(l))),M.bind(r(ys,stored(l,xs)),k),v),C.Failed{}))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +c = Cmp.is_lt(Z.compare(Y.wide(l),0n))
  -mid = Bool.pick(C.Reply,bound(l,xs),Bool.pick(C.Reply,D.active(S.row_at(xs,Y.wide(l))),M.bind(r(ys,stored(l,xs)),k),v),C.Failed{})
  +body : W.Code = W.Block{X.owned(help),X.after_owned(X.onward(next))}
  +f = M.run(ls,ys,W.EmptyStack{})
  M.then(o,J.prefix(T.head()),body,f,T.quit(c,ls,ys),m,n,p,i,Bool.pick(C.Reply,c,C.Width{w,ys},mid),T.ended(l,ys,ls,m,n,cur),
    M.pick(o,body,c,W.Jump{1n,ls,R.state(ys)},f,m,n,p,i,C.Width{w,ys},mid,quits,
      field(o,next,help,a,xs,ys,i,l,w,ls,m,r,k,v,length,kept,cur,count,reply,more,skips)))

# One visit of the loop, for any code that runs after it.
def Walk(+s: S.Schedule,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Type:
  @+x: W.Code -> @+d: Nat -> @+l: Nat -> @+w: Nat -> @+ys: U.Rows() -> @+ls: W.Locals -> @+length: K.Count(a,ys) -> @+kept: T.Kept(a,xs,i,w,3n,ls) ->
    @+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot} ->
      M.Meets(T.within(x,d),c,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,Q.run(s,K.mode(m),Q.Owner{},xs,ys,D.At{Y.wide(l)},w))

# The rule of one visit, in the order of the compiled tests.
def split(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+w: Nat,+m: Nat) ->
  {Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,D.At{j},w) ==
   Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     Bool.pick(C.Reply,D.active(S.row_at(xs,j)),
       M.bind(answer(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => T.later(rest,m,Q.Owner{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},S.sum(64n,w,u))),
       T.later(rest,m,Q.Owner{},xs)(ys,D.At{D.wide(S.row_at(xs,j),6n)},w)),C.Failed{})) : C.Reply}:
  %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,D.At{j},w),T.opened(K.mode(m),Q.Owner{},sub,rest,xs,ys,j,w),
      T.opens(K.mode(m),Q.Owner{},sub,rest,xs,ys,j,w)) :
    {_ == Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     Bool.pick(C.Reply,D.active(S.row_at(xs,j)),
       M.bind(answer(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => T.later(rest,m,Q.Owner{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},S.sum(64n,w,u))),
       T.later(rest,m,Q.Owner{},xs)(ys,D.At{D.wide(S.row_at(xs,j),6n)},w)),C.Failed{})) : C.Reply}
  turned(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),D.active(S.row_at(xs,j)),answer(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),w,ys,S.row_at(xs,j),m,T.later(rest,m,Q.Owner{},xs))

def round(+sub: S.Schedule,+rest: S.Schedule,+o: M.Outer,+next: W.Code,+help: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},
          count: T.Counts(a,answer(sub,m,xs)),reply: T.Answers(help,a,xs,m,answer(sub,m,xs)),
          quits: M.Meets(o,W.Block{X.owned(help),X.after_owned(X.onward(next))},W.Jump{1n,ls,R.state(ys)},m,1n+S.rows(xs),R.owner(a,xs),i,C.Width{w,ys}),
          more: @+u: Nat -> @+zs: U.Rows() -> @+length: K.Count(a,zs) ->
            M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,outcome(l,w,R.owner(a,xs),u,ready(R.owner(a,xs),l,ls)))},zs,W.EmptyStack{}),
              m,1n+S.rows(xs),R.owner(a,xs),i,T.later(rest,m,Q.Owner{},xs)(zs,D.At{D.wide(S.row_at(xs,Y.wide(l)),6n)},S.sum(64n,w,u))),
          skips: M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,ready(R.owner(a,xs),l,ls))},ys,W.EmptyStack{}),
              m,1n+S.rows(xs),R.owner(a,xs),i,T.later(rest,m,Q.Owner{},xs)(ys,D.At{D.wide(S.row_at(xs,Y.wide(l)),6n)},w))) ->
  M.Meets(o,X.owner_turn(help,X.onward(next)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,D.At{Y.wide(l)},w)):
  +j = Y.wide(l)
  +row = S.row_at(xs,j)
  +sign = Z.compare(j,0n)
  +c = answer(sub,m,xs)(ys,D.wide(row,10n))
  +tail = D.wide(row,6n)
  -more_of : T.More() = +u => +zs => T.later(rest,m,Q.Owner{},xs)(zs,D.At{tail},S.sum(64n,w,u))
  +still = T.later(rest,m,Q.Owner{},xs)(ys,D.At{tail},w)
  %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,D.At{j},w),
     Bool.pick(C.Reply,Cmp.is_lt(sign),C.Width{w,ys},Bool.pick(C.Reply,bound(l,xs),Bool.pick(C.Reply,D.active(row),M.bind(c,more_of),still),C.Failed{})),
     split(sub,rest,xs,ys,j,w,m)) :
    M.Meets(o,X.owner_turn(help,X.onward(next)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,_)
  turn(o,next,help,a,xs,ys,i,l,w,ls,m,answer(sub,m,xs),more_of,still,length,kept,cur,count,reply,quits,more,skips)

def visit(+sub: S.Schedule,+rest: S.Schedule,+help: W.Code,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat,
          count: T.Counts(a,answer(sub,m,xs)),reply: T.Answers(help,a,xs,m,answer(sub,m,xs)),
          go: Walk(rest,next,a,xs,i,m),pass: Walk(rest,next,a,xs,i,m)) -> Walk(S.Visit{sub,rest},X.owner_turn(help,X.onward(next)),a,xs,i,m):
  +x => +d => +l => +w => +ys => +ls => +length => +kept => +cur =>
    +p = R.owner(a,xs)
    +link : Nat = Y.link(Y.Next{},xs,Y.wide(l))
    round(sub,rest,T.within(x,d),next,help,a,xs,ys,i,l,w,ls,m,length,kept,cur,count,reply,
      T.leaves(W.Block{X.owned(help),X.after_owned(X.onward(next))},x,d,a,xs,ys,i,w,ls,m,1n+S.rows(xs),kept),
      +u => +zs => +length => go(x,d,link,S.sum(64n,w,u),zs,W.SetAt{8n,W.Full32{link},ready(p,l,outcome(l,w,p,u,ready(p,l,ls)))},length,
        T.three(a,xs,i,w,S.sum(64n,w,u),ls,kept),{==}),
      pass(x,d,link,w,ys,W.SetAt{8n,W.Full32{link},ready(p,l,ready(p,l,ls))},length,kept,{==}))

def stop(+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Walk(S.Exhausted{},W.exhausted(),a,xs,i,m):
  +x => +d => +l => +w => +ys => +ls => +length => +kept => +cur => M.stuck(T.within(x,d),ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i)
