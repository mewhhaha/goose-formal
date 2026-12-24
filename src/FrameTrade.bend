import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FrameMeets.bend as M
import ./FrameRule.bend as Q
import ./FrameOwn.bend as O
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

# The fields of a record. Each one trades its checked size for its frame.
def seven(zs: U.Rows(),k: Nat) -> Nat:
  S.cell(S.row_at(zs,k),7n)

def traded(+w: Nat,+u: Nat,+z: Nat) -> Nat:
  S.sum(64n,w,S.difference(64n,u,z))

def tested(+b: Bool,+v: Nat,+zs: U.Rows(),+row: List<&2,Nat>,-rest: Q.Rest()) ->
  {RR.onward(Bool.pick(C.Reply,b,C.Width{v,zs},C.Failed{}),row,rest) == Bool.pick(C.Reply,b,rest(zs,D.At{D.wide(row,6n)},v),C.Failed{}) : C.Reply}:
  match b:
    case True{}: {==}
    case False{}: {==}

def turned(+s: Cmp,+b: Bool,+act: Bool,+c: C.Reply,+k: Nat,+w: Nat,+ys: U.Rows(),+row: List<&2,Nat>,+m: Nat,-rest: Q.Rest()) ->
  {Bool.pick(C.Reply,Cmp.is_ge(s),Bool.pick(C.Reply,b,RR.onward(Bool.pick(C.Reply,act,Q.exchange(U.policy(K.mode(m)),k,w,c),C.Width{w,ys}),row,rest),C.Failed{}),C.Width{w,ys}) ==
   Bool.pick(C.Reply,Cmp.is_lt(s),C.Width{w,ys},Bool.pick(C.Reply,b,Bool.pick(C.Reply,act,
     M.bind(c,+u => +zs => Bool.pick(C.Reply,Nat.is_lt(k,S.rows(zs)),rest(zs,D.At{D.wide(row,6n)},traded(w,u,seven(zs,k))),C.Failed{})),
     rest(ys,D.At{D.wide(row,6n)},w)),C.Failed{})) : C.Reply}:
  match s b act c:
    case LT{} _ _ _: {==}
    case EQ{} False{} _ _: {==}
    case GT{} False{} _ _: {==}
    case EQ{} True{} False{} _: {==}
    case GT{} True{} False{} _: {==}
    case EQ{} True{} True{} C.Failed{}: {==}
    case GT{} True{} True{} C.Failed{}: {==}
    case EQ{} True{} True{} C.Width{+u,+zs}: tested(Nat.is_lt(k,S.rows(zs)),traded(w,u,seven(zs,k)),zs,row,rest)
    case GT{} True{} True{} C.Width{+u,+zs}: tested(Nat.is_lt(k,S.rows(zs)),traded(w,u,seven(zs,k)),zs,row,rest)

# A record names each field by its address in local 9.
def ready(+p: W.Slot,+l: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{9n,Y.place(X.Nodes{},p,Y.wide(l)),O.ready(p,l,ls)}

def onward(+o: M.Outer,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
           at: {W.get(ls,9n) == Y.place(X.Nodes{},R.owner(a,xs),j) : W.Slot},
           go: M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,j)},ls},ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.after_traded(X.onward(next)),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  +step = X.set(8n,X.onward(next))
  Y.got(o,9n,X.half(X.Nodes{},32n,step),ls,ys,W.EmptyStack{},Y.place(X.Nodes{},p,j),m,n,p,i,r,at,{==},
    Y.half(o,Y.Next{},step,a,xs,ys,j,ls,Y.Bare{},m,n,i,r,go))

# The exchange of one size after the call.
def three(z: Nat,u: Nat,w: Nat) -> W.Stack:
  W.Push{W.Long{z},T.pair(u,w)}

def exchanged(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+z: Nat,+u: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot}) ->
  {F.path(W.limited(W.Step{W.Sub64{},X.keep()},M.run(ls,zs,three(z,u,w)),m,n)) == M.run(W.SetAt{3n,W.Long{traded(w,u,z)},ls},zs,W.EmptyStack{}) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),own) :
    {F.path(T.last(W.add64(w,S.difference(64n,u,z),_,ls,W.EmptyStack{},R.state(zs)),m,n)) == M.run(W.SetAt{3n,W.Long{traded(w,u,z)},ls},zs,W.EmptyStack{}) : W.Flow}
  {==}

def line() -> W.Immediate:
  W.Groups{68n,2n}

def typed(+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,Y.grid(X.Types{},p),Y.tabled(X.Types{},X.Ten{},p,ls)}

def keyed(+p: W.Slot,+k: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Long{k},typed(p,ls)}

def paid(+p: W.Slot,+k: Nat,+v: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{3n,W.Long{v},keyed(p,k,ls)}

def minus(+o: M.Outer,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+j: Nat,+u: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
          +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},at: {W.get(ls,9n) == Y.place(X.Nodes{},R.owner(a,xs),j) : W.Slot},+length: K.Count(a,zs),
          go: M.Meets(o,t,M.run(paid(R.owner(a,xs),D.wide(S.row_at(xs,j),10n),traded(w,u,seven(zs,D.wide(S.row_at(xs,j),10n))),ls),zs,W.EmptyStack{}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(M.Inside{t,o},X.minus(),M.run(ls,zs,T.pair(u,w)),m,n,R.owner(a,xs),i,
    Bool.pick(C.Reply,Nat.is_lt(D.wide(S.row_at(xs,j),10n),S.rows(zs)),r,C.Failed{})):
  +p = R.owner(a,xs)
  +e : M.Outer = M.Inside{t,o}
  +k = D.wide(S.row_at(xs,j),10n)
  +s = T.pair(u,w)
  -v = Bool.pick(C.Reply,Nat.is_lt(k,S.rows(zs)),r,C.Failed{})
  +rest : W.Code = W.Step{W.Sub64{},X.keep()}
  +load = X.word(X.Types{},56n,rest)
  +test = X.tee(5n,X.index(X.Types{},4n,5n,line(),load))
  +code = X.half(X.Nodes{},48n,X.widen(test))
  +us = typed(p,ls)
  +ws = keyed(p,k,ls)
  Y.table(e,X.Types{},X.Ten{},line(),X.set(4n,X.get(9n,code)),a,xs,zs,ls,Y.Sums{u,w},m,n,i,v,own,
    Y.got(e,9n,code,us,zs,s,Y.place(X.Nodes{},p,j),m,n,p,i,v,at,{==},
      Y.half(e,Y.Typed{},X.widen(test),a,xs,zs,j,us,Y.Sums{u,w},m,n,i,v,
        Y.index(e,X.Types{},4n,5n,line(),load,a,xs,zs,k,ws,Y.Sums{u,w},m,n,i,r,length,{==},{==},
          +ok => Y.word(e,Y.Size{},rest,a,xs,zs,k,ws,Y.Sums{u,w},m,n,i,r,
            M.then(e,J.prefix(rest),W.End{},M.run(ws,zs,three(seven(zs,k),u,w)),M.run(paid(p,k,traded(w,u,seven(zs,k)),ls),zs,W.EmptyStack{}),m,n,p,i,r,
              exchanged(a,xs,zs,seven(zs,k),u,w,ws,m,n,own),
              M.ends(o,t,paid(p,k,traded(w,u,seven(zs,k)),ls),zs,m,n,p,i,r,go)))))))

# The search below runs on the type of the field.
def asked(+o: M.Outer,+t: W.Code,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+w: Nat,+ls: W.Locals,+m: Nat,r: T.Rule(),-k: T.More(),
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),+at: {W.get(ls,9n) == Y.place(X.Nodes{},R.owner(a,xs),j) : W.Slot},
          count: T.Counts(a,r),reply: T.Answers(child,a,xs,m,r),
          next: @+u: Nat -> @+zs: U.Rows() -> @+length: K.Count(a,zs) ->
            M.Meets(o,t,M.run(paid(R.owner(a,xs),D.wide(S.row_at(xs,j),10n),traded(w,u,seven(zs,D.wide(S.row_at(xs,j),10n))),ls),zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,k(u,zs))) ->
  M.Meets(M.Inside{t,o},X.trades(child),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    M.bind(r(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => Bool.pick(C.Reply,Nat.is_lt(D.wide(S.row_at(xs,j),10n),S.rows(zs)),k(u,zs),C.Failed{}))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e : M.Outer = M.Inside{t,o}
  +key = D.wide(S.row_at(xs,j),10n)
  -f : T.More() = +u => +zs => Bool.pick(C.Reply,Nat.is_lt(key,S.rows(zs)),k(u,zs),C.Failed{})
  -v = M.bind(r(ys,key),f)
  +one : W.Stack = W.Push{W.Long{w},W.EmptyStack{}}
  +two : W.Stack = W.Push{p,one}
  +call = X.ask(G.cc_frame_size_index(),child,X.minus())
  +load = X.half(X.Nodes{},48n,X.widen(call))
  +own = T.is_own(a,xs,i,w,3n,ls,kept)
  Y.got(e,3n,X.get(0n,X.get(9n,load)),ls,ys,W.EmptyStack{},W.Long{w},m,n,p,i,v,T.is_acc(a,xs,i,w,3n,ls,kept),{==},
    Y.got(e,0n,X.get(9n,load),ls,ys,one,p,m,n,p,i,v,own,{==},
      Y.got(e,9n,load,ls,ys,two,Y.place(X.Nodes{},p,j),m,n,p,i,v,at,{==},
        Y.half(e,Y.Typed{},X.widen(call),a,xs,ys,j,ls,Y.Pair{w},m,n,i,v,
          M.asked(e,G.cc_frame_size_index(),child,X.minus(),a,xs,ys,key,ls,one,r(ys,key),f,m,n,i,count(ys,key,length),
            reply(ys,key,W.shared(ls),T.alone(ls,T.is_base(a,xs,i,w,3n,ls,kept)),length),
            +u => +zs => +length => minus(o,t,a,xs,zs,i,j,u,w,ls,m,n,k(u,zs),own,at,length,next(u,zs,length)))))))

def flag() -> W.Code:
  X.flagged(W.Step{W.Ne64{},W.Step{W.BrIf{0n},W.End{}}})

def padded(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat) ->
  {F.path(W.limited(flag(),M.run(ls,ys,W.Push{W.Long{Y.value(Y.Flags{},xs,ys,j)},W.EmptyStack{}}),m,n)) ==
   M.leave(Bool.not(D.active(S.row_at(xs,j))),ls,ys) : W.Flow}:
  {==}

def after(+p: W.Slot,+k: Nat,+v: Nat,+l: Nat,ls: W.Locals) -> W.Locals:
  paid(p,k,v,ready(p,l,ls))

# One field, behind its bound test.
def field(+o: M.Outer,+next: W.Code,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,r: T.Rule(),-k: T.More(),-v: C.Reply,
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),
          count: T.Counts(a,r),reply: T.Answers(child,a,xs,m,r),
          more: @+u: Nat -> @+zs: U.Rows() -> @+length: K.Count(a,zs) ->
            M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},after(R.owner(a,xs),O.stored(l,xs),traded(w,u,seven(zs,O.stored(l,xs))),l,ls)},zs,W.EmptyStack{}),
              m,1n+S.rows(xs),R.owner(a,xs),i,k(u,zs)),
          skips: M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,ls)},ys,W.EmptyStack{}),
              m,1n+S.rows(xs),R.owner(a,xs),i,v)) ->
  M.Meets(o,X.record_field(child,X.onward(next)),M.run(ready(R.owner(a,xs),l,ls),ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,D.active(S.row_at(xs,Y.wide(l))),
      M.bind(r(ys,O.stored(l,xs)),+u => +zs => Bool.pick(C.Reply,Nat.is_lt(O.stored(l,xs),S.rows(zs)),k(u,zs),C.Failed{})),v)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +j = Y.wide(l)
  +t = X.after_traded(X.onward(next))
  +e : M.Outer = M.Inside{t,o}
  +act = D.active(S.row_at(xs,j))
  +key = O.stored(l,xs)
  -c = M.bind(r(ys,key),+u => +zs => Bool.pick(C.Reply,Nat.is_lt(key,S.rows(zs)),k(u,zs),C.Failed{}))
  -mid = Bool.pick(C.Reply,act,c,v)
  +tests = X.flagged(W.Step{W.Ne64{},W.Step{W.BrIf{0n},X.trades(child)}})
  +ws = ready(p,l,ls)
  M.enter(o,X.traded(child),t,ws,ys,m,n,p,i,mid,
    Y.got(e,9n,X.word(X.Nodes{},8n,tests),ws,ys,W.EmptyStack{},Y.place(X.Nodes{},p,j),m,n,p,i,mid,{==},{==},
      Y.word(e,Y.Flags{},tests,a,xs,ys,j,ws,Y.Bare{},m,n,i,mid,
        M.then(e,J.prefix(flag()),X.trades(child),M.run(ws,ys,W.Push{W.Long{Y.value(Y.Flags{},xs,ys,j)},W.EmptyStack{}}),M.leave(Bool.not(act),ws,ys),m,n,p,i,mid,
          padded(a,xs,ys,j,ws,m,n),
          T.skip(act,o,t,X.trades(child),ws,ys,m,n,p,i,c,v,
            asked(o,t,child,a,xs,ys,i,j,w,ws,m,r,k,length,kept,{==},count,reply,
              +u => +zs => +length => onward(o,next,a,xs,zs,i,j,after(p,key,traded(w,u,seven(zs,key)),l,ls),m,n,k(u,zs),{==},more(u,zs,length))),
            onward(o,next,a,xs,ys,i,j,ws,m,n,v,{==},skips))))))

def Walk(+s: S.Schedule,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Type:
  @+x: W.Code -> @+d: Nat -> @+l: Nat -> @+w: Nat -> @+ys: U.Rows() -> @+ls: W.Locals -> @+length: K.Count(a,ys) -> @+kept: T.Kept(a,xs,i,w,3n,ls) ->
    @+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot} ->
      M.Meets(T.within(x,d),c,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,Q.run(s,K.mode(m),Q.Record{},xs,ys,D.At{Y.wide(l)},w))

def first() -> W.Immediate:
  W.Groups{67n,2n}

# The rule of one visit, in the order of the compiled tests.
def split(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+w: Nat,+m: Nat) ->
  {Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,D.At{j},w) ==
   Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     Bool.pick(C.Reply,D.active(S.row_at(xs,j)),
       M.bind(T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => Bool.pick(C.Reply,Nat.is_lt(D.wide(S.row_at(xs,j),10n),S.rows(zs)),
         T.later(rest,m,Q.Record{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},traded(w,u,seven(zs,D.wide(S.row_at(xs,j),10n)))),C.Failed{})),
       T.later(rest,m,Q.Record{},xs)(ys,D.At{D.wide(S.row_at(xs,j),6n)},w)),C.Failed{})) : C.Reply}:
  %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,D.At{j},w),T.opened(K.mode(m),Q.Record{},sub,rest,xs,ys,j,w),
      T.opens(K.mode(m),Q.Record{},sub,rest,xs,ys,j,w)) :
    {_ == Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     Bool.pick(C.Reply,D.active(S.row_at(xs,j)),
       M.bind(T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => Bool.pick(C.Reply,Nat.is_lt(D.wide(S.row_at(xs,j),10n),S.rows(zs)),
         T.later(rest,m,Q.Record{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},traded(w,u,seven(zs,D.wide(S.row_at(xs,j),10n)))),C.Failed{})),
       T.later(rest,m,Q.Record{},xs)(ys,D.At{D.wide(S.row_at(xs,j),6n)},w)),C.Failed{})) : C.Reply}
  turned(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),D.active(S.row_at(xs,j)),T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),D.wide(S.row_at(xs,j),10n),w,ys,S.row_at(xs,j),m,T.later(rest,m,Q.Record{},xs))

def visit(+sub: S.Schedule,+rest: S.Schedule,+child: W.Code,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat,
          count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs)),
          go: Walk(rest,next,a,xs,i,m),pass: Walk(rest,next,a,xs,i,m)) -> Walk(S.Visit{sub,rest},X.record_turn(child,X.onward(next)),a,xs,i,m):
  +x => +d => +l => +w => +ys => +ls => +length => +kept => +cur =>
    +p = R.owner(a,xs)
    +n : Nat = 1n+S.rows(xs)
    +e = T.within(x,d)
    +j = Y.wide(l)
    +row = S.row_at(xs,j)
    +sign = Z.compare(j,0n)
    +key = D.wide(row,10n)
    +tail = D.wide(row,6n)
    +c = T.child(sub,m,xs)(ys,key)
    -more : T.More() = +u => +zs => Q.run(rest,K.mode(m),Q.Record{},xs,zs,D.At{tail},traded(w,u,seven(zs,key)))
    +still = Q.run(rest,K.mode(m),Q.Record{},xs,ys,D.At{tail},w)
    -mid = Bool.pick(C.Reply,D.active(row),M.bind(c,+u => +zs => Bool.pick(C.Reply,Nat.is_lt(key,S.rows(zs)),more(u,zs),C.Failed{})),still)
    -late = Bool.pick(C.Reply,O.bound(l,xs),mid,C.Failed{})
    +all = X.set(9n,X.record_field(child,X.onward(next)))
    +code = X.linked(X.Nodes{},4n,5n,8n,first(),all)
    +body = X.table(X.Nodes{},X.Nine{},first(),X.set(4n,code))
    +f = M.run(ls,ys,W.EmptyStack{})
    +link : Nat = Y.link(Y.Next{},xs,j)
    %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,D.At{j},w),Bool.pick(C.Reply,Cmp.is_lt(sign),C.Width{w,ys},late),
      split(sub,rest,xs,ys,j,w,m)) :
      M.Meets(e,X.record_turn(child,X.onward(next)),f,m,n,p,i,_)
    M.then(e,J.prefix(T.head()),body,f,T.quit(Cmp.is_lt(sign),ls,ys),m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(sign),C.Width{w,ys},late),T.ended(l,ys,ls,m,n,cur),
      M.pick(e,body,Cmp.is_lt(sign),W.Jump{1n,ls,R.state(ys)},f,m,n,p,i,C.Width{w,ys},late,
        T.leaves(body,x,d,a,xs,ys,i,w,ls,m,n,kept),
        Y.table(e,X.Nodes{},X.Nine{},first(),X.set(4n,code),a,xs,ys,ls,Y.Bare{},m,n,i,late,T.is_own(a,xs,i,w,3n,ls,kept),
          Y.linked(e,X.Nodes{},4n,5n,8n,first(),all,a,xs,ys,l,O.scanned(p,ls),Y.Bare{},m,n,i,mid,length,cur,{==},{==},
            +ok => field(e,next,child,a,xs,ys,i,l,w,ls,m,T.child(sub,m,xs),more,still,length,kept,count,reply,
              +u => +zs => +length => go(x,d,link,traded(w,u,seven(zs,key)),zs,W.SetAt{8n,W.Full32{link},after(p,key,traded(w,u,seven(zs,key)),l,ls)},length,
                T.three(a,xs,i,w,traded(w,u,seven(zs,key)),ls,kept),{==}),
              pass(x,d,link,w,ys,W.SetAt{8n,W.Full32{link},ready(p,l,ls)},length,kept,{==}))))))

def stop(+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Walk(S.Exhausted{},W.exhausted(),a,xs,i,m):
  +x => +d => +l => +w => +ys => +ls => +length => +kept => +cur => M.stuck(T.within(x,d),ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i)
