import Base
import ./CallCode.bend as CC
import ./CallExecution.bend as CE
import ./CodeJoin.bend as J
import ./FrameArms.bend as A
import ./FrameEnum.bend as E
import ./FrameItems.bend as I
import ./FrameLinked.bend as B
import ./FrameMeets.bend as M
import ./FrameOwn.bend as O
import ./FrameRows.bend as FR
import ./FrameRule.bend as Q
import ./FrameSteps.bend as Y
import ./FrameText.bend as X
import ./FrameTrade.bend as V
import ./FrameTurns.bend as T
import ./GuardPublish.bend as Pub
import ./ImageCode.bend as IC
import ./ImageTypeCode.bend as TC
import ./ImageTypeExecution.bend as TE
import ./ImageTypePublish.bend as IP
import ./ImageTypeRule.bend as TR
import ./RegionCache.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeCode.bend as SC
import ./SizePredicate.bend as SP
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailCode.bend as C2
import ./TailCount.bend as TK
import ./TailLink.bend as TL
import ./TailReply.bend as RP
import ./TailRule.bend as U
import ./TailSearch.bend as TS
import ./TailInduction.bend as TW
import ./Target.bend as G
import ./Wasm.bend as W

# The first branches of the search: an image, a run relative to itself, a
# root and a record with a relative tail. Three locals are live before the
# row of the type is known.
type Live is Data:
  Live{own: W.Slot,key: W.Slot,acc: W.Slot,base: W.Locals}

def Begins(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals) -> Data:
  {Live{W.get(ls,0n),W.get(ls,1n),W.get(ls,3n),W.shared(ls)} == Live{R.owner(a,xs),W.Long{i},W.Long{w},W.BaseLocals{}} : Live}

def own(v: Live) -> W.Slot:
  match v:
    case Live{x,_,_,_}: x

def key(v: Live) -> W.Slot:
  match v:
    case Live{_,x,_,_}: x

def acc(v: Live) -> W.Slot:
  match v:
    case Live{_,_,x,_}: x

def base(v: Live) -> W.Locals:
  match v:
    case Live{_,_,_,x}: x

def put(+w: Nat,v: Live) -> Live:
  match v:
    case Live{x,y,_,z}: Live{x,y,W.Long{w},z}

def lay(+r: W.Slot,v: Live) -> T.Regs:
  match v:
    case Live{x,y,z,b}: T.Regs{x,y,z,r,b}

def live(ls: W.Locals) -> Live:
  +ls = ls
  Live{W.get(ls,0n),W.get(ls,1n),W.get(ls,3n),W.shared(ls)}

def is_own(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,ok: Begins(a,xs,i,w,ls)) -> {W.get(ls,0n) == R.owner(a,xs) : W.Slot}:
  %ok : {own(live(ls)) == own(_) : W.Slot}
  {==}

def is_key(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,ok: Begins(a,xs,i,w,ls)) -> {W.get(ls,1n) == W.Long{i} : W.Slot}:
  %ok : {key(live(ls)) == key(_) : W.Slot}
  {==}

def is_acc(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,ok: Begins(a,xs,i,w,ls)) -> {W.get(ls,3n) == W.Long{w} : W.Slot}:
  %ok : {acc(live(ls)) == acc(_) : W.Slot}
  {==}

def is_base(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,ok: Begins(a,xs,i,w,ls)) -> {W.shared(ls) == W.BaseLocals{} : W.Locals}:
  %ok : {base(live(ls)) == base(_) : W.Locals}
  {==}

def three(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+v: Nat,+ls: W.Locals,ok: Begins(a,xs,i,w,ls)) -> Begins(a,xs,i,v,W.SetAt{3n,W.Long{v},ls}):
  %ok : {put(v,live(ls)) == put(v,_) : Live}
  {==}

# The address of the row goes to local 7.
def rowed(+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{4n,Y.grid(X.Types{},p),Y.tabled(X.Types{},X.Seven{},p,ls)}

def settled(+p: W.Slot,+i: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{7n,Y.place(X.Types{},p,i),rowed(p,ls)}

def kept(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,ok: Begins(a,xs,i,w,ls)) -> T.Kept(a,xs,i,w,3n,settled(R.owner(a,xs),i,ls)):
  +r = Y.place(X.Types{},R.owner(a,xs),i)
  %ok : {lay(r,live(ls)) == lay(r,_) : T.Regs}
  {==}

# An early answer leaves the search from any depth.
def rests(+d: Nat,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+ok: Begins(a,xs,i,w,ls)) ->
  M.Meets(T.nest(d),W.End{},M.run(ls,zs,W.EmptyStack{}),m,n,R.owner(a,xs),i,C.Width{w,zs}):
  match d:
    case 0n:
      M.ends(M.Top{},W.End{},ls,zs,m,n,R.owner(a,xs),i,C.Width{w,zs},
        M.shown(ls,R.owner(a,xs),i,zs,w,m,n,is_own(a,xs,i,w,ls,ok),is_key(a,xs,i,w,ls,ok),is_acc(a,xs,i,w,ls,ok)))
    case 1n++d: M.ends(T.nest(d),W.End{},ls,zs,m,n,R.owner(a,xs),i,C.Width{w,zs},rests(d,a,xs,zs,i,w,ls,m,n,ok))

def quits(+d: Nat,+c: W.Code,+x: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+ok: Begins(a,xs,i,w,ls)) ->
  M.Meets(M.Inside{x,T.nest(d)},c,W.Jump{1n,ls,R.state(zs)},m,n,R.owner(a,xs),i,C.Width{w,zs}):
  match d:
    case 0n:
      +p = R.owner(a,xs)
      +r : C.Reply = C.Width{w,zs}
      M.up(T.nest(0n),x,c,0n,ls,zs,m,n,p,i,r,M.out(M.Top{},W.End{},x,ls,zs,m,n,p,i,r,
        M.shown(ls,p,i,zs,w,m,n,is_own(a,xs,i,w,ls,ok),is_key(a,xs,i,w,ls,ok),is_acc(a,xs,i,w,ls,ok))))
    case 1n++d:
      +p = R.owner(a,xs)
      +r : C.Reply = C.Width{w,zs}
      M.up(T.nest(1n+d),x,c,0n,ls,zs,m,n,p,i,r,M.out(T.nest(d),W.End{},x,ls,zs,m,n,p,i,r,rests(d,a,xs,zs,i,w,ls,m,n,ok)))

# A nested question about the type itself. Its yes runs the code behind it
# and its no runs the next branch.
def Then(-o: M.Outer,-t: W.Code,-a: R.ABI,-xs: U.Rows(),-i: Nat,-ls: W.Locals,-m: Nat,-k: @+zs: U.Rows() -> C.Reply) -> Type:
  @+zs: U.Rows() -> @+length: K.Count(a,zs) -> M.Meets(o,t,M.run(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,k(zs))

def held(+n: Nat,+r: TR.Reply,ok: TK.Count(n,r)) -> M.Flagged(n,r):
  match r:
    case TR.Failed{}: Unit{}
    case TR.Flagged{b,zs}: ok

def tested(+o: M.Outer,+x: W.Code,+v: W.Immediate,+b: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+r: TR.Reply,
           -yes: @+zs: U.Rows() -> C.Reply,-no: @+zs: U.Rows() -> C.Reply,
           own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           count: TK.Count(S.rows(R.initial(a)),r),
           ok: {R.finish(W.limited(b,R.start(P.params(False{},R.owner(a,xs),i,W.shared(ls)),ys),m,1n+S.rows(xs))) == Pub.end(r) : W.Flow},
           one: Then(M.Inside{x,o},t,a,xs,i,ls,m,yes),two: Then(o,x,a,xs,i,ls,m,no)) ->
  M.Meets(M.Inside{x,o},X.tested(v,b,t),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,M.choose(r,yes,no)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e : M.Outer = M.Inside{x,o}
  +test = X.unless(W.End{})
  +call = X.ask(v,b,X.unless(t))
  -all = M.choose(r,yes,no)
  Y.got(e,0n,X.get(1n,call),ls,ys,W.EmptyStack{},p,m,n,p,i,all,own,{==},
    Y.got(e,1n,call,ls,ys,W.Push{p,W.EmptyStack{}},W.Long{i},m,n,p,i,all,key,{==},
      M.tested(e,v,b,X.unless(t),a,xs,ys,i,ls,r,yes,no,m,n,i,held(S.rows(R.initial(a)),r,count),ok,
        +zs => +length => M.then(e,J.prefix(test),t,M.run(ls,zs,M.flag(True{},W.EmptyStack{})),M.run(ls,zs,W.EmptyStack{}),m,n,p,i,yes(zs),{==},one(zs,length)),
        +zs => +length => M.then(e,J.prefix(test),t,M.run(ls,zs,M.flag(False{},W.EmptyStack{})),W.Jump{0n,ls,R.state(zs)},m,n,p,i,no(zs),{==},
          M.out(o,x,t,ls,zs,m,n,p,i,no(zs),two(zs,length))))))

# Two spellings of the same answer.
def respelled(+r: TR.Reply,+f: W.Flow,ok: {f == IP.end(r) : W.Flow}) -> {f == Pub.end(r) : W.Flow}:
  match r:
    case TR.Failed{}: ok
    case TR.Flagged{b,ys}: ok

# The replies of the nested questions on the current table.
def linked_image(+k: B.Kit,+d: Nat,+n: Nat,+e: W.Flow,+m: Nat,+out: W.Flow,same: {k == B.kit(d,n) : B.Kit},
                 ok: {R.finish(W.limited(CC.image(d,1n+n),e,m,1n+n)) == out : W.Flow}) -> {R.finish(W.limited(B.image(k),e,m,1n+n)) == out : W.Flow}:
  %Equal.sym(B.Kit,k,B.kit(d,n),same) : {R.finish(W.limited(B.image(_),e,m,1n+n)) == out : W.Flow}
  ok

def carried(+d: Nat,+n: Nat,+e: W.Flow,+m: Nat,+out: W.Flow,ok: {R.finish(W.exec(TC.whole(SC.linked(d,n),IC.linked(d,n)),e,m)) == out : W.Flow}) ->
  {R.finish(W.limited(CC.image(d,n),e,m,n)) == out : W.Flow}:
  CE.carry(CC.image(d,n),TC.whole(SC.linked(d,n),IC.linked(d,n)),e,m,n,out,{==},CC.image_fixed(d,n),ok)

def imaged(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: E.Linked(a,xs,k),+ys: U.Rows(),+i: Nat,+m: Nat,+ls: W.Locals,+length: K.Count(a,ys)) ->
  {R.finish(W.limited(B.image(k),R.start(P.params(False{},R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) == Pub.end(TR.run(S.Modulo{m},xs,ys,i)) : W.Flow}:
  +e = R.start(P.params(False{},R.owner(a,xs),i,ls),ys)
  +r = TR.run(S.Modulo{m},xs,ys,i)
  respelled(r,R.finish(W.limited(B.image(k),e,m,1n+S.rows(xs))),
    linked_image(k,1n+S.rows(R.initial(a)),S.rows(xs),e,m,IP.end(r),same,
      carried(1n+S.rows(R.initial(a)),1n+S.rows(xs),e,m,IP.end(r),TE.revised(a,xs,ys,i,m,False{},ls,length))))

def selfed(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: E.Linked(a,xs,k),+ys: U.Rows(),+i: Nat,+m: Nat,+ls: W.Locals,bare: {ls == W.BaseLocals{} : W.Locals},+length: K.Count(a,ys)) ->
  {R.finish(W.limited(C2.run(B.rest(k)),R.start(P.params(False{},R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) == Pub.end(U.self(K.mode(m),xs,ys,i)) : W.Flow}:
  %Equal.sym(W.Locals,ls,W.BaseLocals{},bare) :
    {R.finish(W.limited(C2.run(B.rest(k)),R.start(P.params(False{},R.owner(a,xs),i,_),ys),m,1n+S.rows(xs))) == Pub.end(U.self(K.mode(m),xs,ys,i)) : W.Flow}
  RP.run(a,xs,B.rest(k),E.is_rest(a,xs,k,same),ys,i,m,length)

def tail_rule(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+m: Nat,length: K.Count(a,ys)) ->
  {Pub.end(U.run(1n+S.rows(R.initial(a)),K.mode(m),xs,ys,i)) == Pub.end(Q.tailed(K.mode(m),xs,ys,i)) : W.Flow}:
  %length : {Pub.end(U.run(1n+_,K.mode(m),xs,ys,i)) == Pub.end(Q.tailed(K.mode(m),xs,ys,i)) : W.Flow}
  {==}

def is_tail(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,ok: E.Linked(a,xs,k)) ->
  {B.tail(k) == C2.linked(1n+S.rows(R.initial(a)),S.rows(xs),TL.kit(1n+S.rows(R.initial(a)),S.rows(xs))) : W.Code}:
  %Equal.sym(B.Kit,k,B.kit(1n+S.rows(R.initial(a)),S.rows(xs)),ok) :
    {B.tail(_) == C2.linked(1n+S.rows(R.initial(a)),S.rows(xs),TL.kit(1n+S.rows(R.initial(a)),S.rows(xs))) : W.Code}
  {==}

def tailed(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: E.Linked(a,xs,k),+ys: U.Rows(),+i: Nat,+m: Nat,+ls: W.Locals,+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},+length: K.Count(a,ys)) ->
  {R.finish(W.limited(B.tail(k),R.start(P.params(False{},R.owner(a,xs),i,ls),ys),m,1n+S.rows(xs))) == Pub.end(Q.tailed(K.mode(m),xs,ys,i)) : W.Flow}:
  +d : Nat = 1n+S.rows(R.initial(a))
  +q = TL.kit(d,S.rows(xs))
  K.kept(B.tail(k),C2.linked(d,S.rows(xs),q),R.start(P.params(False{},R.owner(a,xs),i,ls),ys),xs,m,
    Pub.end(U.run(d,K.mode(m),xs,ys,i)),Pub.end(Q.tailed(K.mode(m),xs,ys,i)),is_tail(a,xs,k,same),tail_rule(a,xs,ys,i,m,length),
    TW.level(d,q,a,xs,m,{==})(ys,i,ls,bare,length))

def counted(+a: R.ABI,+ys: U.Rows(),-r: TR.Reply,length: K.Count(a,ys),ok: TK.Count(S.rows(ys),r)) -> TK.Count(S.rows(R.initial(a)),r):
  %length : TK.Count(_,r)
  ok

# A relative tail counts eight bytes and the frame of its last field.
def added(+r: C.Reply,+m: Nat) -> {M.bind(r,+u => +zs => C.Width{S.sum(64n,8n,u),zs}) == Q.add(S.Modulo{m},8n,r) : C.Reply}:
  match r:
    case C.Failed{}: {==}
    case C.Width{u,zs}: {==}

def known(+x: Bool,+y: Bool,-r: C.Reply,ok: {x == True{} : Bool}) ->
  {Bool.pick(C.Reply,Bool.and(x,y),r,C.Failed{}) == Bool.pick(C.Reply,y,r,C.Failed{}) : C.Reply}:
  %Equal.sym(Bool,x,True{},ok) : {Bool.pick(C.Reply,Bool.and(_,y),r,C.Failed{}) == Bool.pick(C.Reply,y,r,C.Failed{}) : C.Reply}
  {==}

def line() -> W.Immediate:
  W.Groups{63n,2n}

def last_of(+ys: U.Rows(),+i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),16n)

def found(+sub: S.Schedule,+m: Nat,+xs: U.Rows(),+i: Nat) -> @+zs: U.Rows() -> C.Reply:
  +zs => Bool.pick(C.Reply,Bool.and(Nat.is_lt(i,S.rows(zs)),Nat.is_lt(last_of(zs,i),S.rows(xs))),
    Q.add(S.Modulo{m},8n,T.child(sub,m,xs)(zs,D.wide(S.row_at(xs,last_of(zs,i)),10n))),C.Failed{})

def ends_in(child: W.Code) -> W.Code:
  X.number(8n,X.get(0n,X.table(X.Nodes{},X.Eight{},line(),X.set(4n,X.get(7n,X.word(X.Types{},128n,X.tee(5n,X.index(X.Nodes{},4n,5n,line(),
    X.half(X.Nodes{},48n,X.widen(X.ask(G.cc_frame_size_index(),child,X.add(X.set(3n,X.out(1n))))))))))))))

def ending(+sub: S.Schedule,+x: W.Code,+d: Nat,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
           +length: K.Count(a,zs),+kept: T.Kept(a,xs,i,0n,3n,ls),here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs))) ->
  M.Meets(M.Inside{x,T.nest(1n+d)},ends_in(child),M.run(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,found(sub,m,xs,i)(zs)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e : M.Outer = M.Inside{x,T.nest(1n+d)}
  +t = last_of(zs,i)
  +l = Y.link(Y.Typed{},xs,t)
  +j = Y.wide(l)
  +c = T.child(sub,m,xs)(zs,j)
  -k : T.More() = +u => +zs => C.Width{S.sum(64n,8n,u),zs}
  -r = M.bind(c,k)
  -v = Bool.pick(C.Reply,Nat.is_lt(t,S.rows(xs)),r,C.Failed{})
  +one : W.Stack = W.Push{W.Long{8n},W.EmptyStack{}}
  +two : W.Stack = W.Push{p,one}
  +plus = X.add(X.set(3n,X.out(1n)))
  +call = X.widen(X.ask(G.cc_frame_size_index(),child,plus))
  +half = X.half(X.Nodes{},48n,call)
  +code = X.tee(5n,X.index(X.Nodes{},4n,5n,line(),half))
  +load = X.word(X.Types{},128n,code)
  +table = X.table(X.Nodes{},X.Eight{},line(),X.set(4n,X.get(7n,load)))
  +us = A.scanned(4n,p,ls)
  +ws = A.keyed(4n,5n,p,t,ls)
  +own = T.is_own(a,xs,i,0n,3n,ls,kept)
  %Equal.sym(C.Reply,found(sub,m,xs,i)(zs),Bool.pick(C.Reply,Nat.is_lt(t,S.rows(xs)),Q.add(S.Modulo{m},8n,c),C.Failed{}),
    known(Nat.is_lt(i,S.rows(zs)),Nat.is_lt(t,S.rows(xs)),Q.add(S.Modulo{m},8n,c),E.smaller(a,zs,i,length,here))) :
      M.Meets(e,ends_in(child),M.run(ls,zs,W.EmptyStack{}),m,n,p,i,_)
  %added(c,m) : M.Meets(e,ends_in(child),M.run(ls,zs,W.EmptyStack{}),m,n,p,i,Bool.pick(C.Reply,Nat.is_lt(t,S.rows(xs)),_,C.Failed{}))
  Y.got(e,0n,table,ls,zs,one,p,m,n,p,i,v,own,{==},
    Y.table(e,X.Nodes{},X.Eight{},line(),X.set(4n,X.get(7n,load)),a,xs,zs,ls,Y.Pair{8n},m,n,i,v,own,
      Y.got(e,7n,load,us,zs,two,Y.place(X.Types{},p,i),m,n,p,i,v,T.is_row(a,xs,i,0n,3n,ls,kept),{==},
        Y.word(e,Y.Tail{},code,a,xs,zs,i,us,Y.Pair{8n},m,n,i,v,
          Y.index(e,X.Nodes{},4n,5n,line(),half,a,xs,zs,t,ws,Y.Pair{8n},m,n,i,r,length,{==},{==},
            +ok => Y.half(e,Y.Typed{},call,a,xs,zs,t,ws,Y.Pair{8n},m,n,i,r,
              M.asked(e,G.cc_frame_size_index(),child,plus,a,xs,zs,j,ws,one,c,k,m,n,i,count(zs,j,length),
                reply(zs,j,W.shared(ws),T.alone(ws,T.is_base(a,xs,i,0n,3n,ls,kept)),length),
                +u => +zs => +length =>
                  M.then(e,J.prefix(X.keep()),X.out(1n),M.run(ws,zs,T.pair(u,8n)),M.run(W.SetAt{3n,W.Long{S.sum(64n,8n,u)},ws},zs,W.EmptyStack{}),m,n,p,i,C.Width{S.sum(64n,8n,u),zs},
                    T.summed(a,xs,zs,u,8n,ws,m,n,own),
                    T.exits(W.End{},x,d,a,xs,zs,i,S.sum(64n,8n,u),W.SetAt{3n,W.Long{S.sum(64n,8n,u)},ws},m,n,T.three(a,xs,i,0n,S.sum(64n,8n,u),ls,kept))))))))))

def whole_rest(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+i: Nat) -> @+zs: U.Rows() -> C.Reply:
  +zs => Bool.pick(C.Reply,Nat.is_lt(i,S.rows(zs)),Q.aggregate(K.mode(m),xs,zs,i,Q.decide(xs,S.row_at(zs,i)),FR.loops(S.Visit{sub,rest},K.mode(m),xs)),C.Failed{})

def split(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+i: Nat,+r: TR.Reply) ->
  {Q.tail(K.mode(m),xs,i,r,T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs)) == M.choose(r,found(sub,m,xs,i),whole_rest(sub,rest,m,xs,i)) : C.Reply}:
  match r:
    case TR.Failed{}: {==}
    case TR.Flagged{True{},+zs}: {==}
    case TR.Flagged{False{},+zs}: {==}

# The type is no root: ask for a relative tail, then take the last branches.
def relative(+sub: S.Schedule,+rest: S.Schedule,+k: B.Kit,+child: W.Code,+b: W.Code,+c: W.Code,+e: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
             +same: E.Linked(a,xs,k),+length: K.Count(a,ys),+kept: T.Kept(a,xs,i,0n,3n,ls),+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
             count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs)),
             records: V.Walk(S.Visit{sub,rest},b,a,xs,i,m),items: I.Walk(S.Visit{sub,rest},c,a,xs,i,m),variants: E.Walk(S.Visit{sub,rest},e,k,a,xs,i,m)) ->
  M.Meets(T.nest(2n),X.relative(B.tail(k),child,X.unwound(b),X.unwound(c),X.unwound(e),C2.region(B.rest(k))),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.tail(K.mode(m),xs,i,Q.tailed(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +r = Q.tailed(K.mode(m),xs,ys,i)
  +x = X.aggregate(X.unwound(b),X.unwound(c),X.unwound(e),C2.region(B.rest(k)))
  +t = X.ending(B.tail(k),child)
  -v = M.choose(r,found(sub,m,xs,i),whole_rest(sub,rest,m,xs,i))
  %Equal.sym(C.Reply,Q.tail(K.mode(m),xs,i,r,T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs)),v,split(sub,rest,m,xs,i,r)) :
    M.Meets(T.nest(2n),W.Block{W.Block{t,x},W.End{}},M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  M.enter(T.nest(2n),W.Block{t,x},W.End{},ls,ys,m,n,p,i,v,
    M.enter(T.nest(3n),t,x,ls,ys,m,n,p,i,v,
      tested(T.nest(3n),x,G.cc_relative_tail_struct_index(),B.tail(k),ends_in(child),a,xs,ys,i,ls,m,r,found(sub,m,xs,i),whole_rest(sub,rest,m,xs,i),
        T.is_own(a,xs,i,0n,3n,ls,kept),T.is_key(a,xs,i,0n,3n,ls,kept),counted(a,ys,r,length,FR.tailed(K.mode(m),xs,ys,i)),
        tailed(a,xs,k,same,ys,i,m,W.shared(ls),T.alone(ls,T.is_base(a,xs,i,0n,3n,ls,kept)),length),
        +zs => +length => ending(sub,x,2n,child,a,xs,zs,i,ls,m,length,kept,here,count,reply),
        +zs => +length =>
          (%Equal.sym(C.Reply,whole_rest(sub,rest,m,xs,i)(zs),Q.aggregate(K.mode(m),xs,zs,i,Q.decide(xs,S.row_at(zs,i)),FR.loops(S.Visit{sub,rest},K.mode(m),xs)),
              E.present(Nat.is_lt(i,S.rows(zs)),Q.aggregate(K.mode(m),xs,zs,i,Q.decide(xs,S.row_at(zs,i)),FR.loops(S.Visit{sub,rest},K.mode(m),xs)),E.smaller(a,zs,i,length,here))) :
              M.Meets(T.nest(3n),x,M.run(ls,zs,W.EmptyStack{}),m,n,p,i,_)
            A.aggregate(sub,rest,k,2n,b,c,e,a,xs,zs,i,ls,m,length,kept,here,records,items,variants)))))

# The root predicate traps on a declaration outside the node table.
def screened(+act: Bool,+valid: Bool,+root: Bool,+o: M.Outer,+x: W.Code,+t: W.Code,+sub: S.Schedule,+rest: S.Schedule,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
             yes: M.Meets(M.Inside{x,o},t,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
               Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,Q.declared(xs,A.decl_of(ys,i)),0n)),
             no: M.Meets(o,x,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
               Q.tail(K.mode(m),xs,i,Q.tailed(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs)))) ->
  M.Meets(M.Inside{x,o},X.unless(t),R.bind(SP.rule(ys,True{},act,valid,root),ls),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.owner(K.mode(m),xs,ys,i,Bool.pick(Maybe<&2,Bool>,act,Bool.pick(Maybe<&2,Bool>,valid,Some{root},None{}),Some{False{}}),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))):
  match act valid root:
    case True{} False{} _:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e : M.Outer = M.Inside{x,o}
      +test = X.unless(W.End{})
      -v = Q.tail(K.mode(m),xs,i,Q.tailed(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))
      M.trapped(e,X.unless(t),m,n,p,i)
    case True{} True{} True{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e : M.Outer = M.Inside{x,o}
      +test = X.unless(W.End{})
      -v = Q.tail(K.mode(m),xs,i,Q.tailed(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))
      M.then(e,J.prefix(test),t,M.run(ls,ys,M.flag(True{},W.EmptyStack{})),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,
        Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,Q.declared(xs,A.decl_of(ys,i)),0n),{==},yes)
    case True{} True{} False{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e : M.Outer = M.Inside{x,o}
      +test = X.unless(W.End{})
      -v = Q.tail(K.mode(m),xs,i,Q.tailed(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))
      M.then(e,J.prefix(test),t,M.run(ls,ys,M.flag(False{},W.EmptyStack{})),W.Jump{0n,ls,R.state(ys)},m,n,p,i,v,{==},M.out(o,x,t,ls,ys,m,n,p,i,v,no))
    case False{} _ _:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e : M.Outer = M.Inside{x,o}
      +test = X.unless(W.End{})
      -v = Q.tail(K.mode(m),xs,i,Q.tailed(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))
      M.then(e,J.prefix(test),t,M.run(ls,ys,M.flag(False{},W.EmptyStack{})),W.Jump{0n,ls,R.state(ys)},m,n,p,i,v,{==},M.out(o,x,t,ls,ys,m,n,p,i,v,no))

def owner(+sub: S.Schedule,+rest: S.Schedule,+x: W.Code,+h: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,0n,3n,ls),here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
          sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},owners: O.Walk(S.Visit{sub,rest},h,a,xs,i,m),
          no: M.Meets(T.nest(2n),x,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
            Q.tail(K.mode(m),xs,i,Q.tailed(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs)))) ->
  M.Meets(M.Inside{x,T.nest(2n)},X.owner(X.unwound(h)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.owner(K.mode(m),xs,ys,i,Q.root(xs,S.row_at(ys,i)),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e : M.Outer = M.Inside{x,T.nest(2n)}
  +q = A.decl_of(ys,i)
  +j = D.wide(S.row_at(xs,q),4n)
  +vs = A.started(4n,5n,p,q,A.head(xs,q),ls)
  +loop = X.looped(X.unwound(h),X.out(1n))
  +walked = X.first(4n,5n,W.Groups{60n,2n},loop)
  +b = G.root_struct_type_body()
  +v = G.root_struct_type_index()
  +call = X.ask(v,b,X.unless(walked))
  +own = T.is_own(a,xs,i,0n,3n,ls,kept)
  -r = Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,D.At{j},0n)
  -all = Q.owner(K.mode(m),xs,ys,i,Q.root(xs,S.row_at(ys,i)),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))
  +act = Bool.and(Nat.is_eq(A.kind_of(ys,i),8n),D.nonnegative(q))
  +valid = Nat.is_lt(q,S.rows(xs))
  Y.got(e,0n,X.get(1n,call),ls,ys,W.EmptyStack{},p,m,n,p,i,all,own,{==},
    Y.got(e,1n,call,ls,ys,W.Push{p,W.EmptyStack{}},W.Long{i},m,n,p,i,all,T.is_key(a,xs,i,0n,3n,ls,kept),{==},
      M.then(e,J.prefix(W.Call{v,2n,b,W.End{}}),X.unless(walked),M.run(ls,ys,M.pair(i,p,W.EmptyStack{})),R.bind(SP.test(xs,ys,i,True{}),ls),m,n,p,i,all,
        M.call(a,xs,v,b,ys,i,ls,W.EmptyStack{},m,n,SP.test(xs,ys,i,True{}),TS.predicate(a,xs,ys,i,W.shared(ls),m,length,E.smaller(a,ys,i,length,here),sign)),
        screened(act,valid,D.root(S.row_at(xs,q)),T.nest(2n),x,walked,sub,rest,a,xs,ys,i,ls,m,
          (%Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Owner{},xs,ys,Q.declared(xs,q),0n),Bool.pick(C.Reply,valid,r,C.Failed{}),
              A.begun(valid,sub,rest,m,Q.Owner{},xs,ys,j,0n)) : M.Meets(e,walked,M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
            A.first(e,4n,5n,W.Groups{60n,2n},loop,a,xs,ys,i,ls,m,n,r,length,own,T.is_row(a,xs,i,0n,3n,ls,kept),{==},{==},
              A.looped(x,1n,h,vs,ys,m,n,p,i,r,owners(x,1n,A.head(xs,q),0n,ys,vs,length,kept,{==})))),no))))

def second() -> W.Immediate:
  W.Groups{56n,2n}

def after_self(+sub: S.Schedule,+rest: S.Schedule,+k: B.Kit,+child: W.Code,+h: W.Code,+b: W.Code,+c: W.Code,+e: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
               +same: E.Linked(a,xs,k),+length: K.Count(a,ys),+ok: Begins(a,xs,i,0n,ls),+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
               sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs)),
               owners: O.Walk(S.Visit{sub,rest},h,a,xs,i,m),records: V.Walk(S.Visit{sub,rest},b,a,xs,i,m),items: I.Walk(S.Visit{sub,rest},c,a,xs,i,m),
               variants: E.Walk(S.Visit{sub,rest},e,k,a,xs,i,m)) ->
  M.Meets(T.nest(1n),X.after_self(B.parts(k,child,h,b,c,e)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.choose(K.mode(m),xs,ys,i,T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +o = T.nest(1n)
  +x = X.relative(B.tail(k),child,X.unwound(b),X.unwound(c),X.unwound(e),C2.region(B.rest(k)))
  +t = X.owner(X.unwound(h))
  +body : W.Code = W.Block{W.Block{t,x},W.End{}}
  +code = X.index(X.Types{},4n,1n,second(),X.set(7n,body))
  -r = Q.owner(K.mode(m),xs,ys,i,Q.root(xs,S.row_at(ys,i)),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))
  -v = Bool.pick(C.Reply,Nat.is_lt(i,S.rows(ys)),r,C.Failed{})
  +us = rowed(p,ls)
  +ws = settled(p,i,ls)
  +key = is_key(a,xs,i,0n,ls,ok)
  +held = kept(a,xs,i,0n,ls,ok)
  Y.table(o,X.Types{},X.Seven{},second(),X.set(4n,X.get(1n,code)),a,xs,ys,ls,Y.Bare{},m,n,i,v,is_own(a,xs,i,0n,ls,ok),
    Y.got(o,1n,code,us,ys,W.EmptyStack{},W.Long{i},m,n,p,i,v,key,{==},
      Y.index(o,X.Types{},4n,1n,second(),X.set(7n,body),a,xs,ys,i,us,Y.Bare{},m,n,i,r,length,{==},key,
        +inside => M.enter(o,W.Block{t,x},W.End{},ws,ys,m,n,p,i,r,
          M.enter(T.nest(2n),t,x,ws,ys,m,n,p,i,r,
            owner(sub,rest,x,h,a,xs,ys,i,ws,m,length,held,here,sign,owners,
              relative(sub,rest,k,child,b,c,e,a,xs,ys,i,ws,m,same,length,held,here,count,reply,records,items,variants)))))))

def width(+w: Nat) -> @+zs: U.Rows() -> C.Reply:
  +zs => C.Width{w,zs}

def chosen(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+i: Nat) -> @+zs: U.Rows() -> C.Reply:
  +zs => Q.choose(K.mode(m),xs,zs,i,T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))

def selves(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+i: Nat) -> @+zs: U.Rows() -> C.Reply:
  +zs => Q.self(K.mode(m),xs,i,U.self(K.mode(m),xs,zs,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))

def self_split(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+i: Nat,+r: TR.Reply) ->
  {Q.self(K.mode(m),xs,i,r,T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs)) == M.choose(r,width(32n),chosen(sub,rest,m,xs,i)) : C.Reply}:
  match r:
    case TR.Failed{}: {==}
    case TR.Flagged{True{},+zs}: {==}
    case TR.Flagged{False{},+zs}: {==}

def image_split(+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+i: Nat,+r: TR.Reply) ->
  {Q.image(K.mode(m),xs,i,r,T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs)) == M.choose(r,width(24n),selves(sub,rest,m,xs,i)) : C.Reply}:
  match r:
    case TR.Failed{}: {==}
    case TR.Flagged{True{},+zs}: {==}
    case TR.Flagged{False{},+zs}: {==}

# The two fixed frames. The instruction pushes the number.
def fixed(+d: Nat,+x: W.Code,+c: W.Instr,+w: Nat,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+ok: Begins(a,xs,i,0n,ls),
          runs: {W.limited(X.fixed(c),M.run(ls,zs,W.EmptyStack{}),m,n) == W.Jump{1n,W.SetAt{3n,W.Long{w},ls},R.state(zs)} : W.Flow}) ->
  M.Meets(M.Inside{x,T.nest(d)},X.fixed(c),M.run(ls,zs,W.EmptyStack{}),m,n,R.owner(a,xs),i,C.Width{w,zs}):
  +ws : W.Locals = W.SetAt{3n,W.Long{w},ls}
  +e : M.Outer = M.Inside{x,T.nest(d)}
  +f : W.Flow = W.Jump{1n,ws,R.state(zs)}
  %Equal.sym(W.Flow,W.limited(X.fixed(c),M.run(ls,zs,W.EmptyStack{}),m,n),f,runs) :
    {M.finish(e,_,m,n) == M.goal(e,R.owner(a,xs),i,C.Width{w,zs}) : M.View}
  quits(d,W.End{},x,a,xs,zs,i,w,ws,m,n,three(a,xs,i,0n,w,ls,ok))

def search(+sub: S.Schedule,+rest: S.Schedule,+k: B.Kit,+child: W.Code,+h: W.Code,+b: W.Code,+c: W.Code,+e: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
           +same: E.Linked(a,xs,k),+length: K.Count(a,ys),+ok: Begins(a,xs,i,0n,ls),+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
           sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs)),
           owners: O.Walk(S.Visit{sub,rest},h,a,xs,i,m),records: V.Walk(S.Visit{sub,rest},b,a,xs,i,m),items: I.Walk(S.Visit{sub,rest},c,a,xs,i,m),
           variants: E.Walk(S.Visit{sub,rest},e,k,a,xs,i,m)) ->
  M.Meets(T.nest(0n),X.search(B.parts(k,child,h,b,c,e)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.image(K.mode(m),xs,i,Q.imaged(K.mode(m),xs,ys,i),T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +q = B.parts(k,child,h,b,c,e)
  +last = X.after_self(q)
  +x : W.Code = W.Block{W.Block{X.self(q),last},W.End{}}
  +r = Q.imaged(K.mode(m),xs,ys,i)
  +one : W.Instr = W.Const64{24n}
  +two : W.Instr = W.Count64{}
  -v = M.choose(r,width(24n),selves(sub,rest,m,xs,i))
  +own = is_own(a,xs,i,0n,ls,ok)
  +key = is_key(a,xs,i,0n,ls,ok)
  +bare = is_base(a,xs,i,0n,ls,ok)
  %Equal.sym(C.Reply,Q.image(K.mode(m),xs,i,r,T.child(sub,m,xs),FR.loops(S.Visit{sub,rest},K.mode(m),xs)),v,image_split(sub,rest,m,xs,i,r)) :
    M.Meets(T.nest(0n),X.search(q),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  M.enter(T.nest(0n),X.image(q),x,ls,ys,m,n,p,i,v,
    tested(T.nest(0n),x,G.cc_image_type_index(),B.image(k),X.fixed(one),a,xs,ys,i,ls,m,r,width(24n),selves(sub,rest,m,xs,i),own,key,
      counted(a,ys,r,length,FR.imaged(K.mode(m),xs,ys,i)),imaged(a,xs,k,same,ys,i,m,W.shared(ls),length),
      +zs => +length => fixed(0n,x,one,24n,a,xs,zs,i,ls,m,n,ok,{==}),
      +zs => +length =>
        (%Equal.sym(C.Reply,selves(sub,rest,m,xs,i)(zs),M.choose(U.self(K.mode(m),xs,zs,i),width(32n),chosen(sub,rest,m,xs,i)),self_split(sub,rest,m,xs,i,U.self(K.mode(m),xs,zs,i))) :
            M.Meets(T.nest(0n),x,M.run(ls,zs,W.EmptyStack{}),m,n,p,i,_)
          M.enter(T.nest(0n),W.Block{X.self(q),last},W.End{},ls,zs,m,n,p,i,M.choose(U.self(K.mode(m),xs,zs,i),width(32n),chosen(sub,rest,m,xs,i)),
            M.enter(T.nest(1n),X.self(q),last,ls,zs,m,n,p,i,M.choose(U.self(K.mode(m),xs,zs,i),width(32n),chosen(sub,rest,m,xs,i)),
              tested(T.nest(1n),last,G.cc_self_run_index(),C2.run(B.rest(k)),X.fixed(two),a,xs,zs,i,ls,m,U.self(K.mode(m),xs,zs,i),width(32n),chosen(sub,rest,m,xs,i),own,key,
                TK.self(S.rows(R.initial(a)),K.mode(m),xs,i)(zs,length),selfed(a,xs,k,same,zs,i,m,W.shared(ls),bare,length),
                +us => +length => fixed(1n,last,two,32n,a,xs,us,i,ls,m,n,ok,{==}),
                +us => +length => after_self(sub,rest,k,child,h,b,c,e,a,xs,us,i,ls,m,same,length,ok,here,sign,count,reply,owners,records,items,variants)))))))
