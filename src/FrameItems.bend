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

# The items of a tuple. A pointer takes eight bytes, any other item its frame.
def turned(+s: Cmp,+b: Bool,+here: Bool,+ptr: Bool,+c: C.Reply,+w: Nat,+ys: U.Rows(),+row: List<&2,Nat>,+m: Nat,-rest: Q.Rest()) ->
  {Bool.pick(C.Reply,Cmp.is_ge(s),Bool.pick(C.Reply,b,RR.onward(
     Bool.pick(C.Reply,here,Bool.pick(C.Reply,ptr,Q.plus(U.policy(K.mode(m)),w,8n,ys),Q.add(U.policy(K.mode(m)),w,c)),C.Failed{}),row,rest),C.Failed{}),C.Width{w,ys}) ==
   Bool.pick(C.Reply,Cmp.is_lt(s),C.Width{w,ys},Bool.pick(C.Reply,b,Bool.pick(C.Reply,here,Bool.pick(C.Reply,ptr,
     rest(ys,D.At{D.wide(row,6n)},S.sum(64n,w,8n)),M.bind(c,+u => +zs => rest(zs,D.At{D.wide(row,6n)},S.sum(64n,w,u)))),C.Failed{}),C.Failed{})) : C.Reply}:
  match s b here ptr c:
    case LT{} _ _ _ _: {==}
    case EQ{} False{} _ _ _: {==}
    case GT{} False{} _ _ _: {==}
    case EQ{} True{} False{} _ _: {==}
    case GT{} True{} False{} _ _: {==}
    case EQ{} True{} True{} True{} _: {==}
    case GT{} True{} True{} True{} _: {==}
    case EQ{} True{} True{} False{} C.Failed{}: {==}
    case GT{} True{} True{} False{} C.Failed{}: {==}
    case EQ{} True{} True{} False{} C.Width{u,zs}: {==}
    case GT{} True{} True{} False{} C.Width{u,zs}: {==}

# The index of the item in local 4 and the link to its type in local 8.
type Item is Data:
  Item{at: W.Slot,kind: W.Slot}

def Held(+j: Nat,+l: Nat,+ls: W.Locals) -> Data:
  {Item{W.get(ls,4n),W.get(ls,8n)} == Item{W.Long{j},W.Full32{l}} : Item}

def at(t: Item) -> W.Slot:
  match t:
    case Item{x,_}: x

def kind(t: Item) -> W.Slot:
  match t:
    case Item{_,x}: x

def is_at(+j: Nat,+l: Nat,+ls: W.Locals,ok: Held(j,l,ls)) -> {W.get(ls,4n) == W.Long{j} : W.Slot}:
  %ok : {at(Item{W.get(ls,4n),W.get(ls,8n)}) == at(_) : W.Slot}
  {==}

def is_kind(+j: Nat,+l: Nat,+ls: W.Locals,ok: Held(j,l,ls)) -> {W.get(ls,8n) == W.Full32{l} : W.Slot}:
  %ok : {kind(Item{W.get(ls,4n),W.get(ls,8n)}) == kind(_) : W.Slot}
  {==}

def flag(b: Bool) -> W.Stack:
  M.flag(b,W.EmptyStack{})

def line() -> W.Immediate:
  W.Groups{75n,2n}

# One cell of the type of the item.
def scanned(+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,Y.grid(X.Types{},p),Y.tabled(X.Types{},X.Nine{},p,ls)}

def typed(+p: W.Slot,+l: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{Y.wide(l)},scanned(p,ls)}

def load(+o: M.Outer,+c: Y.Column,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
         +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},+length: K.Count(a,ys),
         next: @+ok: {Nat.is_lt(Y.wide(l),S.rows(ys)) == True{} : Bool} ->
           M.Meets(o,X.word(X.Types{},Y.off(c),t),M.run(typed(R.owner(a,xs),l,ls),ys,W.Push{Y.place(X.Types{},R.owner(a,xs),Y.wide(l)),W.EmptyStack{}}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.typed(Y.off(c),t),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(Y.wide(l),S.rows(ys)),r,C.Failed{})):
  +p = R.owner(a,xs)
  +word = X.word(X.Types{},Y.off(c),t)
  Y.table(o,X.Types{},X.Nine{},line(),X.set(5n,X.linked(X.Types{},5n,6n,8n,line(),word)),a,xs,ys,ls,Y.Bare{},m,n,i,
    Bool.pick(C.Reply,Nat.is_lt(Y.wide(l),S.rows(ys)),r,C.Failed{}),own,
    Y.linked(o,X.Types{},5n,6n,8n,line(),word,a,xs,ys,l,scanned(p,ls),Y.Bare{},m,n,i,r,length,cur,{==},{==},next))

# The size of a pointer is added at once.
def eighth() -> W.Code:
  X.get(3n,X.number(8n,X.add(X.set(3n,X.out(1n)))))

def grown(+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: T.Kept(a,xs,i,w,3n,ls)) ->
  {F.path(W.limited(eighth(),M.run(ls,ys,W.EmptyStack{}),m,n)) == W.Jump{1n,W.SetAt{3n,W.Long{S.sum(64n,w,8n)},ls},R.state(ys)} : W.Flow}:
  +want : W.Flow = W.Jump{1n,W.SetAt{3n,W.Long{S.sum(64n,w,8n)},ls},R.state(ys)}
  %Equal.sym(W.Slot,W.get(ls,3n),W.Long{w},T.is_acc(a,xs,i,w,3n,ls,kept)) :
    {F.path(W.limited(X.number(8n,X.add(X.set(3n,X.out(1n)))),W.push(_,ls,W.EmptyStack{},R.state(ys)),m,n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),T.is_own(a,xs,i,w,3n,ls,kept)) :
    {F.path(W.limited(X.set(3n,X.out(1n)),W.add64(w,8n,_,ls,W.EmptyStack{},R.state(ys)),m,n)) == want : W.Flow}
  {==}

def Goes(-o: M.Outer,-t: W.Code,-a: R.ABI,-xs: U.Rows(),-ys: U.Rows(),-i: Nat,-j: Nat,-l: Nat,-w: Nat,-m: Nat,-v: C.Reply) -> Type:
  @+ls: W.Locals -> @+kept: T.Kept(a,xs,i,w,3n,ls) -> @+held: Held(j,l,ls) -> M.Meets(o,t,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,v)

def inner(+o: M.Outer,+child: W.Code,+t: W.Code) -> M.Outer:
  M.Inside{X.summed(child),M.Inside{t,o}}

def decided(+b: Bool,+o: M.Outer,+child: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,-u: C.Reply,-v: C.Reply,
            +kept: T.Kept(a,xs,i,w,3n,ls),+held: Held(j,l,ls),
            yes: Goes(o,t,a,xs,ys,i,j,l,S.sum(64n,w,8n),m,u),no: Goes(M.Inside{t,o},X.summed(child),a,xs,ys,i,j,l,w,m,v)) ->
  M.Meets(inner(o,child,t),X.eight(),M.run(ls,ys,flag(b)),m,1n+S.rows(xs),R.owner(a,xs),i,Bool.pick(C.Reply,b,u,v)):
  match b:
    case True{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +ws : W.Locals = W.SetAt{3n,W.Long{S.sum(64n,w,8n)},ls}
      M.then(inner(o,child,t),J.prefix(X.unless(W.End{})),eighth(),M.run(ls,ys,flag(True{})),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,u,{==},
        M.then(inner(o,child,t),J.prefix(eighth()),W.End{},M.run(ls,ys,W.EmptyStack{}),W.Jump{1n,ws,R.state(ys)},m,n,p,i,u,grown(a,xs,ys,i,w,ls,m,n,kept),
          M.up(M.Inside{t,o},X.summed(child),W.End{},0n,ws,ys,m,n,p,i,u,
            M.out(o,t,X.summed(child),ws,ys,m,n,p,i,u,yes(ws,T.three(a,xs,i,w,S.sum(64n,w,8n),ls,kept),held)))))
    case False{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      M.then(inner(o,child,t),J.prefix(X.unless(W.End{})),eighth(),M.run(ls,ys,flag(False{})),W.Jump{0n,ls,R.state(ys)},m,n,p,i,v,{==},
        M.out(M.Inside{t,o},X.summed(child),eighth(),ls,ys,m,n,p,i,v,no(ls,kept,held)))

def nine(o: M.Outer,child: W.Code,t: W.Code) -> M.Outer:
  M.Inside{W.End{},M.Inside{X.eight(),inner(o,child,t)}}

def mode(+k: Nat,ys: U.Rows()) -> Bool:
  Nat.is_ne(S.cell(S.row_at(ys,k),10n),0n)

def three(+k: Nat,ys: U.Rows()) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,k),0n),3n)

def seven(+k: Nat,ys: U.Rows()) -> Bool:
  Nat.is_eq(S.cell(S.row_at(ys,k),0n),7n)

# An integer with a storage mode is a pointer too.
def encoded(+b: Bool,+o: M.Outer,+child: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,-u: C.Reply,-v: C.Reply,
            +length: K.Count(a,ys),+ok: {Nat.is_lt(Y.wide(l),S.rows(ys)) == True{} : Bool},+kept: T.Kept(a,xs,i,w,3n,ls),+held: Held(j,l,ls),
            yes: Goes(o,t,a,xs,ys,i,j,l,S.sum(64n,w,8n),m,u),no: Goes(M.Inside{t,o},X.summed(child),a,xs,ys,i,j,l,w,m,v)) ->
  M.Meets(M.Inside{X.eight(),inner(o,child,t)},W.If32{X.stored(),X.no(),W.End{}},M.run(ls,ys,flag(b)),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,Bool.and(b,mode(Y.wide(l),ys)),u,v)):
  match b:
    case False{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +k = Y.wide(l)
      +e : M.Outer = M.Inside{X.eight(),inner(o,child,t)}
      +f = nine(o,child,t)
      M.right(e,X.stored(),X.no(),W.End{},ls,ys,m,n,p,i,v,decided(False{},o,child,t,a,xs,ys,i,j,l,w,ls,m,u,v,kept,held,yes,no))
    case True{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +k = Y.wide(l)
      +e : M.Outer = M.Inside{X.eight(),inner(o,child,t)}
      +f = nine(o,child,t)
      -r = Bool.pick(C.Reply,mode(k,ys),u,v)
      +test = X.number(0n,W.Step{W.Ne64{},W.End{}})
      +ws = typed(p,l,ls)
      M.left(e,X.stored(),X.no(),W.End{},ls,ys,m,n,p,i,r,
        Y.passed(f,X.stored(),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,r,Nat.is_lt(k,S.rows(ys)),ok,
          load(f,Y.Storage{},test,a,xs,ys,i,l,ls,m,n,r,T.is_own(a,xs,i,w,3n,ls,kept),is_kind(j,l,ls,held),length,
            +ok => Y.word(f,Y.Storage{},test,a,xs,ys,k,ws,Y.Bare{},m,n,i,r,
              decided(mode(k,ys),o,child,t,a,xs,ys,i,j,l,w,ws,m,u,v,kept,held,yes,no)))))

def chosen(+b: Bool,+o: M.Outer,+child: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,-u: C.Reply,-v: C.Reply,
           +length: K.Count(a,ys),+ok: {Nat.is_lt(Y.wide(l),S.rows(ys)) == True{} : Bool},+kept: T.Kept(a,xs,i,w,3n,ls),+held: Held(j,l,ls),
           yes: Goes(o,t,a,xs,ys,i,j,l,S.sum(64n,w,8n),m,u),no: Goes(M.Inside{t,o},X.summed(child),a,xs,ys,i,j,l,w,m,v)) ->
  M.Meets(inner(o,child,t),W.If32{X.yes(),X.integer(),X.eight()},M.run(ls,ys,flag(b)),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,Bool.or(b,Bool.and(three(Y.wide(l),ys),mode(Y.wide(l),ys))),u,v)):
  match b:
    case True{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +k = Y.wide(l)
      +e = inner(o,child,t)
      +f : M.Outer = M.Inside{X.eight(),e}
      M.left(e,X.yes(),X.integer(),X.eight(),ls,ys,m,n,p,i,u,decided(True{},o,child,t,a,xs,ys,i,j,l,w,ls,m,u,v,kept,held,yes,no))
    case False{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +k = Y.wide(l)
      +e = inner(o,child,t)
      +f : M.Outer = M.Inside{X.eight(),e}
      -r = Bool.pick(C.Reply,Bool.and(three(k,ys),mode(k,ys)),u,v)
      +test = X.number(3n,W.Step{W.Eq64{},W.If32{X.stored(),X.no(),W.End{}}})
      +ws = typed(p,l,ls)
      M.right(e,X.yes(),X.integer(),X.eight(),ls,ys,m,n,p,i,r,
        Y.passed(f,X.integer(),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,r,Nat.is_lt(k,S.rows(ys)),ok,
          load(f,Y.Sort{},test,a,xs,ys,i,l,ls,m,n,r,T.is_own(a,xs,i,w,3n,ls,kept),is_kind(j,l,ls,held),length,
            +ok => Y.word(f,Y.Sort{},test,a,xs,ys,k,ws,Y.Bare{},m,n,i,r,
              encoded(three(k,ys),o,child,t,a,xs,ys,i,j,l,w,ws,m,u,v,length,ok,kept,held,yes,no)))))

def pointed(+o: M.Outer,+child: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,-u: C.Reply,-v: C.Reply,
            +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),+held: Held(j,l,ls),
            yes: Goes(o,t,a,xs,ys,i,j,l,S.sum(64n,w,8n),m,u),no: Goes(M.Inside{t,o},X.summed(child),a,xs,ys,i,j,l,w,m,v)) ->
  M.Meets(o,W.Block{W.Block{X.pointed(),X.summed(child)},t},M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,Nat.is_lt(Y.wide(l),S.rows(ys)),Bool.pick(C.Reply,Q.pointer(S.row_at(ys,Y.wide(l))),u,v),C.Failed{})):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +k = Y.wide(l)
  +e = inner(o,child,t)
  -r = Bool.pick(C.Reply,Q.pointer(S.row_at(ys,k)),u,v)
  -all = Bool.pick(C.Reply,Nat.is_lt(k,S.rows(ys)),r,C.Failed{})
  +test = X.number(7n,W.Step{W.Eq64{},W.If32{X.yes(),X.integer(),X.eight()}})
  +ws = typed(p,l,ls)
  M.enter(o,W.Block{X.pointed(),X.summed(child)},t,ls,ys,m,n,p,i,all,
    M.enter(M.Inside{t,o},X.pointed(),X.summed(child),ls,ys,m,n,p,i,all,
      load(e,Y.Sort{},test,a,xs,ys,i,l,ls,m,n,r,T.is_own(a,xs,i,w,3n,ls,kept),is_kind(j,l,ls,held),length,
        +ok => Y.word(e,Y.Sort{},test,a,xs,ys,k,ws,Y.Bare{},m,n,i,r,
          chosen(seven(k,ys),o,child,t,a,xs,ys,i,j,l,w,ws,m,u,v,length,ok,kept,held,yes,no)))))

# Any other item asks for its own frame.
def asked(+o: M.Outer,+t: W.Code,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+l: Nat,+w: Nat,+ls: W.Locals,+m: Nat,r: T.Rule(),-k: T.More(),
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),+held: Held(j,l,ls),
          count: T.Counts(a,r),reply: T.Answers(child,a,xs,m,r),
          next: @+u: Nat -> @+zs: U.Rows() -> @+length: K.Count(a,zs) ->
            M.Meets(o,t,M.run(W.SetAt{3n,W.Long{S.sum(64n,w,u)},ls},zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,k(u,zs))) ->
  M.Meets(M.Inside{t,o},X.summed(child),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,M.bind(r(ys,Y.wide(l)),k)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e : M.Outer = M.Inside{t,o}
  +key = Y.wide(l)
  -v = M.bind(r(ys,key),k)
  +one : W.Stack = W.Push{W.Long{w},W.EmptyStack{}}
  +two : W.Stack = W.Push{p,one}
  +call = X.widen(X.ask(G.cc_frame_size_index(),child,X.keep()))
  +own = T.is_own(a,xs,i,w,3n,ls,kept)
  Y.got(e,3n,X.get(0n,X.get(8n,call)),ls,ys,W.EmptyStack{},W.Long{w},m,n,p,i,v,T.is_acc(a,xs,i,w,3n,ls,kept),{==},
    Y.got(e,0n,X.get(8n,call),ls,ys,one,p,m,n,p,i,v,own,{==},
      Y.got(e,8n,call,ls,ys,two,W.Full32{l},m,n,p,i,v,is_kind(j,l,ls,held),{==},
        M.asked(e,G.cc_frame_size_index(),child,X.keep(),a,xs,ys,key,ls,one,r(ys,key),k,m,n,i,count(ys,key,length),
          reply(ys,key,W.shared(ls),T.alone(ls,T.is_base(a,xs,i,w,3n,ls,kept)),length),
          +u => +zs => +length => M.then(e,J.prefix(X.keep()),W.End{},M.run(ls,zs,T.pair(u,w)),M.run(W.SetAt{3n,W.Long{S.sum(64n,w,u)},ls},zs,W.EmptyStack{}),m,n,p,i,k(u,zs),
            T.summed(a,xs,zs,u,w,ls,m,n,own),M.ends(o,t,W.SetAt{3n,W.Long{S.sum(64n,w,u)},ls},zs,m,n,p,i,k(u,zs),next(u,zs,length)))))))

# The next item. Its link is widened before it is kept.
def third() -> W.Immediate:
  W.Groups{76n,2n}

def noded(+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,Y.grid(X.Nodes{},p),Y.tabled(X.Nodes{},X.Eight{},p,ls)}

def onward(+o: M.Outer,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
           +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+at: {W.get(ls,4n) == W.Long{j} : W.Slot},+length: K.Count(a,ys),+ok: {Nat.is_lt(j,S.rows(xs)) == True{} : Bool},
           go: M.Meets(o,next,M.run(W.SetAt{4n,W.Long{D.wide(S.row_at(xs,j),6n)},noded(R.owner(a,xs),ls)},ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.after_item(X.onward(next)),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  +step = X.widen(X.set(4n,X.onward(next)))
  +half = X.half(X.Nodes{},32n,step)
  +code = X.index(X.Nodes{},5n,4n,third(),half)
  +ws = noded(p,ls)
  Y.table(o,X.Nodes{},X.Eight{},third(),X.set(5n,X.get(4n,code)),a,xs,ys,ls,Y.Bare{},m,n,i,r,own,
    Y.got(o,4n,code,ws,ys,W.EmptyStack{},W.Long{j},m,n,p,i,r,at,{==},
      Y.passed(o,code,M.run(ws,ys,W.Push{W.Long{j},W.EmptyStack{}}),m,n,p,i,r,Nat.is_lt(j,S.rows(xs)),ok,
        Y.index(o,X.Nodes{},5n,4n,third(),half,a,xs,ys,j,ws,Y.Bare{},m,n,i,r,length,{==},at,
          +ok => Y.half(o,Y.Next{},step,a,xs,ys,j,ws,Y.Bare{},m,n,i,r,go)))))

def Walk(+s: S.Schedule,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Type:
  @+x: W.Code -> @+d: Nat -> @+j: Nat -> @+w: Nat -> @+ys: U.Rows() -> @+ls: W.Locals -> @+length: K.Count(a,ys) -> @+kept: T.Kept(a,xs,i,w,3n,ls) ->
    @+cur: {W.get(ls,4n) == W.Long{j} : W.Slot} ->
      M.Meets(T.within(x,d),c,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,Q.run(s,K.mode(m),Q.Items{},xs,ys,D.At{j},w))

def head() -> W.Code:
  X.get(4n,X.number(0n,W.Step{W.LtS64{},W.Step{W.BrIf{1n},W.End{}}}))

def ended(+j: Nat,+ys: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,cur: {W.get(ls,4n) == W.Long{j} : W.Slot}) ->
  {F.path(W.limited(head(),M.run(ls,ys,W.EmptyStack{}),m,n)) == T.quit(Cmp.is_lt(Z.compare(j,0n)),ls,ys) : W.Flow}:
  %Equal.sym(W.Slot,W.get(ls,4n),W.Long{j},cur) :
    {F.path(W.limited(X.number(0n,W.Step{W.LtS64{},W.Step{W.BrIf{1n},W.End{}}}),W.push(_,ls,W.EmptyStack{},R.state(ys)),m,n)) == T.quit(Cmp.is_lt(Z.compare(j,0n)),ls,ys) : W.Flow}
  {==}

def first() -> W.Immediate:
  W.Groups{74n,2n}

def started(+p: W.Slot,+l: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Full32{l},noded(p,ls)}

def holds(+j: Nat,+l: Nat,+p: W.Slot,+ls: W.Locals,cur: {W.get(ls,4n) == W.Long{j} : W.Slot}) -> Held(j,l,started(p,l,ls)):
  %cur : {Item{W.get(ls,4n),W.Full32{l}} == Item{_,W.Full32{l}} : Item}
  {==}

# The rule of one visit, in the order of the compiled tests.
def split(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+w: Nat,+m: Nat) ->
  {Q.run(S.Visit{sub,rest},K.mode(m),Q.Items{},xs,ys,D.At{j},w) ==
   Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     Bool.pick(C.Reply,Nat.is_lt(D.wide(S.row_at(xs,j),10n),S.rows(ys)),Bool.pick(C.Reply,Q.pointer(S.row_at(ys,D.wide(S.row_at(xs,j),10n))),
       T.later(rest,m,Q.Items{},xs)(ys,D.At{D.wide(S.row_at(xs,j),6n)},S.sum(64n,w,8n)),
       M.bind(T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => T.later(rest,m,Q.Items{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},S.sum(64n,w,u)))),C.Failed{}),C.Failed{})) : C.Reply}:
  %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Items{},xs,ys,D.At{j},w),T.opened(K.mode(m),Q.Items{},sub,rest,xs,ys,j,w),
      T.opens(K.mode(m),Q.Items{},sub,rest,xs,ys,j,w)) :
    {_ == Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     Bool.pick(C.Reply,Nat.is_lt(D.wide(S.row_at(xs,j),10n),S.rows(ys)),Bool.pick(C.Reply,Q.pointer(S.row_at(ys,D.wide(S.row_at(xs,j),10n))),
       T.later(rest,m,Q.Items{},xs)(ys,D.At{D.wide(S.row_at(xs,j),6n)},S.sum(64n,w,8n)),
       M.bind(T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => T.later(rest,m,Q.Items{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},S.sum(64n,w,u)))),C.Failed{}),C.Failed{})) : C.Reply}
  turned(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),Nat.is_lt(D.wide(S.row_at(xs,j),10n),S.rows(ys)),Q.pointer(S.row_at(ys,D.wide(S.row_at(xs,j),10n))),T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),w,ys,S.row_at(xs,j),m,T.later(rest,m,Q.Items{},xs))

def visit(+sub: S.Schedule,+rest: S.Schedule,+child: W.Code,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat,
          count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs)),
          go: Walk(rest,next,a,xs,i,m),pass: Walk(rest,next,a,xs,i,m)) -> Walk(S.Visit{sub,rest},X.item_turn(child,X.onward(next)),a,xs,i,m):
  +x => +d => +j => +w => +ys => +ls => +length => +kept => +cur =>
    +p = R.owner(a,xs)
    +n : Nat = 1n+S.rows(xs)
    +e = T.within(x,d)
    +row = S.row_at(xs,j)
    +sign = Z.compare(j,0n)
    +l = Y.link(Y.Typed{},xs,j)
    +key = Y.wide(l)
    +tail = D.wide(row,6n)
    +c = T.child(sub,m,xs)(ys,key)
    +ptr = Q.pointer(S.row_at(ys,key))
    +eight = Q.run(rest,K.mode(m),Q.Items{},xs,ys,D.At{tail},S.sum(64n,w,8n))
    -more : T.More() = +u => +zs => Q.run(rest,K.mode(m),Q.Items{},xs,zs,D.At{tail},S.sum(64n,w,u))
    -mid = Bool.pick(C.Reply,Nat.is_lt(key,S.rows(ys)),Bool.pick(C.Reply,ptr,eight,M.bind(c,more)),C.Failed{})
    -late = Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),mid,C.Failed{})
    +t = X.after_item(X.onward(next))
    +all = X.set(8n,X.item_field(child,X.onward(next)))
    +half = X.half(X.Nodes{},48n,all)
    +code = X.index(X.Nodes{},5n,4n,first(),half)
    +body = X.table(X.Nodes{},X.Eight{},first(),X.set(5n,X.get(4n,code)))
    +f = M.run(ls,ys,W.EmptyStack{})
    +ws = noded(p,ls)
    +own = T.is_own(a,xs,i,w,3n,ls,kept)
    %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Items{},xs,ys,D.At{j},w),Bool.pick(C.Reply,Cmp.is_lt(sign),C.Width{w,ys},late),
      split(sub,rest,xs,ys,j,w,m)) :
      M.Meets(e,X.item_turn(child,X.onward(next)),f,m,n,p,i,_)
    M.then(e,J.prefix(head()),body,f,T.quit(Cmp.is_lt(sign),ls,ys),m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(sign),C.Width{w,ys},late),ended(j,ys,ls,m,n,cur),
      M.pick(e,body,Cmp.is_lt(sign),W.Jump{1n,ls,R.state(ys)},f,m,n,p,i,C.Width{w,ys},late,
        T.leaves(body,x,d,a,xs,ys,i,w,ls,m,n,kept),
        Y.table(e,X.Nodes{},X.Eight{},first(),X.set(5n,X.get(4n,code)),a,xs,ys,ls,Y.Bare{},m,n,i,late,own,
          Y.got(e,4n,code,ws,ys,W.EmptyStack{},W.Long{j},m,n,p,i,late,cur,{==},
            Y.index(e,X.Nodes{},5n,4n,first(),half,a,xs,ys,j,ws,Y.Bare{},m,n,i,mid,length,{==},cur,
              +ok => Y.half(e,Y.Typed{},all,a,xs,ys,j,ws,Y.Bare{},m,n,i,mid,
                pointed(e,child,t,a,xs,ys,i,j,l,w,started(p,l,ls),m,eight,M.bind(c,more),length,kept,holds(j,l,p,ls,cur),
                  +vs => +kept => +held => onward(e,next,a,xs,ys,i,j,vs,m,n,eight,T.is_own(a,xs,i,S.sum(64n,w,8n),3n,vs,kept),is_at(j,l,vs,held),length,ok,
                    go(x,d,tail,S.sum(64n,w,8n),ys,W.SetAt{4n,W.Long{tail},noded(p,vs)},length,kept,{==})),
                  +vs => +kept => +held => asked(e,t,child,a,xs,ys,i,j,l,w,vs,m,T.child(sub,m,xs),more,length,kept,held,count,reply,
                    +u => +zs => +length => onward(e,next,a,xs,zs,i,j,W.SetAt{3n,W.Long{S.sum(64n,w,u)},vs},m,n,more(u,zs),T.is_own(a,xs,i,w,3n,vs,kept),is_at(j,l,vs,held),length,ok,
                      pass(x,d,tail,S.sum(64n,w,u),zs,W.SetAt{4n,W.Long{tail},noded(p,W.SetAt{3n,W.Long{S.sum(64n,w,u)},vs})},length,
                        T.three(a,xs,i,w,S.sum(64n,w,u),vs,kept),{==}))))))))))

def stop(+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Walk(S.Exhausted{},W.exhausted(),a,xs,i,m):
  +x => +d => +j => +w => +ys => +ls => +length => +kept => +cur => M.stuck(T.within(x,d),ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i)
