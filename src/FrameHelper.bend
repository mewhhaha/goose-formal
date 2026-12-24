import Base
import ./CodeJoin.bend as J
import ./FrameMeets.bend as M
import ./FrameRule.bend as Q
import ./FrameSteps.bend as Y
import ./FrameText.bend as X
import ./FrameTurns.bend as T
import ./RegionCache.bend as C
import ./RegionLoop.bend as RL
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeProbe.bend as P
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailRule.bend as U
import ./Target.bend as G
import ./Wasm.bend as W

# The helper between a root and the search below it. It answers for an
# encoded integer itself and passes every other key on.
def flag(b: Bool) -> W.Stack:
  M.flag(b,W.EmptyStack{})

def last() -> W.Code:
  X.get(2n,W.End{})

def outer() -> M.Outer:
  M.Inside{last(),M.Answer{}}

def shown(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,two: {W.get(ls,2n) == W.Long{w} : W.Slot}) ->
  M.Meets(M.Answer{},last(),M.run(ls,zs,W.EmptyStack{}),m,n,R.owner(a,xs),j,C.Width{w,zs}):
  Y.got(M.Answer{},2n,W.End{},ls,zs,W.EmptyStack{},W.Long{w},m,n,R.owner(a,xs),j,C.Width{w,zs},two,{==},{==})

# The search below, with its answer in local 2.
def passes(child: W.Code) -> W.Code:
  X.get(0n,X.get(1n,X.ask(G.cc_frame_size_index(),child,X.set(2n,X.out(0n)))))

def same(+r: C.Reply) -> {M.bind(r,+w => +zs => C.Width{w,zs}) == r : C.Reply}:
  match r:
    case C.Failed{}: {==}
    case C.Width{w,zs}: {==}

def searched(+child: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,r: T.Rule(),+length: K.Count(a,zs),
             own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ls,1n) == W.Long{j} : W.Slot},bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},
             count: T.Counts(a,r),reply: T.Answers(child,a,xs,m,r)) ->
  M.Meets(outer(),passes(child),M.run(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),j,r(zs,j)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +kept = X.set(2n,X.out(0n))
  +call = X.ask(G.cc_frame_size_index(),child,kept)
  +c = r(zs,j)
  -k : T.More() = +w => +zs => C.Width{w,zs}
  -v = M.bind(c,k)
  %same(c) : M.Meets(outer(),passes(child),M.run(ls,zs,W.EmptyStack{}),m,n,p,j,_)
  Y.got(outer(),0n,X.get(1n,call),ls,zs,W.EmptyStack{},p,m,n,p,j,v,own,{==},
    Y.got(outer(),1n,call,ls,zs,W.Push{p,W.EmptyStack{}},W.Long{j},m,n,p,j,v,key,{==},
      M.asked(outer(),G.cc_frame_size_index(),child,kept,a,xs,zs,j,ls,W.EmptyStack{},c,k,m,n,j,count(zs,j,length),
        reply(zs,j,W.shared(ls),T.alone(ls,bare),length),
        +w => +zs => +length => M.then(outer(),J.prefix(kept),W.End{},M.run(ls,zs,W.Push{W.Long{w},W.EmptyStack{}}),W.Jump{0n,W.SetAt{2n,W.Long{w},ls},R.state(zs)},m,n,p,j,C.Width{w,zs},{==},
          M.out(M.Answer{},last(),W.End{},W.SetAt{2n,W.Long{w},ls},zs,m,n,p,j,C.Width{w,zs},
            shown(a,xs,zs,j,w,W.SetAt{2n,W.Long{w},ls},m,n,{==}))))))

def ten() -> W.Code:
  X.number(10n,X.set(2n,X.out(1n)))

def Below(-child: W.Code,-a: R.ABI,-xs: U.Rows(),-zs: U.Rows(),-j: Nat,-m: Nat,-r: C.Reply) -> Type:
  @+ls: W.Locals -> @+own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} -> @+key: {W.get(ls,1n) == W.Long{j} : W.Slot} -> @+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals} ->
    M.Meets(outer(),passes(child),M.run(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),j,r)

def inner(child: W.Code) -> M.Outer:
  M.Inside{passes(child),outer()}

def decided(+b: Bool,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,-r: C.Reply,
            +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{j} : W.Slot},+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},
            next: Below(child,a,xs,zs,j,m,r)) ->
  M.Meets(inner(child),X.unless(ten()),M.run(ls,zs,flag(b)),m,1n+S.rows(xs),R.owner(a,xs),j,Bool.pick(C.Reply,b,C.Width{10n,zs},r)):
  match b:
    case True{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e = inner(child)
      +ws : W.Locals = W.SetAt{2n,W.Long{10n},ls}
      +v : C.Reply = C.Width{10n,zs}
      M.then(e,J.prefix(X.unless(W.End{})),ten(),M.run(ls,zs,flag(True{})),M.run(ls,zs,W.EmptyStack{}),m,n,p,j,v,{==},
        M.then(e,J.prefix(ten()),W.End{},M.run(ls,zs,W.EmptyStack{}),W.Jump{1n,ws,R.state(zs)},m,n,p,j,v,{==},
          M.up(outer(),passes(child),W.End{},0n,ws,zs,m,n,p,j,v,
            M.out(M.Answer{},last(),passes(child),ws,zs,m,n,p,j,v,shown(a,xs,zs,j,10n,ws,m,n,{==})))))
    case False{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e = inner(child)
      M.then(e,J.prefix(X.unless(W.End{})),ten(),M.run(ls,zs,flag(False{})),W.Jump{0n,ls,R.state(zs)},m,n,p,j,r,{==},
        M.out(outer(),passes(child),ten(),ls,zs,m,n,p,j,r,next(ls,own,key,bare)))

# One cell of the type.
def line() -> W.Immediate:
  W.Groups{99n,2n}

def typed(+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{3n,Y.grid(X.Types{},p),Y.tabled(X.Types{},X.Four{},p,ls)}

def equals(k: Nat) -> W.Code:
  X.number(k,W.Step{W.Eq64{},W.End{}})

def load(+o: M.Outer,+c: Y.Column,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
         +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{j} : W.Slot},+length: K.Count(a,zs),
         next: @+ok: {Nat.is_lt(j,S.rows(zs)) == True{} : Bool} ->
           M.Meets(o,X.word(X.Types{},Y.off(c),t),M.run(typed(R.owner(a,xs),ls),zs,W.Push{Y.place(X.Types{},R.owner(a,xs),j),W.EmptyStack{}}),m,n,R.owner(a,xs),j,r)) ->
  M.Meets(o,X.table(X.Types{},X.Four{},line(),X.set(3n,X.get(1n,X.index(X.Types{},3n,1n,line(),X.word(X.Types{},Y.off(c),t))))),M.run(ls,zs,W.EmptyStack{}),m,n,R.owner(a,xs),j,
    Bool.pick(C.Reply,Nat.is_lt(j,S.rows(zs)),r,C.Failed{})):
  +p = R.owner(a,xs)
  +word = X.word(X.Types{},Y.off(c),t)
  +code = X.index(X.Types{},3n,1n,line(),word)
  -v = Bool.pick(C.Reply,Nat.is_lt(j,S.rows(zs)),r,C.Failed{})
  +ws = typed(p,ls)
  Y.table(o,X.Types{},X.Four{},line(),X.set(3n,X.get(1n,code)),a,xs,zs,ls,Y.Bare{},m,n,j,v,own,
    Y.got(o,1n,code,ws,zs,W.EmptyStack{},W.Long{j},m,n,p,j,v,key,{==},
      Y.index(o,X.Types{},3n,1n,line(),word,a,xs,zs,j,ws,Y.Bare{},m,n,j,r,length,{==},key,next)))

def three(+j: Nat,zs: U.Rows()) -> Bool:
  Nat.is_eq(S.cell(S.row_at(zs,j),0n),3n)

def one(+j: Nat,zs: U.Rows()) -> Bool:
  Nat.is_eq(S.cell(S.row_at(zs,j),10n),1n)

def second() -> W.Code:
  W.If32{X.field(80n,1n),X.no(),X.unless(ten())}

def encoded(+b: Bool,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,-r: C.Reply,+length: K.Count(a,zs),
            +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{j} : W.Slot},+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},
            +ok: {Nat.is_lt(j,S.rows(zs)) == True{} : Bool},next: Below(child,a,xs,zs,j,m,r)) ->
  M.Meets(inner(child),second(),M.run(ls,zs,flag(b)),m,1n+S.rows(xs),R.owner(a,xs),j,Bool.pick(C.Reply,Bool.and(b,one(j,zs)),C.Width{10n,zs},r)):
  match b:
    case False{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e = inner(child)
      +f : M.Outer = M.Inside{X.unless(ten()),e}
      M.right(e,X.field(80n,1n),X.no(),X.unless(ten()),ls,zs,m,n,p,j,r,decided(False{},child,a,xs,zs,j,ls,m,r,own,key,bare,next))
    case True{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e = inner(child)
      +f : M.Outer = M.Inside{X.unless(ten()),e}
      -v = Bool.pick(C.Reply,one(j,zs),C.Width{10n,zs},r)
      +ws = typed(p,ls)
      M.left(e,X.field(80n,1n),X.no(),X.unless(ten()),ls,zs,m,n,p,j,v,
        Y.passed(f,X.field(80n,1n),M.run(ls,zs,W.EmptyStack{}),m,n,p,j,v,Nat.is_lt(j,S.rows(zs)),ok,
          load(f,Y.Storage{},equals(1n),a,xs,zs,j,ls,m,n,v,own,key,length,
            +ok => Y.word(f,Y.Storage{},equals(1n),a,xs,zs,j,ws,Y.Bare{},m,n,j,v,
              decided(one(j,zs),child,a,xs,zs,j,ws,m,r,own,key,bare,next)))))

# A negative key has no row and goes straight to the search.
def signed(+b: Bool,+child: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ls: W.Locals,+m: Nat,-r: C.Reply,+length: K.Count(a,zs),
           +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+key: {W.get(ls,1n) == W.Long{j} : W.Slot},+bare: {W.shared(ls) == W.BaseLocals{} : W.Locals},
           next: Below(child,a,xs,zs,j,m,r)) ->
  M.Meets(inner(child),W.If32{X.field(0n,3n),X.no(),second()},M.run(ls,zs,flag(b)),m,1n+S.rows(xs),R.owner(a,xs),j,
    Bool.pick(C.Reply,b,Bool.pick(C.Reply,Nat.is_lt(j,S.rows(zs)),Bool.pick(C.Reply,Q.encoded(S.row_at(zs,j)),C.Width{10n,zs},r),C.Failed{}),r)):
  match b:
    case False{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e = inner(child)
      +f : M.Outer = M.Inside{second(),e}
      M.right(e,X.field(0n,3n),X.no(),second(),ls,zs,m,n,p,j,r,
        M.right(e,X.field(80n,1n),X.no(),X.unless(ten()),ls,zs,m,n,p,j,r,decided(False{},child,a,xs,zs,j,ls,m,r,own,key,bare,next)))
    case True{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +e = inner(child)
      +f : M.Outer = M.Inside{second(),e}
      -u = Bool.pick(C.Reply,Bool.and(three(j,zs),one(j,zs)),C.Width{10n,zs},r)
      -v = Bool.pick(C.Reply,Nat.is_lt(j,S.rows(zs)),u,C.Failed{})
      +ws = typed(p,ls)
      M.left(e,X.field(0n,3n),X.no(),second(),ls,zs,m,n,p,j,v,
        load(f,Y.Sort{},equals(3n),a,xs,zs,j,ls,m,n,u,own,key,length,
          +ok => Y.word(f,Y.Sort{},equals(3n),a,xs,zs,j,ws,Y.Bare{},m,n,j,u,
            encoded(three(j,zs),child,a,xs,zs,j,ws,m,r,length,own,key,bare,ok,next))))

def positive() -> W.Code:
  X.number(0n,W.Step{W.GeS64{},W.End{}})

def final(v: M.View) -> W.Flow:
  match v:
    case M.Seen{_}: W.Trap{}
    case M.Final{f}: f

def closed(+c: W.Code,+f: W.Flow,+m: Nat,+n: Nat,+p: W.Slot,+j: Nat,+r: C.Reply,ok: M.Meets(M.Answer{},c,f,m,n,p,j,r)) ->
  {R.finish(W.limited(c,f,m,n)) == RL.end(r) : W.Flow}:
  %ok : {final(M.Final{R.finish(W.limited(c,f,m,n))}) == final(_) : W.Flow}
  {==}

# The arguments can arrive in either order.
def ran(+child: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+ws: W.Locals,+m: Nat,+sub: S.Schedule,+length: K.Count(a,zs),
        own: {W.get(ws,0n) == R.owner(a,xs) : W.Slot},key: {W.get(ws,1n) == W.Long{j} : W.Slot},bare: {W.shared(ws) == W.BaseLocals{} : W.Locals},
        count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs))) ->
  {R.finish(W.limited(X.helper(child),M.run(ws,zs,W.EmptyStack{}),m,1n+S.rows(xs))) == RL.end(Q.component(zs,j,T.child(sub,m,xs)(zs,j))) : W.Flow}:
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e = inner(child)
  +c = T.child(sub,m,xs)(zs,j)
  +v = Q.component(zs,j,c)
  +own = own
  +key = key
  +bare = bare
  +tests : W.Code = W.If32{X.field(0n,3n),X.no(),second()}
  closed(X.helper(child),M.run(ws,zs,W.EmptyStack{}),m,n,p,j,v,
    M.enter(M.Answer{},W.Block{X.component(),passes(child)},last(),ws,zs,m,n,p,j,v,
      M.enter(outer(),X.component(),passes(child),ws,zs,m,n,p,j,v,
        Y.got(e,1n,X.number(0n,W.Step{W.GeS64{},tests}),ws,zs,W.EmptyStack{},W.Long{j},m,n,p,j,v,key,{==},
          M.then(e,J.prefix(positive()),tests,M.run(ws,zs,W.Push{W.Long{j},W.EmptyStack{}}),M.run(ws,zs,flag(D.nonnegative(j))),m,n,p,j,v,{==},
            signed(D.nonnegative(j),child,a,xs,zs,j,ws,m,c,length,own,key,bare,
              +vs => +own => +key => +bare => searched(child,a,xs,zs,j,vs,m,T.child(sub,m,xs),length,own,key,bare,count,reply)))))))

def answers(+child: W.Code,+a: R.ABI,+xs: U.Rows(),+m: Nat,+sub: S.Schedule,
            count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs))) ->
  T.Answers(X.helper(child),a,xs,m,+zs => +j => Q.component(zs,j,T.child(sub,m,xs)(zs,j))):
  +zs => +j => +ls => +bare => +length =>
    ran(child,a,xs,zs,j,P.params(False{},R.owner(a,xs),j,ls),m,sub,length,{==},{==},bare,count,reply)
