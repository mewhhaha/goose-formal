import Base
import ./CodeJoin.bend as J
import ./CodeSplit.bend as A
import ./FrameLinked.bend as B
import ./FrameMeets.bend as M
import ./FrameRows.bend as FR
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
import ./TailCode.bend as C2
import ./TailReply.bend as TR
import ./TailRule.bend as U
import ./Target.bend as G
import ./Wasm.bend as W

# What the kit is tied to. The tail search needs its own kit below it.
def Linked(+a: R.ABI,+xs: U.Rows(),+k: B.Kit) -> Data:
  {k == B.kit(1n+S.rows(R.initial(a)),S.rows(xs)) : B.Kit}

def is_rest(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,ok: Linked(a,xs,k)) -> K.Linked(a,xs,B.rest(k)):
  %Equal.sym(B.Kit,k,B.kit(1n+S.rows(R.initial(a)),S.rows(xs)),ok) : K.Linked(a,xs,B.rest(_))
  {==}

# The code behind the loop of an enum adds the payload offset of the type,
# and a pointer when the payload owns a region. Local 3 gets the answer.
def outside(+d: Nat) -> M.Outer:
  M.Inside{X.sized(W.End{}),T.nest(1n+d)}

def offset(+zs: U.Rows(),+i: Nat) -> Nat:
  S.cell(S.row_at(zs,i),11n)

# Local 3 changes and the size of the variants stays in local 4.
def answered(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+v: Nat,+ls: W.Locals,ok: T.Kept(a,xs,i,w,4n,ls)) -> T.Kept(a,xs,i,v,3n,W.SetAt{3n,W.Long{v},ls}):
  %ok : {T.put(v,T.regs(4n,ls)) == T.put(v,_) : T.Regs}
  {==}

def eighth() -> W.Code:
  X.get(3n,X.number(8n,X.keep()))

def eight(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: T.Kept(a,xs,i,w,3n,ls)) ->
  {F.path(W.limited(eighth(),M.run(ls,zs,W.EmptyStack{}),m,n)) == M.run(W.SetAt{3n,W.Long{S.sum(64n,w,8n)},ls},zs,W.EmptyStack{}) : W.Flow}:
  +want = M.run(W.SetAt{3n,W.Long{S.sum(64n,w,8n)},ls},zs,W.EmptyStack{})
  %Equal.sym(W.Slot,W.get(ls,3n),W.Long{w},T.is_acc(a,xs,i,w,3n,ls,kept)) :
    {F.path(W.limited(X.number(8n,X.keep()),W.push(_,ls,W.EmptyStack{},R.state(zs)),m,n)) == want : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),R.owner(a,xs),T.is_own(a,xs,i,w,3n,ls,kept)) :
    {F.path(T.last(W.add64(w,8n,_,ls,W.EmptyStack{},R.state(zs)),m,n)) == want : W.Flow}
  {==}

def tested() -> W.Code:
  X.number(0n,W.Step{W.LeS64{},W.Step{W.BrIf{0n},W.End{}}})

def test(+u: Nat,+ls: W.Locals,+zs: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(tested(),M.run(ls,zs,W.Push{W.Long{u},W.EmptyStack{}}),m,n)) == M.leave(Cmp.is_le(Z.compare(u,0n)),ls,zs) : W.Flow}:
  {==}

def closes(+d: Nat,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: T.Kept(a,xs,i,w,3n,ls)) ->
  M.Meets(outside(d),X.out(1n),M.run(ls,zs,W.EmptyStack{}),m,n,R.owner(a,xs),i,C.Width{w,zs}):
  T.exits(W.End{},X.sized(W.End{}),d,a,xs,zs,i,w,ls,m,n,kept)

def adds(+s: Cmp,+d: Nat,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: T.Kept(a,xs,i,w,3n,ls)) ->
  M.Meets(M.Inside{X.out(1n),outside(d)},eighth(),M.leave(Cmp.is_le(s),ls,zs),m,n,R.owner(a,xs),i,
    Bool.pick(C.Reply,Cmp.is_gt(s),Q.plus(S.Modulo{m},w,8n,zs),C.Width{w,zs})):
  match s:
    case LT{}:
      +p = R.owner(a,xs)
      +o = outside(d)
      M.out(o,X.out(1n),eighth(),ls,zs,m,n,p,i,C.Width{w,zs},closes(d,a,xs,zs,i,w,ls,m,n,kept))
    case EQ{}:
      +p = R.owner(a,xs)
      +o = outside(d)
      M.out(o,X.out(1n),eighth(),ls,zs,m,n,p,i,C.Width{w,zs},closes(d,a,xs,zs,i,w,ls,m,n,kept))
    case GT{}:
      +p = R.owner(a,xs)
      +o = outside(d)
      +v = S.sum(64n,w,8n)
      +ws : W.Locals = W.SetAt{3n,W.Long{v},ls}
      M.then(M.Inside{X.out(1n),o},J.prefix(eighth()),W.End{},M.run(ls,zs,W.EmptyStack{}),M.run(ws,zs,W.EmptyStack{}),m,n,p,i,C.Width{v,zs},eight(a,xs,zs,i,w,ls,m,n,kept),
        M.ends(o,X.out(1n),ws,zs,m,n,p,i,C.Width{v,zs},closes(d,a,xs,zs,i,v,ws,m,n,T.three(a,xs,i,w,v,ls,kept))))

def bound(+r: C.Reply,+p: S.Policy,+w: Nat) ->
  {M.bind(r,+u => +zs => Bool.pick(C.Reply,Cmp.is_gt(Z.compare(u,0n)),Q.plus(p,w,8n,zs),C.Width{w,zs})) == Q.region(p,w,r) : C.Reply}:
  match r:
    case C.Failed{}: {==}
    case C.Width{u,zs}: {==}

def held(+n: Nat,+r: C.Reply,ok: FR.Kept(n,r)) -> M.Held(n,r):
  match r:
    case C.Failed{}: Unit{}
    case C.Width{w,zs}: ok

def widths(+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+j: Nat,+m: Nat,length: K.Count(a,zs)) -> M.Held(S.rows(R.initial(a)),Q.width(K.mode(m),xs,zs,j)):
  %length : M.Held(_,Q.width(K.mode(m),xs,zs,j))
  held(S.rows(zs),Q.width(K.mode(m),xs,zs,j),FR.width(K.mode(m),xs,zs,j))

def regions(+a: R.ABI,+xs: U.Rows(),+k: B.Kit,+same: Linked(a,xs,k),+m: Nat) -> T.Answers(C2.region(B.rest(k)),a,xs,m,+zs => +j => Q.width(K.mode(m),xs,zs,j)):
  +zs => +j => +ls => +bare => +length => TR.region(a,xs,B.rest(k),is_rest(a,xs,k,same),zs,j,m,ls,length)

def region(+k: B.Kit,+d: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+same: Linked(a,xs,k),+length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls)) ->
  M.Meets(M.Inside{X.out(1n),outside(d)},X.region(C2.region(B.rest(k))),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.region(S.Modulo{m},w,Q.width(K.mode(m),xs,ys,i))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +e : M.Outer = M.Inside{X.out(1n),outside(d)}
  +code = C2.region(B.rest(k))
  +r = Q.width(K.mode(m),xs,ys,i)
  +rest : W.Code = J.emit(J.prefix(tested()),eighth())
  +call = X.ask(G.cc_region_width_index(),code,rest)
  -f : T.More() = +u => +zs => Bool.pick(C.Reply,Cmp.is_gt(Z.compare(u,0n)),Q.plus(S.Modulo{m},w,8n,zs),C.Width{w,zs})
  -v = M.bind(r,f)
  +own = T.is_own(a,xs,i,w,3n,ls,kept)
  %bound(r,S.Modulo{m},w) : M.Meets(e,X.region(code),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  Y.got(e,0n,X.get(1n,call),ls,ys,W.EmptyStack{},p,m,n,p,i,v,own,{==},
    Y.got(e,1n,call,ls,ys,W.Push{p,W.EmptyStack{}},W.Long{i},m,n,p,i,v,T.is_key(a,xs,i,w,3n,ls,kept),{==},
      M.asked(e,G.cc_region_width_index(),code,rest,a,xs,ys,i,ls,W.EmptyStack{},r,f,m,n,i,widths(a,xs,ys,i,m,length),
        regions(a,xs,k,same,m)(ys,i,W.shared(ls),T.alone(ls,T.is_base(a,xs,i,w,3n,ls,kept)),length),
        +u => +zs => +length => M.then(e,J.prefix(tested()),eighth(),M.run(ls,zs,W.Push{W.Long{u},W.EmptyStack{}}),M.leave(Cmp.is_le(Z.compare(u,0n)),ls,zs),m,n,p,i,f(u,zs),
          test(u,ls,zs,m,n),adds(Z.compare(u,0n),d,a,xs,zs,i,w,ls,m,n,kept)))))

def present(+b: Bool,+r: C.Reply,ok: {b == True{} : Bool}) -> {Bool.pick(C.Reply,b,r,C.Failed{}) == r : C.Reply}:
  %Equal.sym(Bool,b,True{},ok) : {Bool.pick(C.Reply,_,r,C.Failed{}) == r : C.Reply}
  {==}

def smaller(+a: R.ABI,+ys: U.Rows(),+i: Nat,length: K.Count(a,ys),here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) -> {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(ys),S.rows(R.initial(a)),length) : {Nat.is_lt(i,_) == True{} : Bool}
  here

def payload(+k: B.Kit,+d: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+same: Linked(a,xs,k),+length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,4n,ls),
            here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  M.Meets(outside(d),X.payload(C2.region(B.rest(k))),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,Q.payload(K.mode(m),xs,i,C.Width{w,ys})):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +o = outside(d)
  +z = offset(ys,i)
  +v = S.sum(64n,z,w)
  +ws : W.Locals = W.SetAt{3n,W.Long{v},ls}
  +code = X.region(C2.region(B.rest(k)))
  +last : W.Code = W.Block{code,X.out(1n)}
  +rest = X.get(4n,X.add(X.set(3n,last)))
  +r = Q.region(S.Modulo{m},v,Q.width(K.mode(m),xs,ys,i))
  +one : W.Stack = W.Push{W.Long{z},W.EmptyStack{}}
  %Equal.sym(C.Reply,Q.payload(K.mode(m),xs,i,C.Width{w,ys}),r,present(Nat.is_lt(i,S.rows(ys)),r,smaller(a,ys,i,length,here))) :
    M.Meets(o,X.payload(C2.region(B.rest(k))),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  Y.got(o,7n,X.word(X.Types{},88n,rest),ls,ys,W.EmptyStack{},Y.place(X.Types{},p,i),m,n,p,i,r,T.is_row(a,xs,i,w,4n,ls,kept),{==},
    Y.word(o,Y.Length{},rest,a,xs,ys,i,ls,Y.Bare{},m,n,i,r,
      Y.got(o,4n,X.add(X.set(3n,last)),ls,ys,one,W.Long{w},m,n,p,i,r,T.is_acc(a,xs,i,w,4n,ls,kept),{==},
        M.then(o,J.prefix(X.keep()),last,M.run(ls,ys,T.pair(w,z)),M.run(ws,ys,W.EmptyStack{}),m,n,p,i,r,T.summed(a,xs,ys,w,z,ls,m,n,T.is_own(a,xs,i,w,4n,ls,kept)),
          M.enter(o,code,X.out(1n),ws,ys,m,n,p,i,r,region(k,d,a,xs,ys,i,v,ws,m,same,length,answered(a,xs,i,w,v,ls,kept)))))))

# The variants. The largest payload stays in local 4.
def turned(+s: Cmp,+b: Bool,+act: Bool,+c: C.Reply,+w: Nat,+ys: U.Rows(),+row: List<&2,Nat>,-rest: Q.Rest()) ->
  {Bool.pick(C.Reply,Cmp.is_ge(s),Bool.pick(C.Reply,b,RR.onward(Bool.pick(C.Reply,act,Q.largest(w,c),C.Width{w,ys}),row,rest),C.Failed{}),C.Width{w,ys}) ==
   Bool.pick(C.Reply,Cmp.is_lt(s),C.Width{w,ys},Bool.pick(C.Reply,b,Bool.pick(C.Reply,act,
     M.bind(c,+u => +zs => rest(zs,D.At{D.wide(row,6n)},RR.maximum(w,u))),rest(ys,D.At{D.wide(row,6n)},w)),C.Failed{})) : C.Reply}:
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

def paying(+k: B.Kit,d: Nat) -> M.Outer:
  M.Inside{W.End{},M.Inside{X.payload(C2.region(B.rest(k))),outside(d)}}

def leaves(+c: W.Code,+k: B.Kit,+d: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+same: Linked(a,xs,k),+length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,4n,ls),
           here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool}) ->
  M.Meets(paying(k,d),c,W.Jump{1n,ls,R.state(ys)},m,1n+S.rows(xs),R.owner(a,xs),i,Q.payload(K.mode(m),xs,i,C.Width{w,ys})):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +t = X.payload(C2.region(B.rest(k)))
  +r = Q.payload(K.mode(m),xs,i,C.Width{w,ys})
  M.up(M.Inside{t,outside(d)},W.End{},c,0n,ls,ys,m,n,p,i,r,M.out(outside(d),t,W.End{},ls,ys,m,n,p,i,r,payload(k,d,a,xs,ys,i,w,ls,m,same,length,kept,here)))

def second() -> W.Immediate:
  W.Groups{82n,2n}

def noded(+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,Y.grid(X.Nodes{},p),Y.tabled(X.Nodes{},X.Nine{},p,ls)}

def ready(+p: W.Slot,+l: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Long{Y.wide(l)},noded(p,ls)}

def onward(+o: M.Outer,+next: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+l: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
           +own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},+length: K.Count(a,ys),+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},+ok: {O.bound(l,xs) == True{} : Bool},
           go: M.Meets(o,next,M.run(W.SetAt{8n,W.Full32{Y.link(Y.Next{},xs,Y.wide(l))},ready(R.owner(a,xs),l,ls)},ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.after_variant(X.onward(next)),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  +step = X.set(8n,X.onward(next))
  +load = X.half(X.Nodes{},32n,step)
  +code = X.linked(X.Nodes{},5n,6n,8n,second(),load)
  Y.table(o,X.Nodes{},X.Nine{},second(),X.set(5n,code),a,xs,ys,ls,Y.Bare{},m,n,i,r,own,
    Y.passed(o,code,M.run(noded(p,ls),ys,W.EmptyStack{}),m,n,p,i,r,O.bound(l,xs),ok,
      Y.linked(o,X.Nodes{},5n,6n,8n,second(),load,a,xs,ys,l,noded(p,ls),Y.Bare{},m,n,i,r,length,cur,{==},{==},
        +ok => Y.half(o,Y.Next{},step,a,xs,ys,Y.wide(l),ready(p,l,ls),Y.Bare{},m,n,i,r,go))))

def compared() -> W.Code:
  X.get(5n,X.get(4n,W.Step{W.LeS64{},W.Step{W.BrIf{0n},W.End{}}}))

def compare(+u: Nat,+w: Nat,+zs: U.Rows(),+ls: W.Locals,+m: Nat,+n: Nat,acc: {W.get(ls,4n) == W.Long{w} : W.Slot}) ->
  {F.path(W.limited(compared(),M.run(W.SetAt{5n,W.Long{u},ls},zs,W.EmptyStack{}),m,n)) == M.leave(Cmp.is_le(Z.compare(u,w)),W.SetAt{5n,W.Long{u},ls},zs) : W.Flow}:
  +ws : W.Locals = W.SetAt{5n,W.Long{u},ls}
  %Equal.sym(W.Slot,W.get(ls,4n),W.Long{w},acc) :
    {F.path(W.limited(W.Step{W.LeS64{},W.Step{W.BrIf{0n},W.End{}}},W.push(_,ws,W.Push{W.Long{u},W.EmptyStack{}},R.state(zs)),m,n)) == M.leave(Cmp.is_le(Z.compare(u,w)),ws,zs) : W.Flow}
  {==}

def Next(-o: M.Outer,-t: W.Code,-a: R.ABI,-xs: U.Rows(),-zs: U.Rows(),-i: Nat,-l: Nat,-m: Nat,-k: @+v: Nat -> C.Reply) -> Type:
  @+v: Nat -> @+ls: W.Locals -> @+kept: T.Kept(a,xs,i,v,4n,ls) -> @+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot} ->
    M.Meets(o,t,M.run(ls,zs,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,k(v))

# The larger of the two sizes stays.
def larger(+s: Cmp,+o: M.Outer,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+zs: U.Rows(),+i: Nat,+l: Nat,+u: Nat,+w: Nat,+ls: W.Locals,+m: Nat,-k: @+v: Nat -> C.Reply,
           +kept: T.Kept(a,xs,i,w,4n,ls),+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot},next: Next(o,t,a,xs,zs,i,l,m,k)) ->
  M.Meets(M.Inside{t,o},X.get(5n,X.set(4n,W.End{})),M.leave(Cmp.is_le(s),W.SetAt{5n,W.Long{u},ls},zs),m,1n+S.rows(xs),R.owner(a,xs),i,k(Bool.pick(Nat,Cmp.is_gt(s),u,w))):
  match s:
    case LT{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +c = X.get(5n,X.set(4n,W.End{}))
      +ws : W.Locals = W.SetAt{5n,W.Long{u},ls}
      M.out(o,t,c,ws,zs,m,n,p,i,k(w),next(w,ws,kept,cur))
    case EQ{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +c = X.get(5n,X.set(4n,W.End{}))
      +ws : W.Locals = W.SetAt{5n,W.Long{u},ls}
      M.out(o,t,c,ws,zs,m,n,p,i,k(w),next(w,ws,kept,cur))
    case GT{}:
      +p = R.owner(a,xs)
      +n : Nat = 1n+S.rows(xs)
      +c = X.get(5n,X.set(4n,W.End{}))
      +ws : W.Locals = W.SetAt{5n,W.Long{u},ls}
      M.ends(o,t,W.SetAt{4n,W.Long{u},ws},zs,m,n,p,i,k(u),next(u,W.SetAt{4n,W.Long{u},ws},T.four(a,xs,i,w,u,ws,kept),cur))

def Walk(+s: S.Schedule,+c: W.Code,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Type:
  @+d: Nat -> @+l: Nat -> @+w: Nat -> @+ys: U.Rows() -> @+ls: W.Locals -> @+length: K.Count(a,ys) -> @+kept: T.Kept(a,xs,i,w,4n,ls) ->
    @+cur: {W.get(ls,8n) == W.Full32{l} : W.Slot} -> @+here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} ->
      M.Meets(paying(k,d),c,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,Q.payload(K.mode(m),xs,i,Q.run(s,K.mode(m),Q.Payloads{},xs,ys,D.At{Y.wide(l)},w)))

def first() -> W.Immediate:
  W.Groups{81n,2n}

# The payload code runs behind both ends of a visit.
def spread(+s: Bool,+b: Bool,+c: C.Reply,-w: C.Reply,-f: T.More(),-g: @+r: C.Reply -> C.Reply,none: {g(C.Failed{}) == C.Failed{} : C.Reply}) ->
  {g(Bool.pick(C.Reply,s,w,Bool.pick(C.Reply,b,M.bind(c,f),C.Failed{}))) == Bool.pick(C.Reply,s,g(w),Bool.pick(C.Reply,b,M.bind(c,+u => +zs => g(f(u,zs))),C.Failed{})) : C.Reply}:
  match s b c:
    case True{} _ _: {==}
    case False{} False{} _: none
    case False{} True{} C.Failed{}: none
    case False{} True{} C.Width{u,zs}: {==}

# The rule of one visit, in the order of the compiled tests.
def split(+sub: S.Schedule,+rest: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+w: Nat,+m: Nat) ->
  {Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,D.At{j},w) ==
   Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     M.bind(T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => T.later(rest,m,Q.Payloads{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},RR.maximum(w,u))),C.Failed{})) : C.Reply}:
  %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,D.At{j},w),T.opened(K.mode(m),Q.Payloads{},sub,rest,xs,ys,j,w),
      T.opens(K.mode(m),Q.Payloads{},sub,rest,xs,ys,j,w)) :
    {_ == Bool.pick(C.Reply,Cmp.is_lt(Z.compare(j,0n)),C.Width{w,ys},Bool.pick(C.Reply,Nat.is_lt(j,S.rows(xs)),
     M.bind(T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),+u => +zs => T.later(rest,m,Q.Payloads{},xs)(zs,D.At{D.wide(S.row_at(xs,j),6n)},RR.maximum(w,u))),C.Failed{})) : C.Reply}
  turned(Z.compare(j,0n),Nat.is_lt(j,S.rows(xs)),True{},T.child(sub,m,xs)(ys,D.wide(S.row_at(xs,j),10n)),w,ys,S.row_at(xs,j),T.later(rest,m,Q.Payloads{},xs))

def visit(+sub: S.Schedule,+rest: S.Schedule,+child: W.Code,+next: W.Code,+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat,+same: Linked(a,xs,k),
          count: T.Counts(a,T.child(sub,m,xs)),reply: T.Answers(child,a,xs,m,T.child(sub,m,xs)),
          go: Walk(rest,next,k,a,xs,i,m)) -> Walk(S.Visit{sub,rest},X.variant_turn(child,X.onward(next)),k,a,xs,i,m):
  +d => +l => +w => +ys => +ls => +length => +kept => +cur => +here =>
    +p = R.owner(a,xs)
    +n : Nat = 1n+S.rows(xs)
    +e = paying(k,d)
    +j = Y.wide(l)
    +row = S.row_at(xs,j)
    +sign = Z.compare(j,0n)
    +key = D.wide(row,10n)
    +tail = D.wide(row,6n)
    +c = T.child(sub,m,xs)(ys,key)
    -end : @+r: C.Reply -> C.Reply = +r => Q.payload(K.mode(m),xs,i,r)
    -from : @+zs: U.Rows() -> @+v: Nat -> C.Reply = +zs => +v => Q.run(rest,K.mode(m),Q.Payloads{},xs,zs,D.At{tail},v)
    -more : T.More() = +u => +zs => end(from(zs,RR.maximum(w,u)))
    -mid = M.bind(c,more)
    -late = Bool.pick(C.Reply,O.bound(l,xs),mid,C.Failed{})
    +t = X.after_variant(X.onward(next))
    +all = X.set(5n,X.variant_field(X.onward(next)))
    +call = X.widen(X.ask(G.cc_frame_size_index(),child,all))
    +half = X.half(X.Nodes{},48n,call)
    +code = X.linked(X.Nodes{},5n,6n,8n,first(),half)
    +load = X.table(X.Nodes{},X.Nine{},first(),X.set(5n,code))
    +body = X.get(0n,load)
    +f = M.run(ls,ys,W.EmptyStack{})
    +link : Nat = Y.link(Y.Next{},xs,j)
    +ws = ready(p,l,ls)
    +own = T.is_own(a,xs,i,w,4n,ls,kept)
    +one : W.Stack = W.Push{p,W.EmptyStack{}}
    %Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,D.At{j},w),
      Bool.pick(C.Reply,Cmp.is_lt(sign),C.Width{w,ys},Bool.pick(C.Reply,O.bound(l,xs),M.bind(c,+u => +zs => from(zs,RR.maximum(w,u))),C.Failed{})),
      split(sub,rest,xs,ys,j,w,m)) :
      M.Meets(e,X.variant_turn(child,X.onward(next)),f,m,n,p,i,Q.payload(K.mode(m),xs,i,_))
    %Equal.sym(C.Reply,end(Bool.pick(C.Reply,Cmp.is_lt(sign),C.Width{w,ys},Bool.pick(C.Reply,O.bound(l,xs),M.bind(c,+u => +zs => from(zs,RR.maximum(w,u))),C.Failed{}))),
      Bool.pick(C.Reply,Cmp.is_lt(sign),end(C.Width{w,ys}),late),
      spread(Cmp.is_lt(sign),O.bound(l,xs),c,C.Width{w,ys},+u => +zs => from(zs,RR.maximum(w,u)),end,{==})) :
      M.Meets(e,X.variant_turn(child,X.onward(next)),f,m,n,p,i,_)
    M.then(e,J.prefix(T.head()),body,f,T.quit(Cmp.is_lt(sign),ls,ys),m,n,p,i,Bool.pick(C.Reply,Cmp.is_lt(sign),end(C.Width{w,ys}),late),T.ended(l,ys,ls,m,n,cur),
      M.pick(e,body,Cmp.is_lt(sign),W.Jump{1n,ls,R.state(ys)},f,m,n,p,i,end(C.Width{w,ys}),late,
        leaves(body,k,d,a,xs,ys,i,w,ls,m,same,length,kept,here),
        Y.got(e,0n,load,ls,ys,W.EmptyStack{},p,m,n,p,i,late,own,{==},
          Y.table(e,X.Nodes{},X.Nine{},first(),X.set(5n,code),a,xs,ys,ls,Y.Kept{},m,n,i,late,own,
            Y.linked(e,X.Nodes{},5n,6n,8n,first(),half,a,xs,ys,l,noded(p,ls),Y.Kept{},m,n,i,mid,length,cur,{==},{==},
              +ok => Y.half(e,Y.Typed{},call,a,xs,ys,j,ws,Y.Kept{},m,n,i,mid,
                M.asked(e,G.cc_frame_size_index(),child,all,a,xs,ys,key,ws,W.EmptyStack{},T.child(sub,m,xs)(ys,key),more,m,n,i,count(ys,key,length),
                  reply(ys,key,W.shared(ws),T.alone(ws,T.is_base(a,xs,i,w,4n,ls,kept)),length),
                  +u => +zs => +length => M.enter(e,X.larger(),t,W.SetAt{5n,W.Long{u},ws},zs,m,n,p,i,more(u,zs),
                    M.then(M.Inside{t,e},J.prefix(compared()),X.get(5n,X.set(4n,W.End{})),M.run(W.SetAt{5n,W.Long{u},ws},zs,W.EmptyStack{}),
                      M.leave(Cmp.is_le(Z.compare(u,w)),W.SetAt{5n,W.Long{u},ws},zs),m,n,p,i,more(u,zs),
                      compare(u,w,zs,ws,m,n,T.is_acc(a,xs,i,w,4n,ls,kept)),
                      larger(Z.compare(u,w),e,t,a,xs,zs,i,l,u,w,ws,m,+v => end(from(zs,v)),kept,cur,
                        +v => +vs => +kept => +cur => onward(e,next,a,xs,zs,i,l,vs,m,n,end(from(zs,v)),T.is_own(a,xs,i,v,4n,vs,kept),length,cur,ok,
                          go(d,link,v,zs,W.SetAt{8n,W.Full32{link},ready(p,l,vs)},length,kept,{==},here))))))))))))

def stop(+k: B.Kit,+a: R.ABI,+xs: U.Rows(),+i: Nat,+m: Nat) -> Walk(S.Exhausted{},W.exhausted(),k,a,xs,i,m):
  +d => +l => +w => +ys => +ls => +length => +kept => +cur => +here => M.stuck(paying(k,d),ls,ys,m,1n+S.rows(xs),R.owner(a,xs),i)
