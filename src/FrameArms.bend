import Base
import ./CodeJoin.bend as J
import ./FrameEnum.bend as E
import ./FrameItems.bend as I
import ./FrameLinked.bend as B
import ./FrameMeets.bend as M
import ./FrameRows.bend as FR
import ./FrameRule.bend as Q
import ./FrameSteps.bend as Y
import ./FrameText.bend as X
import ./FrameTrade.bend as V
import ./FrameTurns.bend as T
import ./RegionCache.bend as C
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeReturn.bend as R
import ./TailCall.bend as K
import ./TailCode.bend as C2
import ./TailRule.bend as U
import ./Wasm.bend as W

# The last branches of the search: a record, a tuple, an enum, and every
# other type with its stored size. A failed test runs the next branch.
def kind_of(+ys: U.Rows(),+i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),0n)

def decl_of(+ys: U.Rows(),+i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),3n)

def size_of(+ys: U.Rows(),+i: Nat) -> Nat:
  S.cell(S.row_at(ys,i),7n)

def negated(+s: Cmp) -> {Cmp.is_lt(s) == Bool.not(Cmp.is_ge(s)) : Bool}:
  match s:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def differs(k: Nat) -> W.Code:
  X.number(k,W.Step{W.Ne64{},W.Step{W.BrIf{0n},W.End{}}})

def differ(+v: Nat,+k: Nat,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(differs(k),M.run(ls,ys,W.Push{W.Long{v},W.EmptyStack{}}),m,n)) == M.leave(Bool.not(Nat.is_eq(v,k)),ls,ys) : W.Flow}:
  {==}

def kind(+o: M.Outer,+x: W.Code,+k: Nat,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-u: C.Reply,-v: C.Reply,
         row: {W.get(ls,7n) == Y.place(X.Types{},R.owner(a,xs),i) : W.Slot},
         yes: M.Meets(M.Inside{x,o},t,M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,u),no: M.Meets(o,x,M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,v)) ->
  M.Meets(M.Inside{x,o},X.kind(k,t),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_eq(kind_of(ys,i),k),u,v)):
  +p = R.owner(a,xs)
  +e : M.Outer = M.Inside{x,o}
  +c = kind_of(ys,i)
  -r = Bool.pick(C.Reply,Nat.is_eq(c,k),u,v)
  +rest = J.emit(J.prefix(differs(k)),t)
  Y.got(e,7n,X.word(X.Types{},0n,rest),ls,ys,W.EmptyStack{},Y.place(X.Types{},p,i),m,n,p,i,r,row,{==},
    Y.word(e,Y.Sort{},rest,a,xs,ys,i,ls,Y.Bare{},m,n,i,r,
      M.then(e,J.prefix(differs(k)),t,M.run(ls,ys,W.Push{W.Long{c},W.EmptyStack{}}),M.leave(Bool.not(Nat.is_eq(c,k)),ls,ys),m,n,p,i,r,differ(c,k,ls,ys,m,n),
        T.skip(Nat.is_eq(c,k),o,x,t,ls,ys,m,n,p,i,u,v,yes,no))))

def negative() -> W.Code:
  X.number(0n,W.Step{W.LtS64{},W.Step{W.BrIf{0n},W.End{}}})

def refused(+v: Nat,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat) ->
  {F.path(W.limited(negative(),M.run(ls,ys,W.Push{W.Long{v},W.EmptyStack{}}),m,n)) == M.leave(Bool.not(D.nonnegative(v)),ls,ys) : W.Flow}:
  %negated(Z.compare(v,0n)) : {F.path(W.limited(negative(),M.run(ls,ys,W.Push{W.Long{v},W.EmptyStack{}}),m,n)) == M.leave(_,ls,ys) : W.Flow}
  {==}

def declared(+o: M.Outer,+x: W.Code,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-u: C.Reply,-v: C.Reply,
             row: {W.get(ls,7n) == Y.place(X.Types{},R.owner(a,xs),i) : W.Slot},
             yes: M.Meets(M.Inside{x,o},t,M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,u),no: M.Meets(o,x,M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,v)) ->
  M.Meets(M.Inside{x,o},X.declared(t),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,D.nonnegative(decl_of(ys,i)),u,v)):
  +p = R.owner(a,xs)
  +e : M.Outer = M.Inside{x,o}
  +c = decl_of(ys,i)
  -r = Bool.pick(C.Reply,D.nonnegative(c),u,v)
  +rest = J.emit(J.prefix(negative()),t)
  Y.got(e,7n,X.word(X.Types{},24n,rest),ls,ys,W.EmptyStack{},Y.place(X.Types{},p,i),m,n,p,i,r,row,{==},
    Y.word(e,Y.Decl{},rest,a,xs,ys,i,ls,Y.Bare{},m,n,i,r,
      M.then(e,J.prefix(negative()),t,M.run(ls,ys,W.Push{W.Long{c},W.EmptyStack{}}),M.leave(Bool.not(D.nonnegative(c)),ls,ys),m,n,p,i,r,refused(c,ls,ys,m,n),
        T.skip(D.nonnegative(c),o,x,t,ls,ys,m,n,p,i,u,v,yes,no))))

# The stored size of the type, in local 3.
def sized(+o: M.Outer,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
          row: {W.get(ls,7n) == Y.place(X.Types{},R.owner(a,xs),i) : W.Slot},
          next: M.Meets(o,t,M.run(W.SetAt{3n,W.Long{size_of(ys,i)},ls},ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.sized(t),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r):
  +p = R.owner(a,xs)
  Y.got(o,7n,X.word(X.Types{},56n,X.set(3n,t)),ls,ys,W.EmptyStack{},Y.place(X.Types{},p,i),m,n,p,i,r,row,{==},
    Y.word(o,Y.Size{},X.set(3n,t),a,xs,ys,i,ls,Y.Bare{},m,n,i,r,next))

def fixed(+d: Nat,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,+n: Nat,+kept: T.Kept(a,xs,i,w,3n,ls)) ->
  M.Meets(T.nest(d),X.sized(W.End{}),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,C.Width{size_of(ys,i),ys}):
  +v = size_of(ys,i)
  sized(T.nest(d),W.End{},a,xs,ys,i,ls,m,n,C.Width{v,ys},T.is_row(a,xs,i,w,3n,ls,kept),
    T.settled(d,a,xs,ys,i,v,W.SetAt{3n,W.Long{v},ls},m,n,T.three(a,xs,i,w,v,ls,kept)))

# The first field of the declaration, for all three loops that have one.
def scanned(+x: Nat,+p: W.Slot,ls: W.Locals) -> W.Locals:
  W.SetAt{x,Y.grid(X.Nodes{},p),Y.tabled(X.Nodes{},X.Eight{},p,ls)}

def keyed(+x: Nat,+k: Nat,+p: W.Slot,+d: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{k,W.Long{d},scanned(x,p,ls)}

def started(+x: Nat,+k: Nat,+p: W.Slot,+d: Nat,+l: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.Full32{l},keyed(x,k,p,d,ls)}

def head(xs: U.Rows(),d: Nat) -> Nat:
  Y.link(Y.First{},xs,d)

def first(+o: M.Outer,+x: Nat,+k: Nat,+line: W.Immediate,+t: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,+n: Nat,-r: C.Reply,
          length: K.Count(a,ys),own: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},row: {W.get(scanned(x,R.owner(a,xs),ls),7n) == Y.place(X.Types{},R.owner(a,xs),i) : W.Slot},
          has: {W.get(keyed(x,k,R.owner(a,xs),decl_of(ys,i),ls),x) == Y.grid(X.Nodes{},R.owner(a,xs)) : W.Slot},
          key: {W.get(keyed(x,k,R.owner(a,xs),decl_of(ys,i),ls),k) == W.Long{decl_of(ys,i)} : W.Slot},
          next: M.Meets(o,t,M.run(started(x,k,R.owner(a,xs),decl_of(ys,i),head(xs,decl_of(ys,i)),ls),ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,r)) ->
  M.Meets(o,X.first(x,k,line,t),M.run(ls,ys,W.EmptyStack{}),m,n,R.owner(a,xs),i,Bool.pick(C.Reply,Nat.is_lt(decl_of(ys,i),S.rows(xs)),r,C.Failed{})):
  +p = R.owner(a,xs)
  +d = decl_of(ys,i)
  -v = Bool.pick(C.Reply,Nat.is_lt(d,S.rows(xs)),r,C.Failed{})
  +half = X.half(X.Nodes{},24n,X.set(8n,t))
  +code = X.tee(k,X.index(X.Nodes{},x,k,line,half))
  +load = X.word(X.Types{},24n,code)
  +ws = scanned(x,p,ls)
  Y.table(o,X.Nodes{},X.Eight{},line,X.set(x,X.get(7n,load)),a,xs,ys,ls,Y.Bare{},m,n,i,v,own,
    Y.got(o,7n,load,ws,ys,W.EmptyStack{},Y.place(X.Types{},p,i),m,n,p,i,v,row,{==},
      Y.word(o,Y.Decl{},code,a,xs,ys,i,ws,Y.Bare{},m,n,i,v,
        Y.index(o,X.Nodes{},x,k,line,half,a,xs,ys,d,keyed(x,k,p,d,ls),Y.Bare{},m,n,i,r,length,has,key,
          +ok => Y.half(o,Y.First{},X.set(8n,t),a,xs,ys,d,keyed(x,k,p,d,ls),Y.Bare{},m,n,i,r,next)))))

def begun(+b: Bool,+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+g: Q.Group,+xs: U.Rows(),+ys: U.Rows(),+j: Nat,+w: Nat) ->
  {Q.run(S.Visit{sub,rest},K.mode(m),g,xs,ys,Bool.pick(D.Cursor,b,D.At{j},D.Outside{}),w) ==
   Bool.pick(C.Reply,b,Q.run(S.Visit{sub,rest},K.mode(m),g,xs,ys,D.At{j},w),C.Failed{}) : C.Reply}:
  match b:
    case True{}: {==}
    case False{}: {==}

# The two blocks around a loop.
def looped(+x: W.Code,+d: Nat,+c: W.Code,+ls: W.Locals,+ys: U.Rows(),+m: Nat,+n: Nat,+p: W.Slot,+i: Nat,-r: C.Reply,
           ok: M.Meets(T.within(x,d),c,M.run(ls,ys,W.EmptyStack{}),m,n,p,i,r)) ->
  M.Meets(M.Inside{x,T.nest(1n+d)},X.looped(X.unwound(c),X.out(1n)),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,r):
  +o : M.Outer = M.Inside{x,T.nest(1n+d)}
  M.enter(o,X.unwound(c),X.out(1n),ls,ys,m,n,p,i,r,M.enter(M.Inside{X.out(1n),o},c,W.End{},ls,ys,m,n,p,i,r,ok))

def both(+x: Bool,+y: Bool,-u: C.Reply,-v: C.Reply) ->
  {Bool.pick(C.Reply,x,Bool.pick(C.Reply,y,u,v),v) == Bool.pick(C.Reply,Bool.and(x,y),u,v) : C.Reply}:
  match x:
    case True{}: {==}
    case False{}: {==}

def record(+sub: S.Schedule,+rest: S.Schedule,+x: W.Code,+d: Nat,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,-v: C.Reply,
           +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),walk: V.Walk(S.Visit{sub,rest},c,a,xs,i,m),
           +no: M.Meets(T.nest(1n+d),x,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,v)) ->
  M.Meets(M.Inside{x,T.nest(1n+d)},X.record(X.unwound(c)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,Bool.and(Nat.is_eq(kind_of(ys,i),8n),D.nonnegative(decl_of(ys,i))),
      Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,Q.declared(xs,decl_of(ys,i)),size_of(ys,i)),v)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +o = T.nest(1n+d)
  +e : M.Outer = M.Inside{x,o}
  +k = decl_of(ys,i)
  +z = size_of(ys,i)
  +j = D.wide(S.row_at(xs,k),4n)
  +ws : W.Locals = W.SetAt{3n,W.Long{z},ls}
  +vs = started(4n,5n,p,k,head(xs,k),ws)
  +loop = X.looped(X.unwound(c),X.out(1n))
  +walked = X.first(4n,5n,W.Groups{65n,2n},loop)
  -r = Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,D.At{j},z)
  -all = Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,Q.declared(xs,k),z)
  +row = T.is_row(a,xs,i,w,3n,ls,kept)
  %both(Nat.is_eq(kind_of(ys,i),8n),D.nonnegative(k),all,v) : M.Meets(e,X.record(X.unwound(c)),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  kind(o,x,8n,X.declared(X.sized(walked)),a,xs,ys,i,ls,m,n,Bool.pick(C.Reply,D.nonnegative(k),all,v),v,row,
    declared(o,x,X.sized(walked),a,xs,ys,i,ls,m,n,all,v,row,
      sized(e,walked,a,xs,ys,i,ls,m,n,all,row,
        (%Equal.sym(C.Reply,all,Bool.pick(C.Reply,Nat.is_lt(k,S.rows(xs)),r,C.Failed{}),begun(Nat.is_lt(k,S.rows(xs)),sub,rest,m,Q.Record{},xs,ys,j,z)) :
            M.Meets(e,walked,M.run(ws,ys,W.EmptyStack{}),m,n,p,i,_)
          first(e,4n,5n,W.Groups{65n,2n},loop,a,xs,ys,i,ws,m,n,r,length,T.is_own(a,xs,i,w,3n,ls,kept),row,{==},{==},
            looped(x,d,c,vs,ys,m,n,p,i,r,walk(x,d,head(xs,k),z,ys,vs,length,T.three(a,xs,i,w,z,ls,kept),{==}))))),no),no)

def tuple(+sub: S.Schedule,+rest: S.Schedule,+x: W.Code,+d: Nat,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,-v: C.Reply,
          +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,0n,3n,ls),walk: I.Walk(S.Visit{sub,rest},c,a,xs,i,m),
          no: M.Meets(T.nest(1n+d),x,M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,v)) ->
  M.Meets(M.Inside{x,T.nest(1n+d)},X.tuple(X.unwound(c)),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,Nat.is_eq(kind_of(ys,i),13n),Q.run(S.Visit{sub,rest},K.mode(m),Q.Items{},xs,ys,D.At{S.cell(S.row_at(ys,i),4n)},0n),v)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +o = T.nest(1n+d)
  +e : M.Outer = M.Inside{x,o}
  +j = S.cell(S.row_at(ys,i),4n)
  +ws : W.Locals = W.SetAt{4n,W.Long{j},ls}
  +loop = X.set(4n,X.looped(X.unwound(c),X.out(1n)))
  +load = X.word(X.Types{},32n,loop)
  -r = Q.run(S.Visit{sub,rest},K.mode(m),Q.Items{},xs,ys,D.At{j},0n)
  +row = T.is_row(a,xs,i,0n,3n,ls,kept)
  kind(o,x,13n,X.get(7n,load),a,xs,ys,i,ls,m,n,r,v,row,
    Y.got(e,7n,load,ls,ys,W.EmptyStack{},Y.place(X.Types{},p,i),m,n,p,i,r,row,{==},
      Y.word(e,Y.Head{},loop,a,xs,ys,i,ls,Y.Bare{},m,n,i,r,
        looped(x,d,c,ws,ys,m,n,p,i,r,walk(x,d,j,0n,ys,ws,length,kept,{==})))),no)

# The largest payload starts at zero in local 4.
def cleared(+a: R.ABI,+xs: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,ok: T.Kept(a,xs,i,w,3n,ls)) -> T.Kept(a,xs,i,0n,4n,W.SetAt{4n,W.Long{0n},ls}):
  %ok : {T.put(0n,T.regs(3n,ls)) == T.put(0n,_) : T.Regs}
  {==}

def tagged(+b: Bool,+m: Nat,+xs: U.Rows(),+i: Nat,-r: C.Reply) ->
  {Q.payload(K.mode(m),xs,i,Bool.pick(C.Reply,b,r,C.Failed{})) == Bool.pick(C.Reply,b,Q.payload(K.mode(m),xs,i,r),C.Failed{}) : C.Reply}:
  match b:
    case True{}: {==}
    case False{}: {==}

def enum(+sub: S.Schedule,+rest: S.Schedule,+k: B.Kit,+d: Nat,+c: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+w: Nat,+ls: W.Locals,+m: Nat,-v: C.Reply,
         +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,w,3n,ls),here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},walk: E.Walk(S.Visit{sub,rest},c,k,a,xs,i,m),
         +no: M.Meets(T.nest(1n+d),X.sized(W.End{}),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,v)) ->
  M.Meets(E.outside(d),X.enum(X.unwound(c),C2.region(B.rest(k))),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Bool.pick(C.Reply,Bool.and(Nat.is_eq(kind_of(ys,i),9n),D.nonnegative(decl_of(ys,i))),
      Q.payload(K.mode(m),xs,i,Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,Q.declared(xs,decl_of(ys,i)),0n)),v)):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +o = T.nest(1n+d)
  +x = X.sized(W.End{})
  +e = E.outside(d)
  +q = decl_of(ys,i)
  +j = D.wide(S.row_at(xs,q),4n)
  +ws : W.Locals = W.SetAt{4n,W.Long{0n},ls}
  +vs = started(5n,6n,p,q,head(xs,q),ws)
  +pay = X.payload(C2.region(B.rest(k)))
  +loop = X.looped(X.unwound(c),pay)
  +walked = X.first(5n,6n,W.Groups{79n,2n},loop)
  +zero = X.number(0n,X.set(4n,walked))
  -one = Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,D.At{j},0n)
  -r = Q.payload(K.mode(m),xs,i,one)
  -all = Q.payload(K.mode(m),xs,i,Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,Q.declared(xs,q),0n))
  +row = T.is_row(a,xs,i,w,3n,ls,kept)
  %both(Nat.is_eq(kind_of(ys,i),9n),D.nonnegative(q),all,v) : M.Meets(e,X.enum(X.unwound(c),C2.region(B.rest(k))),M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  kind(o,x,9n,X.declared(zero),a,xs,ys,i,ls,m,n,Bool.pick(C.Reply,D.nonnegative(q),all,v),v,row,
    declared(o,x,zero,a,xs,ys,i,ls,m,n,all,v,row,
      (%Equal.sym(C.Reply,Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,Q.declared(xs,q),0n),Bool.pick(C.Reply,Nat.is_lt(q,S.rows(xs)),one,C.Failed{}),
          begun(Nat.is_lt(q,S.rows(xs)),sub,rest,m,Q.Payloads{},xs,ys,j,0n)) : M.Meets(e,zero,M.run(ls,ys,W.EmptyStack{}),m,n,p,i,Q.payload(K.mode(m),xs,i,_))
        %Equal.sym(C.Reply,Q.payload(K.mode(m),xs,i,Bool.pick(C.Reply,Nat.is_lt(q,S.rows(xs)),one,C.Failed{})),Bool.pick(C.Reply,Nat.is_lt(q,S.rows(xs)),r,C.Failed{}),
          tagged(Nat.is_lt(q,S.rows(xs)),m,xs,i,one)) : M.Meets(e,zero,M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
        first(e,5n,6n,W.Groups{79n,2n},loop,a,xs,ys,i,ws,m,n,r,length,T.is_own(a,xs,i,w,3n,ls,kept),row,{==},{==},
          M.enter(e,X.unwound(c),pay,vs,ys,m,n,p,i,r,
            M.enter(M.Inside{pay,e},c,W.End{},vs,ys,m,n,p,i,r,
              walk(d,head(xs,q),0n,ys,vs,length,cleared(a,xs,i,w,ls,kept),{==},here))))),no),no)

# The rule decides between the four branches at once.
def planned(+x: Bool,+y: Bool,+z: Bool,+sub: S.Schedule,+rest: S.Schedule,+m: Nat,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+first: D.Cursor,+j: Nat,+w: Nat) ->
  {Q.aggregate(K.mode(m),xs,ys,i,Bool.pick(Q.Decision,x,Q.Fold{Q.Record{},first,w},Bool.pick(Q.Decision,y,Q.Fold{Q.Items{},D.At{j},0n},
      Bool.pick(Q.Decision,z,Q.Fold{Q.Payloads{},first,0n},Q.Fixed{w}))),FR.loops(S.Visit{sub,rest},K.mode(m),xs)) ==
   Bool.pick(C.Reply,x,Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,first,w),
     Bool.pick(C.Reply,y,Q.run(S.Visit{sub,rest},K.mode(m),Q.Items{},xs,ys,D.At{j},0n),
       Bool.pick(C.Reply,z,Q.payload(K.mode(m),xs,i,Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,first,0n)),C.Width{w,ys}))) : C.Reply}:
  match x y z:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def aggregate(+sub: S.Schedule,+rest: S.Schedule,+k: B.Kit,+d: Nat,+b: W.Code,+c: W.Code,+e: W.Code,+a: R.ABI,+xs: U.Rows(),+ys: U.Rows(),+i: Nat,+ls: W.Locals,+m: Nat,
              +length: K.Count(a,ys),+kept: T.Kept(a,xs,i,0n,3n,ls),here: {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool},
              records: V.Walk(S.Visit{sub,rest},b,a,xs,i,m),items: I.Walk(S.Visit{sub,rest},c,a,xs,i,m),variants: E.Walk(S.Visit{sub,rest},e,k,a,xs,i,m)) ->
  M.Meets(T.nest(1n+d),X.aggregate(X.unwound(b),X.unwound(c),X.unwound(e),C2.region(B.rest(k))),M.run(ls,ys,W.EmptyStack{}),m,1n+S.rows(xs),R.owner(a,xs),i,
    Q.aggregate(K.mode(m),xs,ys,i,Q.decide(xs,S.row_at(ys,i)),FR.loops(S.Visit{sub,rest},K.mode(m),xs))):
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +code = C2.region(B.rest(k))
  +q = decl_of(ys,i)
  +w = size_of(ys,i)
  +t = kind_of(ys,i)
  +j = S.cell(S.row_at(ys,i),4n)
  +first = Q.declared(xs,q)
  +x = Bool.and(Nat.is_eq(t,8n),D.nonnegative(q))
  +y = Nat.is_eq(t,13n)
  +z = Bool.and(Nat.is_eq(t,9n),D.nonnegative(q))
  -four = Bool.pick(C.Reply,z,Q.payload(K.mode(m),xs,i,Q.run(S.Visit{sub,rest},K.mode(m),Q.Payloads{},xs,ys,first,0n)),C.Width{w,ys})
  -three = Bool.pick(C.Reply,y,Q.run(S.Visit{sub,rest},K.mode(m),Q.Items{},xs,ys,D.At{j},0n),four)
  -two = Bool.pick(C.Reply,x,Q.run(S.Visit{sub,rest},K.mode(m),Q.Record{},xs,ys,first,w),three)
  +last = X.sized(W.End{})
  +others = X.others(X.unwound(e),code)
  +more : W.Code = W.Block{W.Block{X.tuple(X.unwound(c)),others},W.End{}}
  +whole = X.aggregate(X.unwound(b),X.unwound(c),X.unwound(e),code)
  %Equal.sym(C.Reply,Q.aggregate(K.mode(m),xs,ys,i,Q.decide(xs,S.row_at(ys,i)),FR.loops(S.Visit{sub,rest},K.mode(m),xs)),two,
    planned(x,y,z,sub,rest,m,xs,ys,i,first,j,w)) : M.Meets(T.nest(1n+d),whole,M.run(ls,ys,W.EmptyStack{}),m,n,p,i,_)
  M.enter(T.nest(1n+d),W.Block{X.record(X.unwound(b)),more},W.End{},ls,ys,m,n,p,i,two,
    M.enter(T.nest(2n+d),X.record(X.unwound(b)),more,ls,ys,m,n,p,i,two,
      record(sub,rest,more,1n+d,b,a,xs,ys,i,0n,ls,m,three,length,kept,records,
        M.enter(T.nest(2n+d),W.Block{X.tuple(X.unwound(c)),others},W.End{},ls,ys,m,n,p,i,three,
          M.enter(T.nest(3n+d),X.tuple(X.unwound(c)),others,ls,ys,m,n,p,i,three,
            tuple(sub,rest,others,2n+d,c,a,xs,ys,i,ls,m,four,length,kept,items,
              M.enter(T.nest(3n+d),W.Block{X.enum(X.unwound(e),code),last},W.End{},ls,ys,m,n,p,i,four,
                M.enter(T.nest(4n+d),X.enum(X.unwound(e),code),last,ls,ys,m,n,p,i,four,
                  enum(sub,rest,k,3n+d,e,a,xs,ys,i,0n,ls,m,C.Width{w,ys},length,kept,here,variants,
                    fixed(4n+d,a,xs,ys,i,0n,ls,m,n,kept))))))))))
