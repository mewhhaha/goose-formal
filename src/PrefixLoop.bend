import Base
import ./CloneStable.bend as M
import ./CodeJoin.bend as J
import ./ImageTypeRule.bend as X
import ./LinkedGuard.bend as G
import ./MemoFlag.bend as N
import ./MemoFlagPublish.bend as Pub
import ./PrefixCode.bend as C
import ./PrefixFlow.bend as V
import ./PrefixLeft.bend as L
import ./PrefixRight.bend as H
import ./PrefixRoute.bend as Q
import ./PrefixRule.bend as P
import ./PrefixStable.bend as E
import ./PrefixStep.bend as Step
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeCode.bend as B
import ./SizeFrame.bend as Frame
import ./SizeLive.bend as K
import ./SizeProbe.bend as A
import ./SizeReturn.bend as R
import ./Wasm.bend as W

# The whole field walk. Every query it starts sees the header of the
# root call and the type table left by the query before it.
def depth(a: R.ABI) -> Nat:
  1n+S.rows(R.initial(a))

def links(xs: List<&2,List<&2,Nat>>) -> Nat:
  1n+S.rows(xs)

def code(s: S.Schedule,a: R.ABI,xs: List<&2,List<&2,Nat>>) -> W.Code:
  C.code(s,depth(a),links(xs))

# What linked code returns for a query on any later type table. The
# code is a parameter, because its text is large.
def Queried(+z: W.Code,+top: Bool,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(z,R.start(A.params(top,R.owner(a,xs),i,ls),ys),m)) ==
    Pub.end(P.run(s,S.Modulo{m},xs,ys,D.At{i})) : W.Flow}

def view(f: W.Flow) -> K.View:
  K.look(W.leave(W.leave(F.path(f))))

def Walks(+c: W.Code,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+j: Nat -> @+ls: W.Locals ->
  @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  @owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot} ->
  @cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot} ->
  @alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot} ->
  {view(W.exec(c,R.start(ls,ys),m)) ==
    N.goal(R.owner(a,xs),i,P.run(s,S.Modulo{m},xs,ys,D.At{S.link(True{},j)})) : K.View}

def failure(+c: W.Code,+m: Nat) ->
  {view(W.exec(c,W.Trap{},m)) == K.SizeStop{} : K.View}:
  %J.stop(c,m) : {view(_) == K.SizeStop{} : K.View}
  {==}

# Leaving the loop keeps the owner, the key, the answer and the table.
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

# The replies of the image query and of the recursive query, each on
# the table it receives. Queries that never run have no reply.
def image(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,r: D.Reply) -> X.Reply:
  match r:
    case D.Sized{D.Class1{},ys}: X.run(p,xs,ys,k)
    case _: X.Failed{}

def member(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Flagged{False{},ys}: P.run(s,p,xs,ys,D.At{k})
    case _: X.Failed{}

def negated(+r: X.Reply) -> {L.negate(r) == P.negate(r) : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,ys}: {==}

def framed(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: D.Reply) ->
  {L.first(r,image(p,xs,k,r)) == P.framed(p,xs,k,r) : X.Reply}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{D.Class0{},ys}: {==}
    case D.Sized{D.Class1{},ys}: negated(X.run(p,xs,ys,k))
    case D.Sized{D.Class2{},ys}: {==}

def either(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: X.Reply) ->
  {H.either(r,member(s,p,xs,k,r)) == P.either(r,E.child(s,p,xs,k)) : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},ys}: {==}
    case X.Flagged{False{},ys}: {==}

# What the caller must know about the linked image query.
def Called(+y: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @count: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(y,R.start(A.params(False{},R.owner(a,xs),i,ls),ys),m)) ==
    Pub.end(X.run(S.Modulo{m},xs,ys,i)) : W.Flow}

# Both replies come from linked code run with the locals of this pass.
def image_call(+y: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+k: Nat,+base: W.Locals,+m: Nat,+r: D.Reply,
               held: Frame.Held(Frame.Count{},S.rows(R.initial(a)),r),images: Called(y,a,xs,m)) ->
  L.NeedsImage(y,R.owner(a,xs),k,base,m,r,image(S.Modulo{m},xs,k,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{D.Class0{},ys}: Unit{}
    case D.Sized{D.Class2{},ys}: Unit{}
    case D.Sized{D.Class1{},+ys}: images(ys,k,W.shared(base),held)

def member_call(+z: W.Code,+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+k: Nat,+base: W.Locals,+m: Nat,+r: X.Reply,
                held: M.Held(Frame.Count{},S.rows(R.initial(a)),r),ih: Queried(z,False{},s,a,xs,m)) ->
  H.NeedsPrefix(z,R.owner(a,xs),k,base,m,r,member(s,S.Modulo{m},xs,k,r)):
  match r:
    case X.Failed{}: Unit{}
    case X.Flagged{True{},ys}: Unit{}
    case X.Flagged{False{},+ys}: ih(ys,k,W.shared(base),held)

def needed(+sign: Cmp,+order: Cmp,+skip: Bool,calls: Type,ok: calls) -> Q.needed(sign,order,skip,calls):
  match sign order skip:
    case LT{} _ _: Unit{}
    case EQ{} LT{} True{}: Unit{}
    case EQ{} LT{} False{}: ok
    case GT{} LT{} True{}: Unit{}
    case GT{} LT{} False{}: ok
    case EQ{} EQ{} _: Unit{}
    case EQ{} GT{} _: Unit{}
    case GT{} EQ{} _: Unit{}
    case GT{} GT{} _: Unit{}

def next(xs: List<&2,List<&2,Nat>>,j: Nat) -> Nat:
  S.cell(S.row_at(xs,S.link(True{},j)),6n)

def advanced(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,ls: W.Locals) -> W.Locals:
  W.SetAt{5n,W.Full32{next(xs,j)},V.ready(R.owner(a,xs),j,ls)}

def answer(+tail: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
           sign: Cmp,order: Cmp,active: Bool,r: X.Reply) -> X.Reply:
  Bool.pick(X.Reply,Cmp.is_ge(sign),
    Bool.pick(X.Reply,Cmp.is_lt(order),
      P.either(Bool.pick(X.Reply,active,r,X.Flagged{False{},ys}),E.child(tail,p,xs,k)),X.Failed{}),X.Flagged{False{},ys})

def flow(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,
         sign: Cmp,order: Cmp,active: Bool,r: X.Reply) -> W.Flow:
  +base = V.ready(R.owner(a,xs),j,ls)
  Q.outcome(sign,order,Bool.not(active),W.Jump{1n,ls,R.state(ys)},V.advance(xs,j,base,ys),H.exit(xs,j,base,r))

def resume(+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
           +ls: W.Locals,+m: Nat,+sign: Cmp,+order: Cmp,+active: Bool,+r: X.Reply,
           count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
           held: M.Held(Frame.Count{},S.rows(R.initial(a)),r),
           owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
           key: {W.get(ls,1n) == W.Long{i} : W.Slot},
           bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
           alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},ih: Walks(code(tail,a,xs),tail,a,xs,m)) ->
  {view(W.exec(code(tail,a,xs),flow(a,xs,ys,j,ls,sign,order,active,r),m)) ==
    N.goal(R.owner(a,xs),i,answer(tail,S.Modulo{m},xs,ys,S.link(True{},next(xs,j)),sign,order,active,r)) : K.View}:
  match sign order active r:
    case LT{} _ _ _: hit(code(tail,a,xs),m,ls,ys,R.owner(a,xs),i,False{},owner,key,bit)
    case EQ{} EQ{} _ _: failure(code(tail,a,xs),m)
    case EQ{} GT{} _ _: failure(code(tail,a,xs),m)
    case GT{} EQ{} _ _: failure(code(tail,a,xs),m)
    case GT{} GT{} _ _: failure(code(tail,a,xs),m)
    case EQ{} LT{} False{} _: ih(ys,i,next(xs,j),advanced(a,xs,j,ls),count,owner,key,bit,{==},alias)
    case GT{} LT{} False{} _: ih(ys,i,next(xs,j),advanced(a,xs,j,ls),count,owner,key,bit,{==},alias)
    case EQ{} LT{} True{} X.Failed{}: failure(code(tail,a,xs),m)
    case GT{} LT{} True{} X.Failed{}: failure(code(tail,a,xs),m)
    case EQ{} LT{} True{} X.Flagged{True{},+zs}:
      hit(code(tail,a,xs),m,W.SetAt{3n,W.Flag{True{}},V.ready(R.owner(a,xs),j,ls)},zs,R.owner(a,xs),i,True{},owner,key,{==})
    case GT{} LT{} True{} X.Flagged{True{},+zs}:
      hit(code(tail,a,xs),m,W.SetAt{3n,W.Flag{True{}},V.ready(R.owner(a,xs),j,ls)},zs,R.owner(a,xs),i,True{},owner,key,{==})
    case EQ{} LT{} True{} X.Flagged{False{},+zs}:
      ih(zs,i,next(xs,j),advanced(a,xs,j,ls),held,owner,key,bit,{==},alias)
    case GT{} LT{} True{} X.Flagged{False{},+zs}:
      ih(zs,i,next(xs,j),advanced(a,xs,j,ls),held,owner,key,bit,{==},alias)

# The row count of a size reply, as a fact that can be used twice.
def Kept(n: Nat,r: D.Reply) -> Data:
  match r:
    case D.Failed{}: Unit
    case D.Sized{_,ys}: {S.rows(ys) == n : Nat}

def keep(+n: Nat,+r: D.Reply,held: Frame.Held(Frame.Count{},n,r)) -> Kept(n,r):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{_,ys}: held

def held(+n: Nat,+r: D.Reply,kept: Kept(n,r)) -> Frame.Held(Frame.Count{},n,r):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{_,ys}: kept

def framed_rows(+m: Nat,+n: Nat,+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: D.Reply,kept: Kept(n,r)) ->
  M.Held(Frame.Count{},n,P.framed(S.Modulo{m},xs,k,r)):
  E.framed(Frame.Count{},n,S.Modulo{m},xs,k,r,{==},held(n,r,kept))

# The size query of one pass, at the root extents or at its own.
def sized(+d: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+m: Nat,
          count: {S.rows(ys) == d : Nat}) ->
  {D.run(S.schedule(1n+d,1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{k},D.Class0{}) == X.classify(xs,ys,k,S.Modulo{m}) : D.Reply}:
  %count : {D.run(S.schedule(1n+_,1n+S.rows(xs)),S.Modulo{m},xs,ys,D.At{k},D.Class0{}) == X.classify(xs,ys,k,S.Modulo{m}) : D.Reply}
  {==}

# The checked replies of one pass, for a size reply with the row count
# of the root call. The linked code stays a parameter here.
def bundle(+y: W.Code,+z: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat,+r: D.Reply,
           +h: X.Reply,+u: X.Reply,+left: X.Reply,first: {L.first(r,h) == left : X.Reply},
           image: L.NeedsImage(y,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,h),
           member: H.NeedsPrefix(z,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,left,u)) ->
  Q.Checks(a,xs,j,ls,y,z,m,r,h,u):
  needed(Z.compare32(j,0n),Nat.cmp(S.link(True{},j),S.rows(xs)),Q.skip(xs,j),
    Q.Calls(y,z,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,h,u),
    (image,
     (%Equal.sym(X.Reply,L.first(r,h),left,first) :
        H.NeedsPrefix(z,R.owner(a,xs),V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,_,u)
      member)))

def called(+y: W.Code,+z: W.Code,+sub: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat,+r: D.Reply,
           +left: X.Reply,first: {L.first(r,image(S.Modulo{m},xs,V.key(xs,j),r)) == left : X.Reply},
           held: Frame.Held(Frame.Count{},S.rows(R.initial(a)),r),
           saved: M.Held(Frame.Count{},S.rows(R.initial(a)),left),images: Called(y,a,xs,m),child: Queried(z,False{},sub,a,xs,m)) ->
  Q.Checks(a,xs,j,ls,y,z,m,r,image(S.Modulo{m},xs,V.key(xs,j),r),
    member(sub,S.Modulo{m},xs,V.key(xs,j),left)):
  bundle(y,z,a,xs,j,ls,m,r,image(S.Modulo{m},xs,V.key(xs,j),r),
    member(sub,S.Modulo{m},xs,V.key(xs,j),left),left,first,
    image_call(y,a,xs,V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,r,held,images),
    member_call(z,sub,a,xs,V.key(xs,j),V.ready(R.owner(a,xs),j,ls),m,left,saved,child))

# Enter the next pass with whatever this one returned.
def pass(+tail: S.Schedule,+y: W.Code,+w: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,
         +ls: W.Locals,+m: Nat,+h: X.Reply,+u: X.Reply,+v: X.Reply,
         +count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
         same: {H.either(L.first(Step.result(depth(a),links(xs),xs,ys,j,m),h),u) == v : X.Reply},
         held: M.Held(Frame.Count{},S.rows(R.initial(a)),v),
         +owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         key: {W.get(ls,1n) == W.Long{i} : W.Slot},
         bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
         cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot},
         +alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
         calls: Q.Checks(a,xs,j,ls,y,w,m,Step.result(depth(a),links(xs),xs,ys,j,m),h,u),
         ih: Walks(code(tail,a,xs),tail,a,xs,m)) ->
  {view(W.exec(W.rewind(C.body(B.linked(depth(a),links(xs)),y,w),code(tail,a,xs)),R.start(ls,ys),m)) ==
    N.goal(R.owner(a,xs),i,answer(tail,S.Modulo{m},xs,ys,S.link(True{},next(xs,j)),Z.compare32(j,0n),
      Nat.cmp(S.link(True{},j),S.rows(xs)),D.active(S.row_at(xs,S.link(True{},j))),v)) : K.View}:
  +c = code(tail,a,xs)
  +sign = Z.compare32(j,0n)
  +order = Nat.cmp(S.link(True{},j),S.rows(xs))
  +active = D.active(S.row_at(xs,S.link(True{},j)))
  +r = Step.result(depth(a),links(xs),xs,ys,j,m)
  +out = N.goal(R.owner(a,xs),i,answer(tail,S.Modulo{m},xs,ys,S.link(True{},next(xs,j)),sign,order,active,v))
  %Equal.sym(W.Flow,F.path(W.exec(W.rewind(C.body(B.linked(depth(a),links(xs)),y,w),c),R.start(ls,ys),m)),
    F.path(W.exec(c,Q.expected(a,xs,ys,j,ls,r,h,u),m)),
    Step.iteration(depth(a),links(xs),y,w,c,a,xs,ys,j,ls,m,h,u,count,owner,cursor,alias,calls)) :
    {K.look(W.leave(W.leave(_))) == out : K.View}
  %Equal.sym(X.Reply,H.either(L.first(r,h),u),v,same) :
    {view(W.exec(c,flow(a,xs,ys,j,ls,sign,order,active,_),m)) == out : K.View}
  resume(tail,a,xs,ys,i,j,ls,m,sign,order,active,v,count,held,owner,key,bit,alias,ih)

# The cursor is a 32-bit link; its sign survives the widening.
def signed(+tail: S.Schedule,+sub: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {answer(tail,p,xs,ys,S.link(True{},next(xs,j)),Z.compare32(j,0n),
      Nat.cmp(S.link(True{},j),S.rows(xs)),D.active(S.row_at(xs,S.link(True{},j))),
      P.either(P.framed(p,xs,V.key(xs,j),X.classify(xs,ys,V.key(xs,j),p)),E.child(sub,p,xs,V.key(xs,j)))) ==
   P.run(S.Visit{sub,tail},p,xs,ys,D.At{S.link(True{},j)}) : X.Reply}:
  %Equal.sym(Cmp,Z.compare32(j,0n),Z.compare(S.link(True{},j),0n),G.zero(j)) :
    {answer(tail,p,xs,ys,S.link(True{},next(xs,j)),_,
      Nat.cmp(S.link(True{},j),S.rows(xs)),D.active(S.row_at(xs,S.link(True{},j))),
      P.either(P.framed(p,xs,V.key(xs,j),X.classify(xs,ys,V.key(xs,j),p)),E.child(sub,p,xs,V.key(xs,j)))) ==
     P.run(S.Visit{sub,tail},p,xs,ys,D.At{S.link(True{},j)}) : X.Reply}
  {==}

# Replace the size reply at the root extents by the one of the rule.
def settled(+y: W.Code,+z: W.Code,+sub: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+j: Nat,+ls: W.Locals,+m: Nat,
            +r: D.Reply,+own: D.Reply,same: {r == own : D.Reply},+kept: Kept(S.rows(R.initial(a)),own),
            images: Called(y,a,xs,m),child: Queried(z,False{},sub,a,xs,m)) ->
  Q.Checks(a,xs,j,ls,y,z,m,r,image(S.Modulo{m},xs,V.key(xs,j),own),
    member(sub,S.Modulo{m},xs,V.key(xs,j),P.framed(S.Modulo{m},xs,V.key(xs,j),own))):
  +p : S.Policy = S.Modulo{m}
  +k = V.key(xs,j)
  +old = S.rows(R.initial(a))
  +left = P.framed(p,xs,k,own)
  %Equal.sym(D.Reply,r,own,same) : Q.Checks(a,xs,j,ls,y,z,m,_,image(p,xs,k,own),member(sub,p,xs,k,left))
  called(y,z,sub,a,xs,j,ls,m,own,left,framed(p,xs,k,own),held(old,own,kept),framed_rows(m,old,xs,k,own,kept),images,child)

def combined(+sub: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+k: Nat,+r: D.Reply,+own: D.Reply,
             same: {r == own : D.Reply}) ->
  {H.either(L.first(r,image(p,xs,k,own)),member(sub,p,xs,k,P.framed(p,xs,k,own))) ==
    P.either(P.framed(p,xs,k,own),E.child(sub,p,xs,k)) : X.Reply}:
  +left = P.framed(p,xs,k,own)
  +u = member(sub,p,xs,k,left)
  +v = P.either(left,E.child(sub,p,xs,k))
  %Equal.sym(D.Reply,r,own,same) : {H.either(L.first(_,image(p,xs,k,own)),u) == v : X.Reply}
  %Equal.sym(X.Reply,L.first(own,image(p,xs,k,own)),left,framed(p,xs,k,own)) : {H.either(_,u) == v : X.Reply}
  either(sub,p,xs,k,left)

def combined_rows(+sub: S.Schedule,+m: Nat,+old: Nat,+xs: List<&2,List<&2,Nat>>,+k: Nat,+own: D.Reply,kept: Kept(old,own)) ->
  M.Held(Frame.Count{},old,P.either(P.framed(S.Modulo{m},xs,k,own),E.child(sub,S.Modulo{m},xs,k))):
  E.either(Frame.Count{},old,P.framed(S.Modulo{m},xs,k,own),sub,S.Modulo{m},xs,k,framed_rows(m,old,xs,k,own,kept),
    +zs => E.frame(sub,Frame.Count{},S.Modulo{m},xs,zs,D.At{k},{==}))

def entered(+y: W.Code,+w: W.Code,+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
            +ys: List<&2,List<&2,Nat>>,+i: Nat,+j: Nat,+ls: W.Locals,+own: D.Reply,
            +same: {Step.result(depth(a),links(xs),xs,ys,j,m) == own : D.Reply},
            +kept: Kept(S.rows(R.initial(a)),own),
            count: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
            owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
            key: {W.get(ls,1n) == W.Long{i} : W.Slot},
            bit: {W.get(ls,3n) == W.Flag{False{}} : W.Slot},
            cursor: {W.get(ls,5n) == W.Full32{j} : W.Slot},
            alias: {W.get(ls,6n) == W.Flag{False{}} : W.Slot},
            images: Called(y,a,xs,m),child: Queried(w,False{},sub,a,xs,m),rest: Walks(code(tail,a,xs),tail,a,xs,m)) ->
  {view(W.exec(W.rewind(C.body(B.linked(depth(a),links(xs)),y,w),code(tail,a,xs)),R.start(ls,ys),m)) ==
    N.goal(R.owner(a,xs),i,answer(tail,S.Modulo{m},xs,ys,S.link(True{},next(xs,j)),Z.compare32(j,0n),
      Nat.cmp(S.link(True{},j),S.rows(xs)),D.active(S.row_at(xs,S.link(True{},j))),
      P.either(P.framed(S.Modulo{m},xs,V.key(xs,j),own),E.child(sub,S.Modulo{m},xs,V.key(xs,j))))) : K.View}:
  +p : S.Policy = S.Modulo{m}
  +k = V.key(xs,j)
  +old = S.rows(R.initial(a))
  +left = P.framed(p,xs,k,own)
  +r = Step.result(depth(a),links(xs),xs,ys,j,m)
  pass(tail,y,w,a,xs,ys,i,j,ls,m,image(p,xs,k,own),member(sub,p,xs,k,left),P.either(left,E.child(sub,p,xs,k)),count,
    combined(sub,p,xs,k,r,own,same),combined_rows(sub,m,old,xs,k,own,kept),owner,key,bit,cursor,alias,
    settled(y,w,sub,a,xs,j,ls,m,r,own,same,kept,images,child),rest)

def walked(+y: W.Code,+w: W.Code,+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          images: Called(y,a,xs,m),child: Queried(w,False{},sub,a,xs,m),rest: Walks(code(tail,a,xs),tail,a,xs,m)) ->
  Walks(W.rewind(C.body(B.linked(depth(a),links(xs)),y,w),code(tail,a,xs)),S.Visit{sub,tail},a,xs,m):
  +ys => +i => +j => +ls => count => owner => key => bit => cursor => alias =>
    +count : {S.rows(ys) == S.rows(R.initial(a)) : Nat} = count
    +p : S.Policy = S.Modulo{m}
    +q : Frame.Probe = Frame.Count{}
    +old = S.rows(R.initial(a))
    +k = V.key(xs,j)
    +own = X.classify(xs,ys,k,p)
    +r = Step.result(depth(a),links(xs),xs,ys,j,m)
    +same : {r == own : D.Reply} = sized(old,xs,ys,k,m,count)
    +kept : Kept(old,own) =
      keep(old,own,(%count : Frame.Held(q,_,own) E.classified(q,p,xs,ys,k,{==})))
    %signed(tail,sub,p,xs,ys,j) :
      {view(W.exec(W.rewind(C.body(B.linked(depth(a),links(xs)),y,w),code(tail,a,xs)),R.start(ls,ys),m)) == N.goal(R.owner(a,xs),i,_) : K.View}
    entered(y,w,sub,tail,a,xs,m,ys,i,j,ls,own,same,kept,count,owner,key,bit,cursor,alias,images,child,rest)

def expanded(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>) ->
  {W.rewind(C.body(B.linked(depth(a),links(xs)),C.image(depth(a),links(xs)),code(sub,a,xs)),code(tail,a,xs)) ==
    code(S.Visit{sub,tail},a,xs) : W.Code}:
  {==}

def visit(+sub: S.Schedule,+tail: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,
          images: Called(C.image(depth(a),links(xs)),a,xs,m),child: Queried(code(sub,a,xs),False{},sub,a,xs,m),
          rest: Walks(code(tail,a,xs),tail,a,xs,m)) -> Walks(code(S.Visit{sub,tail},a,xs),S.Visit{sub,tail},a,xs,m):
  %expanded(sub,tail,a,xs) : Walks(_,S.Visit{sub,tail},a,xs,m)
  walked(C.image(depth(a),links(xs)),code(sub,a,xs),sub,tail,a,xs,m,images,child,rest)

def empty(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) ->
  Walks(W.exhausted(),S.Exhausted{},a,xs,m):
  +ys => +i => +j => +ls => count => owner => key => bit => cursor => alias => {==}

def selected(+f: W.Flow) ->
  {K.look(W.leave(W.leave(f))) == view(f) : K.View}:
  match f:
    case W.Fork{True{},x,y}: selected(x)
    case W.Fork{False{},x,y}: selected(y)
    case W.Jump{d,ls,st}: {==}
    case W.Run{ls,s,st}: {==}
    case W.Trap{}: {==}
    case W.Exited{v,st}: {==}

# The loop is the last item of two nested blocks.
def labels(+f: W.Flow,+m: Nat) ->
  {K.look(W.exec(W.End{},W.leave(W.exec(W.End{},W.leave(f),m)),m)) == view(f) : K.View}:
  +g = W.leave(W.exec(W.End{},W.leave(f),m))
  %Equal.sym(W.Flow,W.exec(W.End{},g,m),g,F.end_in(g,m,W.scratch())) :
    {K.look(_) == view(f) : K.View}
  %Equal.sym(W.Flow,W.exec(W.End{},W.leave(f),m),W.leave(f),F.end_in(W.leave(f),m,W.scratch())) :
    {K.look(W.leave(_)) == view(f) : K.View}
  selected(f)
