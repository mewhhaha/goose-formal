import Base
import ./CloneStable.bend as Stable
import ./GuardPublish.bend as Pub
import ./GuardScanCode.bend as C
import ./GuardScanLimit.bend as Q
import ./ImageCode.bend as I
import ./ImageTypeCode.bend as Y
import ./ImageTypeExecution.bend as Image
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as P
import ./RunMachineCode.bend as M
import ./RunRule.bend as Self
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeCode.bend as V
import ./SizeExecution.bend as Size
import ./SizeFrame.bend as Frame
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./StageChoice.bend as H
import ./StageCode.bend as B
import ./StageFrame.bend as Keep
import ./StageMachine.bend as N
import ./StageRule.bend as Rule
import ./Wasm.bend as W

# Keep the linked body abstract while its limit and its equality change.
def carry(+code: W.Code,+body: W.Code,+entry: W.Flow,+m: Nat,+n: Nat,+out: W.Flow,
          same: {code == body : W.Code},fixed: {Q.quote(code) == code : W.Code},
          ok: {R.finish(W.exec(body,entry,m)) == out : W.Flow}) ->
  {R.finish(W.limited(code,entry,m,n)) == out : W.Flow}:
  %Equal.sym(W.Flow,W.limited(code,entry,m,n),W.exec(code,entry,m),Q.same(code,entry,m,n,fixed)) : {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Code,code,body,same) : {R.finish(W.exec(_,entry,m)) == out : W.Flow}
  ok

# The size query starts on revised rows. Their count is unchanged, so
# the caller's linked schedule is still the one the rule describes.
def counted(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,
            length: {S.rows(zs) == S.rows(R.initial(a)) : Nat}) ->
  {D.run(S.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs)),S.Modulo{m},xs,zs,D.At{j},D.Class0{}) ==
   X.classify(xs,zs,j,S.Modulo{m}) : D.Reply}:
  %length : {D.run(S.schedule(1n+_,1n+S.rows(xs)),S.Modulo{m},xs,zs,D.At{j},D.Class0{}) ==
    X.classify(xs,zs,j,S.Modulo{m}) : D.Reply}
  {==}

def size(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat,+top: Bool,+ls: W.Locals,
         +length: {S.rows(zs) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(W.limited(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
     R.start(K.params(top,R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) ==
   R.end(X.classify(xs,zs,j,S.Modulo{m})) : W.Flow}:
  %counted(a,xs,zs,j,m,length) :
    {R.finish(W.limited(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
       R.start(K.params(top,R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs))) == R.end(_) : W.Flow}
  carry(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),V.code(S.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs))),
    R.start(K.params(top,R.owner(a,xs),j,ls),zs),m,1n+S.rows(xs),
    R.end(D.run(S.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs)),S.Modulo{m},xs,zs,D.At{j},D.Class0{})),
    Equal.sym(W.Code,V.code(S.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs))),
      V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),V.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs))),
    C.linked_fixed(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    Size.induction(S.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs)),True{},a,xs,m,
      P.schedule(1n+S.rows(R.initial(a)),1n+S.rows(xs)))(zs,j,top,ls,length))

# The linked size query, stated for any body that answers it.
def Sizes(+code: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+zs: List<&2,List<&2,Nat>> -> @+j: Nat -> @length: {S.rows(zs) == S.rows(R.initial(a)) : Nat} ->
    {R.finish(W.limited(code,R.start(K.params(False{},R.owner(a,xs),j,W.BaseLocals{}),zs),m,1n+S.rows(xs))) ==
     R.end(X.classify(xs,zs,j,S.Modulo{m})) : W.Flow}

def load(+order: Cmp,+r: D.Reply) ->
  {M.load(Cmp.is_ge(order),Cmp.is_lt(order),N.end(Rule.graded(r))) ==
   N.end(Rule.graded(Bool.pick(D.Reply,Cmp.is_lt(order),r,D.Failed{}))) : W.Flow}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def false(+code: W.Code,+image: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,
          +both: Bool,+m: Nat,+length: {S.rows(zs) == S.rows(R.initial(a)) : Nat},sizes: Sizes(code,a,xs,m)) ->
  {R.finish(N.grown(code,image,
     R.bind(Pub.end(X.Flagged{False{},zs}),N.ready(both,R.owner(a,xs),i,k)),m,1n+S.rows(xs))) ==
   N.end(Rule.graded(Rule.element(S.Modulo{m},xs,zs,i))) : W.Flow}:
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +n : Nat = 1n+S.rows(xs)
  +j = S.cell(S.row_at(zs,i),1n)
  +ls = N.ready(both,p,i,k)
  +f = M.child(code,p,j,zs,m,n)
  +r = X.classify(xs,zs,j,S.Modulo{m})
  +o = Nat.cmp(i,S.rows(ys))
  +inner = R.finish(N.measured(image,W.resume(f,N.again(p,ls)),m,n))
  +whole = R.finish(N.grown(code,image,R.bind(Pub.end(X.Flagged{False{},zs}),ls),m,n))
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),length) :
    {whole == N.end(Rule.graded(Bool.pick(D.Reply,Nat.is_lt(i,_),r,D.Failed{}))) : W.Flow}
  %Equal.sym(W.Flow,whole,M.load(Cmp.is_ge(o),Cmp.is_lt(o),inner),N.reread(code,image,a,xs,zs,i,k,both,m,n)) :
    {_ == N.end(Rule.graded(Bool.pick(D.Reply,Cmp.is_lt(o),r,D.Failed{}))) : W.Flow}
  %Equal.sym(W.Flow,inner,N.end(Rule.graded(r)),N.measure(image,f,N.again(p,ls),m,n,r,sizes(zs,j,length))) :
    {M.load(Cmp.is_ge(o),Cmp.is_lt(o),_) ==
     N.end(Rule.graded(Bool.pick(D.Reply,Cmp.is_lt(o),r,D.Failed{}))) : W.Flow}
  load(o,r)

# A false self reply fixes the row count needed by the next query.
def reply(+code: W.Code,+image: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+both: Bool,+m: Nat,+r: X.Reply,
          same: {Self.run(S.Modulo{m},xs,R.initial(a),i) == r : X.Reply},sizes: Sizes(code,a,xs,m)) ->
  {R.finish(N.grown(code,image,
     R.bind(Pub.end(r),N.ready(both,R.owner(a,xs),i,k)),m,1n+S.rows(xs))) ==
   N.end(Rule.after(S.Modulo{m},xs,i,r)) : W.Flow}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},zs}: {==}
    case X.Flagged{False{},+zs}:
      false(code,image,a,xs,zs,i,k,both,m,
        Keep.stable(S.Modulo{m},xs,R.initial(a),i,zs,False{},same)(Frame.Count{},{==}),sizes)

def grow(+code: W.Code,+image: W.Code,+f: W.Flow,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+k: Nat,+both: Bool,+m: Nat,
         ok: {R.finish(f) == Pub.end(Self.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow},sizes: Sizes(code,a,xs,m)) ->
  {R.finish(N.grown(code,image,
     W.resume(f,N.ready(both,R.owner(a,xs),i,k)),m,1n+S.rows(xs))) ==
   N.end(Rule.after(S.Modulo{m},xs,i,Self.run(S.Modulo{m},xs,R.initial(a),i))) : W.Flow}:
  +n : Nat = 1n+S.rows(xs)
  +r = Self.run(S.Modulo{m},xs,R.initial(a),i)
  +ls = N.ready(both,R.owner(a,xs),i,k)
  +g = R.bind(Pub.end(r),ls)
  R.use(N.grown(code,image,W.resume(f,ls),m,n),N.grown(code,image,g,m,n),N.end(Rule.after(S.Modulo{m},xs,i,r)),
    N.grow_path(code,image,W.resume(f,ls),g,m,n,N.resumed(f,ls,r,ok)),
    reply(code,image,a,xs,i,k,both,m,r,{==},sizes))

# An unknown argument order keeps the linked body from running while
# its two presentations are compared.
def image(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,+top: Bool,+ls: W.Locals) ->
  {R.finish(W.limited(B.image(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
     R.start(K.params(top,R.owner(a,xs),i,ls),R.initial(a)),m,1n+S.rows(xs))) ==
   Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  carry(B.image(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    Y.whole(V.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs)),I.linked(1n+S.rows(R.initial(a)),1n+S.rows(xs))),
    R.start(K.params(top,R.owner(a,xs),i,ls),R.initial(a)),m,1n+S.rows(xs),
    Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i)),{==},
    B.image_fixed(1n+S.rows(R.initial(a)),1n+S.rows(xs)),
    Image.execute(a,xs,i,m,top,ls))

# Replace each call by its reply. The array arm and the image call can
# each be reached with different locals, which the answer does not keep.
def execute(+run: W.Code,+size: W.Code,+pic: W.Code,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
            one: {R.finish(N.grown(size,pic,W.resume(M.child(run,R.owner(a,xs),i,R.initial(a),m,1n+S.rows(xs)),
              N.ready(False{},R.owner(a,xs),i,S.cell(S.row_at(R.initial(a),i),0n))),m,1n+S.rows(xs))) ==
              N.end(Rule.after(S.Modulo{m},xs,i,Self.run(S.Modulo{m},xs,R.initial(a),i))) : W.Flow},
            two: {R.finish(N.grown(size,pic,W.resume(M.child(run,R.owner(a,xs),i,R.initial(a),m,1n+S.rows(xs)),
              N.ready(True{},R.owner(a,xs),i,S.cell(S.row_at(R.initial(a),i),0n))),m,1n+S.rows(xs))) ==
              N.end(Rule.after(S.Modulo{m},xs,i,Self.run(S.Modulo{m},xs,R.initial(a),i))) : W.Flow},
            +view: {R.finish(W.limited(pic,R.start(K.params(False{},R.owner(a,xs),i,W.BaseLocals{}),R.initial(a)),m,1n+S.rows(xs))) ==
              Pub.end(X.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}) ->
  {R.finish(W.limited(B.whole(run,size,pic),
     R.start(M.params(R.owner(a,xs),i),R.initial(a)),m,1n+S.rows(xs))) ==
   N.end(Rule.run(S.Modulo{m},xs,R.initial(a),i)) : W.Flow}:
  +ys = R.initial(a)
  +p = R.owner(a,xs)
  +row = S.row_at(ys,i)
  +k = S.cell(row,0n)
  +n : Nat = 1n+S.rows(xs)
  +sign = Z.compare(i,0n)
  +big = Cmp.is_ge(Z.compare(i,S.rows(ys)))
  +o = Nat.cmp(i,S.rows(ys))
  +five = Nat.is_eq(k,5n)
  +three = Nat.is_eq(S.cell(row,9n),3n)
  +four = Nat.is_eq(S.cell(row,9n),4n)
  +f = M.child(run,p,i,ys,m,n)
  +g = M.child(pic,p,i,ys,m,n)
  +r = Rule.after(S.Modulo{m},xs,i,Self.run(S.Modulo{m},xs,ys,i))
  +v = X.run(S.Modulo{m},xs,ys,i)
  +seen = N.end(Rule.imaged(v))
  +other = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),True{}),
    X.select(ys,X.lookup(ys,i),X.miss(xs,ys,i,S.Modulo{m},row)),X.Failed{})
  +out = N.end(Rule.run(S.Modulo{m},xs,ys,i))
  +past = R.finish(N.pictured(W.resume(g,H.outer(p,i)),m,n))
  +skip = R.finish(N.pictured(W.resume(g,H.beyond(p,i)),m,n))
  +kind = R.finish(N.pictured(W.resume(g,N.kinded(p,i,k)),m,n))
  +none = R.finish(N.pictured(W.resume(g,N.modes(p,i,k)),m,n))
  +first = R.finish(N.grown(size,pic,W.resume(f,N.mode(p,i,k)),m,n))
  +second = R.finish(N.grown(size,pic,W.resume(f,N.modes(p,i,k)),m,n))
  +flow = R.finish(W.limited(B.whole(run,size,pic),R.start(M.params(p,i),ys),m,n))
  %Equal.sym(W.Flow,flow,H.choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,past,skip,kind,none,first,second),
    H.machine(run,size,pic,a,xs,i,m,n)) : {_ == out : W.Flow}
  %Equal.sym(W.Flow,past,seen,N.picture(g,H.outer(p,i),m,n,v,view)) :
    {H.choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,_,skip,kind,none,first,second) == out : W.Flow}
  %Equal.sym(W.Flow,skip,seen,N.picture(g,H.beyond(p,i),m,n,v,view)) :
    {H.choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,seen,_,kind,none,first,second) == out : W.Flow}
  %Equal.sym(W.Flow,kind,seen,N.picture(g,N.kinded(p,i,k),m,n,v,view)) :
    {H.choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,seen,seen,_,none,first,second) == out : W.Flow}
  %Equal.sym(W.Flow,none,seen,N.picture(g,N.modes(p,i,k),m,n,v,view)) :
    {H.choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,seen,seen,seen,_,first,second) == out : W.Flow}
  %Equal.sym(W.Flow,first,N.end(r),one) :
    {H.choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,seen,seen,seen,seen,_,second) == out : W.Flow}
  %Equal.sym(W.Flow,second,N.end(r),two) :
    {H.choice(ys,sign,big,Cmp.is_ge(o),Cmp.is_lt(o),five,three,four,seen,seen,seen,seen,N.end(r),_) == out : W.Flow}
  H.choose(ys,sign,big,o,five,three,four,r,other)
