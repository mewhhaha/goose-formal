import Base
import ./GuardPublish.bend as Pub
import ./GuardScanCode.bend as C
import ./GuardScanLimit.bend as Q
import ./ImageCode.bend as I
import ./ImageTypeCode.bend as Y
import ./ImageTypeExecution.bend as Image
import ./ImageTypeRule.bend as X
import ./LayoutSchedule.bend as P
import ./Semantics.bend as S
import ./SizeClass.bend as D
import ./SizeCode.bend as V
import ./SizeExecution.bend as Size
import ./SizeProbe.bend as K
import ./SizeReturn.bend as R
import ./CallCode.bend as B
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
