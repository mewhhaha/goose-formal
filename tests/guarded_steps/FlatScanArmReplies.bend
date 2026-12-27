import Base
import ./FlatScanArm.bend as A
import ./FlatScanArmAdmission.bend as J
import ./FlatScanArmChildren.bend as C
import ./FlatScanArmContract.bend as L
import ./FlatScanArmFailed.bend as D
import ./FlatScanArmFault.bend as H
import ./FlatScanArmMode.bend as P
import ./FlatScanArmTrace.bend as T
import ./FlatScanEntry.bend as E
import ./FlatScanFixed.bend as Y
import ./FlatScanFrame.bend as F
import ./FlatScanImage.bend as I
import ./FlatScanRule.bend as Z
import ./FlatScanWidth.bend as W
import ./FrameRule.bend as U
import ./Goose.bend as G
import ./ImageTypeRule.bend as X
import ./RegionRule.bend as R
import ./Semantics.bend as S
import ./StorageRule.bend as V
import ./TailRule.bend as K

# Interpret the first failure on the table that reaches each query.
def reason(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+x: G.Expr,+k: Nat,+f: T.Failure,
           xim: C.ImageCall(q,xs,ys,x),
           xfx: C.FixedCall(q,xs,ys,x),
           xwd: C.WidthCall(q,xs,ys,x),
           xfr: C.FrameCall(q,xs,ys,x),
           +env: G.Env,owner: {G.lookup(env,0n) == E.record(xs,zs) : S.Value},
           +key: {G.lookup(env,34n) == S.word(k) : S.Value},
           +inside: {Nat.is_lt(k,S.rows(zs)) == True{} : Bool},
           +size: {S.rows(zs) == S.rows(ys) : Nat},
           plain: {P.mode(q) == K.Plain{P.policy(q)} : K.Mode},
           trace: T.Reason(P.mode(q),xs,zs,k,f)) ->
  H.Halt(P.source(q),A.image(x),A.fixed(x),A.width(x),A.frame(x),
    P.policy(q),env,xs,zs,k,f):
  match f:
    case T.AtImage{}:
      +m = P.mode(q)
      +p = P.policy(q)
      +s = P.source(q)
      +i = Z.element(zs,k)
      +v = A.first(s,A.image(x),p,env,E.record(xs,zs),k)
      Equal.trans(S.Value,v,X.result(p,xs,zs,i),S.Fault{},
        xim(zs,k,env,owner,key,inside,size),D.image(m,p,xs,zs,i,plain,trace))
    case T.AtFixed{+a}:
      (image,one,failed) = trace
      +m = P.mode(q)
      +p = P.policy(q)
      +s = P.source(q)
      +length : {S.rows(a) == S.rows(zs) : Nat} = one
      +e = L.initial(xs,a,env)
      +i = Z.element(a,k)
      +v = A.second(s,A.fixed(x),p,e,E.record(xs,a),k)
      (C.imaged(q,xs,ys,zs,x,k,xim,env,False{},a,owner,key,inside,size,image),
       Equal.trans(S.Value,v,V.result(p,xs,a,i),S.Fault{},
         xfx(a,k,e,{==},key,C.present(zs,a,k,inside,length),C.length(ys,zs,a,size,length)),
         D.fixed(m,p,xs,a,i,plain,failed)))
    case T.AtWidth{+a,+b}:
      (image,one,fixed,two,failed) = trace
      +m = P.mode(q)
      +p = P.policy(q)
      +s = P.source(q)
      +one_size : {S.rows(a) == S.rows(zs) : Nat} = one
      +two_size : {S.rows(b) == S.rows(zs) : Nat} = two
      +e = L.middle(xs,a,b,env)
      +i = Z.element(b,k)
      +v = A.third(s,A.width(x),p,e,E.record(xs,b),k)
      (C.imaged(q,xs,ys,zs,x,k,xim,env,False{},a,owner,key,inside,size,image),
       C.fixed(q,xs,ys,a,x,k,xfx,L.initial(xs,a,env),True{},b,{==},key,
         C.present(zs,a,k,inside,one_size),C.length(ys,zs,a,size,one_size),fixed),
       Equal.trans(S.Value,v,R.result(p,xs,b,i),S.Fault{},
         xwd(b,k,e,{==},key,C.present(zs,b,k,inside,two_size),C.length(ys,zs,b,size,two_size)),
         D.width(m,p,xs,b,i,plain,failed)))
    case T.AtFrame{+a,+b,+c}:
      (image,one,fixed,two,width,three,failed) = trace
      +m = P.mode(q)
      +p = P.policy(q)
      +s = P.source(q)
      +one_size : {S.rows(a) == S.rows(zs) : Nat} = one
      +two_size : {S.rows(b) == S.rows(zs) : Nat} = two
      +three_size : {S.rows(c) == S.rows(zs) : Nat} = three
      +e = L.final(xs,a,c,env)
      +i = Z.element(c,k)
      +v = A.fourth(s,A.frame(x),p,e,E.record(xs,c),k)
      (C.imaged(q,xs,ys,zs,x,k,xim,env,False{},a,owner,key,inside,size,image),
       C.fixed(q,xs,ys,a,x,k,xfx,L.initial(xs,a,env),True{},b,{==},key,
         C.present(zs,a,k,inside,one_size),C.length(ys,zs,a,size,one_size),fixed),
       C.width(q,xs,ys,b,x,k,xwd,L.middle(xs,a,b,env),0n,c,{==},key,
         C.present(zs,b,k,inside,two_size),C.length(ys,zs,b,size,two_size),width),
       Equal.trans(S.Value,v,U.result(K.Plain{p},xs,c,i),S.Fault{},
         xfr(c,k,e,{==},key,C.present(zs,c,k,inside,three_size),C.length(ys,zs,c,size,three_size)),
         D.frame(m,p,xs,c,i,plain,failed)))

# Carry the four query proofs together until the reference arm has
# selected its expression. Each query is still run on its own receiver.
def Queries(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+x: G.Expr) -> Type:
  C.ImageCall(q,xs,ys,x) & C.FixedCall(q,xs,ys,x) & C.WidthCall(q,xs,ys,x) & C.FrameCall(q,xs,ys,x)

def queries(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+id: Nat) ->
  Queries(q,xs,ys,P.code(xs,ys,id)):
  (+ts => +j => +env => owner => key => +inside => len =>
      I.query(q,xs,ys,ts,id,j,env,owner,key,inside,len),
    +ts => +j => +env => owner => key => +inside => len =>
      Y.query(q,xs,ys,ts,id,j,env,owner,key,inside,len),
    +ts => +j => +env => owner => key => +inside => len =>
      W.query(q,xs,ys,ts,id,j,env,owner,key,inside,len),
    +ts => +j => +env => owner => key => +inside => len =>
      F.query(q,xs,ys,ts,id,j,env,owner,key,inside,len))

def through(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+zs: K.Rows(),+x: G.Expr,+k: Nat,+r: Z.Calls,
            proof: Queries(q,xs,ys,x),
            +size: {S.rows(zs) == S.rows(ys) : Nat},
            plain: J.Allowed(P.mode(q),r),trace: T.Trace(P.mode(q),xs,zs,k,r)) ->
  C.Child(q,xs,zs,x,k,r):
  match r:
    case Z.Failed{}:
      (xim,xfx,xwd,xfr) = proof
      (+f,why) = trace
      +env => owner => key => inside =>
        H.failed(P.source(q),A.image(x),A.fixed(x),A.width(x),A.frame(x),
          P.policy(q),env,xs,zs,k,f,reason(q,xs,ys,zs,x,k,f,xim,xfx,xwd,xfr,env,owner,key,inside,size,plain,why))
    case Z.Image{+a}:
      (xim,xfx,xwd,xfr) = proof
      (image,_) = trace
      +env => owner => key => yes =>
        C.imaged(q,xs,ys,zs,x,k,xim,env,True{},a,owner,key,yes,size,image)
    case Z.Unfixed{+a,+b}:
      (xim,xfx,xwd,xfr) = proof
      (image,one,storage,_) = trace
      +env => owner => key => yes =>
        +field : {G.lookup(env,34n) == S.word(k) : S.Value} = key
        +live : {Nat.is_lt(k,S.rows(zs)) == True{} : Bool} = yes
        +one_size : {S.rows(a) == S.rows(zs) : Nat} = one
        (C.imaged(q,xs,ys,zs,x,k,xim,env,False{},a,owner,field,live,size,image),
         C.fixed(q,xs,ys,a,x,k,xfx,L.initial(xs,a,env),False{},b,{==},field,
           C.present(zs,a,k,live,one_size),C.length(ys,zs,a,size,one_size),storage))
    case Z.Region{+a,+b,+w,+c}:
      (xim,xfx,xwd,xfr) = proof
      (image,one,storage,two,wide,_,positive) = trace
      +env => owner => key => yes =>
        +field : {G.lookup(env,34n) == S.word(k) : S.Value} = key
        +live : {Nat.is_lt(k,S.rows(zs)) == True{} : Bool} = yes
        +one_size : {S.rows(a) == S.rows(zs) : Nat} = one
        +two_size : {S.rows(b) == S.rows(zs) : Nat} = two
        (C.imaged(q,xs,ys,zs,x,k,xim,env,False{},a,owner,field,live,size,image),
         C.fixed(q,xs,ys,a,x,k,xfx,L.initial(xs,a,env),True{},b,{==},field,
           C.present(zs,a,k,live,one_size),C.length(ys,zs,a,size,one_size),storage),
         C.width(q,xs,ys,b,x,k,xwd,L.middle(xs,a,b,env),w,c,{==},field,
           C.present(zs,b,k,live,two_size),C.length(ys,zs,b,size,two_size),wide),positive)
    case Z.Frame{+a,+b,+c,+w,+d}:
      (xim,xfx,xwd,xfr) = proof
      (image,one,storage,two,wide,three,framed,four) = trace
      +env => owner => key => yes =>
        +field : {G.lookup(env,34n) == S.word(k) : S.Value} = key
        +live : {Nat.is_lt(k,S.rows(zs)) == True{} : Bool} = yes
        +one_size : {S.rows(a) == S.rows(zs) : Nat} = one
        +two_size : {S.rows(b) == S.rows(zs) : Nat} = two
        +three_size : {S.rows(c) == S.rows(zs) : Nat} = three
        (C.imaged(q,xs,ys,zs,x,k,xim,env,False{},a,owner,field,live,size,image),
         C.fixed(q,xs,ys,a,x,k,xfx,L.initial(xs,a,env),True{},b,{==},field,
           C.present(zs,a,k,live,one_size),C.length(ys,zs,a,size,one_size),storage),
         C.width(q,xs,ys,b,x,k,xwd,L.middle(xs,a,b,env),0n,c,{==},field,
           C.present(zs,b,k,live,two_size),C.length(ys,zs,b,size,two_size),wide),
         C.frame(q,xs,ys,c,x,k,xfr,L.final(xs,a,c,env),w,d,{==},field,
           C.present(zs,c,k,live,three_size),C.length(ys,zs,c,size,three_size),framed),C.present(zs,d,k,live,four))

# Only substitute the full expression inside the four query proofs.
def prepared(+q: P.Run,+xs: K.Rows(),+ys: K.Rows(),+id: Nat,+x: G.Expr,
             same: {P.code(xs,ys,id) == x : G.Expr}) ->
  Queries(q,xs,ys,x):
  %same : Queries(q,xs,ys,_)
  queries(q,xs,ys,id)
