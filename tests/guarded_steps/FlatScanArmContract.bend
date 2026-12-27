import Base
import ./FlatScanArm.bend as A
import ./FlatScanArmSelected.bend as P
import ./FlatScanEntry.bend as E
import ./FlatScanRule.bend as Z
import ./Goose.bend as G
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./TailRule.bend as K

def initial(xs: K.Rows(),ys: K.Rows(),e: G.Env) -> G.Env:
  P.scope(xs,ys,e,51n,True{})

def middle(+xs: K.Rows(),a: K.Rows(),b: K.Rows(),e: G.Env) -> G.Env:
  P.scope(xs,b,initial(xs,a,e),70n,False{})

def final(+xs: K.Rows(),a: K.Rows(),c: K.Rows(),e: G.Env) -> G.Env:
  P.scope(xs,c,initial(xs,a,e),89n,False{})

# Each obligation is for the row table returned by the preceding
# query. A frame reads its key from the region result. Its lexical
# parent is the image branch, because slot 70 is local to the test.
def Replies(+s: Bool,im: G.Expr,fx: G.Expr,wd: G.Expr,fr: G.Expr,+p: S.Policy,+e: G.Env,
            +xs: K.Rows(),ys: K.Rows(),+k: Nat,r: Z.Calls) -> Type:
  match r:
    case Z.Failed{}: {A.failed(s,im,fx,wd,fr,p,e,E.record(xs,ys),k) == S.Fault{} : S.Value}
    case Z.Image{a}: {A.first(s,im,p,e,E.record(xs,ys),k) == P.flag(xs,a,True{}) : S.Value}
    case Z.Unfixed{+a,b}:
      {A.first(s,im,p,e,E.record(xs,ys),k) == P.flag(xs,a,False{}) : S.Value} &
      {A.second(s,fx,p,initial(xs,a,e),E.record(xs,a),k) == P.flag(xs,b,False{}) : S.Value}
    case Z.Region{+a,+b,+w,c}:
      {A.first(s,im,p,e,E.record(xs,ys),k) == P.flag(xs,a,False{}) : S.Value} &
      {A.second(s,fx,p,initial(xs,a,e),E.record(xs,a),k) == P.flag(xs,b,True{}) : S.Value} &
      {A.third(s,wd,p,middle(xs,a,b,e),E.record(xs,b),k) == C.value(xs,C.Width{w,c}) : S.Value} &
      {Nat.is_ne(w,0n) == True{} : Bool}
    case Z.Frame{+a,+b,+c,w,+d}:
      {A.first(s,im,p,e,E.record(xs,ys),k) == P.flag(xs,a,False{}) : S.Value} &
      {A.second(s,fx,p,initial(xs,a,e),E.record(xs,a),k) == P.flag(xs,b,True{}) : S.Value} &
      {A.third(s,wd,p,middle(xs,a,b,e),E.record(xs,b),k) == C.value(xs,C.Width{0n,c}) : S.Value} &
      {A.fourth(s,fr,p,final(xs,a,c,e),E.record(xs,c),k) == C.value(xs,C.Width{w,d}) : S.Value} &
      {Nat.is_lt(k,S.rows(d)) == True{} : Bool}

def finishes(+s: Bool,+im: G.Expr,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,
             +xs: K.Rows(),+ys: K.Rows(),+k: Nat,+j: Nat,+b: Bool,+r: Z.Calls) -> Type:
  {A.answer(s,j,b,A.failed(s,im,fx,wd,fr,p,e,E.record(xs,ys),k)) ==
   P.issued(s,xs,Z.decide(k,j,b,r)) : S.Value}

def measured(+s: Bool,+xs: K.Rows(),+a: K.Rows(),+b: K.Rows(),+c: K.Rows(),+fx: G.Expr,+wd: G.Expr,
             +p: S.Policy,+e: G.Env,+k: Nat,+w: Nat,
             fixed: {A.second(s,fx,p,initial(xs,a,e),E.record(xs,a),k) == P.flag(xs,b,True{}) : S.Value},
             wide: {A.third(s,wd,p,middle(xs,a,b,e),E.record(xs,b),k) == C.value(xs,C.Width{w,c}) : S.Value}) ->
  {A.storage(s,fx,wd,p,initial(xs,a,e),E.record(xs,a),k) == P.flag(xs,c,Nat.is_ne(w,0n)) : S.Value}:
  +u = initial(xs,a,e)
  +query = A.storage(s,fx,wd,p,u,E.record(xs,a),k)
  +test = A.second(s,fx,p,u,E.record(xs,a),k)
  +value = A.third(s,wd,p,middle(xs,a,b,e),E.record(xs,b),k)
  Equal.trans(S.Value,query,A.wide(value),P.flag(xs,c,Nat.is_ne(w,0n)),
    P.fixed(s,xs,b,wd,p,u,k,test,fixed),P.width(xs,c,w,value,wide))

def step(+s: Bool,+im: G.Expr,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,
         +xs: K.Rows(),+ys: K.Rows(),+k: Nat,+j: Nat,+b: Bool,+r: Z.Calls,
         required: Replies(s,im,fx,wd,fr,p,e,xs,ys,k,r)) ->
  finishes(s,im,fx,wd,fr,p,e,xs,ys,k,j,b,r):
  match r:
    case Z.Failed{}:
      +v = A.failed(s,im,fx,wd,fr,p,e,E.record(xs,ys),k)
      %Equal.sym(S.Value,v,S.Fault{},required) : {A.answer(s,j,b,_) == S.Fault{} : S.Value}
      {==}
    case Z.Image{+u}:
      +input = E.record(xs,ys)
      +a = A.first(s,im,p,e,input,k)
      +test = A.failed(s,im,fx,wd,fr,p,e,input,k)
      P.passed(s,xs,u,j,b,test,False{},P.success(s,xs,u,fx,wd,fr,p,e,k,a,required))
    case Z.Unfixed{+u,+v}:
      (image,fixed) = required
      +input = E.record(xs,ys)
      +a = A.first(s,im,p,e,input,k)
      +test = A.failed(s,im,fx,wd,fr,p,e,input,k)
      +env = initial(xs,u,e)
      +r = E.record(xs,u)
      +x = A.backing(s,fx,wd,fr,p,env,r,k)
      +y = A.storage(s,fx,wd,p,env,r,k)
      P.passed(s,xs,v,j,b,test,True{},
        Equal.trans(S.Value,test,x,P.flag(xs,v,True{}),P.continue_image(s,xs,u,fx,wd,fr,p,e,k,a,image),
          P.reject(s,xs,v,fr,p,env,k,y,P.unfixed(s,xs,v,wd,p,env,k,A.second(s,fx,p,env,r,k),fixed))))
    case Z.Region{+u,+v,+w,+z}:
      (image,fixed,width,positive) = required
      +input = E.record(xs,ys)
      +a = A.first(s,im,p,e,input,k)
      +test = A.failed(s,im,fx,wd,fr,p,e,input,k)
      +env = initial(xs,u,e)
      +r = E.record(xs,u)
      +x = A.backing(s,fx,wd,fr,p,env,r,k)
      +y = A.storage(s,fx,wd,p,env,r,k)
      +issued = measured(s,xs,u,v,z,fx,wd,p,e,k,w,fixed,width)
      +stop : {y == P.flag(xs,z,True{}) : S.Value} =
        %positive : {y == P.flag(xs,z,_) : S.Value}
        issued
      P.passed(s,xs,z,j,b,test,True{},
        Equal.trans(S.Value,test,x,P.flag(xs,z,True{}),P.continue_image(s,xs,u,fx,wd,fr,p,e,k,a,image),
          P.reject(s,xs,z,fr,p,env,k,y,stop)))
    case Z.Frame{+u,+v,+z,+w,+d}:
      (image,fixed,width,frame,present) = required
      +input = E.record(xs,ys)
      +a = A.first(s,im,p,e,input,k)
      +test = A.failed(s,im,fx,wd,fr,p,e,input,k)
      +env = initial(xs,u,e)
      +r = E.record(xs,u)
      +x = A.backing(s,fx,wd,fr,p,env,r,k)
      +y = A.storage(s,fx,wd,p,env,r,k)
      +last = A.fourth(s,fr,p,final(xs,u,z,e),E.record(xs,z),k)
      +out = P.issued(s,xs,Z.compare(j,b,d,k,w))
      +go = measured(s,xs,u,v,z,fx,wd,p,e,k,0n,fixed,width)
      %Equal.sym(S.Value,test,x,P.continue_image(s,xs,u,fx,wd,fr,p,e,k,a,image)) :
        {A.answer(s,j,b,_) == out : S.Value}
      %Equal.sym(S.Value,x,A.last(k,last),P.compare(s,xs,z,fr,p,env,k,y,go)) :
        {A.answer(s,j,b,_) == out : S.Value}
      P.framed(s,xs,d,j,b,k,w,last,present,frame)
