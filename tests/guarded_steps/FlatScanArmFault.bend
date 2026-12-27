import Base
import ./FlatScanArm.bend as A
import ./FlatScanArmContract.bend as L
import ./FlatScanArmSelected.bend as P
import ./FlatScanArmTrace.bend as T
import ./FlatScanEntry.bend as E
import ./Goose.bend as G
import ./RegionCache.bend as C
import ./Semantics.bend as S
import ./TailRule.bend as K

# Follow the failed call only as far as the surrounding short circuit.
# The frame and width return a word, the other two queries a Boolean.
def Halt(+s: Bool,+im: G.Expr,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,
         +xs: K.Rows(),ys: K.Rows(),+k: Nat,f: T.Failure) -> Type:
  match f:
    case T.AtImage{}:
      {A.first(s,im,p,e,E.record(xs,ys),k) == S.Fault{} : S.Value}
    case T.AtFixed{+a}:
      {A.first(s,im,p,e,E.record(xs,ys),k) == P.flag(xs,a,False{}) : S.Value} &
      {A.second(s,fx,p,L.initial(xs,a,e),E.record(xs,a),k) == S.Fault{} : S.Value}
    case T.AtWidth{+a,+b}:
      {A.first(s,im,p,e,E.record(xs,ys),k) == P.flag(xs,a,False{}) : S.Value} &
      {A.second(s,fx,p,L.initial(xs,a,e),E.record(xs,a),k) == P.flag(xs,b,True{}) : S.Value} &
      {A.third(s,wd,p,L.middle(xs,a,b,e),E.record(xs,b),k) == S.Fault{} : S.Value}
    case T.AtFrame{+a,+b,+c}:
      {A.first(s,im,p,e,E.record(xs,ys),k) == P.flag(xs,a,False{}) : S.Value} &
      {A.second(s,fx,p,L.initial(xs,a,e),E.record(xs,a),k) == P.flag(xs,b,True{}) : S.Value} &
      {A.third(s,wd,p,L.middle(xs,a,b,e),E.record(xs,b),k) == C.value(xs,C.Width{0n,c}) : S.Value} &
      {A.fourth(s,fr,p,L.final(xs,a,c,e),E.record(xs,c),k) == S.Fault{} : S.Value}

def image(+s: Bool,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,
          failed: {v == S.Fault{} : S.Value}) ->
  {A.after_image(s,fx,wd,fr,p,e,k,v) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,v,S.Fault{},failed) : {A.after_image(s,fx,wd,fr,p,e,k,_) == S.Fault{} : S.Value}
  {==}

def next(+s: Bool,+xs: K.Rows(),+a: K.Rows(),+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,
         +p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,no: {v == P.flag(xs,a,False{}) : S.Value},
         failed: {A.backing(s,fx,wd,fr,p,L.initial(xs,a,e),E.record(xs,a),k) == S.Fault{} : S.Value}) ->
  {A.after_image(s,fx,wd,fr,p,e,k,v) == S.Fault{} : S.Value}:
  +u = A.backing(s,fx,wd,fr,p,L.initial(xs,a,e),E.record(xs,a),k)
  Equal.trans(S.Value,A.after_image(s,fx,wd,fr,p,e,k,v),u,S.Fault{},P.continue_image(s,xs,a,fx,wd,fr,p,e,k,v,no),failed)

def fixed(+s: Bool,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,
          failed: {v == S.Fault{} : S.Value}) ->
  {A.after_size(s,fr,p,e,k,A.after_fixed(s,wd,p,e,k,v)) == S.Fault{} : S.Value}:
  %Equal.sym(S.Value,v,S.Fault{},failed) :
    {A.after_size(s,fr,p,e,k,A.after_fixed(s,wd,p,e,k,_)) == S.Fault{} : S.Value}
  {==}

def width(+s: Bool,+xs: K.Rows(),+b: K.Rows(),+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,
          +k: Nat,+v: S.Value,yes: {v == P.flag(xs,b,True{}) : S.Value},
          failed: {A.third(s,wd,p,P.scope(xs,b,e,70n,False{}),E.record(xs,b),k) == S.Fault{} : S.Value}) ->
  {A.after_size(s,fr,p,e,k,A.after_fixed(s,wd,p,e,k,v)) == S.Fault{} : S.Value}:
  +actual = A.third(s,wd,p,P.scope(xs,b,e,70n,False{}),E.record(xs,b),k)
  +out = A.wide(actual)
  %Equal.sym(S.Value,A.after_fixed(s,wd,p,e,k,v),out,P.fixed(s,xs,b,wd,p,e,k,v,yes)) :
    {A.after_size(s,fr,p,e,k,_) == S.Fault{} : S.Value}
  %Equal.sym(S.Value,actual,S.Fault{},failed) : {A.after_size(s,fr,p,e,k,A.wide(_)) == S.Fault{} : S.Value}
  {==}

def frame(+s: Bool,+xs: K.Rows(),+c: K.Rows(),+fr: G.Expr,+p: S.Policy,+e: G.Env,+k: Nat,+v: S.Value,
          zero: {v == P.flag(xs,c,False{}) : S.Value},
          failed: {A.fourth(s,fr,p,P.scope(xs,c,e,89n,False{}),E.record(xs,c),k) == S.Fault{} : S.Value}) ->
  {A.after_size(s,fr,p,e,k,v) == S.Fault{} : S.Value}:
  +u = A.fourth(s,fr,p,P.scope(xs,c,e,89n,False{}),E.record(xs,c),k)
  %Equal.sym(S.Value,A.after_size(s,fr,p,e,k,v),A.last(k,u),P.compare(s,xs,c,fr,p,e,k,v,zero)) :
    {_ == S.Fault{} : S.Value}
  %Equal.sym(S.Value,u,S.Fault{},failed) : {A.last(k,_) == S.Fault{} : S.Value}
  {==}

def failed(+s: Bool,+im: G.Expr,+fx: G.Expr,+wd: G.Expr,+fr: G.Expr,+p: S.Policy,+e: G.Env,
           +xs: K.Rows(),+ys: K.Rows(),+k: Nat,+f: T.Failure,stop: Halt(s,im,fx,wd,fr,p,e,xs,ys,k,f)) ->
  {A.failed(s,im,fx,wd,fr,p,e,E.record(xs,ys),k) == S.Fault{} : S.Value}:
  match f:
    case T.AtImage{}: image(s,fx,wd,fr,p,e,k,A.first(s,im,p,e,E.record(xs,ys),k),stop)
    case T.AtFixed{+a}:
      (no,halt) = stop
      +u = L.initial(xs,a,e)
      +test = A.second(s,fx,p,u,E.record(xs,a),k)
      next(s,xs,a,fx,wd,fr,p,e,k,A.first(s,im,p,e,E.record(xs,ys),k),no,fixed(s,wd,fr,p,u,k,test,halt))
    case T.AtWidth{+a,+b}:
      (no,yes,halt) = stop
      +u = L.initial(xs,a,e)
      +test = A.second(s,fx,p,u,E.record(xs,a),k)
      next(s,xs,a,fx,wd,fr,p,e,k,A.first(s,im,p,e,E.record(xs,ys),k),no,width(s,xs,b,wd,fr,p,u,k,test,yes,halt))
    case T.AtFrame{+a,+b,+c}:
      (no,yes,zero,halt) = stop
      +u = L.initial(xs,a,e)
      +measured = A.storage(s,fx,wd,p,u,E.record(xs,a),k)
      next(s,xs,a,fx,wd,fr,p,e,k,A.first(s,im,p,e,E.record(xs,ys),k),no,frame(s,xs,c,fr,p,u,k,measured,
        L.measured(s,xs,a,b,c,fx,wd,p,e,k,0n,yes,zero),halt))
