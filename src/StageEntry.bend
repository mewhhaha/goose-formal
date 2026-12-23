import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./GuardEntry.bend as E
import ./ImageTypeCache.bend as K
import ./ImageTypeExpr.bend as X
import ./ImageTypeRule.bend as Y
import ./ImageTypeTotal.bend as T
import ./ImageGraph.bend as H
import ./Requires.bend as Q
import ./RunFrame.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeDecision.bend as J
import ./SizeGraph.bend as A
import ./StageCapture.bend as C
import ./StageDispatch.bend as D
import ./StageRule.bend as Rule
import ./Token.bend as V

def Allowed(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> Data:
  {G.execute(Q.entry(),C.input(xs,ys,i),S.Exact{}) == S.bit(True{}) : S.Value}

# Name the three requirements in the contract. Only one of the two
# selected branches is evaluated.
def self(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.If{_,G.Binary{S.And{},x,_},_}}: x
    case _: G.Abort{}

def image(e: G.Expr) -> G.Expr:
  match e:
    case G.Binary{S.Or{},_,G.If{_,_,x}}: x
    case _: G.Abort{}

def layout(+j: S.Value,env: G.Env) -> S.Value:
  S.seq(j,G.execute(G.RankedLayout{0n,5n,4n,1n,A.shape()},G.Bind{1n,j,env},S.Exact{}))

def columns(outside: S.Value,+live: Bool,+row: List<&2,Nat>,one: S.Value,three: S.Value,env: G.Env) -> S.Value:
  +mode = S.within(live,S.word(S.cell(row,9n)))
  E.either(outside,S.choose(E.both(X.eq(S.within(live,S.word(S.cell(row,0n))),5n),E.either(X.eq(mode,3n),X.eq(mode,4n))),
    E.both(one,layout(S.within(live,S.word(S.cell(row,1n))),env)),three))

def one(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  G.execute(self(Q.entry()),C.input(xs,ys,i),S.Exact{})

def three(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> S.Value:
  G.execute(image(Q.entry()),C.input(xs,ys,i),S.Exact{})

def split(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {G.execute(Q.entry(),C.input(xs,ys,i),S.Exact{}) ==
   columns(X.guard(i,ys),Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),one(xs,ys,i),three(xs,ys,i),C.input(xs,ys,i)) : S.Value}:
  {==}

def nested(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {one(xs,ys,i) == R.require(xs,ys,i) : S.Value}:
  +live = Nat.is_lt(i,S.rows(ys))
  +row = S.row_at(ys,i)
  +env = C.input(xs,ys,i)
  %R.loaded(live,row,1n,env,self(Q.entry()),E.require(xs,ys,S.cell(row,1n)),{==}) :
    {one(xs,ys,i) == E.either(S.bit(Cmp.is_lt(Z.compare(i,0n))),_) : S.Value}
  {==}

# Outside the signed bounds the contract holds at once. Otherwise the
# first load in the condition needs the row to exist.
def reached(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            ok: Allowed(xs,ys,i),out: {Y.outside(i,ys) == False{} : Bool}) ->
  {columns(S.bit(False{}),Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),one(xs,ys,i),three(xs,ys,i),C.input(xs,ys,i)) ==
   S.bit(True{}) : S.Value}:
  %out : {columns(S.bit(_),Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),one(xs,ys,i),three(xs,ys,i),C.input(xs,ys,i)) ==
    S.bit(True{}) : S.Value}
  %K.guard(i,ys) : {columns(_,Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),one(xs,ys,i),three(xs,ys,i),C.input(xs,ys,i)) ==
    S.bit(True{}) : S.Value}
  ok

def Missing(+b: Bool,+row: List<&2,Nat>,+a: S.Value,+c: S.Value,+env: G.Env) -> Data:
  {columns(S.bit(False{}),b,row,a,c,env) == S.bit(True{}) : S.Value}

def present(+b: Bool,+row: List<&2,Nat>,+a: S.Value,+c: S.Value,+env: G.Env,
            ok: Missing(b,row,a,c,env)) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},V.yes(S.Fault{},ok))

def inside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           ok: Allowed(xs,ys,i),out: {Y.outside(i,ys) == False{} : Bool}) ->
  {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}:
  present(Nat.is_lt(i,S.rows(ys)),S.row_at(ys,i),one(xs,ys,i),three(xs,ys,i),C.input(xs,ys,i),reached(xs,ys,i,ok,out))

def chosen(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,
           +ok: Allowed(xs,ys,i),+out: {Y.outside(i,ys) == False{} : Bool},
           grow: {Rule.growing(S.row_at(ys,i)) == b : Bool}) ->
  {S.choose(S.bit(b),E.both(one(xs,ys,i),S.bit(A.allowed(xs,ys,S.cell(S.row_at(ys,i),1n)))),three(xs,ys,i)) == S.bit(True{}) : S.Value}:
  +row = S.row_at(ys,i)
  +left = E.both(one(xs,ys,i),S.bit(A.allowed(xs,ys,S.cell(row,1n))))
  +right = three(xs,ys,i)
  %grow : {S.choose(S.bit(_),left,right) == S.bit(True{}) : S.Value}
  %D.tag(Nat.is_eq(S.cell(row,0n),5n),Nat.is_eq(S.cell(row,9n),3n),Nat.is_eq(S.cell(row,9n),4n)) :
    {S.choose(_,left,right) == S.bit(True{}) : S.Value}
  %inside(xs,ys,i,ok,out) :
    {columns(S.bit(False{}),_,row,one(xs,ys,i),right,C.input(xs,ys,i)) == S.bit(True{}) : S.Value}
  reached(xs,ys,i,ok,out)

def left(+a: S.Value,+b: Bool,ok: V.Active(E.both(a,S.bit(b)))) -> {a == S.bit(True{}) : S.Value}:
  match a:
    case S.Good{S.Bit{True{}}}: {==}
    case S.Good{S.Bit{False{}}}: match ok:
    case S.Fault{}: match ok:
    case S.Good{S.Word{_}}: match ok:
    case S.Good{S.Limit{True{},_}}: match ok:
    case S.Good{S.Limit{False{},_}}: match ok:
    case S.Good{S.Power{_}}: match ok:
    case S.Good{S.Flags{_}}: match ok:
    case S.Good{S.Int{_,_}}: match ok:
    case S.Good{S.Float{_,_}}: match ok:
    case S.Good{S.View{_,_,_}}: match ok:
    case S.Good{S.Pair{_,_}}: match ok:
    case S.Good{S.Buffer{_,_}}: match ok:
    case S.Good{S.Table{_}}: match ok:
    case S.Good{S.Row{_}}: match ok:
    case S.Good{S.PendingRow{_}}: match ok:
    case S.Good{S.EmptyRecord{}}: match ok:
    case S.Good{S.Field{_,_,_}}: match ok:

def growing(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +ok: Allowed(xs,ys,i),+out: {Y.outside(i,ys) == False{} : Bool},
            +grow: {Rule.growing(S.row_at(ys,i)) == True{} : Bool}) -> R.Allowed(xs,ys,i):
  +v = A.allowed(xs,ys,S.cell(S.row_at(ys,i),1n))
  %nested(xs,ys,i) : {_ == S.bit(True{}) : S.Value}
  left(one(xs,ys,i),v,V.yes(E.both(one(xs,ys,i),S.bit(v)),chosen(xs,ys,i,True{},ok,out,grow)))

def element(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +ok: Allowed(xs,ys,i),+out: {Y.outside(i,ys) == False{} : Bool},
            +grow: {Rule.growing(S.row_at(ys,i)) == True{} : Bool}) ->
  {A.allowed(xs,ys,S.cell(S.row_at(ys,i),1n)) == True{} : Bool}:
  +a = A.allowed(xs,ys,S.cell(S.row_at(ys,i),1n))
  V.enabled(True{},a,V.yes(S.bit(a),
    %Equal.trans(S.Value,one(xs,ys,i),R.require(xs,ys,i),S.bit(True{}),nested(xs,ys,i),growing(xs,ys,i,ok,out,grow)) :
      {E.both(_,S.bit(a)) == S.bit(True{}) : S.Value}
    chosen(xs,ys,i,True{},ok,out,grow)))

def both(+a: Bool,+b: Bool) -> {E.both(S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

# The image contract already admits every key outside the bounds.
def pictured(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {three(xs,ys,i) == S.bit(T.allowed(xs,ys,i)) : S.Value}:
  +a = A.allowed(xs,ys,i)
  +b = H.allowed(xs,ys,i)
  +goal = S.bit(T.allowed(xs,ys,i))
  %Equal.sym(S.Value,X.guard(i,ys),S.bit(Y.outside(i,ys)),K.guard(i,ys)) :
    {E.either(_,E.both(S.bit(a),S.bit(b))) == goal : S.Value}
  %Equal.sym(S.Value,E.both(S.bit(a),S.bit(b)),S.bit(Bool.and(a,b)),both(a,b)) :
    {E.either(S.bit(Y.outside(i,ys)),_) == goal : S.Value}
  J.either(Y.outside(i,ys),Bool.and(a,b))

def pick(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,
         +ok: Allowed(xs,ys,i),+out: {Y.outside(i,ys) == b : Bool},
         other: {Bool.and(Bool.not(b),Rule.growing(S.row_at(ys,i))) == False{} : Bool}) ->
  {T.allowed(xs,ys,i) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(Bool,Y.outside(i,ys),True{},out) :
        {Bool.or(_,Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i))) == True{} : Bool}
      {==}
    case False{}:
      V.enabled(True{},T.allowed(xs,ys,i),V.yes(S.bit(T.allowed(xs,ys,i)),
        %pictured(xs,ys,i) : {_ == S.bit(True{}) : S.Value}
        chosen(xs,ys,i,False{},ok,out,other)))

def picture(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: Allowed(xs,ys,i),
            other: {Bool.and(Bool.not(Y.outside(i,ys)),Rule.growing(S.row_at(ys,i))) == False{} : Bool}) ->
  {T.allowed(xs,ys,i) == True{} : Bool}:
  pick(xs,ys,i,Y.outside(i,ys),ok,{==},other)
