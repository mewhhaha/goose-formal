import Base
import ./ImageGraph.bend as I
import ./ImageTypeRule.bend as X
import ./RegionCacheFrame.bend as E
import ./RegionGraphFrame.bend as T
import ./RegionGraphPreserve.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as A
import ./StageRule.bend as W
import ./StorageGraph.bend as H
import ./StorageRule.bend as R
import ./TailGraph.bend as G
import ./TailRule.bend as U

# A search compares every later table with the one it started from. Each
# condition below reads only columns that no query in the history revises.
def cell(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,+k: Nat,
         done: T.Done(xs,ys,zs,log),ok: T.Safe(xs,ys,log),
         stable: {F.stable(F.Cell{i,k}) == True{} : Bool},apart: {E.unaltered(F.Cell{i,k}) == True{} : Bool}) ->
  {S.cell(S.row_at(zs,i),k) == S.cell(S.row_at(ys,i),k) : Nat}:
  T.read(xs,ys,zs,log,F.Cell{i,k},done,ok,
    %Equal.sym(Bool,F.stable(F.Cell{i,k}),True{},stable) : {Bool.and(_,E.unaltered(F.Cell{i,k})) == True{} : Bool} apart)

def count(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,
          done: T.Done(xs,ys,zs,log),ok: T.Safe(xs,ys,log)) -> {S.rows(zs) == S.rows(ys) : Nat}:
  T.read(xs,ys,zs,log,F.Count{},done,ok,{==})

def head(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
         +done: T.Done(xs,ys,zs,log),+ok: T.Safe(xs,ys,log)) ->
  {R.first(xs,S.row_at(zs,i)) == R.first(xs,S.row_at(ys,i)) : D.Cursor}:
  +new = S.row_at(zs,i)
  +old = S.row_at(ys,i)
  +goal = R.first(xs,old)
  %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),cell(xs,ys,zs,log,i,0n,done,ok,{==},{==})) :
    {H.fields(xs,_,S.cell(new,4n),S.cell(new,3n)) == goal : D.Cursor}
  %Equal.sym(Nat,S.cell(new,4n),S.cell(old,4n),cell(xs,ys,zs,log,i,4n,done,ok,{==},{==})) :
    {H.fields(xs,S.cell(old,0n),_,S.cell(new,3n)) == goal : D.Cursor}
  %Equal.sym(Nat,S.cell(new,3n),S.cell(old,3n),cell(xs,ys,zs,log,i,3n,done,ok,{==},{==})) :
    {H.fields(xs,S.cell(old,0n),S.cell(old,4n),_) == goal : D.Cursor}
  {==}

def path(+s: S.Schedule,+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+at: D.Cursor,
         +done: T.Done(xs,ys,zs,log),+ok: T.Safe(xs,ys,log)) ->
  {H.valid(s,xs,zs,at) == H.valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{S.Visit{+sub,+tail}} D.At{+i}:
      +t : S.Schedule = S.Visit{sub,tail}
      +new = S.row_at(zs,i)
      +old = S.row_at(ys,i)
      +goal = Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.edge(sub,tail,xs,ys,old)))
      +c = H.valid(sub,xs,ys,D.At{S.cell(old,1n)})
      +r = H.valid(t,xs,ys,R.first(xs,old))
      Equal.trans(Bool,H.valid(S.Query{t},xs,zs,D.At{i}),Bool.or(X.outside(i,zs),Bool.and(K.small(i),H.edge(sub,tail,xs,zs,new))),
        H.valid(S.Query{t},xs,ys,D.At{i}),H.query(sub,tail,xs,zs,i),
        (%Equal.sym(Bool,H.valid(S.Query{t},xs,ys,D.At{i}),goal,H.query(sub,tail,xs,ys,i)) :
          {Bool.or(X.outside(i,zs),Bool.and(K.small(i),H.edge(sub,tail,xs,zs,new))) == _ : Bool}
        %Equal.sym(Nat,S.rows(zs),S.rows(ys),count(xs,ys,zs,log,done,ok)) :
          {Bool.or(Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,_))),
            Bool.and(K.small(i),H.edge(sub,tail,xs,zs,new))) == goal : Bool}
        %Equal.sym(Bool,H.valid(t,xs,zs,R.first(xs,new)),H.valid(t,xs,ys,R.first(xs,new)),path(t,xs,ys,zs,log,R.first(xs,new),done,ok)) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            H.valid(sub,xs,zs,D.At{S.cell(new,1n)}),_))) == goal : Bool}
        %Equal.sym(Bool,H.valid(sub,xs,zs,D.At{S.cell(new,1n)}),H.valid(sub,xs,ys,D.At{S.cell(new,1n)}),
          path(sub,xs,ys,zs,log,D.At{S.cell(new,1n)},done,ok)) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            _,H.valid(t,xs,ys,R.first(xs,new))))) == goal : Bool}
        %Equal.sym(D.Cursor,R.first(xs,new),R.first(xs,old),head(xs,ys,zs,log,i,done,ok)) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            H.valid(sub,xs,ys,D.At{S.cell(new,1n)}),H.valid(t,xs,ys,_)))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,1n),S.cell(old,1n),cell(xs,ys,zs,log,i,1n,done,ok,{==},{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.joined(S.cell(new,0n),S.cell(new,9n),S.cell(new,2n),
            H.valid(sub,xs,ys,D.At{_}),r))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),cell(xs,ys,zs,log,i,0n,done,ok,{==},{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.joined(_,S.cell(new,9n),S.cell(new,2n),c,r))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,9n),S.cell(old,9n),cell(xs,ys,zs,log,i,9n,done,ok,{==},{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.joined(S.cell(old,0n),_,S.cell(new,2n),c,r))) == goal : Bool}
        %Equal.sym(Nat,S.cell(new,2n),S.cell(old,2n),cell(xs,ys,zs,log,i,2n,done,ok,{==},{==})) :
          {Bool.or(X.outside(i,ys),Bool.and(K.small(i),H.joined(S.cell(old,0n),S.cell(old,9n),_,c,r))) == goal : Bool}
        {==}))
    case S.Visit{+sub,+tail} D.At{+j}:
      +row = S.row_at(xs,j)
      +key : D.Cursor = D.At{D.wide(row,10n)}
      +next : D.Cursor = D.At{D.wide(row,6n)}
      +goal = H.valid(S.Visit{sub,tail},xs,ys,D.At{j})
      %Equal.sym(Bool,H.valid(sub,xs,zs,key),H.valid(sub,xs,ys,key),path(sub,xs,ys,zs,log,key,done,ok)) :
        {A.link(xs,j,_,H.valid(tail,xs,zs,next)) == goal : Bool}
      %Equal.sym(Bool,H.valid(tail,xs,zs,next),H.valid(tail,xs,ys,next),path(tail,xs,ys,zs,log,next,done,ok)) :
        {A.link(xs,j,H.valid(sub,xs,ys,key),_) == goal : Bool}
      {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.Query{S.Visit{_,_}} D.Outside{}: {==}
    case S.Query{S.Visit{_,_}} D.NoFields{}: {==}
    case S.Query{S.Query{_}} _: {==}
    case S.Query{S.NoChild{}} _: {==}
    case S.Query{S.Exhausted{}} _: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def storage(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
            +done: T.Done(xs,ys,zs,log),+ok: T.Safe(xs,ys,log)) ->
  {H.allowed(xs,zs,i) == H.allowed(xs,ys,i) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),count(xs,ys,zs,log,done,ok)) :
    {H.valid(S.schedule(1n+_,1n+S.rows(xs)),xs,zs,D.At{i}) == H.allowed(xs,ys,i) : Bool}
  path(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),xs,ys,zs,log,D.At{i},done,ok)

def layout(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
           done: T.Done(xs,ys,zs,log),ok: T.Safe(xs,ys,log)) ->
  {A.allowed(xs,zs,i) == A.allowed(xs,ys,i) : Bool}:
  P.sized(xs,ys,zs,P.Logged{log},i,done,ok)

def element(+out: Bool,+a: Bool,+k: Nat,+d: Nat,+n: Nat,+b: Bool) -> Bool:
  Bool.or(out,Bool.and(a,Bool.or(Nat.is_ne(k,8n),Bool.and(Bool.and(D.nonnegative(d),Nat.is_lt(d,n)),b))))

def image(+xs: U.Rows(),+ys: U.Rows(),+zs: U.Rows(),+log: T.Trace,+i: Nat,
          +done: T.Done(xs,ys,zs,log),+ok: T.Safe(xs,ys,log)) ->
  {G.image(xs,zs,i) == G.image(xs,ys,i) : Bool}:
  +new = S.row_at(zs,i)
  +old = S.row_at(ys,i)
  +n = S.rows(xs)
  +goal = G.image(xs,ys,i)
  %Equal.sym(Bool,X.outside(i,zs),X.outside(i,ys),P.outside(xs,ys,zs,log,i,done,ok)) :
    {element(_,A.allowed(xs,zs,i),S.cell(new,0n),S.cell(new,3n),n,I.allowed(xs,zs,i)) == goal : Bool}
  %Equal.sym(Bool,A.allowed(xs,zs,i),A.allowed(xs,ys,i),layout(xs,ys,zs,log,i,done,ok)) :
    {element(X.outside(i,ys),_,S.cell(new,0n),S.cell(new,3n),n,I.allowed(xs,zs,i)) == goal : Bool}
  %Equal.sym(Bool,I.allowed(xs,zs,i),I.allowed(xs,ys,i),P.imaged(xs,ys,zs,P.Logged{log},i,done,ok)) :
    {element(X.outside(i,ys),A.allowed(xs,ys,i),S.cell(new,0n),S.cell(new,3n),n,_) == goal : Bool}
  %Equal.sym(Nat,S.cell(new,0n),S.cell(old,0n),cell(xs,ys,zs,log,i,0n,done,ok,{==},{==})) :
    {element(X.outside(i,ys),A.allowed(xs,ys,i),_,S.cell(new,3n),n,I.allowed(xs,ys,i)) == goal : Bool}
  %Equal.sym(Nat,S.cell(new,3n),S.cell(old,3n),cell(xs,ys,zs,log,i,3n,done,ok,{==},{==})) :
    {element(X.outside(i,ys),A.allowed(xs,ys,i),S.cell(old,0n),_,n,I.allowed(xs,ys,i)) == goal : Bool}
  {==}
