import Base
import ./ClonePlan.bend as L
import ./ClonePreserve.bend as C
import ./ImageGraph.bend as O
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as V
import ./PrefixRule.bend as R
import ./PrefixStable.bend as E
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U

def valid(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor) -> Bool:
  S.prefix(s,A.shape(),O.arrays(),xs,ys,D.index(at))

# A query outside the table returns before any other call. Only the
# root can start with a key past the end.
def permitted(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.or(X.outside(i,ys),valid(s,xs,ys,D.At{i}))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat) -> Bool:
  permitted(R.plan(xs,ys),xs,ys,i)

# The unchecked interpreter needs no premise. The one with call checks
# needs the premise of every call that it can still reach.
def Holds(check: Bool,a: Bool) -> Data:
  {Bool.pick(Bool,check,a,True{}) == True{} : Bool}

def left(+check: Bool,+a: Bool,+b: Bool,ok: Holds(check,Bool.and(a,b))) -> Holds(check,a):
  match check:
    case False{}: {==}
    case True{}: U.left(a,b,ok)

def right(+check: Bool,+a: Bool,+b: Bool,ok: Holds(check,Bool.and(a,b))) -> Holds(check,b):
  match check:
    case False{}: {==}
    case True{}: U.right(a,b,ok)

def later(+a: Bool,+b: Bool,ok: {b == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: ok

def entered(+check: Bool,+a: Bool,+b: Bool,ok: Holds(check,b)) -> Holds(check,Bool.or(a,b)):
  match check:
    case False{}: {==}
    case True{}: later(a,b,ok)

def other(+check: Bool,+a: Bool,+b: Bool,no: {a == False{} : Bool},ok: Holds(check,Bool.or(a,b))) -> Holds(check,b):
  %no : Holds(check,Bool.or(_,b))
  ok

def declared(row: List<&2,Nat>) -> Bool:
  S.declared(A.shape(),row)

def deep(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>) -> Bool:
  Bool.and(declared(row),valid(s,xs,ys,A.start(xs,row)))

def edge(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(O.allowed(xs,ys,i),deep(s,xs,ys,S.row_at(ys,i)))

def calls(s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.and(A.allowed(xs,ys,i),Bool.or(Cmp.is_lt(Z.compare(i,0n)),edge(s,xs,ys,i)))

def query(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  {valid(S.Query{s},xs,ys,D.At{i}) == calls(s,xs,ys,i) : Bool}:
  +row = S.row_at(ys,i)
  +a = A.allowed(xs,ys,i)
  +b = O.allowed(xs,ys,i)
  %A.index(xs,row) : {valid(S.Query{s},xs,ys,D.At{i}) == Bool.and(a,Bool.or(Cmp.is_lt(Z.compare(i,0n)),
    Bool.and(b,Bool.and(declared(row),S.prefix(s,A.shape(),O.arrays(),xs,ys,_))))) : Bool}
  {==}

def negative(+i: Nat,+ys: List<&2,List<&2,Nat>>,out: {X.outside(i,ys) == False{} : Bool}) ->
  {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}:
  V.nonnegative(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),out)

def ready(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: Holds(check,permitted(S.Query{s},xs,ys,i))) ->
  Holds(check,calls(s,xs,ys,i)):
  %query(s,xs,ys,i) : Holds(check,_)
  other(check,X.outside(i,ys),valid(S.Query{s},xs,ys,D.At{i}),out,ok)

def scanned(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +out: {X.outside(i,ys) == False{} : Bool},ok: Holds(check,permitted(S.Query{s},xs,ys,i))) ->
  Holds(check,edge(s,xs,ys,i)):
  +sign = Cmp.is_lt(Z.compare(i,0n))
  other(check,sign,edge(s,xs,ys,i),negative(i,ys,out),
    right(check,A.allowed(xs,ys,i),Bool.or(sign,edge(s,xs,ys,i)),ready(check,s,xs,ys,i,out,ok)))

def sized(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          out: {X.outside(i,ys) == False{} : Bool},ok: Holds(check,permitted(S.Query{s},xs,ys,i))) ->
  Holds(check,A.allowed(xs,ys,i)):
  left(check,A.allowed(xs,ys,i),Bool.or(Cmp.is_lt(Z.compare(i,0n)),edge(s,xs,ys,i)),ready(check,s,xs,ys,i,out,ok))

# A member needs the size query for its key, and the image query too
# when that key names a row.
def image_ready(+n: Bool,+m: Bool,+a: Bool,+b: Bool,+rest: Bool,ok: {Bool.and(a,Bool.or(n,Bool.and(b,rest))) == True{} : Bool}) ->
  {Bool.or(Bool.or(n,m),Bool.and(a,b)) == True{} : Bool}:
  match n m a b:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} True{}: {==}
    case False{} False{} True{} False{}: ok
    case False{} False{} False{} _: ok

def member(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
           shape: {L.valid(s,True{}) == True{} : Bool},ok: Holds(check,valid(s,xs,ys,D.At{k}))) ->
  Holds(check,A.allowed(xs,ys,k)) & Holds(check,V.allowed(xs,ys,k)):
  match check s:
    case False{} _: ({==},{==})
    case True{} S.Query{+t}:
      +sign = Cmp.is_lt(Z.compare(k,0n))
      +full : {calls(t,xs,ys,k) == True{} : Bool} = %query(t,xs,ys,k) : {_ == True{} : Bool} ok
      (U.left(A.allowed(xs,ys,k),Bool.or(sign,edge(t,xs,ys,k)),full),
       image_ready(sign,Cmp.is_ge(Z.compare(k,S.rows(ys))),A.allowed(xs,ys,k),O.allowed(xs,ys,k),deep(t,xs,ys,S.row_at(ys,k)),full))
    case True{} S.NoChild{}: U.impossible({A.allowed(xs,ys,k) == True{} : Bool} & {V.allowed(xs,ys,k) == True{} : Bool},ok)
    case True{} S.Exhausted{}: U.impossible({A.allowed(xs,ys,k) == True{} : Bool} & {V.allowed(xs,ys,k) == True{} : Bool},ok)
    case True{} S.Visit{a,b}: U.impossible({A.allowed(xs,ys,k) == True{} : Bool} & {V.allowed(xs,ys,k) == True{} : Bool},shape)

def link(+xs: List<&2,List<&2,Nat>>,+j: Nat,a: Bool,b: Bool) -> Bool:
  Bool.and(Nat.is_lt(j,S.rows(xs)),Bool.and(Bool.pick(Bool,D.active(S.row_at(xs,j)),a,True{}),b))

def links(+check: Bool,+s: S.Schedule,+t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,
          live: {D.nonnegative(j) == True{} : Bool},ok: Holds(check,valid(S.Visit{s,t},xs,ys,D.At{j}))) ->
  Holds(check,link(xs,j,valid(s,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),valid(t,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}))):
  +l = link(xs,j,valid(s,xs,ys,D.At{D.wide(S.row_at(xs,j),10n)}),valid(t,xs,ys,D.At{D.wide(S.row_at(xs,j),6n)}))
  %live : Holds(check,Bool.pick(Bool,_,l,True{}))
  ok

# With a valid declaration, the cursor of the entry condition is the
# one that the loop starts from.
def starts(+a: Bool,+b: Bool,+at: D.Cursor,ok: {Bool.or(Bool.not(a),b) == True{} : Bool}) ->
  {Bool.pick(D.Cursor,Bool.and(a,b),at,D.NoFields{}) == Bool.pick(D.Cursor,a,at,D.NoFields{}) : D.Cursor}:
  match a:
    case False{}: {==}
    case True{}:
      %Equal.sym(Bool,b,True{},ok) : {Bool.pick(D.Cursor,_,at,D.NoFields{}) == at : D.Cursor}
      {==}

def head(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,ok: {declared(row) == True{} : Bool}) ->
  {A.start(xs,row) == R.first(xs,row) : D.Cursor}:
  +k = S.cell(row,0n)
  +d = S.cell(row,3n)
  starts(Bool.or(Nat.is_eq(k,8n),Nat.is_eq(k,9n)),D.nonnegative(d),
    Bool.pick(D.Cursor,Nat.is_lt(d,S.rows(xs)),D.At{D.wide(S.row_at(xs,d),4n)},D.Outside{}),ok)

def descend(+check: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,
            +ok: Holds(check,deep(s,xs,ys,row))) -> Holds(check,valid(s,xs,ys,R.first(xs,row))):
  match check:
    case False{}: {==}
    case True{}:
      +v = valid(s,xs,ys,A.start(xs,row))
      %head(xs,row,U.left(declared(row),v,ok)) : {valid(s,xs,ys,_) == True{} : Bool}
      U.right(declared(row),v,ok)

# The premise reads only columns outside the memo cells. It therefore
# stays valid for the table that an earlier call returned.
def same_row(+op: E.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+b: Bool,+i: Nat,
             +same: E.Done(xs,ys,zs,op,b)) -> {declared(S.row_at(zs,i)) == declared(S.row_at(ys,i)) : Bool}:
  +new = S.row_at(zs,i)
  +old = S.row_at(ys,i)
  %E.read(op,xs,ys,zs,b,F.Cell{i,0n},same,{==}) :
    {declared(new) == Bool.or(Bool.not(Bool.or(Nat.is_eq(_,8n),Nat.is_eq(_,9n))),D.nonnegative(S.cell(old,3n))) : Bool}
  %E.read(op,xs,ys,zs,b,F.Cell{i,3n},same,{==}) :
    {declared(new) == Bool.or(Bool.not(Bool.or(Nat.is_eq(S.cell(new,0n),8n),Nat.is_eq(S.cell(new,0n),9n))),D.nonnegative(_)) : Bool}
  {==}

def same_start(+op: E.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+zs: List<&2,List<&2,Nat>>,+b: Bool,+i: Nat,
               +same: E.Done(xs,ys,zs,op,b)) -> {A.start(xs,S.row_at(zs,i)) == A.start(xs,S.row_at(ys,i)) : D.Cursor}:
  +new = S.row_at(zs,i)
  +old = S.row_at(ys,i)
  %E.read(op,xs,ys,zs,b,F.Cell{i,0n},same,{==}) : {A.start(xs,new) == D.first(xs,_,S.cell(old,3n)) : D.Cursor}
  %E.read(op,xs,ys,zs,b,F.Cell{i,3n},same,{==}) : {A.start(xs,new) == D.first(xs,S.cell(new,0n),_) : D.Cursor}
  {==}

def kept(+s: S.Schedule,+op: E.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +zs: List<&2,List<&2,Nat>>,+b: Bool,+at: D.Cursor,+same: E.Done(xs,ys,zs,op,b)) ->
  {valid(s,xs,zs,at) == valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{+t} D.At{+i}:
      +new = S.row_at(zs,i)
      +old = S.row_at(ys,i)
      +sign = Cmp.is_lt(Z.compare(i,0n))
      +goal = calls(t,xs,zs,i)
      +a = A.allowed(xs,ys,i)
      +o = O.allowed(xs,ys,i)
      %Equal.sym(Bool,valid(S.Query{t},xs,zs,D.At{i}),goal,query(t,xs,zs,i)) : {_ == valid(S.Query{t},xs,ys,D.At{i}) : Bool}
      %Equal.sym(Bool,valid(S.Query{t},xs,ys,D.At{i}),calls(t,xs,ys,i),query(t,xs,ys,i)) : {goal == _ : Bool}
      %kept(t,op,xs,ys,zs,b,A.start(xs,old),same) :
        {goal == Bool.and(a,Bool.or(sign,Bool.and(o,Bool.and(declared(old),_)))) : Bool}
      %same_start(op,xs,ys,zs,b,i,same) :
        {goal == Bool.and(a,Bool.or(sign,Bool.and(o,Bool.and(declared(old),valid(t,xs,zs,_))))) : Bool}
      +v = valid(t,xs,zs,A.start(xs,new))
      %same_row(op,xs,ys,zs,b,i,same) : {goal == Bool.and(a,Bool.or(sign,Bool.and(o,Bool.and(_,v)))) : Bool}
      %C.imaged(xs,ys,zs,C.Prefix{op},i,b,same) :
        {goal == Bool.and(a,Bool.or(sign,Bool.and(_,Bool.and(declared(new),v)))) : Bool}
      %C.sized(xs,ys,zs,C.Prefix{op},i,b,same) :
        {goal == Bool.and(_,Bool.or(sign,Bool.and(O.allowed(xs,zs,i),Bool.and(declared(new),v)))) : Bool}
      {==}
    case S.Visit{+sub,+tail} D.At{+j}:
      +row = S.row_at(xs,j)
      +key : D.Cursor = D.At{D.wide(row,10n)}
      +next : D.Cursor = D.At{D.wide(row,6n)}
      +goal = valid(S.Visit{sub,tail},xs,ys,D.At{j})
      %Equal.sym(Bool,valid(sub,xs,zs,key),valid(sub,xs,ys,key),kept(sub,op,xs,ys,zs,b,key,same)) :
        {A.link(xs,j,_,valid(tail,xs,zs,next)) == goal : Bool}
      %Equal.sym(Bool,valid(tail,xs,zs,next),valid(tail,xs,ys,next),kept(tail,op,xs,ys,zs,b,next,same)) :
        {A.link(xs,j,valid(sub,xs,ys,key),_) == goal : Bool}
      {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.Query{_} D.Outside{}: {==}
    case S.Query{_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def moved(+check: Bool,+s: S.Schedule,+op: E.Change,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +zs: List<&2,List<&2,Nat>>,+b: Bool,+at: D.Cursor,same: E.Done(xs,ys,zs,op,b),ok: Holds(check,valid(s,xs,ys,at))) ->
  Holds(check,valid(s,xs,zs,at)):
  %Equal.sym(Bool,valid(s,xs,zs,at),valid(s,xs,ys,at),kept(s,op,xs,ys,zs,b,at,same)) : Holds(check,_)
  ok

def measured(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,+c: D.Class,+zs: List<&2,List<&2,Nat>>,
             done: {X.classify(xs,ys,k,p) == D.Sized{c,zs} : D.Reply}) -> E.Done(xs,ys,zs,E.Size{p,k},False{}):
  %Equal.sym(D.Reply,X.classify(xs,ys,k,p),D.Sized{c,zs},done) : {E.resized(_) == X.Flagged{False{},zs} : X.Reply}
  {==}
