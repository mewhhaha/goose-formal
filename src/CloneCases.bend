import Base
import ./Bits.bend as B
import ./CloneDepth.bend as L
import ./CloneRule.bend as R
import ./CloneStable.bend as C
import ./ImageTypeRule.bend as X
import ./MemoInsert.bend as I
import ./MemoRows.bend as M
import ./Semantics.bend as S
import ./SizeClass.bend as D

def head(s: S.Schedule) -> S.Schedule:
  match s:
    case S.Query{S.Visit{sub,_}}: sub
    case _: S.NoChild{}

def tail(s: S.Schedule) -> S.Schedule:
  match s:
    case S.Query{S.Visit{_,t}}: t
    case _: S.Exhausted{}

def plan(s: S.Schedule) -> S.Schedule:
  +s = s
  S.Query{S.Visit{head(s),tail(s)}}

def enough(+n: Nat,+links: Nat) ->
  {S.schedule(S.clone_budget(n),1n+links) == plan(S.schedule(S.clone_budget(n),1n+links)) : S.Schedule}:
  match n:
    case 0n: {==}
    case 1n+_: {==}

def full(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {R.plan(xs,ys) == plan(R.plan(xs,ys)) : S.Schedule}:
  enough(S.rows(ys),S.rows(xs))

def Valid(+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Data:
  {Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)) == True{} : Bool}

def Miss(ys: List<&2,List<&2,Nat>>,i: Nat) -> Data:
  {R.lookup(ys,i) == None{} : Maybe<&2,D.Class>}

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> X.Reply:
  X.run(S.Exact{},xs,ys,i)

def descend(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,i: Nat,+d: Nat) -> X.Reply:
  R.choose(S.Exact{},xs,ys,i,d,C.child(head(s),S.Exact{},xs),C.fields(head(s),tail(s),S.Exact{},xs,d))

# The ordinary body without a cutoff or final clone-cache write.
def decision(s: S.Schedule,xs: List<&2,List<&2,Nat>>,i: Nat,d: Nat,image: X.Reply) -> X.Reply:
  match image:
    case X.Failed{}: X.Failed{}
    case X.Flagged{True{},zs}: X.Flagged{True{},zs}
    case X.Flagged{False{},zs}: descend(s,xs,zs,i,d)

# At depth zero the selected bit pair is updated on the last
# receiver, after the child and image writes.
def publish(+i: Nat,r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{+b,+zs}:
      +rows = I.replace(M.clean(zs,i,B.low(32n,i)),i,18n,Bool.pick(Nat,b,2n,1n))
      Bool.pick(X.Reply,Nat.is_lt(i,S.rows(zs)),X.Flagged{b,rows},X.Failed{})

def after(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,i: Nat,+d: Nat,r: X.Reply) -> X.Reply:
  R.after(S.Exact{},xs,i,d,r,C.child(head(s),S.Exact{},xs),C.fields(head(s),tail(s),S.Exact{},xs,d))

def reply(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,d: Nat) -> X.Reply:
  R.run(s,S.Exact{},1n,xs,ys,D.At{i},d)

def selected(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+hit: Maybe<&2,D.Class>,
             ready: {s == plan(s) : S.Schedule},inside: {X.outside(i,ys) == False{} : Bool},
             valid: Valid(ys,i),cached: {R.lookup(ys,i) == hit : Maybe<&2,D.Class>}) ->
  {reply(s,xs,ys,i,d) == X.select(ys,hit,after(s,xs,i,d,image(xs,ys,i))) : X.Reply}:
  +body = after(s,xs,i,d,image(xs,ys,i))
  +actual = X.select(ys,R.lookup(ys,i),body)
  +goal = X.select(ys,hit,body)
  +key = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  %Equal.sym(S.Schedule,s,plan(s),ready) : {reply(_,xs,ys,i,d) == goal : X.Reply}
  %Equal.sym(Bool,X.outside(i,ys),False{},inside) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,key,actual,X.Failed{})) == goal : X.Reply}
  %Equal.sym(Bool,key,True{},valid) : {Bool.pick(X.Reply,_,actual,X.Failed{}) == goal : X.Reply}
  %cached : {actual == X.select(ys,_,body) : X.Reply}
  {==}

def ordinary(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+r: X.Reply,
             open: {L.cut(d) == False{} : Bool}) ->
  {after(s,xs,i,d,r) == R.commit(i,d,decision(s,xs,i,d,r)) : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{True{},_}: {==}
    case X.Flagged{False{},+ys}:
      +v = R.commit(i,d,descend(s,xs,ys,i,d))
      %Equal.sym(Bool,L.cut(d),False{},open) :
        {Bool.pick(X.Reply,_,X.Flagged{True{},ys},v) == v : X.Reply}
      {==}

def root(+i: Nat,+r: X.Reply) ->
  {R.commit(i,0n,r) == publish(i,r) : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{_,_}: {==}

def nested(+i: Nat,+d: Nat,+r: X.Reply,nonzero: {Nat.is_eq(d,0n) == False{} : Bool}) ->
  {R.commit(i,d,r) == r : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{+b,+zs}:
      +v : X.Reply = X.Flagged{b,zs}
      %Equal.sym(Bool,Nat.is_eq(d,0n),False{},nonzero) :
        {Bool.pick(X.Reply,_,publish(i,v),v) == v : X.Reply}
      {==}

def late(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool) ->
  {after(s,xs,i,65n,X.Flagged{b,ys}) == X.Flagged{True{},ys} : X.Reply}:
  match b:
    case True{}: {==}
    case False{}: {==}

def forced(r: X.Reply) -> X.Reply:
  match r:
    case X.Failed{}: X.Failed{}
    case X.Flagged{_,zs}: X.Flagged{True{},zs}

def same(+b: Bool,+v: X.Reply) -> {v == Bool.pick(X.Reply,b,v,v) : X.Reply}:
  match b:
    case True{}: {==}
    case False{}: {==}

# A deeper call keeps every child update. Its own returned Boolean
# does not introduce another clone-cache write.
def unchanged(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,+r: X.Reply,
              nonzero: {Nat.is_eq(d,0n) == False{} : Bool}) ->
  {after(s,xs,i,d,r) == Bool.pick(X.Reply,L.cut(d),forced(r),decision(s,xs,i,d,r)) : X.Reply}:
  match r:
    case X.Failed{}: same(L.cut(d),X.Failed{})
    case X.Flagged{True{},+zs}:
      +v : X.Reply = X.Flagged{True{},zs}
      Equal.trans(X.Reply,R.commit(i,d,v),v,Bool.pick(X.Reply,L.cut(d),v,v),
        nested(i,d,v,nonzero),same(L.cut(d),v))
    case X.Flagged{False{},+zs}:
      +v = descend(s,xs,zs,i,d)
      +t : X.Reply = X.Flagged{True{},zs}
      %nested(i,d,v,nonzero) :
        {Bool.pick(X.Reply,L.cut(d),t,R.commit(i,d,v)) == Bool.pick(X.Reply,L.cut(d),t,_) : X.Reply}
      {==}

def zero(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply) ->
  {after(s,xs,i,0n,r) == publish(i,decision(s,xs,i,0n,r)) : X.Reply}:
  +v = decision(s,xs,i,0n,r)
  Equal.trans(X.Reply,after(s,xs,i,0n,r),R.commit(i,0n,v),publish(i,v),
    ordinary(s,xs,i,0n,r,{==}),root(i,v))

def limit(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: X.Reply) ->
  {after(s,xs,i,64n,r) == decision(s,xs,i,64n,r) : X.Reply}:
  +v = decision(s,xs,i,64n,r)
  Equal.trans(X.Reply,after(s,xs,i,64n,r),R.commit(i,64n,v),v,
    ordinary(s,xs,i,64n,r,{==}),nested(i,64n,v,{==}))

def skipped(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+d: Nat,
            ready: {s == plan(s) : S.Schedule},out: {X.outside(i,ys) == True{} : Bool}) ->
  {reply(s,xs,ys,i,d) == X.Flagged{False{},ys} : X.Reply}:
  +body = after(s,xs,i,d,image(xs,ys,i))
  +actual = X.select(ys,R.lookup(ys,i),body)
  +key = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
  +v : X.Reply = X.Flagged{False{},ys}
  %Equal.sym(S.Schedule,s,plan(s),ready) : {reply(_,xs,ys,i,d) == v : X.Reply}
  %Equal.sym(Bool,X.outside(i,ys),True{},out) :
    {Bool.pick(X.Reply,_,v,Bool.pick(X.Reply,key,actual,X.Failed{})) == v : X.Reply}
  {==}
