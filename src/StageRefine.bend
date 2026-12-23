import Base
import ./BINDINGS.bend as N
import ./Goose.bend as G
import ./GuardFrame.bend as A
import ./GuardRule.bend as F
import ./ImageTypeRule.bend as X
import ./Refine.bend as E
import ./RunFrame.bend as R
import ./RunRule.bend as U
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizePolicy.bend as V
import ./LayoutSchedule.bend as J

# A returned pair determines both its Boolean and its type rows. Hence a
# completed run fixes the reply seen by the sizing evaluation.
def decode(v: S.Value) -> X.Reply:
  match v:
    case S.Good{S.Pair{S.Bit{b},S.Field{_,_,S.Field{_,S.Table{ys},_}}}}: X.Flagged{b,ys}
    case _: X.Failed{}

def decoded(+xs: List<&2,List<&2,Nat>>,+r: X.Reply) -> {decode(X.value(xs,r)) == r : X.Reply}:
  match r:
    case X.Failed{}: {==}
    case X.Flagged{b,ys}: {==}

def unpack(+xs: List<&2,List<&2,Nat>>,+r: X.Reply,+b: Bool,+zs: List<&2,List<&2,Nat>>,
           same: E.Refines(X.value(xs,X.Flagged{b,zs}),X.value(xs,r))) ->
  {r == X.Flagged{b,zs} : X.Reply}:
  %decoded(xs,r) : {_ == X.Flagged{b,zs} : X.Reply}
  %same : {decode(_) == X.Flagged{b,zs} : X.Reply}
  {==}

def exact(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) ->
  E.Refines(U.result(S.Exact{},xs,ys,i),U.result(S.Modulo{0n},xs,ys,i)):
  +body = R.frame(A.program(False{},xs,ys))
  +env = R.input(xs,ys,i,G.EmptyEnv{})
  %R.source(S.Exact{},xs,ys,i,G.EmptyEnv{}) : E.Refines(_,U.result(S.Modulo{0n},xs,ys,i))
  %R.source(S.Modulo{0n},xs,ys,i,G.EmptyEnv{}) : E.Refines(G.execute(body,env,S.Exact{}),_)
  E.execute_simulation(body,env,0n)

# The policy reaches this query only through its size classification.
def element(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,r: D.Reply) -> X.Reply:
  Bool.pick(X.Reply,X.outside(j,ys),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Bool.and(Nat.is_lt(j,S.rows(ys)),D.valid_key(S.Modulo{0n},j)),
      X.select(ys,F.lookup(ys,j),Bool.pick(X.Reply,Nat.is_eq(S.cell(S.row_at(ys,j),0n),8n),
        F.after(xs,j,r),F.write(ys,j,Some{False{}}))),X.Failed{}))

def outer(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,r: D.Reply) -> X.Reply:
  +row = S.row_at(ys,i)
  Bool.pick(X.Reply,Cmp.is_lt(Z.compare(i,0n)),X.Flagged{False{},ys},
    Bool.pick(X.Reply,Nat.is_lt(i,S.rows(ys)),Bool.pick(X.Reply,Nat.is_ne(S.cell(row,0n),5n),X.Flagged{False{},ys},
      Bool.pick(X.Reply,Nat.is_ne(S.cell(row,9n),3n),X.Flagged{False{},ys},element(xs,ys,S.cell(row,1n),r))),X.Failed{}))

def classes(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat,+m: Nat) ->
  {X.classify(xs,ys,j,S.Modulo{m}) == X.classify(xs,ys,j,S.Modulo{0n}) : D.Reply}:
  +s = S.schedule(1n+S.rows(ys),1n+S.rows(xs))
  %V.same(s,True{},xs,m,J.schedule(1n+S.rows(ys),1n+S.rows(xs))) :
    {X.classify(xs,ys,j,S.Modulo{m}) == _(ys,j) : D.Reply}
  {==}

def wrapped(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat) ->
  {U.run(S.Modulo{m},xs,ys,i) == U.run(S.Modulo{0n},xs,ys,i) : X.Reply}:
  %classes(xs,ys,S.cell(S.row_at(ys,i),1n),m) : {U.run(S.Modulo{m},xs,ys,i) == outer(xs,ys,i,_) : X.Reply}
  {==}

def scope(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+b: Bool,+zs: List<&2,List<&2,Nat>>,
          same: {U.run(p,xs,ys,i) == X.Flagged{b,zs} : X.Reply}) ->
  {U.run(S.Modulo{0n},xs,ys,i) == X.Flagged{b,zs} : X.Reply}:
  match p:
    case S.Exact{}:
      +r = U.run(S.Modulo{0n},xs,ys,i)
      unpack(xs,r,b,zs,(%same : E.Refines(X.value(xs,_),X.value(xs,r)) exact(xs,ys,i)))
    case S.Modulo{+m}:
      %wrapped(xs,ys,i,m) : {_ == X.Flagged{b,zs} : X.Reply}
      same
