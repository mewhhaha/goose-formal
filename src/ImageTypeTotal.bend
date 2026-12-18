import Base
import ./SizeGraph.bend as A
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./ImageGraph.bend as H
import ./ImageRule.bend as I
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Refine.bend as R
import ./Bounds.bend as B
import ./SizeTotal.bend as U
import ./SizeSafety.bend as V
import ./SizeBounds.bend as K
import ./ImagePreserve.bend as E
import ./ImageTypeRule.bend as X

def Success(r: X.Reply) -> Type:
  match r:
    case X.Failed{}: Empty
    case X.Flagged{_,_}: Unit

def plan(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.schedule(1n+S.rows(ys),1n+S.rows(xs))

def op(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat) -> A.Change:
  A.Run{plan(xs,ys),S.Exact{},D.At{i},D.Class0{}}

def truth(+b: Bool,yes: {b == True{} : Bool}) -> B.Truth(b):
  %Equal.sym(Bool,b,True{},yes) : B.Truth(_)
  Unit{}

def image(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  R.HasAnswer(I.result(xs,ys,i)):
  H.total(I.plan(xs,ys),xs,ys,D.At{i},truth(H.allowed(xs,ys,i),ok))

def inside(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +c: D.Class,+zs: List<&2,List<&2,Nat>>,
           done: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{c,zs} : D.Reply},
           ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {Nat.is_lt(i,S.rows(zs)) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),A.read(op(xs,ys,i),xs,ys,zs,c,F.Count{},done,{==})) :
    {Nat.is_lt(i,_) == True{} : Bool}
  ok

def graph(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +c: D.Class,+zs: List<&2,List<&2,Nat>>,
          done: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{c,zs} : D.Reply},
          ok: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  {H.allowed(xs,zs,i) == True{} : Bool}:
  Equal.trans(Bool,H.allowed(xs,zs,i),H.allowed(xs,ys,i),True{},
    E.invariant(op(xs,ys,i),xs,ys,zs,c,i,done),ok)

def written(+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: Maybe<&2,Bool>,
            ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},good: R.HasAnswer(r)) ->
  Success(X.write(ys,i,r)):
  match r:
    case None{}: match good:
    case Some{+b}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
        Success(Bool.pick(X.Reply,_,X.Flagged{b,X.changed(ys,i,b)},X.Failed{}))
      Unit{}

def needed(a: Bool,b: Bool,+r: Maybe<&2,Bool>,good: R.HasAnswer(r)) ->
  R.HasAnswer(I.pick(a,I.pick(b,Some{True{}},r),Some{False{}})):
  match a b:
    case True{} False{}: good
    case True{} True{}: Unit{}
    case False{} _: Unit{}

def after(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+en: Bool,+r: D.Reply,
          +done: {X.classify(xs,ys,i,S.Exact{}) == r : D.Reply},good: U.Good(r),
          ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},safe: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  Success(X.after(xs,i,en,r)):
  match r:
    case D.Failed{}: match good:
    case D.Sized{+c,+zs}:
      +b = Nat.is_eq(D.size(c),1n)
      +v = I.result(xs,zs,i)
      written(zs,i,I.pick(b,I.pick(en,Some{True{}},v),Some{False{}}),
        inside(xs,ys,i,c,zs,done,ok),needed(b,en,v,image(xs,zs,i,graph(xs,ys,i,c,zs,done,safe))))

def choose(t: Bool,+x: X.Reply,+y: X.Reply,a: Success(x),b: Success(y)) ->
  Success(Bool.pick(X.Reply,t,x,y)):
  match t:
    case True{}: a
    case False{}: b

def select(+ys: List<&2,List<&2,Nat>>,hit: Maybe<&2,D.Class>,+r: X.Reply,ok: Success(r)) ->
  Success(X.select(ys,hit,r)):
  match hit:
    case Some{c}: Unit{}
    case None{}: ok

def fallback(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             layout: {A.allowed(xs,ys,i) == True{} : Bool},safe: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  Success(X.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))):
  +row = S.row_at(ys,i)
  +kind = S.cell(row,0n)
  +en = Nat.is_eq(kind,9n)
  +array = I.open(S.cell(row,9n),S.cell(row,2n))
  +yes = X.write(ys,i,Some{array})
  +no = X.write(ys,i,Some{False{}})
  +r = X.classify(xs,ys,i,S.Exact{})
  +named = Bool.or(Nat.is_eq(kind,8n),en)
  +child = X.after(xs,i,en,r)
  good = V.total(plan(xs,ys),xs)(ys,D.At{i},D.Class0{},layout)
  choose(Nat.is_eq(kind,5n),yes,Bool.pick(X.Reply,named,child,no),written(ys,i,Some{array},ok,Unit{}),
    choose(named,child,no,after(xs,ys,i,en,r,{==},good,ok,safe),written(ys,i,Some{False{}},ok,Unit{})))

def nonnegative(+a: Bool,+b: Bool,ok: {Bool.or(a,b) == False{} : Bool}) ->
  {a == False{} : Bool}:
  match a:
    case False{}: {==}
    case True{}: U.impossible({True{} == False{} : Bool},Equal.sym(Bool,True{},False{},ok))

def fields(+xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.passes(1n+S.rows(xs),S.schedule(S.rows(ys),1n+S.rows(xs)))

def ready(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          test: {X.outside(i,ys) == False{} : Bool},ok: {A.allowed(xs,ys,i) == True{} : Bool}) ->
  K.Ready(fields(xs,ys),xs,ys,i):
  K.ready(fields(xs,ys),xs,ys,i,nonnegative(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,S.rows(ys))),test),ok)

def query(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +out: {X.outside(i,ys) == False{} : Bool},
          +layout: {A.allowed(xs,ys,i) == True{} : Bool},safe: {H.allowed(xs,ys,i) == True{} : Bool}) ->
  Success(X.run(S.Exact{},xs,ys,i)):
  +s = fields(xs,ys)
  +valid = ready(xs,ys,i,out,layout)
  +row = K.inside(s,xs,ys,i,valid)
  +width = K.width(i,K.narrow(s,xs,ys,i,valid))
  +miss = X.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))
  +r = X.select(ys,X.lookup(ys,i),miss)
  +key = D.valid_key(S.Exact{},i)
  %Equal.sym(Bool,X.outside(i,ys),False{},out) :
    Success(Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),key),r,X.Failed{})))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},row) :
    Success(Bool.pick(X.Reply,Bool.and(_,key),r,X.Failed{}))
  %Equal.sym(Bool,key,True{},width) : Success(Bool.pick(X.Reply,_,r,X.Failed{}))
  select(ys,X.lookup(ys,i),miss,fallback(xs,ys,i,row,layout,safe))

def allowed(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> Bool:
  Bool.or(X.outside(i,ys),Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i)))

def valid(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          test: {X.outside(i,ys) == False{} : Bool},ok: {allowed(xs,ys,i) == True{} : Bool}) ->
  {Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i)) == True{} : Bool}:
  %test : {Bool.or(_,Bool.and(A.allowed(xs,ys,i),H.allowed(xs,ys,i))) == True{} : Bool}
  ok

def skip(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         out: {X.outside(i,ys) == True{} : Bool}) ->
  {X.run(p,xs,ys,i) == X.Flagged{False{},ys} : X.Reply}:
  +miss = X.select(ys,X.lookup(ys,i),X.miss(xs,ys,i,p,S.row_at(ys,i)))
  +r = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),miss,X.Failed{})
  %Equal.sym(Bool,X.outside(i,ys),True{},out) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},r) == X.Flagged{False{},ys} : X.Reply}
  {==}

def cases(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool,
          +out: {X.outside(i,ys) == b : Bool},ok: {allowed(xs,ys,i) == True{} : Bool}) ->
  Success(X.run(S.Exact{},xs,ys,i)):
  match b:
    case True{}:
      %Equal.sym(X.Reply,X.run(S.Exact{},xs,ys,i),X.Flagged{False{},ys},skip(S.Exact{},xs,ys,i,out)) : Success(_)
      Unit{}
    case False{}:
      +both = valid(xs,ys,i,out,ok)
      +a = A.allowed(xs,ys,i)
      +b = H.allowed(xs,ys,i)
      query(xs,ys,i,out,U.left(a,b,both),U.right(a,b,both))

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {allowed(xs,ys,i) == True{} : Bool}) ->
  Success(X.run(S.Exact{},xs,ys,i)):
  cases(xs,ys,i,X.outside(i,ys),{==},ok)

def Output(+xs: List<&2,List<&2,Nat>>,+v: S.Value) -> Type:
  (&b:Bool -> (&zs:List<&2,List<&2,Nat>> -> {v == S.Good{S.Pair{S.Bit{b},D.record(xs,zs)}} : S.Value}))

def observe(+xs: List<&2,List<&2,Nat>>,+v: S.Value,+r: X.Reply,ok: Success(r),
            same: {v == X.value(xs,r) : S.Value}) -> Output(xs,v):
  match r:
    case X.Failed{}: match ok:
    case X.Flagged{+b,+zs}: (b,zs,same)

def answer(+xs: List<&2,List<&2,Nat>>,+v: S.Value,proof: Output(xs,v)) ->
  (&a:S.Atom -> {v == S.Good{a} : S.Value}):
  (+b,+zs,same) = proof
  (S.Pair{S.Bit{b},D.record(xs,zs)},same)
