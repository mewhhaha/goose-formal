import Base
import ./GuardEntry.bend as J
import ./GuardLinks.bend as L
import ./GuardRule.bend as R
import ./ImageGraph.bend as H
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./ImageTypeTotal.bend as T
import ./Refine.bend as E
import ./Semantics.bend as S
import ./SizeBounds.bend as K
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as A
import ./SizeSafety.bend as V
import ./SizeTotal.bend as U

def written(+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: Maybe<&2,Bool>,
            ok: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},good: E.HasAnswer(r)) ->
  T.Success(R.write(ys,i,r)):
  match r:
    case None{}: match good:
    case Some{+b}:
      %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},ok) :
        T.Success(Bool.pick(X.Reply,_,X.Flagged{b,R.changed(ys,i,b)},X.Failed{}))
      Unit{}

def needed(t: Bool,+r: Maybe<&2,Bool>,good: E.HasAnswer(r)) ->
  E.HasAnswer(I.pick(t,r,Some{False{}})):
  match t:
    case True{}: good
    case False{}: Unit{}

# cc_size_class may publish recursively. Transfer the graph and both
# structural columns to its returned table before reasoning about reads.
def scan(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +c: D.Class,+zs: List<&2,List<&2,Nat>>,
         +done: {X.classify(xs,ys,i,S.Exact{}) == D.Sized{c,zs} : D.Reply},
         row: {Nat.is_lt(i,S.rows(zs)) == True{} : Bool},
         kind: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
         +safe: {J.contract(xs,ys,i) == True{} : Bool}) ->
  E.HasAnswer(R.scan(xs,zs,i)):
  +r = S.row_at(ys,i)
  +t = S.row_at(zs,i)
  +d = S.cell(r,3n)
  +bounds = J.bounds(xs,d)
  +graph = H.allowed(xs,ys,i)
  +ok = U.left(bounds,graph,safe)
  +op = T.op(xs,ys,i)
  +tag = A.read(op,xs,ys,zs,c,F.Cell{i,0n},done,{==})
  +decl = A.read(op,xs,ys,zs,c,F.Cell{i,3n},done,{==})
  +eq = Equal.sym(Nat,S.cell(t,3n),d,decl)
  L.scan(xs,zs,i,row,
    %Equal.sym(Nat,S.cell(t,0n),S.cell(r,0n),tag) : {Nat.is_eq(_,8n) == True{} : Bool} kind,
    %eq : {D.nonnegative(_) == True{} : Bool} U.left(D.nonnegative(d),Nat.is_lt(d,S.rows(xs)),ok),
    %eq : {Nat.is_lt(_,S.rows(xs)) == True{} : Bool} U.right(D.nonnegative(d),Nat.is_lt(d,S.rows(xs)),ok),
    T.graph(xs,ys,i,c,zs,done,U.right(bounds,graph,safe)))

def after(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,
          +done: {X.classify(xs,ys,i,S.Exact{}) == r : D.Reply},good: U.Good(r),
          row: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          kind: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool},
          safe: {J.contract(xs,ys,i) == True{} : Bool}) ->
  T.Success(R.after(xs,i,r)):
  match r:
    case D.Failed{}: match good:
    case D.Sized{+c,+zs}:
      +inside = T.inside(xs,ys,i,c,zs,done,row)
      +b = Nat.is_eq(D.size(c),1n)
      +v = R.scan(xs,zs,i)
      written(zs,i,I.pick(b,v,Some{False{}}),inside,
        needed(b,v,scan(xs,ys,i,c,zs,done,inside,kind,safe)))

def branches(b: Bool,+x: X.Reply,+y: X.Reply,
             yes: @ok: {b == True{} : Bool} -> T.Success(x),no: T.Success(y)) ->
  T.Success(Bool.pick(X.Reply,b,x,y)):
  match b:
    case True{}: yes({==})
    case False{}: no

def fallback(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +row: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
             layout: {A.allowed(xs,ys,i) == True{} : Bool},
             safe: @kind: {Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n) == True{} : Bool} ->
               {J.contract(xs,ys,i) == True{} : Bool}) ->
  T.Success(R.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))):
  +kind = Nat.is_eq(S.cell(S.row_at(ys,i),0n),8n)
  +r = X.classify(xs,ys,i,S.Exact{})
  good = V.total(T.plan(xs,ys),xs)(ys,D.At{i},D.Class0{},layout)
  branches(kind,R.after(xs,i,r),R.write(ys,i,Some{False{}}),
    +tag => after(xs,ys,i,r,{==},good,row,tag,safe(tag)),written(ys,i,Some{False{}},row,Unit{}))

def query(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +out: {X.outside(i,ys) == False{} : Bool},+ok: J.Raw(xs,ys,i)) ->
  T.Success(R.run(S.Exact{},xs,ys,i)):
  +layout = J.raw_layout(xs,ys,i,ok,out)
  +s = T.fields(xs,ys)
  +valid = T.ready(xs,ys,i,out,layout)
  +row = K.inside(s,xs,ys,i,valid)
  +width = K.width(i,K.narrow(s,xs,ys,i,valid))
  +miss = R.miss(xs,ys,i,S.Exact{},S.row_at(ys,i))
  +r = X.select(ys,R.lookup(ys,i),miss)
  +key = D.valid_key(S.Exact{},i)
  %Equal.sym(Bool,X.outside(i,ys),False{},out) :
    T.Success(Bool.pick(X.Reply,_,X.Flagged{False{},ys},Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),key),r,X.Failed{})))
  %Equal.sym(Bool,Nat.is_lt(i,S.rows(ys)),True{},row) :
    T.Success(Bool.pick(X.Reply,Bool.and(_,key),r,X.Failed{}))
  %Equal.sym(Bool,key,True{},width) : T.Success(Bool.pick(X.Reply,_,r,X.Failed{}))
  T.select(ys,R.lookup(ys,i),miss,fallback(xs,ys,i,row,layout,kind => J.structure(xs,ys,i,ok,out,row,kind)))

def skip(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         out: {X.outside(i,ys) == True{} : Bool}) ->
  {R.run(p,xs,ys,i) == X.Flagged{False{},ys} : X.Reply}:
  +miss = X.select(ys,R.lookup(ys,i),R.miss(xs,ys,i,p,S.row_at(ys,i)))
  +r = Bool.pick(X.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i)),miss,X.Failed{})
  %Equal.sym(Bool,X.outside(i,ys),True{},out) :
    {Bool.pick(X.Reply,_,X.Flagged{False{},ys},r) == X.Flagged{False{},ys} : X.Reply}
  {==}

def cases(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,b: Bool,
          out: {X.outside(i,ys) == b : Bool},ok: J.Raw(xs,ys,i)) ->
  T.Success(R.run(S.Exact{},xs,ys,i)):
  match b:
    case True{}:
      %Equal.sym(X.Reply,R.run(S.Exact{},xs,ys,i),X.Flagged{False{},ys},skip(S.Exact{},xs,ys,i,out)) : T.Success(_)
      Unit{}
    case False{}: query(xs,ys,i,out,ok)

def raw_total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: J.Raw(xs,ys,i)) ->
  T.Success(R.run(S.Exact{},xs,ys,i)):
  cases(xs,ys,i,X.outside(i,ys),{==},ok)

def total(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+id: Nat,ok: J.Allowed(xs,ys,id)) ->
  T.Success(R.run(S.Exact{},xs,ys,S.bits64(id))):
  raw_total(xs,ys,S.bits64(id),ok)
