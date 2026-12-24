import Base
import ./CloneStable.bend as C
import ./GuardRule.bend as G
import ./ImageRule.bend as I
import ./ImageTypeRule.bend as X
import ./MemoStable.bend as K
import ./RunRule.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeFrame.bend as F
import ./SizeGraph.bend as A
import ./SizeSafety.bend as B
import ./SizeTotal.bend as U

# Relative-image misses publish at shift 4 even when the answer is false.
def publish(+q: F.Probe,+ys: List<&2,List<&2,Nat>>,+i: Nat,+r: Maybe<&2,Bool>,
            +safe: {F.observable(q) == True{} : Bool}) ->
  C.Held(q,F.read(q,ys),G.write(ys,i,r)):
  match r:
    case None{}: Unit{}
    case Some{+b}:
      C.pick(q,F.read(q,ys),Nat.is_lt(i,S.rows(ys)),X.Flagged{b,G.changed(ys,i,b)},X.Failed{},
        K.update(q,ys,i,4n,b,safe,K.relative()),Unit{})

def classified(+q: F.Probe,+old: Nat,+xs: List<&2,List<&2,Nat>>,+i: Nat,+r: D.Reply,
               safe: {F.observable(q) == True{} : Bool},held: F.Held(q,old,r)) ->
  C.Held(q,old,G.after(xs,i,r)):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+ys}:
      +a = I.pick(Nat.is_eq(D.size(c),1n),G.scan(xs,ys,i),Some{False{}})
      %held : C.Held(q,_,G.write(ys,i,a))
      publish(q,ys,i,a,safe)

def relative(+q: F.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +safe: {F.observable(q) == True{} : Bool}) ->
  C.Held(q,F.read(q,ys),G.run(p,xs,ys,i)):
  +old = F.read(q,ys)
  +row = S.row_at(ys,i)
  +computed = G.after(xs,i,X.classify(xs,ys,i,p))
  +miss = G.miss(xs,ys,i,p,row)
  +valid = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(p,i))
  +answer = X.select(ys,G.lookup(ys,i),miss)
  C.pick(q,old,X.outside(i,ys),X.Flagged{False{},ys},Bool.pick(X.Reply,valid,answer,X.Failed{}),{==},
    C.pick(q,old,valid,answer,X.Failed{},
      C.select(q,ys,G.lookup(ys,i),miss,
        C.pick(q,old,Nat.is_eq(S.cell(row,0n),8n),computed,G.write(ys,i,Some{False{}}),
          classified(q,old,xs,i,X.classify(xs,ys,i,p),safe,
            F.observe(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),q,p,xs,ys,D.At{i},D.Class0{},safe)),
          publish(q,ys,i,Some{False{}},safe))),Unit{}))

def observe(+q: F.Probe,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            safe: {F.observable(q) == True{} : Bool}) ->
  C.Held(q,F.read(q,ys),R.run(p,xs,ys,i)):
  +old = F.read(q,ys)
  +row = S.row_at(ys,i)
  +skip : X.Reply = X.Flagged{False{},ys}
  +selected = R.select(p,xs,ys,row)
  +inside = Nat.is_lt(i,S.rows(ys))
  +other = Nat.is_ne(S.cell(row,9n),3n)
  +j = S.cell(row,1n)
  +child = G.run(p,xs,ys,j)
  C.pick(q,old,Cmp.is_lt(Z.compare(i,0n)),skip,Bool.pick(X.Reply,inside,selected,X.Failed{}),{==},
    C.pick(q,old,inside,selected,X.Failed{},
      C.pick(q,old,Nat.is_ne(S.cell(row,0n),5n),skip,Bool.pick(X.Reply,other,skip,child),{==},
        C.pick(q,old,other,skip,child,{==},relative(q,p,xs,ys,j,safe))),Unit{}))

def stable(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +zs: List<&2,List<&2,Nat>>,+b: Bool,same: {R.run(p,xs,ys,i) == X.Flagged{b,zs} : X.Reply}) ->
  C.Frame(ys,zs):
  +q => valid =>
    %same : C.Held(q,F.read(q,ys),_)
    observe(q,p,xs,ys,i,F.accepted(q,valid))

# Reuse the reply equality to obtain a fresh frame at each probe.
def Done(p: S.Policy,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,
         zs: List<&2,List<&2,Nat>>,b: Bool) -> Data:
  {R.run(p,xs,ys,i) == X.Flagged{b,zs} : X.Reply}

# The node links are immutable and neither kind nor declaration is a memo cell.
def head(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +zs: List<&2,List<&2,Nat>>,+b: Bool,+j: Nat,+same: Done(p,xs,ys,i,zs,b)) ->
  {S.layout_head(A.shape(),xs,S.row_at(zs,j)) == S.layout_head(A.shape(),xs,S.row_at(ys,j)) : S.Value}:
  +row = S.row_at(zs,j)
  +d = S.cell(row,3n)
  +r = S.layout_head(A.shape(),xs,S.row_at(ys,j))
  %Equal.sym(Nat,S.cell(row,0n),S.cell(S.row_at(ys,j),0n),stable(p,xs,ys,i,zs,b,same)(F.Cell{j,0n},{==})) :
    {S.field_head(xs,_,8n,9n,d,4n) == r : S.Value}
  %Equal.sym(Nat,d,S.cell(S.row_at(ys,j),3n),stable(p,xs,ys,i,zs,b,same)(F.Cell{j,3n},{==})) :
    {S.field_head(xs,S.cell(S.row_at(ys,j),0n),8n,9n,_,4n) == r : S.Value}
  {==}

def layout(+s: S.Schedule,+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
           +zs: List<&2,List<&2,Nat>>,+b: Bool,+at: D.Cursor,+same: Done(p,xs,ys,k,zs,b)) ->
  {A.valid(s,xs,zs,at) == A.valid(s,xs,ys,at) : Bool}:
  match s at:
    case S.Query{+fields} D.At{+i}:
      +first = S.layout_head(A.shape(),xs,S.row_at(ys,i))
      +later = S.layout_head(A.shape(),xs,S.row_at(zs,i))
      +target = S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,ys,first))
      %Equal.sym(Nat,S.rows(zs),S.rows(ys),stable(p,xs,ys,k,zs,b,same)(F.Count{},{==})) :
        {S.layout_key(i,_,S.layout(fields,A.shape(),xs,zs,later)) == target : Bool}
      %Equal.sym(S.Value,later,first,head(p,xs,ys,k,zs,b,i,same)) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,zs,_)) == target : Bool}
      +j = A.start(xs,S.row_at(ys,i))
      %Equal.sym(S.Value,first,D.index(j),A.index(xs,S.row_at(ys,i))) :
        {S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,zs,_)) ==
         S.layout_key(i,S.rows(ys),S.layout(fields,A.shape(),xs,ys,_)) : Bool}
      %layout(fields,p,xs,ys,k,zs,b,j,same) :
        {S.layout_key(i,S.rows(ys),A.valid(fields,xs,zs,j)) == S.layout_key(i,S.rows(ys),_) : Bool}
      {==}
    case S.Visit{+sub,+rest} D.At{+i}:
      +row = S.row_at(xs,i)
      +key = S.word(D.wide(row,10n))
      +j = S.word(D.wide(row,6n))
      +left = S.layout(sub,A.shape(),xs,zs,key)
      +right = S.layout(rest,A.shape(),xs,zs,j)
      %layout(sub,p,xs,ys,k,zs,b,D.At{D.wide(row,10n)},same) :
        {A.link(xs,i,left,right) == A.link(xs,i,_,S.layout(rest,A.shape(),xs,ys,j)) : Bool}
      %layout(rest,p,xs,ys,k,zs,b,D.At{D.wide(row,6n)},same) :
        {A.link(xs,i,left,right) == A.link(xs,i,left,_) : Bool}
      {==}
    case S.Query{_} D.Outside{}: {==}
    case S.Query{_} D.NoFields{}: {==}
    case S.Visit{_,_} D.Outside{}: {==}
    case S.Visit{_,_} D.NoFields{}: {==}
    case S.NoChild{} _: {==}
    case S.Exhausted{} _: {==}

def sized(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +zs: List<&2,List<&2,Nat>>,+b: Bool,+j: Nat,+same: Done(p,xs,ys,i,zs,b)) ->
  {A.allowed(xs,zs,j) == A.allowed(xs,ys,j) : Bool}:
  %Equal.sym(Nat,S.rows(zs),S.rows(ys),stable(p,xs,ys,i,zs,b,same)(F.Count{},{==})) :
    {A.valid(S.schedule(1n+_,1n+S.rows(xs)),xs,zs,D.At{j}) == A.allowed(xs,ys,j) : Bool}
  layout(S.schedule(1n+S.rows(ys),1n+S.rows(xs)),p,xs,ys,i,zs,b,D.At{j},same)

def element(+p: S.Policy,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
            +zs: List<&2,List<&2,Nat>>,+b: Bool,+same: Done(p,xs,ys,i,zs,b),
            ok: {A.allowed(xs,ys,S.cell(S.row_at(ys,i),1n)) == True{} : Bool}) ->
  {A.allowed(xs,zs,S.cell(S.row_at(zs,i),1n)) == True{} : Bool}:
  +j = S.cell(S.row_at(ys,i),1n)
  %Equal.sym(Nat,S.cell(S.row_at(zs,i),1n),j,stable(p,xs,ys,i,zs,b,same)(F.Cell{i,1n},{==})) :
    {A.allowed(xs,zs,_) == True{} : Bool}
  Equal.trans(Bool,A.allowed(xs,zs,j),A.allowed(xs,ys,j),True{},sized(p,xs,ys,i,zs,b,j,same),ok)

# On the false arm cc_size_class runs on the returned table. Its layout
# precondition can be discharged before the first call.
def fallthrough(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+zs: List<&2,List<&2,Nat>>,
                +same: Done(S.Exact{},xs,ys,i,zs,False{}),
                ok: {A.allowed(xs,ys,S.cell(S.row_at(ys,i),1n)) == True{} : Bool}) ->
  U.Good(X.classify(xs,zs,S.cell(S.row_at(zs,i),1n),S.Exact{})):
  B.total(S.schedule(1n+S.rows(zs),1n+S.rows(xs)),xs)(zs,D.At{S.cell(S.row_at(zs,i),1n)},D.Class0{},
    element(S.Exact{},xs,ys,i,zs,False{},same,ok))
