import Base
import ./Semantics.bend as S
import ./ScheduleOrder.bend as O
import ./LayoutLift.bend as L
import ./SizeTotal.bend as U
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeBounds.bend as B
import ./SizeFrame.bend as F
import ./Signed.bend as Z

def root(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> S.Schedule:
  S.schedule(1n+S.rows(ys),1n+S.rows(xs))

def Covers(s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>) -> Data:
  {O.within(s,root(xs,ys)) == True{} : Bool}

def run(b: Bool,s: S.Schedule,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,at: D.Cursor,a: D.Class) -> D.Reply:
  D.traverse(b,s,S.Exact{},xs,ys,at,a)

def Same(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class) -> Data:
  {run(True{},s,xs,ys,at,a) == run(False{},s,xs,ys,at,a) : D.Reply}

def Goal(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+at: D.Cursor -> @+a: D.Class ->
  @budget: Covers(s,xs,ys) -> @ok: U.safe(s,xs,ys,at) -> Same(s,xs,ys,at,a)

def decision(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +kind: D.Decision,ih: Goal(s,xs),budget: Covers(s,xs,ys),
             ready: B.Ready(s,xs,ys,i),used: B.Uses(A.start(xs,S.row_at(ys,i)),kind)) ->
  {D.route(True{},s,S.Exact{},xs,ys,i,kind) == D.route(False{},s,S.Exact{},xs,ys,i,kind) : D.Reply}:
  match kind:
    case D.Direct{c}: {==}
    case D.Fields{+j,+a}:
      %ih(ys,j,a,budget,B.permitted(s,xs,ys,i,j,ready,used)) :
        {D.override(xs,i,run(True{},s,xs,ys,j,a)) == D.override(xs,i,_) : D.Reply}
      {==}

def choose(b: Bool,s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           neg: Bool) -> D.Reply:
  +kind = D.choose(xs,S.row_at(ys,i))
  +miss = D.route(b,s,S.Exact{},xs,ys,i,kind)
  Bool.pick(D.Reply,neg,D.Sized{D.Class0{},ys},
    Bool.pick(D.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
      D.select(D.lookup(ys,i),ys,i,miss),D.Failed{}))

def query(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+neg: Bool,
          ih: Goal(s,xs),budget: Covers(s,xs,ys),
          sign: {Cmp.is_lt(Z.compare(i,0n)) == neg : Bool},ok: U.safe(S.Query{s},xs,ys,D.At{i})) ->
  {choose(True{},s,xs,ys,i,neg) == choose(False{},s,xs,ys,i,neg) : D.Reply}:
  match neg:
    case True{}: {==}
    case False{}:
      +row = S.row_at(ys,i)
      +inside = Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i))
      %decision(s,xs,ys,i,D.choose(xs,row),ih,budget,B.ready(s,xs,ys,i,sign,ok),B.chosen(xs,row)) :
        {choose(True{},s,xs,ys,i,False{}) ==
         Bool.pick(D.Reply,inside,D.select(D.lookup(ys,i),ys,i,_),D.Failed{}) : D.Reply}
      {==}

def child(+b: Bool,+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat) -> D.Reply:
  D.check(b,xs,ys,k,run(b,s,xs,ys,D.At{k},D.Class0{}))

def enter(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+k: Nat,
          ih: Goal(s,xs),budget: Covers(s,xs,ys),fit: {O.fits(s,root(xs,ys)) == True{} : Bool},
          +ok: U.safe(s,xs,ys,D.At{k})) ->
  {child(True{},s,xs,ys,k) == child(False{},s,xs,ys,k) : D.Reply}:
  +valid = L.size(s,root(xs,ys),xs,ys,D.At{k},fit,ok)
  %Equal.sym(Bool,D.permitted(xs,ys,k),True{},valid) :
    {Bool.pick(D.Reply,_,run(True{},s,xs,ys,D.At{k},D.Class0{}),D.Failed{}) ==
      child(False{},s,xs,ys,k) : D.Reply}
  ih(ys,D.At{k},D.Class0{},budget,ok)

def onward(+b: Bool,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,row: List<&2,Nat>,change: D.Reply) -> D.Reply:
  D.onward(change,row,+zs => +j => +a => run(b,rest,xs,zs,j,a))

def next(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +k: Nat,+row: List<&2,Nat>,+a: D.Class,+r: D.Reply,
         +done: {child(False{},sub,xs,ys,k) == r : D.Reply},
         tail: Goal(rest,xs),budget: Covers(rest,xs,ys),ok: U.safe(rest,xs,ys,D.At{D.wide(row,6n)})) ->
  {onward(True{},rest,xs,row,D.join(a,r)) == onward(False{},rest,xs,row,D.join(a,r)) : D.Reply}:
  match r:
    case D.Failed{}: {==}
    case D.Sized{+c,+zs}:
      +op : A.Change = A.Run{sub,S.Exact{},D.At{k},D.Class0{}}
      +j : D.Cursor = D.At{D.wide(row,6n)}
      +safe = A.after(rest,op,xs,ys,zs,c,j,done,ok)
      +length = A.read(op,xs,ys,zs,c,F.Count{},done,{==})
      tail(zs,j,D.maximum(a,c),
        (%Equal.sym(Nat,S.rows(zs),S.rows(ys),length) :
          {O.within(rest,S.schedule(1n+_,1n+S.rows(xs))) == True{} : Bool} budget),safe)

def change(+b: Bool,+sub: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
           row: List<&2,Nat>,+a: D.Class,active: Bool) -> D.Reply:
  Bool.pick(D.Reply,active,D.join(a,child(b,sub,xs,ys,D.wide(row,10n))),D.Sized{a,ys})

def step(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +row: List<&2,Nat>,+a: D.Class,+active: Bool,ih: Goal(sub,xs),tail: Goal(rest,xs),
         +budget: Covers(S.Visit{sub,rest},xs,ys),
         check: {Bool.pick(Bool,active,A.valid(sub,xs,ys,D.At{D.wide(row,10n)}),True{}) == True{} : Bool},
         ok: U.safe(rest,xs,ys,D.At{D.wide(row,6n)})) ->
  {onward(True{},rest,xs,row,change(True{},sub,xs,ys,row,a,active)) ==
    onward(False{},rest,xs,row,change(False{},sub,xs,ys,row,a,active)) : D.Reply}:
  match active:
    case True{}:
      +full = root(xs,ys)
      +fit = O.fits(sub,full)
      +l = O.within(sub,full)
      +r = O.within(rest,full)
      +more = U.right(fit,Bool.and(l,r),budget)
      +later = U.right(l,r,more)
      +k = D.wide(row,10n)
      +v = child(False{},sub,xs,ys,k)
      %Equal.sym(D.Reply,child(True{},sub,xs,ys,k),v,
        enter(sub,xs,ys,k,ih,U.left(l,r,more),U.left(fit,Bool.and(l,r),budget),check)) :
        {onward(True{},rest,xs,row,D.join(a,_)) == onward(False{},rest,xs,row,D.join(a,v)) : D.Reply}
      next(sub,rest,xs,ys,k,row,a,v,{==},tail,later,ok)
    case False{}:
      +full = root(xs,ys)
      +fit = O.fits(sub,full)
      +l = O.within(sub,full)
      +r = O.within(rest,full)
      +more = U.right(fit,Bool.and(l,r),budget)
      +later = U.right(l,r,more)
      tail(ys,D.At{D.wide(row,6n)},a,later,ok)

def loop(+b: Bool,+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
         +i: Nat,+a: D.Class,sign: Bool) -> D.Reply:
  +row = S.row_at(xs,i)
  +new = change(b,sub,xs,ys,row,a,D.active(row))
  Bool.pick(D.Reply,sign,
    Bool.pick(D.Reply,Nat.is_lt(i,S.rows(xs)),onward(b,rest,xs,row,new),D.Failed{}),D.Sized{a,ys})

def visit(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,
          +i: Nat,+a: D.Class,+sign: Bool,ih: Goal(sub,xs),tail: Goal(rest,xs),
          budget: Covers(S.Visit{sub,rest},xs,ys),
          +ok: {Bool.pick(Bool,sign,Bool.and(Nat.is_lt(i,S.rows(xs)),
             Bool.and(Bool.pick(Bool,D.active(S.row_at(xs,i)),
               A.valid(sub,xs,ys,D.At{D.wide(S.row_at(xs,i),10n)}),True{}),
               A.valid(rest,xs,ys,D.At{D.wide(S.row_at(xs,i),6n)}))),True{}) == True{} : Bool}) ->
  {loop(True{},sub,rest,xs,ys,i,a,sign) == loop(False{},sub,rest,xs,ys,i,a,sign) : D.Reply}:
  match sign:
    case False{}: {==}
    case True{}:
      +row = S.row_at(xs,i)
      +active = D.active(row)
      +k = D.wide(row,10n)
      +j : D.Cursor = D.At{D.wide(row,6n)}
      +l = Bool.pick(Bool,active,A.valid(sub,xs,ys,D.At{k}),True{})
      +r = A.valid(rest,xs,ys,j)
      +inside = Nat.is_lt(i,S.rows(xs))
      +both = U.right(inside,Bool.and(l,r),ok)
      %step(sub,rest,xs,ys,row,a,active,ih,tail,budget,U.left(l,r,both),U.right(l,r,both)) :
        {loop(True{},sub,rest,xs,ys,i,a,True{}) == Bool.pick(D.Reply,inside,_,D.Failed{}) : D.Reply}
      {==}

def query_at(+s: S.Schedule,+xs: List<&2,List<&2,Nat>>,ih: Goal(s,xs),+ys: List<&2,List<&2,Nat>>,
             +at: D.Cursor,+a: D.Class,budget: Covers(s,xs,ys),ok: U.safe(S.Query{s},xs,ys,at)) ->
  Same(S.Query{s},xs,ys,at,a):
  match at:
    case D.At{+i}: query(s,xs,ys,i,Cmp.is_lt(Z.compare(i,0n)),ih,budget,{==},ok)
    case D.NoFields{}: {==}
    case D.Outside{}: {==}

def visit_at(+sub: S.Schedule,+rest: S.Schedule,+xs: List<&2,List<&2,Nat>>,ih: Goal(sub,xs),
             more: Goal(rest,xs),+ys: List<&2,List<&2,Nat>>,+at: D.Cursor,+a: D.Class,
             budget: Covers(S.Visit{sub,rest},xs,ys),ok: U.safe(S.Visit{sub,rest},xs,ys,at)) ->
  Same(S.Visit{sub,rest},xs,ys,at,a):
  match at:
    case D.At{+i}: visit(sub,rest,xs,ys,i,a,D.nonnegative(i),ih,more,budget,ok)
    case D.NoFields{}: {==}
    case D.Outside{}: {==}

def induction(s: S.Schedule,+xs: List<&2,List<&2,Nat>>) -> Goal(s,xs):
  match s:
    case S.NoChild{}: +ys => +at => +a => budget => ok => {==}
    case S.Exhausted{}: +ys => +at => +a => budget => ok => {==}
    case S.Query{+fields}: +ys => +at => +a => budget => ok =>
      query_at(fields,xs,induction(fields,xs),ys,at,a,budget,ok)
    case S.Visit{+sub,+rest}: +ys => +at => +a => budget => ok =>
      visit_at(sub,rest,xs,induction(sub,xs),induction(rest,xs),ys,at,a,budget,ok)

def same(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,ok: {A.allowed(xs,ys,i) == True{} : Bool}) ->
  Same(root(xs,ys),xs,ys,D.At{i},D.Class0{}):
  induction(root(xs,ys),xs)(ys,D.At{i},D.Class0{},O.full(1n+S.rows(ys),1n+S.rows(xs)),ok)
