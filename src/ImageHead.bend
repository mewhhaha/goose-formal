import Base
import ./SizeReturn.bend as Y
import ./Wasm.bend as W
import ./ImageRule.bend as D
import ./ImageCode.bend as C
import ./Semantics.bend as S
import ./SizeClass.bend as R
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A
import ./ImageFrame.bend as H
import ./ImageScan.bend as V
import ./Signed.bend as Z

def types(r: W.Slot) -> W.Slot:
  match r:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,h,_}}}: h
    case _: W.Unknown{}

def ready(+ys: List<&2,List<&2,Nat>>,p: W.Slot,i: Nat,ls: W.Locals) -> W.Locals:
  +h = types(p)
  +rows = V.table(h)
  W.SetAt{4n,V.field(ys,rows,i),W.SetAt{6n,rows,W.SetAt{4n,h,W.SetAt{3n,W.Saved{},ls}}}}

def row(+ys: List<&2,List<&2,Nat>>,+p: W.Slot,+i: Nat,top: Bool,base: W.Locals) -> W.Locals:
  ready(ys,p,i,H.params(top,p,i,base))

def init(ls: W.Locals) -> W.Locals:
  W.SetAt{6n,W.Limit{True{},0n},ls}

def found(p: W.Slot,d: Nat,ls: W.Locals) -> W.Locals:
  +h = V.nodes(p)
  W.SetAt{8n,W.Long{d},W.SetAt{7n,V.table(h),W.SetAt{5n,h,init(ls)}}}

def rest(loop: W.Code) -> W.Code:
  A.after(38n,C.region(W.End{},loop))

def go(+ys: List<&2,List<&2,Nat>>,loop: W.Code,ls: W.Locals,+m: Nat) -> W.Flow:
  H.finish(H.exit(W.exec(rest(loop),H.start(ys,ls),m),m))

def move(+ys: List<&2,List<&2,Nat>>,+loop: W.Code,+ls: W.Locals,+m: Nat) ->
  {go(ys,loop,ls,m) == H.done(W.exec(loop,H.start(ys,ls),m),m) : W.Flow}:
  +f = W.exec(loop,H.start(ys,ls),m)
  %Equal.sym(W.Flow,W.exec(W.End{},W.leave(f),m),W.leave(f),F.end_in(W.leave(f),m,48n)) :
    {H.finish(H.exit(W.exec(A.after(39n,C.main()),W.leave(_),m),m)) == H.done(f,m) : W.Flow}
  {==}

def run(+ys: List<&2,List<&2,Nat>>,loop: W.Code,ls: W.Locals,+m: Nat) -> W.Flow:
  H.finish(H.exit(W.exec(A.after(35n,C.region(W.End{},loop)),H.start(ys,ls),m),m))

def gate(+eight: Bool,+nine: Bool,+sign: Cmp,+bound: Cmp,+skip: W.Flow,next: W.Flow) -> W.Flow:
  +yes = Bool.pick(W.Flow,Cmp.is_lt(sign),skip,
    Bool.pick(W.Flow,Cmp.is_ge(bound),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(bound),next,W.Trap{})))
  Bool.pick(W.Flow,eight,yes,Bool.pick(W.Flow,Bool.not(nine),skip,yes))

def path(+ys: List<&2,List<&2,Nat>>,+loop: W.Code,+ls: W.Locals,+p: W.Slot,+xs: List<&2,List<&2,Nat>>,+k: Nat,+d: Nat,+m: Nat) -> W.Flow:
  +next = R.wide(S.row_at(xs,d),4n)
  gate(Nat.is_eq(k,8n),Nat.is_eq(k,9n),Z.compare(d,0n),Nat.cmp(d,S.rows(xs)),go(ys,loop,init(ls),m),
    go(ys,loop,W.SetAt{6n,W.Long{next},found(p,d,ls)},m))

def load(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +top: Bool,+base: W.Locals,+m: Nat,+loop: W.Code) ->
  {run(ys,loop,row(ys,H.owner(a,xs,ys),i,top,base),m) ==
   path(ys,loop,row(ys,H.owner(a,xs,ys),i,top,base),H.owner(a,xs,ys),xs,
     S.cell(S.row_at(ys,i),0n),S.cell(S.row_at(ys,i),3n),m) : W.Flow}:
  match top:
    case True{}: {==}
    case False{}: {==}

def select(+eight: Bool,+nine: Bool,+sign: Cmp,+bound: Cmp,+j: Nat,+skip: W.Flow,+next: W.Flow,
           f: @+at: R.Cursor -> W.Flow,
           bad: {W.Trap{} == f(R.Outside{}) : W.Flow},both: @+read: Bool ->
             {Bool.pick(W.Flow,read,next,skip) == f(Bool.pick(R.Cursor,read,R.At{j},R.NoFields{})) : W.Flow}) ->
  {gate(eight,nine,sign,bound,skip,next) ==
   f(Bool.pick(R.Cursor,Bool.and(Bool.or(eight,nine),Cmp.is_ge(sign)),
     Bool.pick(R.Cursor,Cmp.is_lt(bound),R.At{j},R.Outside{}),R.NoFields{})) : W.Flow}:
  match eight nine sign bound:
    case True{} _ LT{} _: both(False{})
    case True{} _ EQ{} LT{}: both(True{})
    case True{} _ GT{} LT{}: both(True{})
    case True{} _ EQ{} EQ{}: bad
    case True{} _ EQ{} GT{}: bad
    case True{} _ GT{} EQ{}: bad
    case True{} _ GT{} GT{}: bad
    case False{} False{} _ _: both(False{})
    case False{} True{} LT{} _: both(False{})
    case False{} True{} EQ{} LT{}: both(True{})
    case False{} True{} GT{} LT{}: both(True{})
    case False{} True{} EQ{} EQ{}: bad
    case False{} True{} EQ{} GT{}: bad
    case False{} True{} GT{} EQ{}: bad
    case False{} True{} GT{} GT{}: bad

def outside(t: S.Schedule,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>) ->
  {W.Trap{} == H.end(ys,D.run(t,xs,ys,R.Outside{})) : W.Flow}:
  match t:
    case S.Query{S.Visit{_,_}}: {==}
    case S.Query{S.NoChild{}}: {==}
    case S.Query{S.Exhausted{}}: {==}
    case S.Query{S.Query{_}}: {==}
    case S.Visit{_,_}: {==}
    case S.NoChild{}: {==}
    case S.Exhausted{}: {==}

def scan(+read: Bool,+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +top: Bool,+base: W.Locals,+m: Nat,+t: S.Schedule,ih: H.Loop(t,a,xs,ys,m),
             +receiver: {W.get(H.params(top,H.owner(a,xs,ys),i,base),0n) == H.owner(a,xs,ys) : W.Slot}) ->
  {Bool.pick(W.Flow,read,go(ys,C.code(t),
      W.SetAt{6n,W.Long{R.wide(S.row_at(xs,S.cell(S.row_at(ys,i),3n)),4n)},
        found(H.owner(a,xs,ys),S.cell(S.row_at(ys,i),3n),row(ys,H.owner(a,xs,ys),i,top,base))},m),
      go(ys,C.code(t),init(row(ys,H.owner(a,xs,ys),i,top,base)),m)) ==
   H.end(ys,D.run(t,xs,ys,Bool.pick(R.Cursor,read,R.At{R.wide(S.row_at(xs,S.cell(S.row_at(ys,i),3n)),4n)},R.NoFields{}))) : W.Flow}:
  match read:
    case True{}:
      +p = H.owner(a,xs,ys)
      +ls = row(ys,p,i,top,base)
      +d = S.cell(S.row_at(ys,i),3n)
      +j = R.wide(S.row_at(xs,d),4n)
      +from = found(p,d,ls)
      +at : W.Locals = W.SetAt{6n,W.Long{j},from}
      +loop = C.code(t)
      Equal.trans(W.Flow,go(ys,loop,at,m),H.done(W.exec(loop,H.start(ys,at),m),m),
        H.end(ys,D.run(t,xs,ys,R.At{j})),move(ys,loop,at,m),ih(from,R.At{j},receiver,{==}))
    case False{}:
      +ls = row(ys,H.owner(a,xs,ys),i,top,base)
      +loop = C.code(t)
      Equal.trans(W.Flow,go(ys,loop,init(ls),m),H.done(W.exec(loop,H.start(ys,init(ls)),m),m),
        H.end(ys,D.run(t,xs,ys,R.NoFields{})),move(ys,loop,init(ls),m),ih(ls,R.NoFields{},receiver,{==}))

def simulate(+a: Y.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
             +top: Bool,+base: W.Locals,+m: Nat,+t: S.Schedule,ih: H.Loop(t,a,xs,ys,m),
             +receiver: {W.get(H.params(top,H.owner(a,xs,ys),i,base),0n) == H.owner(a,xs,ys) : W.Slot}) ->
  {run(ys,C.code(t),row(ys,H.owner(a,xs,ys),i,top,base),m) ==
   H.end(ys,D.run(t,xs,ys,D.head(xs,S.row_at(ys,i)))) : W.Flow}:
  +p = H.owner(a,xs,ys)
  +ls = row(ys,p,i,top,base)
  +loop = C.code(t)
  +k = S.cell(S.row_at(ys,i),0n)
  +d = S.cell(S.row_at(ys,i),3n)
  +j = R.wide(S.row_at(xs,d),4n)
  +from = found(p,d,ls)
  +at : W.Locals = W.SetAt{6n,W.Long{j},from}
  f : @+at: R.Cursor -> W.Flow = +at => H.end(ys,D.run(t,xs,ys,at))
  %Equal.sym(W.Flow,run(ys,loop,ls,m),path(ys,loop,ls,p,xs,k,d,m),load(a,xs,ys,i,top,base,m,loop)) :
    {_ == f(R.first(xs,k,d)) : W.Flow}
  select(Nat.is_eq(k,8n),Nat.is_eq(k,9n),Z.compare(d,0n),Nat.cmp(d,S.rows(xs)),j,
    go(ys,loop,init(ls),m),go(ys,loop,at,m),f,outside(t,xs,ys),
    +read => scan(read,a,xs,ys,i,top,base,m,t,ih,receiver))
