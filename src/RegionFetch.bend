import Base
import ./LayoutSchedule.bend as V
import ./Bounds.bend as T
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./RegionCode.bend as C
import ./RegionLoop.bend as U
import ./SizeReturn.bend as R
import ./SizeGate.bend as G
import ./SelectedFlow.bend as F
import ./CodeSplit.bend as A

# The three loops use the same checked node address calculation. Child
# loads preserve the caller's pending operands, including a summand.
type Load is Data:
  Padding{}
  ChildKey{}
  Successor{}

def source(+k: U.Scan,col: Load) -> W.Code:
  match k col:
    case _ Padding{}: A.take(41n,A.block(4n,C.ops(0n)),W.End{})
    case U.Fields{} ChildKey{}: A.take(42n,A.after(49n,A.block(4n,C.ops(0n))),W.End{})
    case U.Items{} ChildKey{}: A.take(40n,A.after(6n,C.ops(1n)),W.End{})
    case U.Variants{} ChildKey{}: A.take(42n,A.after(5n,C.ops(2n)),W.End{})
    case U.Fields{} Successor{}: A.take(41n,A.after(5n,C.ops(0n)),W.End{})
    case U.Items{} Successor{}: A.take(40n,A.after(49n,C.ops(1n)),W.End{})
    case U.Variants{} Successor{}: A.take(41n,A.after(50n,C.ops(2n)),W.End{})

def frame(k: U.Scan,+p: W.Slot,ls: W.Locals) -> W.Locals:
  match k:
    case U.Fields{}: W.SetAt{4n,G.table(G.header(p)),W.SetAt{9n,G.header(p),ls}}
    case U.Items{}: W.SetAt{5n,G.table(G.header(p)),W.SetAt{8n,G.header(p),ls}}
    case U.Variants{}: W.SetAt{4n,G.table(G.header(p)),W.SetAt{8n,G.header(p),ls}}

def ready(+k: U.Scan,p: W.Slot,ls: W.Locals,j: Nat) -> W.Locals:
  match k:
    case U.Items{}: frame(U.Items{},p,ls)
    case other: W.SetAt{5n,W.Long{S.link(True{},j)},frame(other,p,ls)}

def fetch(+k: U.Scan,col: Load,row: List<&2,Nat>) -> W.Slot:
  match col:
    case Padding{}: W.Long{S.cell(row,1n)}
    case ChildKey{}: W.Long{S.link(True{},S.cell(row,10n))}
    case Successor{}: U.slot(k,U.link(k,S.cell(row,6n)))

def first(c: W.Code,+ls: W.Locals,ys: List<&2,List<&2,Nat>>,s: W.Stack,m: Nat,p: W.Slot) -> W.Flow:
  F.path(G.start(A.after(1n,c),ls,ys,p,s,m))

def probe(+k: U.Scan,c: W.Code,p: W.Slot,ls: W.Locals,ys: List<&2,List<&2,Nat>>,s: W.Stack,m: Nat,v: W.Slot) -> W.Flow:
  F.path(G.start(A.after(18n,c),frame(k,p,ls),ys,v,s,m))

def pick(c: Cmp,next: W.Flow) -> W.Flow:
  +b = c
  Bool.pick(W.Flow,Cmp.is_ge(b),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(b),next,W.Trap{}))

def ok(+k: U.Scan,col: Load,+p: W.Slot,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+s: W.Stack,+j: Nat,row: List<&2,Nat>) -> W.Flow:
  W.Run{ready(k,p,ls,j),W.Push{fetch(k,col,row),s},R.state(ys)}

def valid(k: U.Scan,col: Load) -> Bool:
  match k col:
    case U.Fields{} _: True{}
    case _ Padding{}: False{}
    case _ _: True{}

def pending(k: U.Scan,acc: Nat) -> W.Stack:
  match k:
    case U.Variants{}: W.EmptyStack{}
    case _: R.value(acc)

def saved(k: U.Scan,col: Load,p: W.Slot,acc: Nat) -> W.Stack:
  match col:
    case ChildKey{}: W.Push{p,pending(k,acc)}
    case _: W.EmptyStack{}

def enter(+k: U.Scan,+col: Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,rule: T.Truth(valid(k,col))) ->
  {first(source(k,col),ls,ys,saved(k,col,R.owner(a,xs),acc),m,R.owner(a,xs)) ==
    probe(k,source(k,col),R.owner(a,xs),ls,ys,saved(k,col,R.owner(a,xs),acc),m,W.get(ls,U.index(k))) : W.Flow}:
  match k col:
    case U.Fields{} Padding{}: {==}
    case U.Fields{} ChildKey{}: {==}
    case U.Fields{} Successor{}: {==}
    case U.Items{} ChildKey{}: {==}
    case U.Items{} Successor{}: {==}
    case U.Variants{} ChildKey{}: {==}
    case U.Variants{} Successor{}: {==}
    case U.Items{} Padding{}: match rule:
    case U.Variants{} Padding{}: match rule:

def item(+c: W.Code,+p: W.Slot,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+s: W.Stack,+m: Nat,v: W.Slot) -> W.Flow:
  F.path(G.start(A.after(26n,c),frame(U.Items{},p,ls),ys,v,W.append(G.base(G.table(G.header(p))),s),m))

def checked(+col: Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,+j: Nat,
            rule: T.Truth(valid(U.Items{},col))) ->
  {probe(U.Items{},source(U.Items{},col),R.owner(a,xs),ls,ys,saved(U.Items{},col,R.owner(a,xs),acc),m,W.Long{j}) ==
   Bool.pick(W.Flow,Nat.is_ge(j,S.rows(xs)),W.Trap{},
     item(source(U.Items{},col),R.owner(a,xs),ls,ys,saved(U.Items{},col,R.owner(a,xs),acc),m,W.get(ls,4n))) : W.Flow}:
  match col:
    case Padding{}: match rule:
    case ChildKey{}: {==}
    case Successor{}: {==}

def narrow(+k: U.Scan,+col: Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,+j: Nat,
           rule: T.Truth(valid(k,col)),cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot}) ->
  {probe(k,source(k,col),R.owner(a,xs),ls,ys,saved(k,col,R.owner(a,xs),acc),m,U.slot(k,j)) ==
   pick(Nat.cmp(U.wide(k,j),S.rows(xs)),ok(k,col,R.owner(a,xs),ls,ys,saved(k,col,R.owner(a,xs),acc),j,S.row_at(xs,U.wide(k,j)))) : W.Flow}:
  match k col:
    case U.Fields{} Padding{}: {==}
    case U.Fields{} ChildKey{}: {==}
    case U.Fields{} Successor{}: {==}
    case U.Variants{} ChildKey{}: {==}
    case U.Variants{} Successor{}: {==}
    case U.Variants{} Padding{}: match rule:
    case U.Items{} Padding{}: match rule:
    case U.Items{} ChildKey{}:
      +s = saved(U.Items{},ChildKey{},R.owner(a,xs),acc)
      +c = source(U.Items{},ChildKey{})
      +p = R.owner(a,xs)
      +b = Nat.is_ge(j,S.rows(xs))
      +right = pick(Nat.cmp(j,S.rows(xs)),ok(U.Items{},ChildKey{},p,ls,ys,s,j,S.row_at(xs,j)))
      +lhs = probe(U.Items{},c,p,ls,ys,s,m,W.Long{j})
      %Equal.sym(W.Flow,lhs,Bool.pick(W.Flow,b,W.Trap{},item(c,p,ls,ys,s,m,W.get(ls,4n))),
        checked(ChildKey{},a,xs,ls,ys,acc,m,j,rule)) : {_ == right : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,4n),W.Long{j},cursor) : {Bool.pick(W.Flow,b,W.Trap{},item(c,p,ls,ys,s,m,_)) == right : W.Flow}
      {==}
    case U.Items{} Successor{}:
      +s = saved(U.Items{},Successor{},R.owner(a,xs),acc)
      +c = source(U.Items{},Successor{})
      +p = R.owner(a,xs)
      +b = Nat.is_ge(j,S.rows(xs))
      +right = pick(Nat.cmp(j,S.rows(xs)),ok(U.Items{},Successor{},p,ls,ys,s,j,S.row_at(xs,j)))
      +lhs = probe(U.Items{},c,p,ls,ys,s,m,W.Long{j})
      %Equal.sym(W.Flow,lhs,Bool.pick(W.Flow,b,W.Trap{},item(c,p,ls,ys,s,m,W.get(ls,4n))),
        checked(Successor{},a,xs,ls,ys,acc,m,j,rule)) : {_ == right : W.Flow}
      %Equal.sym(W.Slot,W.get(ls,4n),W.Long{j},cursor) : {Bool.pick(W.Flow,b,W.Trap{},item(c,p,ls,ys,s,m,_)) == right : W.Flow}
      {==}

def truth(+b: Bool,eq: {b == True{} : Bool}) -> T.Truth(b):
  %Equal.sym(Bool,b,True{},eq) : T.Truth(_)
  Unit{}

def begin(+k: U.Scan,+col: Load,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat) ->
  {F.path(W.exec(source(k,col),W.Run{ls,saved(k,col,R.owner(a,xs),acc),R.state(ys)},m)) == first(source(k,col),ls,ys,saved(k,col,R.owner(a,xs),acc),m,W.get(ls,0n)) : W.Flow}:
  match k col:
    case _ Padding{}: {==}
    case U.Fields{} ChildKey{}: {==}
    case U.Fields{} Successor{}: {==}
    case U.Items{} ChildKey{}: {==}
    case U.Items{} Successor{}: {==}
    case U.Variants{} ChildKey{}: {==}
    case U.Variants{} Successor{}: {==}

def load(+k: U.Scan,+col: Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,+j: Nat,
         +rule: {valid(k,col) == True{} : Bool},owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
         +cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot}) ->
  {F.path(W.exec(source(k,col),W.Run{ls,saved(k,col,R.owner(a,xs),acc),R.state(ys)},m)) ==
   pick(Nat.cmp(U.wide(k,j),S.rows(xs)),ok(k,col,R.owner(a,xs),ls,ys,saved(k,col,R.owner(a,xs),acc),j,S.row_at(xs,U.wide(k,j)))) : W.Flow}:
  +p = R.owner(a,xs)
  +c = source(k,col)
  +s = saved(k,col,p,acc)
  +dest = pick(Nat.cmp(U.wide(k,j),S.rows(xs)),ok(k,col,p,ls,ys,s,j,S.row_at(xs,U.wide(k,j))))
  +lhs = F.path(W.exec(c,W.Run{ls,s,R.state(ys)},m))
  %Equal.sym(W.Flow,lhs,first(c,ls,ys,s,m,W.get(ls,0n)),begin(k,col,ls,ys,a,xs,acc,m)) : {_ == dest : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,0n),p,owner) : {first(c,ls,ys,s,m,_) == dest : W.Flow}
  %Equal.sym(W.Flow,first(c,ls,ys,s,m,p),probe(k,c,p,ls,ys,s,m,W.get(ls,U.index(k))),
    enter(k,col,a,xs,ls,ys,acc,m,truth(valid(k,col),rule))) : {_ == dest : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,U.index(k)),U.slot(k,j),cursor) : {probe(k,c,p,ls,ys,s,m,_) == dest : W.Flow}
  narrow(k,col,a,xs,ls,ys,acc,m,j,truth(valid(k,col),rule),cursor)

def yes(+cmp: Cmp,+x: W.Flow,inside: {Cmp.is_lt(cmp) == True{} : Bool}) ->
  {pick(cmp,x) == x : W.Flow}:
  match cmp:
    case LT{}: {==}
    case EQ{}: V.absurd({pick(EQ{},x) == x : W.Flow},V.impossible(inside))
    case GT{}: V.absurd({pick(GT{},x) == x : W.Flow},V.impossible(inside))

def no(+cmp: Cmp,+x: W.Flow,out: {Cmp.is_lt(cmp) == False{} : Bool}) ->
  {pick(cmp,x) == W.Trap{} : W.Flow}:
  match cmp:
    case LT{}: V.absurd({pick(LT{},x) == W.Trap{} : W.Flow},V.impossible(Equal.sym(Bool,True{},False{},out)))
    case EQ{}: {==}
    case GT{}: {==}

def go(+k: U.Scan,+col: Load,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ls: W.Locals,+ys: List<&2,List<&2,Nat>>,+acc: Nat,+m: Nat,+j: Nat,
       rule: {valid(k,col) == True{} : Bool},owner: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
       cursor: {W.get(ls,U.index(k)) == U.slot(k,j) : W.Slot},inside: {Nat.is_lt(U.wide(k,j),S.rows(xs)) == True{} : Bool}) ->
  {F.path(W.exec(source(k,col),W.Run{ls,saved(k,col,R.owner(a,xs),acc),R.state(ys)},m)) ==
    ok(k,col,R.owner(a,xs),ls,ys,saved(k,col,R.owner(a,xs),acc),j,S.row_at(xs,U.wide(k,j))) : W.Flow}:
  +p = R.owner(a,xs)
  +s = saved(k,col,p,acc)
  +out = ok(k,col,p,ls,ys,s,j,S.row_at(xs,U.wide(k,j)))
  Equal.trans(W.Flow,F.path(W.exec(source(k,col),W.Run{ls,s,R.state(ys)},m)),pick(Nat.cmp(U.wide(k,j),S.rows(xs)),out),out,
    load(k,col,a,xs,ls,ys,acc,m,j,rule,owner,cursor),yes(Nat.cmp(U.wide(k,j),S.rows(xs)),out,inside))
