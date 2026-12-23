import Base
import ./Backedge.bend as E
import ./Iteration.bend as I
import ./MarkChain.bend as K
import ./MemoRows.bend as M
import ./Query.bend as Q
import ./Refine.bend as D
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TableRoles.bend as R
import ./Target.bend as T
import ./Wasm.bend as W

def ops() -> W.Code:
  E.body(T.code())

# Only the receiver and the cursor are read again by a later visit.
# Every other register keeps its current value.
def registers(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{j},
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

# The written table lives in the machine state, not in the receiver
# slot. The slot still names the table held at the entry.
def resume(n: Nat, ls: W.Locals, ys: List<&2,List<&2,Nat>>, m: Nat) -> W.Flow:
  +n = n
  +m = m
  state : W.State = W.Revising{W.Saved{},ys,0n,W.Unknown{}}
  W.rounds(n,ops(),W.scheduled(n,ops(),ls,state,m),m)

def finish(+limit: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  none : W.Code = W.Step{W.True32{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  W.limited(W.Step{W.Get{2n},W.End{}},W.leave(W.limited(none,W.leave(f),m,limit)),m,limit)

def run(+limit: Nat, n: Nat, xs: List<&2,List<&2,Nat>>, first: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>,
        p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  W.revision_result(finish(limit,resume(n,registers(p,j,ls),ys,m),m),1n,S.Good{R.owner(xs,first)})

def tree(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, p: Nat, d: Nat, h: Nat, e: Nat, a: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,i,p,d,h,e,a),0n)

def enter(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat) ->
  {W.walk_framed(T.code(),T.inputs(xs,ys,i,p,d,h,e,a),m,ys,1n,S.Good{R.owner(xs,ys)},xs) ==
   run(1n+S.rows(xs),S.rows(xs),xs,ys,ys,tree(xs,ys,i,p,d,h,e,a),i,W.SetAt{6n,W.Long{i},T.inputs(xs,ys,i,p,d,h,e,a)},m) : S.Value}:
  +ls = T.inputs(xs,ys,i,p,d,h,e,a)
  +limit : Nat = 1n+S.rows(xs)
  +entry = registers(W.get(ls,0n),i,W.SetAt{6n,W.Long{i},ls})
  %I.ended_with(resume(S.rows(xs),entry,ys,m),m,limit) :
    {W.walk_framed(T.code(),ls,m,ys,1n,S.Good{R.owner(xs,ys)},xs) ==
     W.revision_result(finish(limit,_,m),1n,S.Good{R.owner(xs,ys)}) : S.Value}
  {==}

# The registers after one visit that goes on, in the order written.
def back(+xs: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, p: Nat, +d: Nat,
         +h: Nat, +e: Nat, +a: Nat, +j: Nat, ls: W.Locals) -> W.Locals:
  +key : W.Slot = W.Column{8n,1n,W.Word{},W.Unknown{}}
  +nodes : W.Slot = W.Rows{d,16n,W.ReadOnly{key},xs}
  +types : W.Slot = W.Rows{e,16n,key,first}
  +links : W.Slot = W.Header{h,nodes}
  +marks : W.Slot = W.Header{a,types}
  +owner = tree(xs,first,i,p,d,h,e,a)
  +old = R.value(ys,j,1n)
  W.SetAt{6n,W.Long{R.value(xs,j,1n)},W.SetAt{7n,nodes,W.SetAt{4n,links,
    W.SetAt{3n,W.Flag{Nat.is_eq(old,1n)},W.SetAt{7n,W.Long{1n},
    W.SetAt{4n,W.Existing{j,W.RowData{16n,key},8n},W.SetAt{9n,types,W.SetAt{4n,marks,
    W.SetAt{8n,W.Long{old},W.SetAt{8n,types,W.SetAt{5n,marks,W.SetAt{7n,W.Long{j},
    W.SetAt{4n,owner,registers(owner,j,ls)}}}}}}}}}}}}}

# Each inlined access resolves its table again. The bound comes from
# the header, which a mark leaves alone; the values come from the
# current table.
def checks(n: Nat, +empty: Bool, v: S.Value) -> S.Value:
  match n:
    case 0n: v
    case 1n+k: S.choose(S.bit(empty),checks(k,empty,v),S.Fault{})

def path(+empty: Bool, sign: Cmp, +b: Cmp, hit: Bool, a: Cmp, yes: S.Value, no: S.Value, next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),no,checks(6n,empty,Q.load(1n,b,checks(6n,empty,Q.load(1n,b,checks(3n,empty,
    S.choose(S.bit(Bool.not(hit)),checks(6n,empty,Q.load(1n,a,next)),yes)))))))

def missed(+a: Cmp, +next: S.Value) -> {Q.load(1n,a,next) == S.within(Cmp.is_lt(a),next) : S.Value}:
  match a:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def branch(+sign: Cmp, +b: Cmp, +hit: Bool, +a: Cmp, +yes: S.Value, +no: S.Value, +next: S.Value) ->
  {path(True{},sign,b,hit,a,yes,no,next) == K.visit(sign,Cmp.is_lt(b),hit,yes,no,S.within(Cmp.is_lt(a),next)) : S.Value}:
  match sign b hit:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} EQ{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} True{}: {==}
    case GT{} LT{} True{}: {==}
    case EQ{} LT{} False{}: missed(a,next)
    case GT{} LT{} False{}: missed(a,next)

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, size: Nat, +j: Nat, +empty: Bool, next: S.Value) -> S.Value:
  path(empty,Z.compare(j,0n),Nat.cmp(j,size),Nat.is_eq(R.value(ys,j,1n),1n),Nat.cmp(j,S.rows(xs)),
    S.Good{K.answer(False{},xs,K.marked(ys,j))},S.Good{K.answer(True{},xs,ys)},next)

def agree(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +size: Nat, +j: Nat, +empty: Bool, +next: S.Value,
          pages: {empty == True{} : Bool}, same: {S.rows(ys) == size : Nat},
          again: {next == K.search(n,xs,K.marked(ys,j),R.value(xs,j,1n)) : S.Value}) ->
  {step(xs,ys,size,j,empty,next) == K.search(1n+n,xs,ys,j) : S.Value}:
  +sign = Z.compare(j,0n)
  +hit = Nat.is_eq(R.value(ys,j,1n),1n)
  +a = Nat.cmp(j,S.rows(xs))
  +yes : S.Value = S.Good{K.answer(False{},xs,K.marked(ys,j))}
  +no : S.Value = S.Good{K.answer(True{},xs,ys)}
  %Equal.sym(Bool,empty,True{},pages) : {step(xs,ys,size,j,_,next) == K.search(1n+n,xs,ys,j) : S.Value}
  %same : {step(xs,ys,_,j,True{},next) == K.search(1n+n,xs,ys,j) : S.Value}
  %again : {step(xs,ys,S.rows(ys),j,True{},next) ==
    K.visit(sign,Nat.is_lt(j,S.rows(ys)),hit,yes,no,S.within(Cmp.is_lt(a),_)) : S.Value}
  branch(sign,Nat.cmp(j,S.rows(ys)),hit,a,yes,no,next)

def pair(-P: Type, -b: Bool, proofs: {b == True{} : Bool} & {b == True{} : Bool},
         f: {b == True{} : Bool} -> {b == True{} : Bool} -> P) -> P:
  (here,there) = proofs
  f(here,there)

# The written table is part of the induction: a later visit starts
# from the rows its predecessor marked. The machine result still
# replaces that field in the record held at the entry.
def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +first: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
             +i: Nat, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat, +j: Nat, +ls: W.Locals,
             pages: {W.pages(W.shared(W.shared(ls))) == True{} : Bool}, +same: {S.rows(ys) == S.rows(first) : Nat}) ->
  {run(limit,n,xs,first,ys,tree(xs,first,i,p,d,h,e,a),j,ls,m) == K.search(1n+n,xs,ys,j) : S.Value}:
  match n:
    case 0n:
      agree(0n,xs,ys,S.rows(first),j,W.pages(W.shared(W.shared(ls))),S.Fault{},pages,same,{==})
    case 1n+ +k:
      +next = R.value(xs,j,1n)
      +zs = K.marked(ys,j)
      +after = back(xs,first,ys,i,p,d,h,e,a,j,ls)
      +owner = tree(xs,first,i,p,d,h,e,a)
      pair({run(limit,1n+k,xs,first,ys,owner,j,ls,m) == K.search(2n+k,xs,ys,j) : S.Value},W.pages(W.shared(W.shared(ls))),
        D.duplicate(Bool,W.pages(W.shared(W.shared(ls))),True{},pages),here => there =>
      agree(1n+k,xs,ys,S.rows(first),j,W.pages(W.shared(W.shared(ls))),run(limit,k,xs,first,zs,owner,next,after,m),here,same,
        simulate(k,limit,xs,first,zs,i,p,d,h,e,a,m,next,after,there,
          Equal.trans(Nat,S.rows(zs),S.rows(ys),S.rows(first),M.length(ys,j,1n,1n),same))))
