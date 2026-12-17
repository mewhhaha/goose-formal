import Base
import ./Refine.bend as D
import ./Iteration.bend as I
import ./Query.bend as Q
import ./TableRoles.bend as R
import ./Signed.bend as Z
import ./Backedge.bend as E
import ./PROOF.bend as P
import ./Semantics.bend as S
import ./Target.bend as T
import ./Visit.bend as V
import ./Wasm.bend as W

def ops() -> W.Code:
  E.body(T.code())

def local(i: Nat, k: Nat) -> Nat:
  Bool.pick(Nat,P.nested(),k,i)

def start(+i: Nat, +ls: W.Locals) -> W.Locals:
  Bool.pick(W.Locals,P.nested(),
    W.SetAt{6n,W.Long{i},W.SetAt{5n,W.Long{i},W.SetAt{11n,W.get(ls,0n),ls}}},
    W.SetAt{4n,W.Long{i},ls})

# The receiver, input ID and cursor are live around the loop. Other
# registers retain their current values and can be reused by the compiler.
def registers(nested: Bool, p: W.Slot, i: Nat, j: Nat, +ls: W.Locals) -> W.Locals:
  match nested:
    case False{}:
      W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
        W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Long{j},W.SetAt{3n,W.get(ls,3n),
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.Long{i},W.SetAt{0n,p,ls}}}}}}}}}
    case True{}:
      W.SetAt{11n,p,W.SetAt{10n,W.get(ls,10n),W.SetAt{9n,W.get(ls,9n),
        W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.Long{j},
        W.SetAt{5n,W.Long{i},W.SetAt{4n,W.get(ls,4n),W.SetAt{3n,W.get(ls,3n),
        W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,W.get(ls,0n),ls}}}}}}}}}}}}

def resume(n: Nat, ls: W.Locals, ys: List<&2,List<&2,Nat>>, m: Nat) -> W.Flow:
  +n = n
  +m = m
  state : W.State = W.Revising{W.Saved{},ys,0n,W.Unknown{}}
  W.rounds(n,ops(),W.scheduled(n,ops(),ls,state,m),m)

def finish(+limit: Nat, f: W.Flow, +m: Nat) -> W.Flow:
  no : W.Code = W.Step{W.Const64{0n},W.Step{W.Set{local(2n,3n)},W.Step{W.Br{0n},W.End{}}}}
  copy : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  +after = W.limited(no,W.leave(f),m,limit)
  +out = Bool.pick(W.Flow,P.nested(),W.limited(copy,W.leave(after),m,limit),after)
  W.limited(W.Step{W.Get{2n},W.End{}},W.leave(out),m,limit)

def run(+limit: Nat, n: Nat, xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
        p: W.Slot, i: Nat, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  start = registers(P.nested(),p,i,j,ls)
  W.revision_result(finish(limit,resume(n,start,ys,m),m),1n,S.Good{V.owner(xs,ys)})

def enter(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat) ->
  {W.walk_framed(T.code(),T.inputs(xs,ys,i,p,d,h,e,a),m,ys,1n,S.Good{V.owner(xs,ys)},xs) ==
   run(1n+S.rows(xs),S.rows(xs),xs,ys,W.get(T.inputs(xs,ys,i,p,d,h,e,a),0n),i,i,start(i,T.inputs(xs,ys,i,p,d,h,e,a)),m) : S.Value}:
  +ls = T.inputs(xs,ys,i,p,d,h,e,a)
  +limit : Nat = 1n+S.rows(xs)
  +entry = registers(P.nested(),W.get(ls,0n),i,i,start(i,ls))
  %I.ended_with(resume(S.rows(xs),entry,ys,m),m,limit) :
    {W.walk_framed(T.code(),ls,m,ys,1n,S.Good{V.owner(xs,ys)},xs) ==
     W.revision_result(finish(limit,_,m),1n,S.Good{V.owner(xs,ys)}) : S.Value}
  {==}

def tree(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, i: Nat, p: Nat, d: Nat, h: Nat, e: Nat, a: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,i,p,d,h,e,a),0n)

def back(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +i: Nat, p: Nat, +d: Nat, +h: Nat, e: Nat, a: Nat,
         +j: Nat, ls: W.Locals) -> W.Locals:
  +rows : W.Slot = W.Rows{d,16n,W.ReadOnly{W.Column{0n,0n,W.Word{},W.Column{8n,1n,W.Word{},W.Unknown{}}}},xs}
  +head : W.Slot = W.Header{h,rows}
  +tables = tree(xs,ys,i,p,d,h,e,a)
  +base = registers(P.nested(),tables,i,j,ls)
  W.SetAt{local(4n,6n),W.Long{R.value(xs,j,1n)},W.SetAt{local(6n,8n),W.Long{j},
    W.SetAt{local(5n,7n),rows,W.SetAt{local(9n,12n),head,
    W.SetAt{local(5n,7n),rows,W.SetAt{local(9n,12n),head,base}}}}}}

# Page checks are repeated by each call to the inlined table helper.
def checks(n: Nat, +empty: Bool, v: S.Value) -> S.Value:
  match n:
    case 0n: v
    case 1n+k: S.choose(S.bit(empty),checks(k,empty,v),S.Fault{})

def update(+empty: Bool, +a: Cmp, b: Cmp, x: Nat, owner: S.Atom) -> S.Value:
  checks(6n,empty,Q.load(1n,a,checks(6n,empty,Q.load(1n,b,
    checks(9n,empty,Q.load(1n,a,S.Good{S.Pair{S.Word{x},owner}}))))))

def path(+empty: Bool, sign: Cmp, +order: Cmp, hit: Bool, yes: S.Value, no: S.Value, next: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(sign)),no,checks(6n,empty,Q.load(1n,order,
    S.choose(S.bit(Bool.not(hit)),checks(6n,empty,Q.load(0n,order,next)),yes))))

def branch(+sign: Cmp, +order: Cmp, +hit: Bool, +yes: S.Value, +no: S.Value, +next: S.Value) ->
  {path(True{},sign,order,hit,yes,no,next) == V.step(sign,Cmp.is_lt(order),hit,yes,no,next) : S.Value}:
  match sign order hit:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case GT{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} False{}: {==}
    case GT{} LT{} False{}: {==}
    case EQ{} LT{} True{}: {==}
    case GT{} LT{} True{}: {==}

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +empty: Bool,
         +next: S.Value) -> S.Value:
  path(empty,Z.compare(j,0n),Nat.cmp(j,S.rows(xs)),Nat.is_eq(R.value(xs,j,0n),1n),
    update(empty,Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)),R.value(xs,i,1n),R.copied(xs,ys,i)),V.miss(xs,ys),next)

def spec(n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, j: Nat) -> S.Value:
  V.search(n,xs,j,V.hit(xs,ys,i),V.miss(xs,ys))

def agree(+n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +empty: Bool,
          +next: S.Value, pages: {empty == True{} : Bool}, again: {next == spec(n,xs,ys,i,R.value(xs,j,1n)) : S.Value}) ->
  {step(xs,ys,i,j,empty,next) == spec(1n+n,xs,ys,i,j) : S.Value}:
  +sign = Z.compare(j,0n)
  +order = Nat.cmp(j,S.rows(xs))
  +hit = Nat.is_eq(R.value(xs,j,0n),1n)
  +yes = V.hit(xs,ys,i)
  +no = V.miss(xs,ys)
  %Equal.sym(Bool,empty,True{},pages) : {step(xs,ys,i,j,_,next) == spec(1n+n,xs,ys,i,j) : S.Value}
  %again : {step(xs,ys,i,j,True{},next) == V.step(sign,Cmp.is_lt(order),hit,yes,no,_) : S.Value}
  %R.read_machine(Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)),R.value(xs,i,1n),R.copied(xs,ys,i)) :
    {step(xs,ys,i,j,True{},next) == V.step(sign,Cmp.is_lt(order),hit,_,no,next) : S.Value}
  branch(sign,order,hit,update(True{},Nat.cmp(i,S.rows(xs)),Nat.cmp(i,S.rows(ys)),R.value(xs,i,1n),R.copied(xs,ys,i)),no,next)

def pair(-P: Type, -b: Bool, proofs: {b == True{} : Bool} & {b == True{} : Bool},
         f: {b == True{} : Bool} -> {b == True{} : Bool} -> P) -> P:
  (a,c) = proofs
  f(a,c)

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat,
             +p: Nat, +d: Nat, +h: Nat, +e: Nat, +a: Nat, +m: Nat, +j: Nat, +ls: W.Locals,
             pages: {W.pages(W.shared(W.shared(ls))) == True{} : Bool}) ->
  {run(limit,n,xs,ys,tree(xs,ys,i,p,d,h,e,a),i,j,ls,m) == spec(1n+n,xs,ys,i,j) : S.Value}:
  match n:
    case 0n:
      agree(0n,xs,ys,i,j,W.pages(W.shared(W.shared(ls))),S.Fault{},pages,{==})
    case 1n+ +k:
      +next = R.value(xs,j,1n)
      +after = back(xs,ys,i,p,d,h,e,a,j,ls)
      +owner = tree(xs,ys,i,p,d,h,e,a)
      pair({run(limit,1n+k,xs,ys,owner,i,j,ls,m) == spec(2n+k,xs,ys,i,j) : S.Value},W.pages(W.shared(W.shared(ls))),
        D.duplicate(Bool,W.pages(W.shared(W.shared(ls))),True{},pages),here => there =>
      agree(1n+k,xs,ys,i,j,W.pages(W.shared(W.shared(ls))),run(limit,k,xs,ys,owner,i,next,after,m),here,
        simulate(k,limit,xs,ys,i,p,d,h,e,a,m,next,after,there)))
