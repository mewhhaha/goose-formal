import Base
import ./Backedge.bend as Edge
import ./Bits.bend as B
import ./Capture.bend as T
import ./Chains.bend as C
import ./Goose.bend as G
import ./Iteration.bend as I
import ./LAWS.bend as Laws
import ./ListLinks.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

# The epilogue is checked as part of the complete code in enter.
def after(code: W.Code) -> W.Code:
  match code:
    case W.Block{W.Loop{b,W.End{}},rest}: rest
    case W.Block{inner,rest}: Edge.found(after(inner),after(rest))
    case W.Step{op,rest}: after(rest)
    case W.Call{i,arity,callee,rest}: after(rest)
    case W.IfVoid{yes,rest}: after(rest)
    case W.If64{yes,no,rest}: after(rest)
    case _: W.End{}

def finish(f: W.Flow, limit: Nat, m: Nat) -> S.Value:
  W.observe(W.leave(W.limited(after(Target.code()),W.leave(f),m,limit)))

def cols() -> W.Slot:
  W.Column{24n,4n,W.Dword{},W.Column{28n,5n,W.Dword{},W.Column{32n,6n,W.Dword{},W.Unknown{}}}}

def packed(xs: List<&2,List<&2,Nat>>, d: Nat) -> W.Slot:
  W.Rows{d,64n,cols(),xs}

# Local 3 retains the original parent address. Local 4 contains the
# successor of the current cursor in local 7, read after the first store.
def ready(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, a: Nat, i: Nat, p: Nat, +d: Nat, +h: Nat,
          +ls: W.Locals) -> W.Locals:
  +i = i
  +rows = packed(xs,d)
  owner : W.Slot = W.Record{p,0n,W.Cell{16n,W.Header{h,rows},W.Unknown{}}}
  W.SetAt{8n,rows,W.SetAt{7n,W.Long{i},W.SetAt{6n,W.get(ls,6n),W.SetAt{5n,W.get(ls,5n),
    W.SetAt{4n,W.Full32{Laws.cell(ys,i,6n)},W.SetAt{3n,W.Existing{a,W.RowData{64n,cols()},0n},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,owner,ls}}}}}}}}}

def run(limit: Nat, +n: Nat, xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
        a: Nat, i: Nat, p: Nat, d: Nat, h: Nat, +m: Nat, ls: W.Locals) -> S.Value:
  regs = ready(xs,ys,a,i,p,d,h,ls)
  first = W.scheduled(n,ops(),regs,W.Revising{W.Saved{},ys,0n,W.Unknown{}},m)
  finish(W.rounds(n,ops(),first,m),limit,m)

def stored(ys: List<&2,List<&2,Nat>>, a: Nat, i: Nat) -> S.Value:
  S.table(L.replace(ys,a,5n,B.low(32n,i)))

def one(xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, a: Nat, +i: Nat, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare32(Laws.cell(ys,i,6n),0n))),stored(ys,a,i),
    Q.load(1n,Nat.cmp(P.next(ys,i),S.rows(xs)),again))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +a: Nat, +i: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat, ls: W.Locals) ->
  {run(limit,0n,xs,ys,a,i,p,d,h,m,ls) == one(xs,ys,a,i,S.Fault{}) : S.Value}:
  {==}

def registers(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
              +a: Nat, +i: Nat, +p: Nat, +d: Nat, +h: Nat, ls: W.Locals) -> W.Locals:
  +j = P.next(ys,i)
  +rows = packed(xs,d)
  W.SetAt{4n,W.Full32{Laws.cell(ys,j,6n)},W.SetAt{8n,rows,W.SetAt{5n,W.Header{h,rows},
    W.SetAt{7n,W.Long{j},ready(xs,ys,a,i,p,d,h,ls)}}}}

def step(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>,
         +a: Nat, +i: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,xs,ys,a,i,p,d,h,m,ls) ==
   one(xs,ys,a,i,run(limit,n,xs,ys,a,P.next(ys,i),p,d,h,m,registers(xs,ys,a,i,p,d,h,ls))) : S.Value}:
  {==}

def enter_parent(+xs: List<&2,List<&2,Nat>>, +a: Nat, b: Nat, p: Nat, +d: Nat, +h: Nat) -> W.Locals:
  +rows = packed(xs,d)
  W.SetAt{4n,W.Full32{Laws.cell(xs,a,5n)},W.SetAt{3n,W.Existing{a,W.RowData{64n,cols()},0n},
    W.SetAt{7n,rows,W.SetAt{3n,W.Header{h,rows},Target.inputs(xs,a,b,p,d,h)}}}}

def first(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, p: Nat, d: Nat, h: Nat) -> W.Locals:
  W.SetAt{6n,W.Offset{b},W.SetAt{5n,W.Existing{a,W.RowData{64n,cols()},24n},enter_parent(xs,a,b,p,d,h)}}

def tail(xs: List<&2,List<&2,Nat>>, a: Nat) -> Nat:
  S.link(True{},Laws.cell(xs,a,5n))

def link(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, p: Nat, +d: Nat, +h: Nat) -> W.Locals:
  +t = tail(xs,a)
  +rows = packed(xs,d)
  W.SetAt{5n,W.Offset{b},W.SetAt{4n,W.Existing{t,W.RowData{64n,cols()},32n},W.SetAt{8n,W.Long{t},
    W.SetAt{7n,rows,W.SetAt{5n,W.Header{h,rows},enter_parent(xs,a,b,p,d,h)}}}}}

def start(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +b: Nat,
          d: Nat, h: Nat, ls: W.Locals) -> W.Locals:
  +rows = packed(xs,d)
  W.SetAt{4n,W.Full32{Laws.cell(ys,b,6n)},W.SetAt{8n,rows,W.SetAt{4n,W.Header{h,rows},
    W.SetAt{7n,W.Long{b},ls}}}}

def branch(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, a: Nat, +b: Nat, p: Nat,
           +d: Nat, +h: Nat, +m: Nat, ls: W.Locals) -> W.Flow:
  +n = S.rows(xs)
  regs = ready(xs,ys,a,b,p,d,h,start(xs,ys,b,d,h,ls))
  W.rounds(n,ops(),W.scheduled(n,ops(),regs,W.Revising{W.Saved{},ys,0n,W.Unknown{}},m),m)

def load(+n: Nat, b: Nat, m: Nat, f: W.Flow) -> S.Value:
  Q.load(1n,Nat.cmp(b,n),finish(f,1n+n,m))

def traverse(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, a: Nat, +b: Nat, p: Nat,
             +d: Nat, +h: Nat, m: Nat, ls: W.Locals) -> S.Value:
  +n = S.rows(xs)
  Q.load(1n,Nat.cmp(b,n),run(1n+n,n,xs,ys,a,b,p,d,h,m,start(xs,ys,b,d,h,ls)))

def paths(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, head: S.Value, old: S.Value) -> S.Value:
  +n = S.rows(xs)
  S.choose(S.bit(Cmp.is_ge(Z.compare(b,0n))),
    Q.load(1n,Nat.cmp(a,n),
      S.choose(S.bit(Cmp.is_ge(Z.compare32(Laws.cell(xs,a,5n),0n))),
        Q.load(1n,Nat.cmp(tail(xs,a),n),old),head)),S.table(xs))

def machine(+xs: List<&2,List<&2,Nat>>, a: Nat, b: Nat, p: Nat, d: Nat, h: Nat, m: Nat) -> S.Value:
  W.run_edits(Target.code(),Target.inputs(xs,a,b,p,d,h),m,xs)

def enter(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat) ->
  {machine(xs,a,b,p,d,h,m) ==
   paths(xs,a,b,
     traverse(xs,L.replace(xs,a,4n,B.low(32n,b)),a,b,p,d,h,m,first(xs,a,b,p,d,h)),
     traverse(xs,L.replace(xs,tail(xs,a),6n,B.low(32n,b)),a,b,p,d,h,m,link(xs,a,b,p,d,h))) : S.Value}:
  +n = S.rows(xs)
  +head = branch(xs,L.replace(xs,a,4n,B.low(32n,b)),a,b,p,d,h,m,first(xs,a,b,p,d,h))
  +old = branch(xs,L.replace(xs,tail(xs,a),6n,B.low(32n,b)),a,b,p,d,h,m,link(xs,a,b,p,d,h))
  %I.ended_with(head,m,1n+n) :
    {machine(xs,a,b,p,d,h,m) == paths(xs,a,b,load(n,b,m,_),load(n,b,m,old)) : S.Value}
  %I.ended_with(old,m,1n+n) :
    {machine(xs,a,b,p,d,h,m) == paths(xs,a,b,load(n,b,m,W.limited(W.End{},head,m,1n+n)),load(n,b,m,_)) : S.Value}
  {==}

def apply_end(ys: List<&2,List<&2,Nat>>, a: Nat, v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Word{i}}: stored(ys,a,i)
    case _: S.Fault{}

def visit(+ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, again: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare32(Laws.cell(ys,i,6n),0n))),stored(ys,a,i),again)

def guard(order: Cmp, sign: Cmp, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +v: S.Value) ->
  {Q.load(1n,order,S.choose(S.bit(Cmp.is_lt(sign)),stored(ys,a,i),apply_end(ys,a,v))) ==
   apply_end(ys,a,C.select(False{},Cmp.is_lt(order),Cmp.is_ge(sign),i,v)) : S.Value}:
  match order sign:
    case LT{} LT{}: {==}
    case LT{} EQ{}: {==}
    case LT{} GT{}: {==}
    case EQ{} _: {==}
    case GT{} _: {==}

def attempt(+n: Nat, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat) -> S.Value:
  visit(ys,a,i,apply_end(ys,a,P.follow(n,ys,P.next(ys,i))))

def checked(+size: Nat, +n: Nat, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +v: S.Value,
            len: {S.rows(ys) == size : Nat}, eq: {v == attempt(n,ys,a,i) : S.Value}) ->
  {Q.load(1n,Nat.cmp(i,size),v) == apply_end(ys,a,P.follow(1n+n,ys,i)) : S.Value}:
  %len : {Q.load(1n,Nat.cmp(i,_),v) == apply_end(ys,a,P.follow(1n+n,ys,i)) : S.Value}
  %Equal.sym(S.Value,v,attempt(n,ys,a,i),eq) :
    {Q.load(1n,Nat.cmp(i,S.rows(ys)),_) == apply_end(ys,a,P.follow(1n+n,ys,i)) : S.Value}
  guard(Nat.cmp(i,S.rows(ys)),Z.compare32(Laws.cell(ys,i,6n),0n),ys,a,i,P.follow(n,ys,P.next(ys,i)))

def exhausted(order: Cmp) -> {Q.load(1n,order,S.Fault{}) == S.Fault{} : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def simulate(+limit: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, +t: Nat, +k: Nat, +b: Nat,
             +a: Nat, +i: Nat, +p: Nat, +d: Nat, +h: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,xs,L.replace(xs,t,k,b),a,i,p,d,h,m,ls) == attempt(n,L.replace(xs,t,k,b),a,i) : S.Value}:
  match n:
    case 0n:
      +ys = L.replace(xs,t,k,b)
      %exhausted(Nat.cmp(P.next(ys,i),S.rows(xs))) :
        {run(limit,0n,xs,ys,a,i,p,d,h,m,ls) == visit(ys,a,i,_) : S.Value}
      stop(limit,xs,ys,a,i,p,d,h,m,ls)
    case 1n+ +j:
      +ys = L.replace(xs,t,k,b)
      +next = P.next(ys,i)
      +regs = registers(xs,ys,a,i,p,d,h,ls)
      %checked(S.rows(xs),j,ys,a,next,run(limit,j,xs,ys,a,next,p,d,h,m,regs),P.size(xs,t,k,b),
        simulate(limit,j,xs,t,k,b,a,next,p,d,h,m,regs)) :
        {run(limit,1n+j,xs,ys,a,i,p,d,h,m,ls) == visit(ys,a,i,_) : S.Value}
      step(limit,j,xs,ys,a,i,p,d,h,m,ls)

def walk(+xs: List<&2,List<&2,Nat>>, +t: Nat, +k: Nat, +a: Nat, +b: Nat, +p: Nat,
         +d: Nat, +h: Nat, +m: Nat, ls: W.Locals) ->
  {traverse(xs,L.replace(xs,t,k,B.low(32n,b)),a,b,p,d,h,m,ls) ==
   apply_end(L.replace(xs,t,k,B.low(32n,b)),a,P.follow(1n+S.rows(xs),L.replace(xs,t,k,B.low(32n,b)),b)) : S.Value}:
  +n = S.rows(xs)
  +v = B.low(32n,b)
  +ys = L.replace(xs,t,k,v)
  +regs = start(xs,ys,b,d,h,ls)
  checked(n,n,ys,a,b,run(1n+n,n,xs,ys,a,b,p,d,h,m,regs),P.size(xs,t,k,v),
    simulate(1n+n,n,xs,t,k,v,a,b,p,d,h,m,regs))

# The walk returns a word or faults. Prove the final store for those
# outcomes without assuming how a cast treats unrelated values.
def Stored(+ys: List<&2,List<&2,Nat>>, +a: Nat, m: Nat, +v: S.Value) -> Type:
  {Nat.is_lt(a,S.rows(ys)) == True{} : Bool} ->
  {apply_end(ys,a,v) == P.finish(S.table(ys),a,S.Modulo{m},v) : S.Value}

def store_step(inside: Bool, active: Bool, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat,
               +m: Nat, +rest: S.Value, next: Stored(ys,a,m,rest)) ->
  Stored(ys,a,m,C.select(False{},inside,active,i,rest)):
  match inside active:
    case False{} _: valid => {==}
    case True{} True{}: next
    case True{} False{}:
      valid =>
        +v = B.low(32n,i)
        Equal.sym(S.Value,S.set_row(ys,a,5n,v),S.table(L.replace(ys,a,5n,v)),
          L.allowed(ys,a,5n,v,valid))

def stored_at(n: Nat, +ys: List<&2,List<&2,Nat>>, +a: Nat, +i: Nat, +m: Nat) ->
  Stored(ys,a,m,P.follow(n,ys,i)):
  match n:
    case 0n: valid => {==}
    case 1n+ +k:
      +j = P.next(ys,i)
      store_step(Nat.is_lt(i,S.rows(ys)),Cmp.is_ge(Z.compare32(Laws.cell(ys,i,6n),0n)),
        ys,a,i,m,P.follow(k,ys,j),stored_at(k,ys,a,j,m))

def complete(+n: Nat, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat,
             valid: {Nat.is_lt(a,S.rows(ys)) == True{} : Bool}) ->
  {apply_end(ys,a,P.follow(n,ys,b)) == P.commit(n,S.table(ys),a,b,S.Modulo{m}) : S.Value}:
  %Equal.sym(S.Value,Model.walk(n,S.table(ys),S.word(b)),P.follow(n,ys,b),P.connect(n,ys,b)) :
    {apply_end(ys,a,P.follow(n,ys,b)) == P.finish(S.table(ys),a,S.Modulo{m},_) : S.Value}
  stored_at(n,ys,a,b,m,valid)

def effect(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, t: Nat, k: Nat) -> S.Value:
  +ys = L.replace(xs,t,k,B.low(32n,b))
  apply_end(ys,a,P.follow(1n+S.rows(xs),ys,b))

def commit(+xs: List<&2,List<&2,Nat>>, a: Nat, +b: Nat, t: Nat, k: Nat, m: Nat) -> S.Value:
  P.commit(1n+S.rows(xs),S.set_row(xs,t,k,B.low(32n,b)),a,b,S.Modulo{m})

def late(order: Cmp, +n: Nat, +ys: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat,
         valid: {Nat.is_lt(a,S.rows(ys)) == True{} : Bool}) ->
  {Q.load(1n,order,apply_end(ys,a,P.follow(n,ys,b))) ==
   P.commit(n,S.within(Cmp.is_lt(order),S.table(ys)),a,b,S.Modulo{m}) : S.Value}:
  match order:
    case LT{}: complete(n,ys,a,b,m,valid)
    case EQ{}: {==}
    case GT{}: {==}

def first_store(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat,
                valid: {Nat.is_lt(a,S.rows(xs)) == True{} : Bool}) ->
  {effect(xs,a,b,a,4n) == commit(xs,a,b,a,4n,m) : S.Value}:
  +v = B.low(32n,b)
  +ys = L.replace(xs,a,4n,v)
  P.narrow({effect(xs,a,b,a,4n) == commit(xs,a,b,a,4n,m) : S.Value},Nat.is_lt(a,S.rows(xs)),valid,
    init => last =>
      %Equal.sym(S.Value,S.set_row(xs,a,4n,v),S.table(ys),L.allowed(xs,a,4n,v,init)) :
        {effect(xs,a,b,a,4n) == P.commit(1n+S.rows(xs),_,a,b,S.Modulo{m}) : S.Value}
      complete(1n+S.rows(xs),ys,a,b,m,
        %Equal.sym(Nat,S.rows(ys),S.rows(xs),P.size(xs,a,4n,v)) : {Nat.is_lt(a,_) == True{} : Bool}
        last))

def link_store(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +t: Nat, +m: Nat,
               valid: {Nat.is_lt(a,S.rows(xs)) == True{} : Bool}) ->
  {Q.load(1n,Nat.cmp(t,S.rows(xs)),effect(xs,a,b,t,6n)) == commit(xs,a,b,t,6n,m) : S.Value}:
  +v = B.low(32n,b)
  +ys = L.replace(xs,t,6n,v)
  +ord = Nat.cmp(t,S.rows(xs))
  %Equal.sym(S.Value,S.set_row(xs,t,6n,v),S.within(Cmp.is_lt(ord),S.table(ys)),L.edit(xs,t,6n,v)) :
    {Q.load(1n,ord,effect(xs,a,b,t,6n)) == P.commit(1n+S.rows(xs),_,a,b,S.Modulo{m}) : S.Value}
  late(ord,1n+S.rows(xs),ys,a,b,m,
    %Equal.sym(Nat,S.rows(ys),S.rows(xs),P.size(xs,t,6n,v)) : {Nat.is_lt(a,_) == True{} : Bool}
    valid)

def destination(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat, +old: S.Value) -> S.Value:
  S.seq(old,P.commit(1n+S.rows(xs),
    S.choose(S.binary(S.SignedLt32{},S.Modulo{m},old,S.word(0n)),
      S.set_row(xs,a,4n,B.low(32n,b)),
      P.store(S.table(xs),S.widen32(old),6n,S.word(B.low(32n,b)))),
    a,b,S.Modulo{m}))

def decide(sign: Cmp, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +t: Nat, +m: Nat,
           valid: {Nat.is_lt(a,S.rows(xs)) == True{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,Nat.cmp(t,S.rows(xs)),effect(xs,a,b,t,6n)),effect(xs,a,b,a,4n)) ==
   P.commit(1n+S.rows(xs),S.choose(S.bit(Cmp.is_lt(sign)),
      S.set_row(xs,a,4n,B.low(32n,b)),S.set_row(xs,t,6n,B.low(32n,b))),a,b,S.Modulo{m}) : S.Value}:
  match sign:
    case LT{}: first_store(xs,a,b,m,valid)
    case EQ{}: link_store(xs,a,b,t,m,valid)
    case GT{}: link_store(xs,a,b,t,m,valid)

def parent(order: Cmp, +xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +t: Nat, +m: Nat,
           exact: {Nat.cmp(a,S.rows(xs)) == order : Cmp}) ->
  {Q.load(1n,order,S.choose(S.bit(Cmp.is_ge(Z.compare32(t,0n))),
    Q.load(1n,Nat.cmp(S.link(True{},t),S.rows(xs)),effect(xs,a,b,S.link(True{},t),6n)),effect(xs,a,b,a,4n))) ==
   destination(xs,a,b,m,S.within(Cmp.is_lt(order),S.word(t))) : S.Value}:
  match order:
    case LT{}:
      decide(Z.compare32(t,0n),xs,a,b,S.link(True{},t),m,
        %Equal.sym(Cmp,Nat.cmp(a,S.rows(xs)),LT{},exact) : {Cmp.is_lt(_) == True{} : Bool}
        {==})
    case EQ{}: {==}
    case GT{}: {==}

def dispatch(+xs: List<&2,List<&2,Nat>>, +a: Nat, +b: Nat, +m: Nat) ->
  {paths(xs,a,b,effect(xs,a,b,a,4n),effect(xs,a,b,tail(xs,a),6n)) ==
   P.program(1n+S.rows(xs),xs,a,b,S.Modulo{m}) : S.Value}:
  +t = Laws.cell(xs,a,5n)
  +ord = Nat.cmp(a,S.rows(xs))
  L.branch(Z.compare(b,0n),Q.load(1n,ord,S.choose(S.bit(Cmp.is_ge(Z.compare32(t,0n))),
      Q.load(1n,Nat.cmp(tail(xs,a),S.rows(xs)),effect(xs,a,b,tail(xs,a),6n)),effect(xs,a,b,a,4n))),
    S.table(xs),destination(xs,a,b,m,P.old(xs,a)),S.table(xs),parent(ord,xs,a,b,t,m,{==}),{==})

def Target.execution(xs,a,b,p,d,h,m):
  +xs = xs
  +a = a
  +b = b
  +p = p
  +d = d
  +h = h
  +m = m
  +t = tail(xs,a)
  +v = machine(xs,a,b,p,d,h,m)
  %Equal.sym(S.Value,G.eval(T.tree(),T.inputs(xs,a,b),S.Modulo{m}),
    P.program(1n+S.rows(xs),xs,a,b,S.Modulo{m}),P.source(xs,a,b,S.Modulo{m})) : {v == _ : S.Value}
  %dispatch(xs,a,b,m) : {v == _ : S.Value}
  %walk(xs,a,4n,a,b,p,d,h,m,first(xs,a,b,p,d,h)) :
    {v == paths(xs,a,b,_,effect(xs,a,b,t,6n)) : S.Value}
  %walk(xs,t,6n,a,b,p,d,h,m,link(xs,a,b,p,d,h)) :
    {v == paths(xs,a,b,traverse(xs,L.replace(xs,a,4n,B.low(32n,b)),a,b,p,d,h,m,first(xs,a,b,p,d,h)),_) : S.Value}
  enter(xs,a,b,p,d,h,m)
