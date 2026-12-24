import Base
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./Target.bend as T
import ./Bits.bend as B
import ./Signed.bend as Z
import ./SizeProbe.bend as K

def run(a: R.ABI,xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,i: Nat,base: W.Locals,m: Nat) -> W.Flow:
  W.exec(T.root_struct_type_body(),R.start(K.params(False{},R.owner(a,xs),i,base),ys),m)

def value(ys: List<&2,List<&2,Nat>>,b: Bool) -> W.Flow:
  W.Run{W.BaseLocals{},W.Push{W.Flag{b},W.EmptyStack{}},R.state(ys)}

# The optimized predicate checks the node bound again before the
# flag load. A failed bound traps even with a non-root flag.
def check(order: Cmp,r: W.Flow) -> W.Flow:
  +order = order
  Bool.pick(W.Flow,Cmp.is_ge(order),W.Trap{},Bool.pick(W.Flow,Cmp.is_lt(order),r,W.Trap{}))

def raw(+ys: List<&2,List<&2,Nat>>,sign: Cmp,bound: Cmp,kind: Bool,decl: Bool,+node: Cmp,name: Bool,
        flag: Bool) -> W.Flow:
  +no = value(ys,False{})
  flags = check(node,value(ys,flag))
  valid = check(node,Bool.pick(W.Flow,name,flags,no))
  result = Bool.pick(W.Flow,kind,Bool.pick(W.Flow,decl,valid,no),no)
  Bool.pick(W.Flow,Cmp.is_ge(sign),check(bound,result),no)

def rule(+ys: List<&2,List<&2,Nat>>,inside: Bool,active: Bool,valid: Bool,root: Bool) -> W.Flow:
  Bool.pick(W.Flow,inside,Bool.pick(W.Flow,active,
    Bool.pick(W.Flow,valid,value(ys,root),W.Trap{}),value(ys,False{})),W.Trap{})

def test(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,inside: Bool) -> W.Flow:
  +row = S.row_at(ys,i)
  +d = S.cell(row,3n)
  +active = Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d))
  rule(ys,inside,active,Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)))

def probe(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,bound: Cmp) -> W.Flow:
  +row = S.row_at(ys,i)
  +d = S.cell(row,3n)
  +node = S.row_at(xs,d)
  raw(ys,Z.compare(i,0n),bound,Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d),Nat.cmp(d,S.rows(xs)),
    Nat.is_eq(D.wide(node,2n),5n),Nat.is_ne(B.single(43n,S.cell(node,1n)),0n))

def execute(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,base: W.Locals,m: Nat) ->
  {R.finish(run(a,xs,ys,i,base,m)) == probe(xs,ys,i,Nat.cmp(i,S.rows(R.initial(a)))) : W.Flow}:
  {==}

def fields(+ys: List<&2,List<&2,Nat>>,+kind: Bool,+decl: Bool,+node: Cmp,+name: Bool,+flag: Bool) ->
  {raw(ys,EQ{},LT{},kind,decl,node,name,flag) ==
   rule(ys,True{},Bool.and(kind,decl),Cmp.is_lt(node),Bool.and(name,flag)) : W.Flow}:
  match kind decl node name:
    case False{} _ _ _: {==}
    case True{} False{} _ _: {==}
    case True{} True{} EQ{} _: {==}
    case True{} True{} GT{} _: {==}
    case True{} True{} LT{} False{}: {==}
    case True{} True{} LT{} True{}: {==}

def agree(+ys: List<&2,List<&2,Nat>>,+sign: Cmp,+bound: Cmp,+kind: Bool,+decl: Bool,+node: Cmp,+name: Bool,+flag: Bool) ->
  {raw(ys,sign,bound,kind,decl,node,name,flag) ==
   Bool.pick(W.Flow,Cmp.is_lt(sign),value(ys,False{}),
     rule(ys,Cmp.is_lt(bound),Bool.and(kind,decl),Cmp.is_lt(node),Bool.and(name,flag))) : W.Flow}:
  match sign bound:
    case LT{} _: {==}
    case EQ{} EQ{}: {==}
    case EQ{} GT{}: {==}
    case GT{} EQ{}: {==}
    case GT{} GT{}: {==}
    case EQ{} LT{}: fields(ys,kind,decl,node,name,flag)
    case GT{} LT{}: fields(ys,kind,decl,node,name,flag)

def simulate(+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+base: W.Locals,+m: Nat,
             length: {S.rows(ys) == S.rows(R.initial(a)) : Nat},
             sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool}) ->
  {R.finish(run(a,xs,ys,i,base,m)) == test(xs,ys,i,Nat.is_lt(i,S.rows(ys))) : W.Flow}:
  +row = S.row_at(ys,i)
  +d = S.cell(row,3n)
  +node = S.row_at(xs,d)
  +lhs = R.finish(run(a,xs,ys,i,base,m))
  +rhs = test(xs,ys,i,Nat.is_lt(i,S.rows(ys)))
  %Equal.sym(W.Flow,lhs,probe(xs,ys,i,Nat.cmp(i,S.rows(R.initial(a)))),execute(a,xs,ys,i,base,m)) :
    {_ == rhs : W.Flow}
  %length : {probe(xs,ys,i,Nat.cmp(i,_)) == rhs : W.Flow}
  %sign : {probe(xs,ys,i,Nat.cmp(i,S.rows(ys))) == Bool.pick(W.Flow,_,value(ys,False{}),rhs) : W.Flow}
  agree(ys,Z.compare(i,0n),Nat.cmp(i,S.rows(ys)),Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(d),
    Nat.cmp(d,S.rows(xs)),Nat.is_eq(D.wide(node,2n),5n),Nat.is_ne(B.single(43n,S.cell(node,1n)),0n))

def valid(+row: List<&2,Nat>) -> Bool:
  Bool.and(Nat.is_eq(S.cell(row,0n),8n),D.nonnegative(S.cell(row,3n)))

def answer(+xs: List<&2,List<&2,Nat>>,+row: List<&2,Nat>,ys: List<&2,List<&2,Nat>>,+c: D.Class) -> D.Reply:
  +d = S.cell(row,3n)
  Bool.pick(D.Reply,Nat.is_lt(d,S.rows(xs)),
    D.Sized{Bool.pick(D.Class,D.root(S.row_at(xs,d)),D.Class2{},c),ys},D.Failed{})
