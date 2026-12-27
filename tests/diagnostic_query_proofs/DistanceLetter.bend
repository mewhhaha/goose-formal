import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Model.bend as M
import ./DistanceIndex.bend as I
import ./DistanceCells.bend as C

# The lowercase helper is the actual generated callee in Model.bend.
def folded(+x: Nat) -> Nat:
  Bool.pick(Nat,Bool.and(Nat.is_ge(x,65n),Nat.is_le(x,90n)),S.sum(8n,x,32n),x)

def select(a: Bool,b: Bool,+x: Nat,+y: Nat) ->
  {S.choose(S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b)),S.word(x),S.word(y)) ==
   S.word(Bool.pick(Nat,Bool.and(a,b),x,y)) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def lower(+x: Nat) -> {M.fn89451(S.word(x)) == S.word(folded(x)) : S.Value}:
  select(Nat.is_ge(x,65n),Nat.is_le(x,90n),S.sum(8n,x,32n),x)

def at(xs: List<&2,Nat>,i: Nat) -> Nat:
  folded(S.cell(xs,i))

def put(+xs: List<&2,Nat>,+i: Nat,fit: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}) ->
  {S.fetch(xs,i) == S.word(S.cell(xs,i)) : S.Value}:
  match xs i:
    case Nil{} 0n: C.fail({S.Fault{} == S.word(0n) : S.Value},fit)
    case Nil{} 1n+n: C.fail({S.Fault{} == S.word(0n) : S.Value},fit)
    case h <> t 0n: {==}
    case h <> t 1n+n: put(t,n,fit)

def read(xs: List<&2,Nat>,key: S.Value) -> S.Value:
  M.fn89451(S.apply(~S.index,S.view(xs),key))

def fetch(+xs: List<&2,Nat>,+i: Nat,+fit: {Nat.is_lt(i,S.count(xs)) == True{} : Bool}) ->
  {read(xs,S.word(i)) == S.word(at(xs,i)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(i,S.count(xs)),True{},fit) :
    {M.fn89451(S.within(_,S.fetch(xs,i))) == S.word(at(xs,i)) : S.Value}
  %Equal.sym(S.Value,S.fetch(xs,i),S.word(S.cell(xs,i)),put(xs,i,fit)) :
    {M.fn89451(_) == S.word(at(xs,i)) : S.Value}
  lower(S.cell(xs,i))

def subtract(i: Nat,k: Nat) -> S.Value:
  S.calculate(S.Minus{},False{},S.Exact{},S.word(i),S.word(k))

def subtracts(+a: Nat,+b: Nat,+x: Nat,
             ok:{S.calculate(S.Minus{},False{},S.Exact{},S.word(a),S.word(b)) == S.word(x) : S.Value}) ->
  {subtract(a,b) == S.word(x) : S.Value}:
  ok

def here(+xs: List<&2,Nat>,+i: Nat,fit: {Nat.is_lt(i,S.count(xs)) == True{} : Bool},
         inside: {Nat.is_lt(1n+i,65n) == True{} : Bool}) ->
  {read(xs,subtract(1n+i,1n)) == S.word(at(xs,i)) : S.Value}:
  %Equal.sym(S.Value,subtract(1n+i,1n),S.word(i),subtracts(1n+i,1n,i,I.prior(i,inside))) :
    {read(xs,_) == S.word(at(xs,i)) : S.Value}
  fetch(xs,i,fit)

def back(+i: Nat,+n: Nat,fit: {Nat.is_lt(1n+i,n) == True{} : Bool}) ->
  {Nat.is_lt(i,n) == True{} : Bool}:
  match n:
    case 0n: C.fail({Nat.is_lt(i,0n) == True{} : Bool},fit)
    case 1n+k: C.small(i,k,fit)

def older(+xs: List<&2,Nat>,+i: Nat,fit: {Nat.is_lt(1n+i,S.count(xs)) == True{} : Bool},
          inside: {Nat.is_lt(2n+i,65n) == True{} : Bool}) ->
  {read(xs,subtract(2n+i,2n)) == S.word(at(xs,i)) : S.Value}:
  %Equal.sym(S.Value,subtract(2n+i,2n),S.word(i),subtracts(2n+i,2n,i,I.earlier(i,inside))) :
    {read(xs,_) == S.word(at(xs,i)) : S.Value}
  fetch(xs,i,back(i,S.count(xs),fit))

def test(i: Nat) -> S.Value:
  S.binary(S.SignedGt{},S.Exact{},S.word(i),S.word(1n))

def greater(+a:Nat,+b:Nat,first:{Nat.is_lt(a,131n) == True{} : Bool},second:{Nat.is_lt(b,131n) == True{} : Bool},
            gt:{Nat.is_gt(a,b) == True{} : Bool}) ->
  {S.binary(S.SignedGt{},S.Exact{},S.word(a),S.word(b)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Cmp,Z.compare(a,b),Nat.cmp(a,b),I.order(a,b,first,second)) :
    {S.bit(Cmp.is_gt(_)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Nat.is_gt(a,b),True{},gt) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}

def tested(+a:Nat,ok:{S.binary(S.SignedGt{},S.Exact{},S.word(a),S.word(1n)) == S.bit(True{}) : S.Value}) ->
  {test(a) == S.bit(True{}) : S.Value}:
  ok

def after(+i: Nat,inside: {Nat.is_lt(2n+i,65n) == True{} : Bool}) ->
  {test(2n+i) == S.bit(True{}) : S.Value}:
  tested(2n+i,greater(2n+i,1n,I.widen(2n+i,65n,131n,inside,{==}),{==},{==}))

def skipped(v:S.Value) -> {S.choose(test(1n),v,S.word(0n)) == S.word(0n) : S.Value}:
  {==}

def previous(xs: List<&2,Nat>,i: Nat) -> Nat:
  match i:
    case 0n: 0n
    case 1n+k: at(xs,k)

# The first character has no predecessor. Keep the unevaluated read
# abstract there: its nominal index is -1 and the arm is not taken.
def Available(+i: Nat,+xs: List<&2,Nat>,+v:S.Value) -> Type:
  @+k:Nat -> @eq:{i == 1n+k : Nat} -> {v == S.word(at(xs,k)) : S.Value}

def witness(+i: Nat,+k: Nat,+xs: List<&2,Nat>,eq:{i == 1n+k : Nat}) ->
  @fit:{Nat.is_lt(i,S.count(xs)) == True{} : Bool} -> @inside:{Nat.is_lt(1n+i,65n) == True{} : Bool} ->
  {read(xs,subtract(1n+i,2n)) == S.word(at(xs,k)) : S.Value}:
  %Equal.sym(Nat,i,1n+k,eq) : (@fit:{Nat.is_lt(_,S.count(xs)) == True{} : Bool} ->
    @inside:{Nat.is_lt(1n+_,65n) == True{} : Bool} -> {read(xs,subtract(1n+_,2n)) == S.word(at(xs,k)) : S.Value})
  fit => inside => older(xs,k,fit,inside)

def available(+i: Nat,+xs: List<&2,Nat>,fit: {Nat.is_lt(i,S.count(xs)) == True{} : Bool},
              inside: {Nat.is_lt(1n+i,65n) == True{} : Bool}) ->
  Available(i,xs,read(xs,subtract(1n+i,2n))):
  +k => eq => witness(i,k,xs,eq,fit,inside)

def use(+i:Nat,+xs:List<&2,Nat>,+v:S.Value,inside:{Nat.is_lt(1n+i,65n) == True{} : Bool},
        ok:Available(i,xs,v)) ->
  {S.choose(test(1n+i),v,S.word(0n)) == S.word(previous(xs,i)) : S.Value}:
  match i:
    case 0n: skipped(v)
    case 1n++k:
      %Equal.sym(S.Value,test(2n+k),S.bit(True{}),after(k,inside)) :
        {S.choose(_,v,S.word(0n)) == S.word(at(xs,k)) : S.Value}
      ok(k,{==})

def prior(+xs: List<&2,Nat>,+i: Nat,fit: {Nat.is_lt(i,S.count(xs)) == True{} : Bool},
          +inside: {Nat.is_lt(1n+i,65n) == True{} : Bool}) ->
  {S.choose(test(1n+i),read(xs,subtract(1n+i,2n)),S.word(0n)) == S.word(previous(xs,i)) : S.Value}:
  use(i,xs,read(xs,subtract(1n+i,2n)),inside,available(i,xs,fit,inside))

def both(a: S.Value,b: S.Value) -> S.Value:
  S.binary(S.And{},S.Exact{},a,b)

def flag(a: Bool,b: Bool) -> {both(S.bit(a),S.bit(b)) == S.bit(Bool.and(a,b)) : S.Value}:
  match a b:
    case True{} True{}: {==}
    case True{} False{}: {==}
    case False{} _: {==}

def matches(height: S.Value,width: S.Value,a: Nat,b: Nat,c: S.Value,other: S.Value) -> S.Value:
  both(both(both(height,width),S.binary(S.Eq{},S.Exact{},S.word(a),other)),S.binary(S.Eq{},S.Exact{},S.word(b),c))

def cross(i: Nat,j: Nat,a: Nat,b: Nat,c: Nat,ys: List<&2,Nat>) -> Bool:
  match i j:
    case 0n _: False{}
    case 1n+k 0n: False{}
    case 1n+k 1n+t: Bool.and(Nat.is_eq(a,at(ys,t)),Nat.is_eq(b,c))

def tested_cross(+i: Nat,+j: Nat,+a: Nat,+b: Nat,+c: Nat,+ys: List<&2,Nat>,+v: S.Value,
                 +rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},+cols: {Nat.is_lt(1n+j,65n) == True{} : Bool},
                 ok: Available(j,ys,v)) ->
  {matches(test(1n+i),test(1n+j),a,b,S.word(c),v) == S.bit(cross(i,j,a,b,c,ys)) : S.Value}:
  match i j:
    case 0n _: {==}
    case 1n++k 0n:
      %Equal.sym(S.Value,test(2n+k),S.bit(True{}),after(k,rows)) :
        {matches(_,test(1n),a,b,S.word(c),v) == S.bit(False{}) : S.Value}
      {==}
    case 1n++k 1n++t:
      +done = S.bit(cross(1n+k,1n+t,a,b,c,ys))
      %Equal.sym(S.Value,test(2n+k),S.bit(True{}),after(k,rows)) :
        {matches(_,test(2n+t),a,b,S.word(c),v) == done : S.Value}
      %Equal.sym(S.Value,test(2n+t),S.bit(True{}),after(t,cols)) :
        {matches(S.bit(True{}),_,a,b,S.word(c),v) == done : S.Value}
      %Equal.sym(S.Value,v,S.word(at(ys,t)),ok(t,{==})) :
        {matches(S.bit(True{}),S.bit(True{}),a,b,S.word(c),_) == done : S.Value}
      flag(Nat.is_eq(a,at(ys,t)),Nat.is_eq(b,c))

def swap(+i: Nat,+j: Nat,+a: Nat,+b: Nat,+c: Nat,+ys: List<&2,Nat>,
         +rows: {Nat.is_lt(1n+i,65n) == True{} : Bool},+cols: {Nat.is_lt(1n+j,65n) == True{} : Bool},
         fit: {Nat.is_lt(j,S.count(ys)) == True{} : Bool}) ->
  {matches(test(1n+i),test(1n+j),a,b,S.word(c),read(ys,subtract(1n+j,2n))) == S.bit(cross(i,j,a,b,c,ys)) : S.Value}:
  tested_cross(i,j,a,b,c,ys,read(ys,subtract(1n+j,2n)),rows,cols,available(j,ys,fit,cols))

def price(a: Nat,b: Nat) -> Nat:
  Bool.pick(Nat,Nat.is_eq(a,b),0n,1n)

def bit(v: Bool) -> {S.choose(S.bit(v),S.word(0n),S.word(1n)) == S.word(Bool.pick(Nat,v,0n,1n)) : S.Value}:
  match v:
    case True{}: {==}
    case False{}: {==}

def cost(+a: Nat,+b: Nat) ->
  {S.choose(S.binary(S.Eq{},S.Exact{},S.word(a),S.word(b)),S.word(0n),S.word(1n)) == S.word(price(a,b)) : S.Value}:
  bit(Nat.is_eq(a,b))
