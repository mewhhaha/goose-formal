import Base
import ./Bits.bend as B
import ./Goose.bend as G
import ./Capture.bend as C
import ./LAWS.bend as L
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target

def line(a: Bool, b: Bool, c: Bool, d: Bool, tail: S.Value) -> S.Value:
  +yes = S.bit(True{})
  S.choose(S.bit(a),yes,S.choose(S.bit(b),yes,S.choose(S.bit(c),yes,S.choose(S.bit(Bool.not(d)),tail,yes))))

def branch(+row: List<&2,Nat>, tail: S.Value) -> S.Value:
  +k = L.kind(row)
  line(Q.high_seen(S.cell(row,1n),36n),Nat.is_eq(k,33n),Nat.is_eq(k,34n),Nat.is_eq(k,35n),tail)

def distribute(+a: Bool, +b: Bool, +c: Bool, +d: Bool, +tail: S.Value) ->
  {line(a,b,c,d,tail) == Bool.pick(S.Value,Bool.or(Bool.or(Bool.or(a,b),c),d),S.bit(True{}),tail) : S.Value}:
  match a b c d:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{}: {==}

def stop(+row: List<&2,Nat>, +tail: S.Value) ->
  {branch(row,tail) == Bool.pick(S.Value,Q.matches(L.stop(row)),S.bit(True{}),tail) : S.Value}:
  +flags = S.cell(row,1n)
  +k = L.kind(row)
  +a = B.test(36n,flags)
  +b = Nat.is_eq(k,33n)
  +c = Nat.is_eq(k,34n)
  +d = Nat.is_eq(k,35n)
  %Equal.sym(Bool,Q.high_seen(flags,36n),a,B.present(a,36n)) :
    {line(_,b,c,d,tail) == Bool.pick(S.Value,Q.matches(L.stop(row)),S.bit(True{}),tail) : S.Value}
  distribute(a,b,c,d,tail)

def final(+a: Bool) -> {Bool.pick(S.Value,a,S.bit(True{}),S.bit(False{})) == S.bit(a) : S.Value}:
  match a:
    case True{}: {==}
    case False{}: {==}

def delay(+order: Cmp, +v: S.Value) ->
  {Q.load(1n,order,v) == S.within(Cmp.is_lt(order),v) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def test(+xs: List<&2,List<&2,Nat>>, +j: Nat) -> S.Value:
  Q.load(1n,Nat.cmp(j,S.rows(xs)),branch(S.row_at(xs,j),S.bit(False{})))

def child(+xs: List<&2,List<&2,Nat>>, +j: Nat) ->
  {test(xs,j) == L.child(xs,j) : S.Value}:
  +row = S.row_at(xs,j)
  +order = Nat.cmp(j,S.rows(xs))
  +hit = Q.matches(L.stop(row))
  %Equal.sym(S.Value,branch(row,S.bit(False{})),Bool.pick(S.Value,hit,S.bit(True{}),S.bit(False{})),
    stop(row,S.bit(False{}))) : {Q.load(1n,order,_) == L.child(xs,j) : S.Value}
  %Equal.sym(S.Value,Bool.pick(S.Value,hit,S.bit(True{}),S.bit(False{})),S.bit(hit),final(hit)) :
    {Q.load(1n,order,_) == L.child(xs,j) : S.Value}
  delay(order,S.bit(hit))

def guarded(block: Bool, sign: Cmp, tail: S.Value) -> S.Value:
  S.choose(S.bit(Bool.not(block)),S.bit(False{}),S.choose(S.bit(Cmp.is_lt(sign)),S.bit(False{}),tail))

def guard(+block: Bool, +sign: Cmp, +tail: S.Value) ->
  {guarded(block,sign,tail) == Bool.pick(S.Value,Bool.and(block,Cmp.is_ge(sign)),tail,S.bit(False{})) : S.Value}:
  match block sign:
    case False{} _: {==}
    case True{} LT{}: {==}
    case True{} EQ{}: {==}
    case True{} GT{}: {==}

def visit(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> S.Value:
  +j = L.last(row)
  branch(row,guarded(Nat.is_eq(L.kind(row),11n),Z.compare32(j,0n),test(xs,B.extend(31n,32n,j))))

def step(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) ->
  {visit(xs,row) == L.visit(xs,row) : S.Value}:
  +j = L.last(row)
  +i = B.extend(31n,32n,j)
  +hit = Q.matches(L.stop(row))
  +block = Nat.is_eq(L.kind(row),11n)
  +sign = Z.compare32(j,0n)
  %child(xs,i) : {visit(xs,row) == L.branch(hit,block,Cmp.is_ge(sign),_) : S.Value}
  %guard(block,sign,test(xs,i)) :
    {visit(xs,row) == Bool.pick(S.Value,hit,S.bit(True{}),_) : S.Value}
  stop(row,guarded(block,sign,test(xs,i)))

def initial(+sign: Cmp, +order: Cmp, +value: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(sign)),Q.load(1n,order,value),S.bit(False{})) ==
   Bool.pick(S.Value,Cmp.is_lt(sign),S.bit(False{}),S.within(Cmp.is_lt(order),value)) : S.Value}:
  match sign:
    case LT{}: {==}
    case EQ{}: delay(order,value)
    case GT{}: delay(order,value)

def machine(+xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(Z.compare(i,0n))),Q.load(1n,Nat.cmp(i,S.rows(xs)),visit(xs,S.row_at(xs,i))),S.bit(False{}))

def target(+xs: List<&2,List<&2,Nat>>, +i: Nat) ->
  {machine(xs,i) == L.result(xs,i) : S.Value}:
  +row = S.row_at(xs,i)
  +sign = Z.compare(i,0n)
  +order = Nat.cmp(i,S.rows(xs))
  %step(xs,row) :
    {machine(xs,i) == Bool.pick(S.Value,Cmp.is_lt(sign),S.bit(False{}),S.within(Cmp.is_lt(order),_)) : S.Value}
  initial(sign,order,visit(xs,row))

def Target.execution(xs,i,record,d,h,m):
  +xs = xs
  +i = i
  +result = L.result(xs,i)
  +source = G.eval(C.tree(),C.inputs(xs,i),S.Modulo{m})
  Equal.trans(S.Value,machine(xs,i),result,source,target(xs,i),
    Equal.sym(S.Value,source,result,P.source(xs,i)))
