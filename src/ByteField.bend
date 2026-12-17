import Base
import ./Bits.bend as B
import ./ByteClass.bend as D
import ./EncodedScalar.bend as E
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Sentinel.bend as N
import ./Signed.bend as Z
import ./TypeQuery.bend as K

# cg_encoded_scalar and its inlined relative-type guard both test
# the signed ID before indexing the type table. The unselected path
# goes to the successor of this node, even if its type ID was invalid.
def check(negative: Bool, past: Bool, +order: Cmp, +storage: Nat, +kind: Nat, +length: Nat,
          +yes: S.Value, +no: S.Value) -> S.Value:
  +negative = negative
  +past = past
  zero = Q.load(1n,order,S.choose(S.bit(Nat.is_ne(length,0n)),no,yes))
  len = Q.load(1n,order,S.choose(S.bit(Cmp.is_ge(Z.compare(length,0n))),zero,no))
  tag = Q.load(0n,order,S.choose(S.bit(Nat.is_eq(kind,7n)),len,no))
  relative = S.choose(S.bit(negative),no,S.choose(S.bit(Bool.not(past)),tag,no))
  S.choose(S.bit(negative),no,S.choose(S.bit(Bool.not(past)),
    Q.load(0n,order,S.choose(S.bit(Nat.is_eq(storage,1n)),yes,relative)),no))

def either(sign: Bool,+no: S.Value) ->
  {S.choose(S.bit(sign),no,no) == no : S.Value}:
  match sign:
    case True{}: {==}
    case False{}: {==}

def length(+n: Nat, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(Cmp.is_ge(Z.compare(n,0n))),S.choose(S.bit(Nat.is_ne(n,0n)),no,yes),no) ==
   S.choose(S.bit(Nat.is_eq(n,0n)),yes,no) : S.Value}:
  match n:
    case 0n: {==}
    case 1n+t: either(Cmp.is_ge(Z.compare(1n+t,0n)),no)

def tag(+special: Bool,+reference: Bool,+n: Nat, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(special),yes,S.choose(S.bit(reference),
    S.choose(S.bit(Cmp.is_ge(Z.compare(n,0n))),S.choose(S.bit(Nat.is_ne(n,0n)),no,yes),no),no)) ==
   S.choose(S.bit(Bool.or(special,Bool.and(reference,Nat.is_eq(n,0n)))),yes,no) : S.Value}:
  match special reference:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: length(n,yes,no)

def inside(+order: Cmp,+storage: Nat,+kind: Nat,+n: Nat,+yes: S.Value,+no: S.Value) ->
  {check(False{},Cmp.is_ge(order),order,storage,kind,n,yes,no) ==
   S.choose(S.bit(Bool.and(Cmp.is_lt(order),E.eligible(storage,kind,n))),yes,no) : S.Value}:
  match order:
    case LT{}: tag(Nat.is_eq(storage,1n),Nat.is_eq(kind,7n),n,yes,no)
    case EQ{}: {==}
    case GT{}: {==}

def classify(+negative: Bool,+huge: Bool,+i: Nat,+size: Nat,+storage: Nat,+kind: Nat,+n: Nat,+yes: S.Value,+no: S.Value) ->
  {check(Cmp.is_lt(Z.order(negative,False{},i,0n)),Cmp.is_ge(Z.order(negative,huge,i,size)),
      Nat.cmp(i,size),storage,kind,n,yes,no) ==
   S.choose(S.bit(Bool.and(K.valid(negative,huge,Nat.is_lt(i,size)),E.eligible(storage,kind,n))),yes,no) : S.Value}:
  match negative huge i:
    case True{} _ _: {==}
    case False{} True{} 0n: {==}
    case False{} True{} 1n+j: {==}
    case False{} False{} 0n: inside(Nat.cmp(0n,size),storage,kind,n,yes,no)
    case False{} False{} 1n+j: inside(Nat.cmp(1n+j,size),storage,kind,n,yes,no)

def encoded(+ys: List<&2,List<&2,Nat>>, +i: Nat, yes: S.Value, no: S.Value) -> S.Value:
  +n = S.rows(ys)
  +row = S.row_at(ys,i)
  check(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)),Nat.cmp(i,n),
    S.cell(row,10n),S.cell(row,0n),S.cell(row,11n),yes,no)

def select(+ys: List<&2,List<&2,Nat>>, +i: Nat, +yes: S.Value, +no: S.Value) ->
  {encoded(ys,i,yes,no) == S.choose(S.bit(E.answer(ys,i)),yes,no) : S.Value}:
  +n = S.rows(ys)
  +row = S.row_at(ys,i)
  classify(Z.high(63n,i),Z.high(63n,n),i,n,S.cell(row,10n),S.cell(row,0n),S.cell(row,11n),yes,no)

# The pad test skips the type access. The two backedges then have
# different temporary registers but the same successor field index.
def branch(sign: Cmp, +o: Cmp, pad: Bool, ys: List<&2,List<&2,Nat>>, ty: Nat, yes: S.Value, no: S.Value,
           first: S.Value, other: S.Value) -> S.Value:
  hit = encoded(ys,ty,yes,Q.load(1n,o,first))
  row = S.choose(S.bit(pad),Q.load(0n,o,hit),Q.load(1n,o,other))
  S.choose(S.bit(Cmp.is_lt(sign)),no,Q.load(1n,o,row))

def collapse(+sign: Cmp, +o: Cmp, +pad: Bool, +ys: List<&2,List<&2,Nat>>, +ty: Nat,
             +yes: S.Value, +no: S.Value, +next: S.Value) ->
  {branch(sign,o,pad,ys,ty,yes,no,next,next) ==
   N.step(Cmp.is_lt(sign),Cmp.is_lt(o),Bool.and(pad,E.answer(ys,ty)),yes,no,next) : S.Value}:
  match sign o pad:
    case LT{} _ _: {==}
    case EQ{} EQ{} _: {==}
    case GT{} EQ{} _: {==}
    case EQ{} GT{} _: {==}
    case GT{} GT{} _: {==}
    case EQ{} LT{} False{}: {==}
    case GT{} LT{} False{}: {==}
    case EQ{} LT{} True{}: select(ys,ty,yes,next)
    case GT{} LT{} True{}: select(ys,ty,yes,next)

def agree(+sign: Cmp, +o: Cmp, +pad: Bool, +ys: List<&2,List<&2,Nat>>, +ty: Nat,
          +a: S.Value,+b: S.Value,+c: S.Value,+d: S.Value,+yes: S.Value,+no: S.Value,+next: S.Value,
          hit: {a == yes : S.Value}, miss: {b == no : S.Value},
          left: {c == next : S.Value}, right: {d == next : S.Value}) ->
  {branch(sign,o,pad,ys,ty,a,b,c,d) ==
   N.step(Cmp.is_lt(sign),Cmp.is_lt(o),Bool.and(pad,E.answer(ys,ty)),yes,no,next) : S.Value}:
  +step = N.step(Cmp.is_lt(sign),Cmp.is_lt(o),Bool.and(pad,E.answer(ys,ty)),yes,no,next)
  %Equal.sym(S.Value,a,yes,hit) : {branch(sign,o,pad,ys,ty,_,b,c,d) == step : S.Value}
  %Equal.sym(S.Value,b,no,miss) : {branch(sign,o,pad,ys,ty,yes,_,c,d) == step : S.Value}
  %Equal.sym(S.Value,c,next,left) : {branch(sign,o,pad,ys,ty,yes,no,_,d) == step : S.Value}
  %Equal.sym(S.Value,d,next,right) : {branch(sign,o,pad,ys,ty,yes,no,next,_) == step : S.Value}
  collapse(sign,o,pad,ys,ty,yes,no,next)
