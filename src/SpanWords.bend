import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./RowRange.bend as D
import ./SpanInput.bend as F
import ./SpanCount.bend as N

# The optimized loop uses i64.ge_s. An abstract length with its
# sign bit set therefore performs no loads. Actual wasm32 lengths
# satisfy the ordinary elementwise comparison law below.
def result(+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>) -> Bool:
  +n = S.rows(a)
  Bool.and(Nat.is_eq(n,S.rows(b)),Bool.or(Z.high(63n,n),F.all(n,0n,F.Specs{a,b})))

def value(+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>) -> S.Value:
  N.scan(1n+S.rows(a),F.Specs{a,b},S.word(0n))

def skipped(+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,high: {Z.high(63n,S.rows(a)) == True{} : Bool}) ->
  {value(a,b) == S.bit(True{}) : S.Value}:
  +n = S.rows(a)
  +incr = D.increment(S.Exact{},0n)
  +check = F.load(F.words(a,b),S.word(0n),S.Exact{})
  +body = S.choose(check,S.bit(False{}),S.seq(incr,N.scan(n,F.Specs{a,b},incr)))
  %Equal.sym(Bool,Z.high(63n,n),True{},high) :
    {S.choose(S.bit(Cmp.is_lt(Z.order(False{},_,0n,n))),body,S.bit(True{})) == S.bit(True{}) : S.Value}
  {==}

def run(high: Bool,+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,
        eq: {Nat.is_eq(S.rows(a),S.rows(b)) == True{} : Bool}, flag: {Z.high(63n,S.rows(a)) == high : Bool}) ->
  {value(a,b) == S.bit(Bool.or(high,F.all(S.rows(a),0n,F.Specs{a,b}))) : S.Value}:
  match high:
    case True{}: skipped(a,b,flag)
    case False{}:
      +n = S.rows(a)
      N.all(F.Specs{a,b},eq,
        %Equal.sym(Bool,Z.high(63n,n),False{},flag) : {Bool.not(_) == True{} : Bool} {==})

def answer(same: Bool, +a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>,
           eq: {Nat.is_eq(S.rows(a),S.rows(b)) == same : Bool}) ->
  {S.choose(S.bit(Bool.not(same)),S.bit(False{}),value(a,b)) ==
   S.bit(Bool.and(same,Bool.or(Z.high(63n,S.rows(a)),F.all(S.rows(a),0n,F.Specs{a,b})))) : S.Value}:
  match same:
    case True{}: run(Z.high(63n,S.rows(a)),a,b,eq,{==})
    case False{}: {==}

def compare(+a: List<&2,List<&2,Nat>>,+b: List<&2,List<&2,Nat>>) ->
  {F.same(a,b,S.Exact{}) == S.bit(result(a,b)) : S.Value}:
  answer(Nat.is_eq(S.rows(a),S.rows(b)),a,b,{==})
