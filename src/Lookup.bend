import Base
import ./Semantics.bend as S
import ./Query.bend as Q

def field(data: List<&2,List<&2,Nat>>, i: Nat, k: Nat) -> Nat:
  S.cell(S.row_at(data,i),k)

def inside(data: List<&2,List<&2,Nat>>, i: Nat) -> Bool:
  Nat.is_lt(i,S.rows(data))

# A table index can itself be the result of a fallible lookup.
def read(data: List<&2,List<&2,Nat>>, index: S.Value, key: Nat) -> S.Value:
  S.apply(~S.column,S.table(data),S.apply(~S.pair,index,S.word(key)))

# Every concrete index is checked against the length. The explicit
# Wasm branch can be optimized out after an earlier identical check.
def checked(+checks: Nat, +order: Cmp, +result: S.Value) ->
  {Q.load(checks,order,result) == S.within(Cmp.is_lt(order),result) : S.Value}:
  match checks order:
    case 0n LT{}:
      {==}
    case 0n EQ{}:
      {==}
    case 0n GT{}:
      {==}
    case 1n+n LT{}:
      {==}
    case 1n+n EQ{}:
      {==}
    case 1n+n GT{}:
      {==}

def linked(+hit: Bool, +data: List<&2,List<&2,Nat>>, +id: Nat, +key: Nat) ->
  {S.within(hit,Q.load(1n,Nat.cmp(id,S.rows(data)),S.word(field(data,id,key)))) ==
   read(data,S.within(hit,S.word(id)),key) : S.Value}:
  match hit:
    case False{}:
      {==}
    case True{}:
      checked(1n,Nat.cmp(id,S.rows(data)),S.word(field(data,id,key)))

def twice(+first: Cmp, +checks: Nat, +data: List<&2,List<&2,Nat>>, +id: Nat, +key: Nat) ->
  {Q.load(checks,first,Q.load(1n,Nat.cmp(id,S.rows(data)),S.word(field(data,id,key)))) ==
    read(data,S.within(Cmp.is_lt(first),S.word(id)),key) : S.Value}:
  +next = Q.load(1n,Nat.cmp(id,S.rows(data)),S.word(field(data,id,key)))
  %Equal.sym(S.Value,Q.load(checks,first,next),S.within(Cmp.is_lt(first),next),
    checked(checks,first,next)) :
    {_ == read(data,S.within(Cmp.is_lt(first),S.word(id)),key) : S.Value}
  linked(Cmp.is_lt(first),data,id,key)

def defined(+model: S.Value, +ok: Bool, +answer: Nat, +guard: S.Value,
            complete: {model == S.within(ok,S.word(answer)) : S.Value},
            domain: {guard == S.bit(ok) : S.Value},
            premise: {guard == S.bit(True{}) : S.Value}) ->
  {model == S.word(answer) : S.Value}:
  %Equal.sym(S.Value,model,S.within(ok,S.word(answer)),complete) :
    {_ == S.word(answer) : S.Value}
  %domain :
    {S.within(Q.flag(_),S.word(answer)) == S.word(answer) : S.Value}
  %Equal.sym(S.Value,guard,S.bit(True{}),premise) :
    {S.within(Q.flag(_),S.word(answer)) == S.word(answer) : S.Value}
  {==}

def predicate(+model: Maybe<&2,Bool>, +ok: Bool, +answer: Bool, +guard: S.Value,
              complete: {model == Q.needed(ok,answer) : Maybe<&2,Bool>},
              domain: {guard == S.bit(ok) : S.Value},
              premise: {guard == S.bit(True{}) : S.Value}) ->
  {model == Some{answer} : Maybe<&2,Bool>}:
  %Equal.sym(Maybe<&2,Bool>,model,Q.needed(ok,answer),complete) :
    {_ == Some{answer} : Maybe<&2,Bool>}
  %domain :
    {Q.needed(Q.flag(_),answer) == Some{answer} : Maybe<&2,Bool>}
  %Equal.sym(S.Value,guard,S.bit(True{}),premise) :
    {Q.needed(Q.flag(_),answer) == Some{answer} : Maybe<&2,Bool>}
  {==}
