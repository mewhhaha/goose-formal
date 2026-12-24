import Base
import ./Backedge.bend as Edge
import ./Chains.bend as C
import ./Query.bend as Q
import ./Semantics.bend as S
import ./Target.bend as Target
import ./Wasm.bend as W

def ops() -> W.Code:
  Edge.body(Target.code())

def finish(f: W.Flow, +limit: Nat, +m: Nat) -> S.Value:
  no : W.Code = W.Step{W.Get{3n},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}
  done : W.Code = W.Step{W.Get{5n},W.Step{W.WriteSP{},W.Step{W.Get{2n},W.End{}}}}
  W.observe(W.limited(done,W.leave(W.limited(no,W.leave(f),m,limit)),m,limit))

def single(+order: Cmp, b: Bool, +i: Nat, again: S.Value) -> S.Value:
  Q.load(1n,order,S.choose(S.bit(Bool.not(b)),S.word(i),Q.load(1n,order,again)))

def guard(gate: S.Gate, +row: List<&2,Nat>, +order: Cmp, +i: Nat, again: S.Value) -> S.Value:
  match gate:
    case S.Both{a,b}:
      Q.load(1n,order,S.choose(S.bit(S.follows(a,i,row)),
        single(order,S.follows(b,i,row),i,again),S.word(i)))
    case g:
      single(order,S.follows(g,i,row),i,again)

def enabled(skip: Bool, sign: Cmp) -> Bool:
  match skip:
    case True{}:
      Cmp.is_gt(sign)
    case False{}:
      Cmp.is_ge(sign)

def sentinel(skip: Bool, sign: Cmp) -> Bool:
  match skip:
    case True{}:
      Cmp.is_le(sign)
    case False{}:
      Cmp.is_lt(sign)

def checked(+order: Cmp, +b: Bool, +i: Nat, +v: S.Value) ->
  {single(order,b,i,v) == C.select(False{},Cmp.is_lt(order),b,i,v) : S.Value}:
  match order b:
    case LT{} True{}:
      {==}
    case LT{} False{}:
      {==}
    case EQ{} _:
      {==}
    case GT{} _:
      {==}

def combined(+order: Cmp, +a: Bool, +b: Bool, +i: Nat, +v: S.Value) ->
  {Q.load(1n,order,S.choose(S.bit(a),single(order,b,i,v),S.word(i))) ==
   C.select(False{},Cmp.is_lt(order),Bool.and(a,b),i,v) : S.Value}:
  match order a:
    case LT{} True{}:
      checked(LT{},b,i,v)
    case LT{} False{}:
      {==}
    case EQ{} _:
      {==}
    case GT{} _:
      {==}

def positive(+gate: S.Gate, +row: List<&2,Nat>, +order: Cmp, +i: Nat, +v: S.Value) ->
  {guard(gate,row,order,i,v) ==
   C.select(False{},Cmp.is_lt(order),S.follows(gate,i,row),i,v) : S.Value}:
  match gate:
    case S.Always{}:
      checked(order,True{},i,v)
    case S.Both{a,b}:
      combined(order,S.follows(a,i,row),S.follows(b,i,row),i,v)
    case S.TagIs{k,s,v0}:
      checked(order,S.follows(S.TagIs{k,s,v0},i,row),i,v)
    case S.Either{a,b}:
      checked(order,S.follows(S.Either{a,b},i,row),i,v)
    case S.BitSet{k,b}:
      checked(order,S.follows(S.BitSet{k,b},i,row),i,v)
    case S.BitClear{k,b}:
      checked(order,S.follows(S.BitClear{k,b},i,row),i,v)
    case S.Nonnegative{k,s}:
      checked(order,S.follows(S.Nonnegative{k,s},i,row),i,v)
    case S.WhileLink32{k}:
      checked(order,S.follows(S.WhileLink32{k},i,row),i,v)
    case S.NotEqual{k,s,x}:
      checked(order,S.follows(S.NotEqual{k,s,x},i,row),i,v)
    case S.Different{k,s}:
      checked(order,S.follows(S.Different{k,s},i,row),i,v)
    case S.AboveZero{}:
      checked(order,S.follows(S.AboveZero{},i,row),i,v)

def decide(skip: Bool, sign: Cmp, +gate: S.Gate, +row: List<&2,Nat>, +order: Cmp, +i: Nat, +v: S.Value) ->
  {S.choose(S.bit(enabled(skip,sign)),guard(gate,row,order,i,v),S.word(i)) ==
   C.select(sentinel(skip,sign),Cmp.is_lt(order),S.follows(gate,i,row),i,v) : S.Value}:
  match skip sign:
    case True{} LT{}:
      {==}
    case True{} EQ{}:
      {==}
    case True{} GT{}:
      positive(gate,row,order,i,v)
    case False{} LT{}:
      {==}
    case False{} EQ{}:
      positive(gate,row,order,i,v)
    case False{} GT{}:
      positive(gate,row,order,i,v)
