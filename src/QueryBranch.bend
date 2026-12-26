import Base
import ./Query.bend as Q
import ./Semantics.bend as S

# Each branch may execute a separate program. Prove these programs
# once, then use their results at every exit of a short-circuit test.
def branch(+code: S.Value, +test: S.Value, +yes: S.Value, +no: S.Value,
           +left: S.Value, +right: S.Value,
           step: {code == Q.resume(test,Q.Inverted{no,yes}) : S.Value},
           hit: {yes == left : S.Value}, miss: {no == right : S.Value}) ->
  {code == S.choose(test,left,right) : S.Value}:
  %hit : {code == S.choose(test,_,right) : S.Value}
  %miss : {code == S.choose(test,yes,_) : S.Value}
  Equal.trans(S.Value,code,Q.resume(test,Q.Inverted{no,yes}),S.choose(test,yes,no),
    step,Q.uninvert(test,yes,no))

def run(test: Q.Test, order: Cmp, checks: Nat, yes: S.Value, no: S.Value) -> S.Value:
  Q.control(test,order,checks,Q.Inverted{no,yes})

def row(+test: Q.Test, +order: Cmp, +checks: Nat, +yes: S.Value, +no: S.Value,
        +left: S.Value, +right: S.Value, +p: S.Policy,
        hit: {yes == left : S.Value}, miss: {no == right : S.Value}) ->
  {run(test,order,checks,yes,no) ==
   S.choose(Q.source(test,Cmp.is_lt(order),p),left,right) : S.Value}:
  branch(run(test,order,checks,yes,no),Q.source(test,Cmp.is_lt(order),p),yes,no,left,right,
    Q.resumed(test,order,checks,Q.Inverted{no,yes},p),hit,miss)

# A helper guards a second load whose value must equal zero.
def zero(test: S.Value, +order: Cmp, checks: Nat, n: Nat, yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(test,run(Q.EqualTo{n,0n},order,checks,yes,no),no)

def share(+x: S.Value, +hit: Bool, +n: Nat, +yes: S.Value, +no: S.Value, +p: S.Policy) ->
  {S.choose(x,S.choose(Q.source(Q.EqualTo{n,0n},hit,p),yes,no),no) ==
   S.choose(S.binary(S.And{},p,x,Q.source(Q.EqualTo{n,0n},hit,p)),yes,no) : S.Value}:
  match x:
    case S.Good{S.Bit{True{}}}:
      {==}
    case S.Good{S.Bit{False{}}}:
      {==}
    case S.Good{S.Word{w}}:
      match hit:
        case True{}:
          {==}
        case False{}:
          {==}
    case S.Good{S.Int{w,n}}:
      {==}
    case S.Good{S.Float{w,value}}:
      match hit:
        case True{}:
          {==}
        case False{}:
          {==}
    case S.Good{S.Limit{False{},bits}}:
      match hit:
        case True{}:
          {==}
        case False{}:
          {==}
    case S.Good{S.Limit{True{},bits}}:
      match hit:
        case True{}:
          {==}
        case False{}:
          {==}
    case S.Good{S.Power{n}}:
      match hit:
        case True{}:
          {==}
        case False{}:
          {==}
    case S.Good{S.Flags{n}}:
      match hit:
        case True{}:
          {==}
        case False{}:
          {==}
    case S.Good{S.Table{rows}}:
      {==}
    case S.Good{S.Row{cells}}:
      {==}
    case S.Good{S.PendingRow{cells}}:
      {==}
    case S.Good{S.EmptyRecord{}}:
      {==}
    case S.Good{S.Field{key,value,rest}}:
      {==}
    case S.Good{S.Buffer{start,xs}}:
      {==}
    case S.Good{S.View{i,j,d}}:
      {==}
    case S.Good{S.Pair{x,y}}:
      {==}
    case S.Fault{}:
      {==}

def guarded(+test: S.Value, +order: Cmp, +checks: Nat, +n: Nat, +yes: S.Value, +no: S.Value,
            +fallback: S.Value, +p: S.Policy, miss: {no == fallback : S.Value}) ->
  {zero(test,order,checks,n,yes,no) ==
   S.choose(S.binary(S.And{},p,test,Q.source(Q.EqualTo{n,0n},Cmp.is_lt(order),p)),yes,fallback) : S.Value}:
  +t : Q.Test = Q.EqualTo{n,0n}
  +hit = Cmp.is_lt(order)
  +value = Q.source(t,hit,p)
  %miss : {zero(test,order,checks,n,yes,no) == S.choose(S.binary(S.And{},p,test,value),yes,_) : S.Value}
  %Equal.sym(S.Value,run(t,order,checks,yes,no),S.choose(value,yes,no),
    row(t,order,checks,yes,no,yes,no,p,{==},{==})) :
    {S.choose(test,_,no) == S.choose(S.binary(S.And{},p,test,value),yes,no) : S.Value}
  share(test,hit,n,yes,no,p)
