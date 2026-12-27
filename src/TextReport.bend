import Base
import ./Semantics.bend as S
import ./Wasm.bend as W

def same(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: same(i)

def args(token: Nat, message: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,S.word(token),message),S.bit(True{}))

def trace(+target: Nat, +record: Nat, token: Nat, message: S.Value) -> S.Value:
  caller : S.Value = S.Good{S.Pair{S.Word{target},S.Word{record}}}
  W.report_trace(S.apply(~S.pair,caller,args(token,message)),target,record)

# Compare the actual record pointer and the function index with the
# expected ones, before projecting the message out of the call trace.
def delivered(+target: Nat, +record: Nat, +token: Nat, +message: S.Value) ->
  {trace(target,record,token,message) == args(token,message) : S.Value}:
  match message:
    case S.Fault{}: {==}
    case S.Good{+v}:
      +result = args(token,S.Good{v})
      %Equal.sym(Bool,Nat.is_eq(target,target),True{},same(target)) :
        {S.within(Bool.and(_,Nat.is_eq(record,record)),result) == result : S.Value}
      %Equal.sym(Bool,Nat.is_eq(record,record),True{},same(record)) :
        {S.within(_,result) == result : S.Value}
      {==}

def done(+target: Nat, +record: Nat, +token: Nat, +out: S.Value) ->
  {trace(target,record,token,S.argument(out)) == S.bind(out,+v => args(token,S.argument(v))) : S.Value}:
  match out:
    case S.Fault{}: {==}
    case S.Good{v}: delivered(target,record,token,S.argument(S.Good{v}))
