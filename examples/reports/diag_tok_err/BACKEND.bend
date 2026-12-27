import Base
import ./LAWS.bend as L
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Token.bend as T
import ./TokenMachine.bend as M
import ./Wasm.bend as W

def same(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n: {==}
    case 1n+i: same(i)

def args(token: Nat, message: S.Value) -> S.Value:
  S.apply(~S.pair,S.apply(~S.pair,S.word(token),message),S.bit(True{}))

def trace(+record: Nat, token: Nat, message: S.Value) -> S.Value:
  caller : S.Value = S.Good{S.Pair{S.Word{134n},S.Word{record}}}
  W.report_trace(S.apply(~S.pair,caller,args(token,message)),134n,record)

# Compare the actual record pointer and the function index with the
# expected ones, before projecting the message out of the call trace.
def delivered(+record: Nat, +token: Nat, +message: S.Value) ->
  {trace(record,token,message) == args(token,message) : S.Value}:
  match message:
    case S.Fault{}: {==}
    case S.Good{+v}:
      +result = args(token,S.Good{v})
      %Equal.sym(Bool,Nat.is_eq(record,record),True{},same(record)) :
        {S.within(_,result) == result : S.Value}
      {==}

def done(+record: Nat, +token: Nat, +out: S.Value) ->
  {trace(record,token,S.argument(out)) == S.bind(out,+v => args(token,S.argument(v))) : S.Value}:
  match out:
    case S.Fault{}: {==}
    case S.Good{v}: delivered(record,token,S.argument(S.Good{v}))

def text(left: List<&2,Nat>, middle: S.Value, right: List<&2,Nat>) -> S.Value:
  first = S.apply(~S.splice,S.buffer(Nil{}),S.part(S.view(left)))
  S.apply(~S.splice,S.apply(~S.splice,first,S.part(middle)),S.part(S.view(right)))

def sent(record: Nat, token: Nat, left: List<&2,Nat>, middle: S.Value, right: List<&2,Nat>) -> S.Value:
  trace(record,token,S.argument(text(left,middle,right)))

def stopped(+token: Nat, +earlier: S.Value, +later: S.Value) ->
  {S.Fault{} == S.bind(S.apply(~S.splice,S.apply(~S.splice,earlier,S.Fault{}),later),
    +v => args(token,S.argument(v))) : S.Value}:
  match earlier:
    case S.Fault{}: {==}
    case S.Good{a}: {==}

def fault(+token: Nat, +left: List<&2,Nat>, +right: List<&2,Nat>) ->
  {S.Fault{} == L.message(token,left,S.Fault{},right) : S.Value}:
  stopped(token,S.apply(~S.splice,S.buffer(Nil{}),S.part(S.view(left))),S.part(S.view(right)))

def lookup(neg: Bool, past: Bool, +order: Cmp, bad: Bool, fits: Bool, +empty: S.Value, hit: S.Value) -> S.Value:
  piece = S.choose(S.bit(bad),S.Fault{},S.choose(S.bit(fits),hit,S.Fault{}))
  indexed = S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),piece,S.Fault{}))
  S.choose(S.bit(neg),empty,S.choose(S.bit(Bool.not(past)),indexed,empty))

# The optimized body inlines token_text. Move the two remaining appends
# and the report through its guards, including both fault paths.
def follow(+neg: Bool, +past: Bool, +order: Cmp, +bad: Bool, +fits: Bool, +piece: S.Value,
           +record: Nat, +token: Nat, +left: List<&2,Nat>, +right: List<&2,Nat>) ->
  {lookup(neg,past,order,bad,fits,sent(record,token,left,S.view(Nil{}),right),sent(record,token,left,piece,right)) ==
   L.message(token,left,lookup(neg,past,order,bad,fits,S.view(Nil{}),piece),right) : S.Value}:
  match neg past order bad fits:
    case True{} _ _ _ _: done(record,token,text(left,S.view(Nil{}),right))
    case False{} True{} _ _ _: done(record,token,text(left,S.view(Nil{}),right))
    case False{} False{} EQ{} _ _: fault(token,left,right)
    case False{} False{} GT{} _ _: fault(token,left,right)
    case False{} False{} LT{} True{} _: fault(token,left,right)
    case False{} False{} LT{} False{} False{}: fault(token,left,right)
    case False{} False{} LT{} False{} True{}: done(record,token,text(left,piece,right))

def Target.execution(data,rows,token,left,i,right,ptr3,ptr5,record,data0,header0,data1,header1,m):
  +data = data
  +rows = rows
  +token = token
  +left = left
  +i = i
  +right = right
  +record = record
  +neg = Cmp.is_lt(Z.compare(i,0n))
  +past = Cmp.is_ge(Z.compare(i,S.rows(rows)))
  +order = Nat.cmp(i,S.rows(rows))
  +row = S.row_at(rows,i)
  +lo = T.start(row)
  +hi = T.stop(row)
  +n = S.difference(64n,hi,lo)
  %M.branch(neg,past,order,data,row) :
    {W.run_text_report(Target.code(),Target.inputs(data,rows,token,left,i,right,ptr3,ptr5,record,data0,header0,data1,header1),m,134n) ==
     L.message(token,left,_,right) : S.Value}
  follow(neg,past,order,Bool.or(W.greater(lo,hi),W.greater(hi,S.count(data))),
    Nat.is_le(Nat.add(lo,n),S.count(data)),S.Good{S.View{lo,n,data}},record,token,left,right)
