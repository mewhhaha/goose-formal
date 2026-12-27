import Base
import ./Bits.bend as B
import ./Model.bend as Model
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Token.bend as T

# The three fixed segments are "extern fn ", ": parameter " and ": ".
def intro() -> List<&2,Nat>:
  [101n,120n,116n,101n,114n,110n,32n,102n,110n,32n]

def parameter() -> List<&2,Nat>:
  [58n,32n,112n,97n,114n,97n,109n,101n,116n,101n,114n,32n]

def separator() -> List<&2,Nat>:
  [58n,32n]

def extend(prefix: S.Value, fixed: List<&2,Nat>, part: S.Value) -> S.Value:
  S.apply(~S.splice,S.apply(~S.splice,prefix,S.part(S.view(fixed))),part)

def build(name: S.Value, extra: Bool, param: S.Value, reason: S.Value) -> S.Value:
  start = extend(S.buffer(Nil{}),intro(),name)
  middle = S.bind(start,+v => S.choose(S.bit(extra),extend(v,parameter(),param),v))
  extend(middle,separator(),reason)

def report(token: S.Value, name: S.Value, extra: Bool, param: S.Value, reason: S.Value) -> S.Value:
  S.bind(build(name,extra,param,reason),
    +v => S.apply(~S.pair,S.apply(~S.pair,token,S.argument(v)),S.bit(True{})))

def token(nodes: List<&2,List<&2,Nat>>, i: Nat) -> Nat:
  B.extend(31n,32n,S.cell(S.row_at(nodes,i),3n))

def lookup(data: List<&2,Nat>, rows: List<&2,List<&2,Nat>>, inside: Bool, n: Nat) -> S.Value:
  S.part(S.within(inside,T.expected(data,rows,n)))

def message(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +inside: Bool, +n: Nat, extra: Bool,
            found: Bool, p: Nat, reason: List<&2,Nat>) -> S.Value:
  report(S.within(inside,S.word(n)),lookup(data,rows,inside,n),extra,lookup(data,rows,found,p),S.part(S.view(reason)))

# Report the function's token in either case. Only the nonnegative
# parameter case looks up the second name or appends its label.
law text:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +nodes: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +reason: List<&2,Nat>
  {Model.run(data,rows,nodes,i,j,reason) ==
   message(data,rows,Nat.is_lt(i,S.rows(nodes)),token(nodes,i),Cmp.is_ge(Z.compare(j,0n)),
           Nat.is_lt(j,S.rows(nodes)),token(nodes,j),reason) : S.Value}
