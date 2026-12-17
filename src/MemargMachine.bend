import Base
import ./Fields.bend as Y
import ./ImmediateMachine.bend as I
import ./LebMachine.bend as H
import ./Memarg.bend as A
import ./Parts.bend as P
import ./Semantics.bend as S

# The encoded offset may be supplied directly or computed from a control word.
def fields(op: A.Operation, x: Nat) -> List<&2,Y.Field>:
  match op:
    case A.Scalar{tag,a}:
      [Y.Raw{[tag,H.digit(a)]},Y.Unsigned{x}]
    case A.Vector{n}:
      [Y.Byte{253n},Y.Unsigned{n},Y.Unsigned{3n},Y.Unsigned{x}]

def slow(+op: A.Operation, writer: Y.Writer, fuel: Nat, xs: List<&2,Nat>, x: Nat, ptr: Nat, m: Nat) -> S.Value:
  +fs = fields(op,x)
  Y.run(fs,writer,ptr,xs,Nil{},0n,0n,Y.capacity(fs),m,fuel)

def paths(+op: A.Operation, writer: Y.Writer, fuel: Nat, +xs: List<&2,Nat>, +x: Nat, ptr: Nat, m: Nat) -> S.Value:
  match op:
    case A.Scalar{+tag,+a}:
      first = P.buffer(xs,[tag,H.digit(a),H.low(x)])
      S.choose(S.bit(Nat.is_ge(x,128n)),slow(op,writer,fuel,xs,x,ptr,m),first)
    case A.Vector{n}:
      slow(op,writer,fuel,xs,x,ptr,m)

def suffix(+op: A.Operation, x: Nat) -> List<&2,Nat>:
  match op:
    case A.Scalar{tag,a}:
      A.bytes(op,x)
    case A.Vector{n}:
      Y.suffix(fields(op,x))

def select(+op: A.Operation, +writer: Y.Writer, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat,
           calls: Y.Calls(fields(op,x),writer,ptr,m)) ->
  {paths(op,writer,10n,xs,x,ptr,m) == P.buffer(xs,suffix(op,x)) : S.Value}:
  match op:
    case A.Scalar{+tag,+a}:
      checked = I.slow(fields(op,x),writer,ptr,xs,m,calls)
      I.memory(xs,tag,a,x,slow(op,writer,10n,xs,x,ptr,m),checked)
    case A.Vector{n}:
      I.slow(fields(op,x),writer,ptr,xs,m,calls)

def machine(+op: A.Operation, +writer: Y.Writer, +xs: List<&2,Nat>, +x: Nat, +ptr: Nat, +m: Nat,
            calls: Y.Calls(fields(op,x),writer,ptr,m),
            ok: {suffix(op,x) == A.bytes(op,x) : List<&2,Nat>}) ->
  {paths(op,writer,10n,xs,x,ptr,m) == P.buffer(xs,A.bytes(op,x)) : S.Value}:
  %ok : {paths(op,writer,10n,xs,x,ptr,m) == P.buffer(xs,_) : S.Value}
  select(op,writer,xs,x,ptr,m,calls)
