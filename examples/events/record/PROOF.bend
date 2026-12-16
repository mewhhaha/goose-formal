import Base
import ./RowPush.bend as R
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Narrowing.bend as N
import ./LAWS.bend as L
import ./Safety.bend as Safety
import ./Token.bend as T

def accept(+flag: Bool, +x: Nat, ok: T.Active(S.bit(flag))) ->
  {S.within(flag,S.word(x)) == S.word(x) : S.Value}:
  match flag:
    case True{}:
      {==}
    case False{}:
      match ok:

def cast(+x: Nat, ok: {S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)) == S.bit(True{}) : S.Value}) ->
  {S.cast32(S.Exact{},S.word(x)) == S.word(B.low(32n,x)) : S.Value}:
  %Equal.sym(Bool,S.fits32(S.word(x)),Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),N.signed32(x)) :
    {S.within(_,S.word(B.low(32n,x))) == S.word(B.low(32n,x)) : S.Value}
  accept(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x),B.low(32n,x),
    T.yes(S.bit(Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)),ok))

def fits(+x: Nat) -> Bool:
  Nat.is_eq(B.extend(31n,32n,B.low(32n,x)),x)

def split(+a: Bool, +b: Bool, ok: T.Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) ->
  {S.bit(a) == S.bit(True{}) : S.Value} & {S.bit(b) == S.bit(True{}) : S.Value}:
  match a b:
    case True{} True{}: ({==},{==})
    case True{} False{}: match ok:
    case False{} _: match ok:

def byte(+op: Nat, ok: {S.bit(Nat.is_lt(op,256n)) == S.bit(True{}) : S.Value}) ->
  {S.apply(~S.narrow,S.word(8n),S.checked_signed(S.Exact{},8n,S.word(op))) == S.word(B.low(8n,op)) : S.Value}:
  +valid = Nat.is_lt(op,256n)
  %Equal.sym(Bool,Bool.not(Z.high(8n,op)),valid,Z.within(8n,op)) :
    {S.apply(~S.narrow,S.word(8n),S.within(_,S.word(op))) == S.word(B.low(8n,op)) : S.Value}
  %Equal.sym(S.Value,S.within(valid,S.word(op)),S.word(op),accept(valid,op,T.yes(S.bit(valid),ok))) :
    {S.apply(~S.narrow,S.word(8n),_) == S.word(B.low(8n,op)) : S.Value}
  {==}

def build(rows: List<&2,List<&2,Nat>>, pos: S.Value, x: S.Value, op: S.Value) -> S.Value:
  row = S.apply(~S.row_cell,pos,S.apply(~S.row_cell,x,S.apply(~S.row_cell,op,S.Good{S.PendingRow{Nil{}}})))
  S.apply(~S.push_row,S.table(rows),row)

def both(+a: Bool, +b: Bool) -> S.Value:
  S.choose(S.bit(a),S.bit(b),S.bit(False{}))

def fields(+a: Bool, +b: Bool, +c: Bool, ok: T.Active(S.choose(S.bit(a),both(b,c),S.bit(False{})))) ->
  {S.bit(a) == S.bit(True{}) : S.Value} & ({S.bit(b) == S.bit(True{}) : S.Value} & {S.bit(c) == S.bit(True{}) : S.Value}):
  match a:
    case True{}: ({==},split(b,c,ok))
    case False{}: match ok:

def cast8(op: Nat) -> S.Value:
  S.apply(~S.narrow,S.word(8n),S.checked_signed(S.Exact{},8n,S.word(op)))

def checked(+events: List<&2,List<&2,Nat>>, +code: List<&2,Nat>, +op: Nat, +arg: Nat,
            valid: {S.bit(fits(S.count(code))) == S.bit(True{}) : S.Value} &
                   ({S.bit(fits(arg)) == S.bit(True{}) : S.Value} &
                    {S.bit(Nat.is_lt(op,256n)) == S.bit(True{}) : S.Value})) ->
  {build(events,S.cast32(S.Exact{},S.word(S.count(code))),S.cast32(S.Exact{},S.word(arg)),cast8(op)) ==
   S.Good{L.recorded(events,True{},code,op,arg)} : S.Value}:
  (pa,(pb,pc)) = valid
  +n = S.count(code)
  +target : S.Value = S.Good{L.recorded(events,True{},code,op,arg)}
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(n)),S.word(B.low(32n,n)),cast(n,pa)) :
    {build(events,_,S.cast32(S.Exact{},S.word(arg)),cast8(op)) == target : S.Value}
  %Equal.sym(S.Value,S.cast32(S.Exact{},S.word(arg)),S.word(B.low(32n,arg)),cast(arg,pb)) :
    {build(events,S.word(B.low(32n,n)),_,cast8(op)) == target : S.Value}
  %Equal.sym(S.Value,cast8(op),S.word(B.low(8n,op)),byte(op,pc)) :
    {build(events,S.word(B.low(32n,n)),S.word(B.low(32n,arg)),_) == target : S.Value}
  +cells : List<&2,S.Cell> = [S.Scalar{B.low(32n,n)},S.Scalar{B.low(32n,arg)},S.Scalar{B.low(8n,op)}]
  %R.materialized(events,cells) :
    {S.table(S.extend_cells(events,cells)) == S.table(_) : S.Value}
  {==}

def L.record_event(events,enabled,code,op,arg,ok):
  match enabled:
    case False{}: {==}
    case True{}:
      +events = events
      +code = code
      +op = op
      +arg = arg
      +n = S.count(code)
      +a = fits(n)
      +b = fits(arg)
      +c = Nat.is_lt(op,256n)
      checked(events,code,op,arg,fields(a,b,c,T.yes(S.choose(S.bit(a),both(b,c),S.bit(False{})),ok)))

def Safety.total(events,enabled,code,op,arg,ok):
  +events = events
  +enabled = enabled
  +code = code
  +op = op
  +arg = arg
  (L.recorded(events,enabled,code,op,arg),L.record_event(events,enabled,code,op,arg,ok))

def Safety.satisfiable():
  (Nil{},(True{},([11n],(32n,(2n,{==})))))
