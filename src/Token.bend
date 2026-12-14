import Base
import ./Bits.bend as B
import ./Semantics.bend as S
import ./Signed.bend as Z

# Token.start and Token.end are signed i32 byte offsets in the Program's
# text. The slice checks use their widened unsigned bit patterns.
def start(row: List<&2,Nat>) -> Nat:
  B.extend(31n,32n,S.cell(row,1n))

def stop(row: List<&2,Nat>) -> Nat:
  B.extend(31n,32n,S.cell(row,2n))

def missing(+i: Nat, n: Nat) -> Bool:
  Bool.or(Cmp.is_lt(Z.compare(i,0n)),Cmp.is_ge(Z.compare(i,n)))

def fits(+row: List<&2,Nat>, size: Nat) -> Bool:
  Bool.and(Nat.is_le(start(row),stop(row)),Nat.is_le(stop(row),size))

def valid(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> Bool:
  Bool.or(missing(i,S.rows(xs)),Bool.and(Nat.is_lt(i,S.rows(xs)),fits(S.row_at(xs,i),S.count(data))))

def span(data: List<&2,Nat>, +row: List<&2,Nat>) -> S.Atom:
  S.View{start(row),Nat.sub(stop(row),start(row)),data}

def answer(data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Atom:
  Bool.pick(S.Atom,missing(i,S.rows(xs)),S.View{0n,0n,Nil{}},span(data,S.row_at(xs,i)))

def expected(+data: List<&2,Nat>, +xs: List<&2,List<&2,Nat>>, +i: Nat) -> S.Value:
  S.within(valid(data,xs,i),S.Good{answer(data,xs,i)})

def read(data: List<&2,Nat>, row: List<&2,Nat>, inside: Bool) -> S.Value:
  S.bind(S.within(inside,S.Good{S.Row{row}}),+v =>
    S.apply(~S.subview,S.view(data),S.apply(~S.pair,S.widen32(S.member(v,1n)),S.widen32(S.member(v,2n)))))

def logic(neg: Bool, past: Bool) -> S.Value:
  S.choose(S.bit(neg),S.bit(True{}),S.bit(past))

def range(a: Bool, b: Bool, result: S.Value) ->
  {S.within(b,S.within(a,result)) == S.within(Bool.and(a,b),result) : S.Value}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def selected(+data: List<&2,Nat>, +row: List<&2,Nat>, +inside: Bool) ->
  {read(data,row,inside) == S.within(Bool.and(inside,fits(row,S.count(data))),S.Good{span(data,row)}) : S.Value}:
  match inside:
    case True{}:
      range(Nat.is_le(start(row),stop(row)),Nat.is_le(stop(row),S.count(data)),S.Good{span(data,row)})
    case False{}:
      {==}

def branches(+neg: Bool, +past: Bool, +data: List<&2,Nat>, +row: List<&2,Nat>, +inside: Bool) ->
  {S.choose(logic(neg,past),S.view(Nil{}),read(data,row,inside)) ==
   S.within(Bool.or(Bool.or(neg,past),Bool.and(inside,fits(row,S.count(data)))),
     S.Good{Bool.pick(S.Atom,Bool.or(neg,past),S.View{0n,0n,Nil{}},span(data,row))}) : S.Value}:
  match neg past:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      selected(data,row,inside)

def field(inside: Bool, n: Nat) -> S.Value:
  S.widen32(S.within(inside,S.word(n)))

def checks(+inside: Bool, +row: List<&2,Nat>, size: Nat) -> S.Value:
  +lo = field(inside,S.cell(row,1n))
  +hi = field(inside,S.cell(row,2n))
  S.binary(S.And{},S.Exact{},S.binary(S.Le{},S.Exact{},lo,hi),S.binary(S.Le{},S.Exact{},hi,S.word(size)))

def contract(neg: Bool, past: Bool, inside: Bool, row: List<&2,Nat>, size: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},logic(neg,past),checks(inside,row,size))

def Active(v: S.Value) -> Type:
  match v:
    case S.Good{S.Bit{True{}}}:
      Unit
    case _:
      Empty

def yes(v: S.Value, proof: {v == S.bit(True{}) : S.Value}) -> Active(v):
  %Equal.sym(S.Value,v,S.bit(True{}),proof) : Active(_) Unit{}

def enabled(a: Bool, +b: Bool, ok: Active(S.choose(S.bit(a),S.bit(b),S.bit(False{})))) ->
  {Bool.and(a,b) == True{} : Bool}:
  match a b:
    case True{} True{}:
      {==}
    case True{} False{}:
      match ok:
    case False{} _:
      match ok:

def safe(neg: Bool, past: Bool, inside: Bool, +row: List<&2,Nat>, +size: Nat,
         proof: {contract(neg,past,inside,row,size) == S.bit(True{}) : S.Value}) ->
  {Bool.or(Bool.or(neg,past),Bool.and(inside,fits(row,size))) == True{} : Bool}:
  match neg past inside:
    case True{} _ _:
      {==}
    case False{} True{} _:
      {==}
    case False{} False{} True{}:
      enabled(Nat.is_le(start(row),stop(row)),Nat.is_le(stop(row),size),
        yes(checks(True{},row,size),proof))
    case False{} False{} False{}:
      Empty.absurd({False{} == True{} : Bool},yes(S.Fault{},proof))
