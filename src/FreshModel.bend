import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./NestSpec.bend as Q
import ./NestModel.bend as N

# The three tables of the record, the symbols last.
def others(ts: List<&2,List<&2,Nat>>, ss: List<&2,List<&2,Nat>>) -> S.Atom:
  S.Field{5n,S.Table{ts},S.Field{11n,S.Table{ss},S.EmptyRecord{}}}

def stop(v3: S.Value) -> S.Value:
  +v3 = v3
  N.either(S.binary(S.Ne{},S.Exact{},S.widen32(S.member(v3,2n)),S.word(17n)),S.binary(S.SignedLt32{},S.Exact{},S.member(v3,11n),S.word(0n)))

def leave(v0: S.Value, v4: S.Value) -> S.Value:
  +v4 = v4
  N.either(N.either(S.binary(S.SignedLt{},S.Exact{},S.member(v4,1n),S.word(0n)),
      S.binary(S.Eq{},S.Exact{},S.apply(~S.column,S.member(v0,5n),S.apply(~S.pair,S.member(v4,1n),S.word(0n))),S.word(7n))),
    S.binary(S.Ne{},S.Exact{},S.binary(S.BitAnd{64n},S.Exact{},S.member(v4,5n),S.binary(S.BitOr{64n},S.Exact{},S.word(4n),S.word(2n))),S.word(0n)))

def after(v3: S.Value, v0: S.Value, call: S.Value) -> S.Value:
  +v0 = v0
  +v4 = S.apply(~S.index,S.member(v0,11n),S.widen32(S.member(v3,11n)))
  S.seq(v4,S.choose(leave(v0,v4),S.bit(False{}),call))

def begin(v3: S.Value, v0: S.Value, call: @+v: S.Value -> S.Value) -> S.Value:
  +v3 = v3
  S.seq(v3,S.choose(stop(v3),S.bit(False{}),after(v3,v0,call(v3))))

# The function up to its call. The call can use the first row.
def outer(v0: S.Value, v1: S.Value, call: @+v: S.Value -> S.Value) -> S.Value:
  +v0 = v0
  begin(S.apply(~S.index,S.member(v0,4n),v1),v0,call)

def last(+ref: Bool, +out: Bool, +answer: Maybe<&2,Bool>) ->
  {S.choose(N.either(S.bit(ref),S.bit(out)),S.bit(False{}),N.value(answer)) == N.value(L.no(ref,L.no(out,answer))) : S.Value}:
  match ref out:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: {==}

def bound(+ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +s: Nat, answer: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  +row = S.row_at(ss,s)
  +t = S.cell(row,1n)
  Q.within(Nat.is_lt(s,S.rows(ss)),L.no(Cmp.is_lt(Z.compare(t,0n)),Q.within(Nat.is_lt(t,S.rows(ts)),
    L.no(L.reference(S.row_at(ts,t)),L.no(L.outside(row),answer)))))

def decided(+xs: List<&2,List<&2,Nat>>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +e: Nat, answer: Maybe<&2,Bool>) -> Maybe<&2,Bool>:
  +row = S.row_at(xs,S.bits64(e))
  Q.within(Nat.is_lt(S.bits64(e),S.rows(xs)),L.no(L.unnamed(row),bound(ts,ss,D.wide(S.cell(row,11n)),answer)))

def tail(+untyped: Bool, +typed: Bool, +k: Nat, +out: Bool, +answer: Maybe<&2,Bool>) ->
  {S.choose(N.either(N.either(S.bit(untyped),S.binary(S.Eq{},S.Exact{},S.within(typed,S.word(k)),S.word(7n))),S.bit(out)),S.bit(False{}),N.value(answer)) ==
   N.value(L.no(untyped,Q.within(typed,L.no(Nat.is_eq(k,7n),L.no(out,answer))))) : S.Value}:
  match untyped typed:
    case True{} _: {==}
    case False{} False{}: {==}
    case False{} True{}: last(Nat.is_eq(k,7n),out,answer)

def symbol(+here: Bool, +row: List<&2,Nat>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +answer: Maybe<&2,Bool>) ->
  {S.seq(S.within(here,S.Good{S.Row{row}}),S.choose(leave(N.table(others(ts,ss),xs),S.within(here,S.Good{S.Row{row}})),S.bit(False{}),N.value(answer))) ==
   N.value(Q.within(here,L.no(Cmp.is_lt(Z.compare(S.cell(row,1n),0n)),Q.within(Nat.is_lt(S.cell(row,1n),S.rows(ts)),
     L.no(L.reference(S.row_at(ts,S.cell(row,1n))),L.no(L.outside(row),answer)))))) : S.Value}:
  match here:
    case False{}: {==}
    case True{}: tail(Cmp.is_lt(Z.compare(S.cell(row,1n),0n)),Nat.is_lt(S.cell(row,1n),S.rows(ts)),S.cell(S.row_at(ts,S.cell(row,1n)),0n),L.outside(row),answer)

def named(+other: Bool, +low: Bool, +rest: S.Value, +answer: Maybe<&2,Bool>, ok: {rest == N.value(answer) : S.Value}) ->
  {S.choose(N.either(S.bit(other),S.bit(low)),S.bit(False{}),rest) == N.value(L.no(Bool.or(other,low),answer)) : S.Value}:
  match other low:
    case True{} _: {==}
    case False{} True{}: {==}
    case False{} False{}: ok

def node(+here: Bool, +row: List<&2,Nat>, +ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, call: @+v: S.Value -> S.Value, +answer: Maybe<&2,Bool>,
         ok: {call(S.Good{S.Row{row}}) == N.value(answer) : S.Value}) ->
  {begin(S.within(here,S.Good{S.Row{row}}),N.table(others(ts,ss),xs),call) == N.value(Q.within(here,L.no(L.unnamed(row),bound(ts,ss,D.wide(S.cell(row,11n)),answer)))) : S.Value}:
  match here:
    case False{}: {==}
    case True{}:
      +s = D.wide(S.cell(row,11n))
      %Equal.sym(S.Value,call(S.Good{S.Row{row}}),N.value(answer),ok) :
        {S.choose(stop(S.Good{S.Row{row}}),S.bit(False{}),after(S.Good{S.Row{row}},N.table(others(ts,ss),xs),_)) == N.value(L.no(L.unnamed(row),bound(ts,ss,s,answer))) : S.Value}
      named(Bool.not(Q.is_kind(row,17n)),Cmp.is_lt(Z.compare32(S.cell(row,11n),0n)),
        after(S.Good{S.Row{row}},N.table(others(ts,ss),xs),N.value(answer)),bound(ts,ss,s,answer),
        symbol(Nat.is_lt(s,S.rows(ss)),S.row_at(ss,s),ts,ss,xs,answer))

# Every table, expression and answer of the call.
def result(+ts: List<&2,List<&2,Nat>>, +ss: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +e: Nat, call: @+v: S.Value -> S.Value, +answer: Maybe<&2,Bool>,
           ok: {call(S.Good{S.Row{S.row_at(xs,S.bits64(e))}}) == N.value(answer) : S.Value}) ->
  {outer(N.table(others(ts,ss),xs),S.word64(e),call) == N.value(decided(xs,ts,ss,e,answer)) : S.Value}:
  node(Nat.is_lt(S.bits64(e),S.rows(xs)),S.row_at(xs,S.bits64(e)),ts,ss,xs,call,answer,ok)
