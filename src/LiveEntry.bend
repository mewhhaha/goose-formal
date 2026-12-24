import Base
import ./Bits.bend as B
import ./DirtyList.bend as I
import ./LiveCell.bend as V
import ./LiveFields.bend as A
import ./LiveSource.bend as L
import ./LiveState.bend as D
import ./MemoRows.bend as M
import ./PairWrites.bend as P
import ./RowPush.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeFrame.bend as N
import ./Token.bend as T

import ./LiveSteps.bend as K
import ./LiveSummary.bend as W
import ./LiveUpdate.bend as Y

def On(b: Bool) -> Data: {b == True{} : Bool}
def Holds(v: S.Value) -> Data: {v == S.bit(True{}) : S.Value}
def Both(A: Data, B: Data) -> Data: +Sigma<A, _ => B>
def state(c: D.Fixed, l: D.Life) -> S.Value: S.Good{D.record(c,l)}

# The conditions, as the values that the entry expression computes.
def field(l: D.Life, x: Nat, k: Nat) -> S.Value:
  S.apply(~S.column,S.table(D.cells(l)),S.apply(~S.pair,S.word(x),S.word(k)))

def slot_held(n: S.Value, +p: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.SignedGe{},S.Exact{},p,S.word(0n))),S.binary(S.Lt{},S.Exact{},S.apply(~S.shr_signed,p,S.word(6n)),n))

def symbol_held(+places: S.Value, +n: S.Value, +s: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.And{},S.Exact{},S.binary(S.SignedGe{},S.Exact{},s,S.word(0n)),S.binary(S.SignedLt{},S.Exact{},s,S.length(places)))),
    S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},s,S.length(places)),slot_held(n,S.widen32(S.apply(~S.column,places,S.apply(~S.pair,s,S.word(0n)))))))

def frame_held(+frames: S.Value, +i: S.Value) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.SignedGt{},S.Exact{},i,S.word(0n))),S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},i,S.length(frames)),
    S.calculate(S.Plus{},True{},S.Exact{},S.apply(~S.column,frames,S.apply(~S.pair,i,S.word(95n))),S.word(1n))))

# Only a visible cell that is live makes the count go down.
def count_held(+k: S.Value, +a: S.Value, +n: Nat) -> S.Value:
  S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.Ne{},S.Exact{},k,S.word(0n))),
    S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.Ne{},S.Exact{},a,S.word(0n))),S.binary(S.SignedGe{},S.Exact{},S.word(n),S.word(1n))))

def low_half(+i: S.Value) -> S.Value:
  S.binary(S.Eq{},S.Exact{},S.widen32(S.apply(~S.narrow,S.word(32n),i)),i)

def c_cells(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(x),S.length(S.table(D.cells(l))))
def c_keys(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(x),S.length(S.table(D.keys(c))))
def c_long(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.invert(S.binary(S.SignedLe{},S.Exact{},S.length(S.table(D.bits(l))),S.word(P.group(x))))
def c_wide(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.invert(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.table(D.words(l)))),S.length(S.table(D.bits(l)))))
def c_bits(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(P.group(x)),S.length(S.table(D.bits(l))))
def c_words(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(P.group(P.group(x))),S.length(S.table(D.words(l))))
def c_holding(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(P.group(x)),S.length(S.table(D.holding(l))))
def c_groups(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(P.group(P.group(x))),S.length(S.table(D.groups(l))))
def c_local(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(P.group(x)),S.length(S.table(D.local(l))))
def c_nearby(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.word(P.group(P.group(x))),S.length(S.table(D.nearby(l))))
def c_holder(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Or{},S.Exact{},S.bit(Bool.not(Cmp.is_lt(D.signed(P.group(x),S.rows(D.holders(c)))))),S.bit(Nat.is_lt(P.group(x),S.rows(D.holders(c)))))
def c_symbol(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: symbol_held(S.table(D.places(c)),S.length(S.table(D.slots(l))),S.widen32(field(l,x,0n)))
def c_frame(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: frame_held(S.table(D.frames(l)),S.word(D.island(c)))
def c_root(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Lt{},S.Exact{},S.widen32(field(l,x,2n)),S.length(S.table(D.roots(l))))
def c_low(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: low_half(S.word(x))
def c_root_low(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: low_half(S.widen32(field(l,x,2n)))
def c_mutated(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.bit(S.safe(S.Plus{},63n,D.mutated(l),1n))
def c_globals(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.bit(S.safe(S.Plus{},63n,D.globals(l),1n))
def c_clock(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.bit(S.safe(S.Plus{},63n,D.clock(l),1n))
def c_grown(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.bit(S.safe(S.Plus{},63n,D.grown(l),1n))
def c_epoch(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.bit(S.safe(S.Plus{},63n,D.epoch(l),1n))
def c_again(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.calculate(S.Plus{},True{},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},S.word(D.epoch(l)),S.word(1n)),S.word(1n))
def c_up(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Or{},S.Exact{},S.bit(Bool.not(on)),S.bit(S.safe(S.Plus{},63n,D.live(l),1n)))
def c_down(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.Or{},S.Exact{},S.bit(on),count_held(S.apply(~S.column,S.table(D.keys(c)),S.apply(~S.pair,S.word(x),S.word(5n))),field(l,x,13n),D.live(l)))

def from_up(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_up(u,c,l,x,on),c_down(u,c,l,x,on))
def from_again(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_again(u,c,l,x,on),from_up(u,c,l,x,on))
def from_epoch(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_epoch(u,c,l,x,on),from_again(u,c,l,x,on))
def from_grown(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_grown(u,c,l,x,on),from_epoch(u,c,l,x,on))
def from_clock(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_clock(u,c,l,x,on),from_grown(u,c,l,x,on))
def from_globals(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_globals(u,c,l,x,on),from_clock(u,c,l,x,on))
def from_mutated(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_mutated(u,c,l,x,on),from_globals(u,c,l,x,on))
def from_root_low(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_root_low(u,c,l,x,on),from_mutated(u,c,l,x,on))
def from_low(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_low(u,c,l,x,on),from_root_low(u,c,l,x,on))
def from_root(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_root(u,c,l,x,on),from_low(u,c,l,x,on))
def from_frame(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_frame(u,c,l,x,on),from_root(u,c,l,x,on))
def from_symbol(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_symbol(u,c,l,x,on),from_frame(u,c,l,x,on))
def from_holder(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_holder(u,c,l,x,on),from_symbol(u,c,l,x,on))
def from_nearby(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_nearby(u,c,l,x,on),from_holder(u,c,l,x,on))
def from_local(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_local(u,c,l,x,on),from_nearby(u,c,l,x,on))
def from_groups(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_groups(u,c,l,x,on),from_local(u,c,l,x,on))
def from_holding(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_holding(u,c,l,x,on),from_groups(u,c,l,x,on))
def from_words(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_words(u,c,l,x,on),from_holding(u,c,l,x,on))
def from_bits(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_bits(u,c,l,x,on),from_words(u,c,l,x,on))
def from_wide(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_wide(u,c,l,x,on),from_bits(u,c,l,x,on))
def from_long(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_long(u,c,l,x,on),from_wide(u,c,l,x,on))
def from_keys(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_keys(u,c,l,x,on),from_long(u,c,l,x,on))
def from_cells(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool) -> S.Value: S.binary(S.And{},S.Exact{},c_cells(u,c,l,x,on),from_keys(u,c,l,x,on))

def is_bit(a: S.Atom) -> Bool:
  match a:
    case S.Bit{b}: True{}
    case _: False{}

def words_split(+a: S.Atom, +b: S.Value, +ok: Holds(S.binary(S.And{},S.Exact{},S.Good{a},b)), +plain: On(Bool.not(is_bit(a)))) -> Both(Holds(S.Good{a}),Holds(b)):
  match a b:
    case S.Word{0n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Fault{}),ok))
    case S.Word{0n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Bit{i}}),ok))
    case S.Word{0n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Word{0n}}),ok))
    case S.Word{0n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Word{1n+j}}),ok))
    case S.Word{0n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Word{0n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Word{0n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Word{0n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Word{0n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Power{i}}),ok))
    case S.Word{0n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Flags{i}}),ok))
    case S.Word{0n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Int{i,j}}),ok))
    case S.Word{0n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Float{i,j}}),ok))
    case S.Word{0n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.View{i,j,h}}),ok))
    case S.Word{0n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Pair{i,j}}),ok))
    case S.Word{0n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Buffer{i,j}}),ok))
    case S.Word{0n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Table{i}}),ok))
    case S.Word{0n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Row{i}}),ok))
    case S.Word{0n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.PendingRow{i}}),ok))
    case S.Word{0n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.EmptyRecord{}}),ok))
    case S.Word{0n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Word{0n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{0n}},S.Good{S.Field{i,j,h}}),ok))
    case S.Word{1n+m} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Fault{}),ok))
    case S.Word{1n+m} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Bit{i}}),ok))
    case S.Word{1n+m} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Word{0n}}),ok))
    case S.Word{1n+m} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Word{1n+j}}),ok))
    case S.Word{1n+m} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Word{1n+m} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Word{1n+m} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Word{1n+m} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Word{1n+m} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Power{i}}),ok))
    case S.Word{1n+m} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Flags{i}}),ok))
    case S.Word{1n+m} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Int{i,j}}),ok))
    case S.Word{1n+m} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Float{i,j}}),ok))
    case S.Word{1n+m} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.View{i,j,h}}),ok))
    case S.Word{1n+m} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Pair{i,j}}),ok))
    case S.Word{1n+m} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Buffer{i,j}}),ok))
    case S.Word{1n+m} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Table{i}}),ok))
    case S.Word{1n+m} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Row{i}}),ok))
    case S.Word{1n+m} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.PendingRow{i}}),ok))
    case S.Word{1n+m} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.EmptyRecord{}}),ok))
    case S.Word{1n+m} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Word{1n+m}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Word{1n+m}},S.Good{S.Field{i,j,h}}),ok))
    case S.Limit{True{},0n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Fault{}),ok))
    case S.Limit{True{},0n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Bit{i}}),ok))
    case S.Limit{True{},0n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Word{0n}}),ok))
    case S.Limit{True{},0n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Word{1n+j}}),ok))
    case S.Limit{True{},0n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Limit{True{},0n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Limit{True{},0n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Limit{True{},0n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Limit{True{},0n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Power{i}}),ok))
    case S.Limit{True{},0n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Flags{i}}),ok))
    case S.Limit{True{},0n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Int{i,j}}),ok))
    case S.Limit{True{},0n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Float{i,j}}),ok))
    case S.Limit{True{},0n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.View{i,j,h}}),ok))
    case S.Limit{True{},0n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Pair{i,j}}),ok))
    case S.Limit{True{},0n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Buffer{i,j}}),ok))
    case S.Limit{True{},0n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Table{i}}),ok))
    case S.Limit{True{},0n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Row{i}}),ok))
    case S.Limit{True{},0n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.PendingRow{i}}),ok))
    case S.Limit{True{},0n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.EmptyRecord{}}),ok))
    case S.Limit{True{},0n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},0n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},0n}},S.Good{S.Field{i,j,h}}),ok))
    case S.Limit{True{},1n+m} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Fault{}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Bit{i}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Word{0n}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Word{1n+j}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Power{i}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Flags{i}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Int{i,j}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Float{i,j}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.View{i,j,h}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Pair{i,j}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Buffer{i,j}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Table{i}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Row{i}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.PendingRow{i}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.EmptyRecord{}}),ok))
    case S.Limit{True{},1n+m} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{True{},1n+m}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{True{},1n+m}},S.Good{S.Field{i,j,h}}),ok))
    case S.Limit{False{},0n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Fault{}),ok))
    case S.Limit{False{},0n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Bit{i}}),ok))
    case S.Limit{False{},0n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Word{0n}}),ok))
    case S.Limit{False{},0n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Word{1n+j}}),ok))
    case S.Limit{False{},0n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Limit{False{},0n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Limit{False{},0n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Limit{False{},0n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Limit{False{},0n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Power{i}}),ok))
    case S.Limit{False{},0n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Flags{i}}),ok))
    case S.Limit{False{},0n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Int{i,j}}),ok))
    case S.Limit{False{},0n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Float{i,j}}),ok))
    case S.Limit{False{},0n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.View{i,j,h}}),ok))
    case S.Limit{False{},0n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Pair{i,j}}),ok))
    case S.Limit{False{},0n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Buffer{i,j}}),ok))
    case S.Limit{False{},0n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Table{i}}),ok))
    case S.Limit{False{},0n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Row{i}}),ok))
    case S.Limit{False{},0n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.PendingRow{i}}),ok))
    case S.Limit{False{},0n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.EmptyRecord{}}),ok))
    case S.Limit{False{},0n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},0n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},0n}},S.Good{S.Field{i,j,h}}),ok))
    case S.Limit{False{},1n+m} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Fault{}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Bit{i}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Word{0n}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Word{1n+j}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Power{i}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Flags{i}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Int{i,j}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Float{i,j}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.View{i,j,h}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Pair{i,j}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Buffer{i,j}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Table{i}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Row{i}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.PendingRow{i}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.EmptyRecord{}}),ok))
    case S.Limit{False{},1n+m} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Limit{False{},1n+m}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Limit{False{},1n+m}},S.Good{S.Field{i,j,h}}),ok))
    case S.Power{+n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Fault{}),ok))
    case S.Power{+n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Bit{i}}),ok))
    case S.Power{+n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Word{0n}}),ok))
    case S.Power{+n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Word{1n+j}}),ok))
    case S.Power{+n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Power{+n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Power{+n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Power{+n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Power{+n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Power{i}}),ok))
    case S.Power{+n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Flags{i}}),ok))
    case S.Power{+n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Int{i,j}}),ok))
    case S.Power{+n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Float{i,j}}),ok))
    case S.Power{+n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.View{i,j,h}}),ok))
    case S.Power{+n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Pair{i,j}}),ok))
    case S.Power{+n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Buffer{i,j}}),ok))
    case S.Power{+n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Table{i}}),ok))
    case S.Power{+n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Row{i}}),ok))
    case S.Power{+n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.PendingRow{i}}),ok))
    case S.Power{+n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.EmptyRecord{}}),ok))
    case S.Power{+n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Power{n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Power{n}},S.Good{S.Field{i,j,h}}),ok))
    case S.Flags{+n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Fault{}),ok))
    case S.Flags{+n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Bit{i}}),ok))
    case S.Flags{+n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Word{0n}}),ok))
    case S.Flags{+n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Word{1n+j}}),ok))
    case S.Flags{+n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Flags{+n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Flags{+n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Flags{+n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Flags{+n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Power{i}}),ok))
    case S.Flags{+n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Flags{i}}),ok))
    case S.Flags{+n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Int{i,j}}),ok))
    case S.Flags{+n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Float{i,j}}),ok))
    case S.Flags{+n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.View{i,j,h}}),ok))
    case S.Flags{+n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Pair{i,j}}),ok))
    case S.Flags{+n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Buffer{i,j}}),ok))
    case S.Flags{+n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Table{i}}),ok))
    case S.Flags{+n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Row{i}}),ok))
    case S.Flags{+n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.PendingRow{i}}),ok))
    case S.Flags{+n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.EmptyRecord{}}),ok))
    case S.Flags{+n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Flags{n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Flags{n}},S.Good{S.Field{i,j,h}}),ok))
    case S.Int{+n,+m} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Fault{}),ok))
    case S.Int{+n,+m} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Bit{i}}),ok))
    case S.Int{+n,+m} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Word{0n}}),ok))
    case S.Int{+n,+m} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Word{1n+j}}),ok))
    case S.Int{+n,+m} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Int{+n,+m} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Int{+n,+m} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Int{+n,+m} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Int{+n,+m} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Power{i}}),ok))
    case S.Int{+n,+m} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Flags{i}}),ok))
    case S.Int{+n,+m} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Int{i,j}}),ok))
    case S.Int{+n,+m} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Float{i,j}}),ok))
    case S.Int{+n,+m} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.View{i,j,h}}),ok))
    case S.Int{+n,+m} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Pair{i,j}}),ok))
    case S.Int{+n,+m} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Buffer{i,j}}),ok))
    case S.Int{+n,+m} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Table{i}}),ok))
    case S.Int{+n,+m} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Row{i}}),ok))
    case S.Int{+n,+m} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.PendingRow{i}}),ok))
    case S.Int{+n,+m} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.EmptyRecord{}}),ok))
    case S.Int{+n,+m} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Int{n,m}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Int{n,m}},S.Good{S.Field{i,j,h}}),ok))
    case S.Float{+n,+m} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Fault{}),ok))
    case S.Float{+n,+m} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Bit{i}}),ok))
    case S.Float{+n,+m} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Word{0n}}),ok))
    case S.Float{+n,+m} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Word{1n+j}}),ok))
    case S.Float{+n,+m} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Float{+n,+m} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Float{+n,+m} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Float{+n,+m} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Float{+n,+m} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Power{i}}),ok))
    case S.Float{+n,+m} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Flags{i}}),ok))
    case S.Float{+n,+m} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Int{i,j}}),ok))
    case S.Float{+n,+m} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Float{i,j}}),ok))
    case S.Float{+n,+m} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.View{i,j,h}}),ok))
    case S.Float{+n,+m} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Pair{i,j}}),ok))
    case S.Float{+n,+m} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Buffer{i,j}}),ok))
    case S.Float{+n,+m} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Table{i}}),ok))
    case S.Float{+n,+m} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Row{i}}),ok))
    case S.Float{+n,+m} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.PendingRow{i}}),ok))
    case S.Float{+n,+m} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.EmptyRecord{}}),ok))
    case S.Float{+n,+m} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Float{n,m}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Float{n,m}},S.Good{S.Field{i,j,h}}),ok))
    case S.View{+n,+m,+k} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Fault{}),ok))
    case S.View{+n,+m,+k} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Bit{i}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Word{0n}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Word{1n+j}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Limit{True{},0n}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Limit{False{},0n}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Power{i}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Flags{i}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Int{i,j}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Float{i,j}}),ok))
    case S.View{+n,+m,+k} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.View{i,j,h}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Pair{i,j}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Buffer{i,j}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Table{i}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Row{i}}),ok))
    case S.View{+n,+m,+k} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.PendingRow{i}}),ok))
    case S.View{+n,+m,+k} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.EmptyRecord{}}),ok))
    case S.View{+n,+m,+k} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.View{n,m,k}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.View{n,m,k}},S.Good{S.Field{i,j,h}}),ok))
    case S.Pair{+n,+m} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Fault{}),ok))
    case S.Pair{+n,+m} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Bit{i}}),ok))
    case S.Pair{+n,+m} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Word{0n}}),ok))
    case S.Pair{+n,+m} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Word{1n+j}}),ok))
    case S.Pair{+n,+m} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Pair{+n,+m} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Pair{+n,+m} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Pair{+n,+m} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Pair{+n,+m} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Power{i}}),ok))
    case S.Pair{+n,+m} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Flags{i}}),ok))
    case S.Pair{+n,+m} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Int{i,j}}),ok))
    case S.Pair{+n,+m} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Float{i,j}}),ok))
    case S.Pair{+n,+m} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.View{i,j,h}}),ok))
    case S.Pair{+n,+m} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Pair{i,j}}),ok))
    case S.Pair{+n,+m} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Buffer{i,j}}),ok))
    case S.Pair{+n,+m} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Table{i}}),ok))
    case S.Pair{+n,+m} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Row{i}}),ok))
    case S.Pair{+n,+m} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.PendingRow{i}}),ok))
    case S.Pair{+n,+m} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.EmptyRecord{}}),ok))
    case S.Pair{+n,+m} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Pair{n,m}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Pair{n,m}},S.Good{S.Field{i,j,h}}),ok))
    case S.Buffer{+n,+m} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Fault{}),ok))
    case S.Buffer{+n,+m} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Bit{i}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Word{0n}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Word{1n+j}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Power{i}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Flags{i}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Int{i,j}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Float{i,j}}),ok))
    case S.Buffer{+n,+m} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.View{i,j,h}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Pair{i,j}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Buffer{i,j}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Table{i}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Row{i}}),ok))
    case S.Buffer{+n,+m} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.PendingRow{i}}),ok))
    case S.Buffer{+n,+m} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.EmptyRecord{}}),ok))
    case S.Buffer{+n,+m} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Buffer{n,m}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Buffer{n,m}},S.Good{S.Field{i,j,h}}),ok))
    case S.Table{+n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Fault{}),ok))
    case S.Table{+n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Bit{i}}),ok))
    case S.Table{+n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Word{0n}}),ok))
    case S.Table{+n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Word{1n+j}}),ok))
    case S.Table{+n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Table{+n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Table{+n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Table{+n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Table{+n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Power{i}}),ok))
    case S.Table{+n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Flags{i}}),ok))
    case S.Table{+n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Int{i,j}}),ok))
    case S.Table{+n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Float{i,j}}),ok))
    case S.Table{+n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.View{i,j,h}}),ok))
    case S.Table{+n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Pair{i,j}}),ok))
    case S.Table{+n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Buffer{i,j}}),ok))
    case S.Table{+n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Table{i}}),ok))
    case S.Table{+n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Row{i}}),ok))
    case S.Table{+n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.PendingRow{i}}),ok))
    case S.Table{+n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.EmptyRecord{}}),ok))
    case S.Table{+n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Table{n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Table{n}},S.Good{S.Field{i,j,h}}),ok))
    case S.Row{+n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Fault{}),ok))
    case S.Row{+n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Bit{i}}),ok))
    case S.Row{+n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Word{0n}}),ok))
    case S.Row{+n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Word{1n+j}}),ok))
    case S.Row{+n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Row{+n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Row{+n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Row{+n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Row{+n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Power{i}}),ok))
    case S.Row{+n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Flags{i}}),ok))
    case S.Row{+n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Int{i,j}}),ok))
    case S.Row{+n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Float{i,j}}),ok))
    case S.Row{+n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.View{i,j,h}}),ok))
    case S.Row{+n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Pair{i,j}}),ok))
    case S.Row{+n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Buffer{i,j}}),ok))
    case S.Row{+n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Table{i}}),ok))
    case S.Row{+n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Row{i}}),ok))
    case S.Row{+n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.PendingRow{i}}),ok))
    case S.Row{+n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.EmptyRecord{}}),ok))
    case S.Row{+n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Row{n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Row{n}},S.Good{S.Field{i,j,h}}),ok))
    case S.PendingRow{+n} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Fault{}),ok))
    case S.PendingRow{+n} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Bit{i}}),ok))
    case S.PendingRow{+n} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Word{0n}}),ok))
    case S.PendingRow{+n} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Word{1n+j}}),ok))
    case S.PendingRow{+n} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Limit{True{},0n}}),ok))
    case S.PendingRow{+n} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.PendingRow{+n} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Limit{False{},0n}}),ok))
    case S.PendingRow{+n} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.PendingRow{+n} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Power{i}}),ok))
    case S.PendingRow{+n} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Flags{i}}),ok))
    case S.PendingRow{+n} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Int{i,j}}),ok))
    case S.PendingRow{+n} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Float{i,j}}),ok))
    case S.PendingRow{+n} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.View{i,j,h}}),ok))
    case S.PendingRow{+n} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Pair{i,j}}),ok))
    case S.PendingRow{+n} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Buffer{i,j}}),ok))
    case S.PendingRow{+n} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Table{i}}),ok))
    case S.PendingRow{+n} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Row{i}}),ok))
    case S.PendingRow{+n} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.PendingRow{i}}),ok))
    case S.PendingRow{+n} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.EmptyRecord{}}),ok))
    case S.PendingRow{+n} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.PendingRow{n}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.PendingRow{n}},S.Good{S.Field{i,j,h}}),ok))
    case S.EmptyRecord{} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Fault{}),ok))
    case S.EmptyRecord{} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Bit{i}}),ok))
    case S.EmptyRecord{} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Word{0n}}),ok))
    case S.EmptyRecord{} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Word{1n+j}}),ok))
    case S.EmptyRecord{} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Limit{True{},0n}}),ok))
    case S.EmptyRecord{} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.EmptyRecord{} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Limit{False{},0n}}),ok))
    case S.EmptyRecord{} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.EmptyRecord{} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Power{i}}),ok))
    case S.EmptyRecord{} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Flags{i}}),ok))
    case S.EmptyRecord{} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Int{i,j}}),ok))
    case S.EmptyRecord{} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Float{i,j}}),ok))
    case S.EmptyRecord{} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.View{i,j,h}}),ok))
    case S.EmptyRecord{} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Pair{i,j}}),ok))
    case S.EmptyRecord{} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Buffer{i,j}}),ok))
    case S.EmptyRecord{} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Table{i}}),ok))
    case S.EmptyRecord{} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Row{i}}),ok))
    case S.EmptyRecord{} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.PendingRow{i}}),ok))
    case S.EmptyRecord{} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.EmptyRecord{}}),ok))
    case S.EmptyRecord{} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.EmptyRecord{}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.EmptyRecord{}},S.Good{S.Field{i,j,h}}),ok))
    case S.Field{+n,+m,+k} S.Fault{}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Fault{})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Fault{}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Bit{+i}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Bit{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Bit{i}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Word{0n}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Word{0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Word{0n}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Word{1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Word{1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Word{1n+j}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Limit{True{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Limit{True{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Limit{True{},0n}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Limit{True{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Limit{True{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Limit{True{},1n+j}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Limit{False{},0n}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Limit{False{},0n}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Limit{False{},0n}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Limit{False{},1n+j}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Limit{False{},1n+j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Limit{False{},1n+j}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Power{+i}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Power{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Power{i}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Flags{+i}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Flags{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Flags{i}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Int{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Int{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Int{i,j}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Float{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Float{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Float{i,j}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.View{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.View{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.View{i,j,h}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Pair{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Pair{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Pair{i,j}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Buffer{+i,+j}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Buffer{i,j}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Buffer{i,j}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Table{+i}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Table{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Table{i}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Row{+i}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Row{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Row{i}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.PendingRow{+i}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.PendingRow{i}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.PendingRow{i}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.EmptyRecord{}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.EmptyRecord{}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.EmptyRecord{}}),ok))
    case S.Field{+n,+m,+k} S.Good{S.Field{+i,+j,+h}}: Empty.absurd(Both(Holds(S.Good{S.Field{n,m,k}}),Holds(S.Good{S.Field{i,j,h}})),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Field{n,m,k}},S.Good{S.Field{i,j,h}}),ok))
    case S.Bit{+n} b: Empty.absurd(Both(Holds(S.Good{S.Bit{n}}),Holds(b)),T.yes(S.bit(False{}),%plain : {S.bit(False{}) == S.bit(_) : S.Value} {==}))

def split(+a: S.Value, +b: S.Value, +ok: Holds(S.binary(S.And{},S.Exact{},a,b))) -> Both(Holds(a),Holds(b)):
  match a:
    case S.Fault{}: Empty.absurd(Both(Holds(S.Fault{}),Holds(b)),T.yes(S.binary(S.And{},S.Exact{},S.Fault{},b),ok))
    case S.Good{S.Bit{True{}}}: ({==},ok)
    case S.Good{S.Bit{False{}}}: Empty.absurd(Both(Holds(S.Good{S.Bit{False{}}}),Holds(b)),T.yes(S.binary(S.And{},S.Exact{},S.Good{S.Bit{False{}}},b),ok))
    case S.Good{S.Word{0n}}: words_split(S.Word{0n},b,ok,{==})
    case S.Good{S.Word{1n+m}}: words_split(S.Word{1n+m},b,ok,{==})
    case S.Good{S.Limit{True{},0n}}: words_split(S.Limit{True{},0n},b,ok,{==})
    case S.Good{S.Limit{True{},1n+m}}: words_split(S.Limit{True{},1n+m},b,ok,{==})
    case S.Good{S.Limit{False{},0n}}: words_split(S.Limit{False{},0n},b,ok,{==})
    case S.Good{S.Limit{False{},1n+m}}: words_split(S.Limit{False{},1n+m},b,ok,{==})
    case S.Good{S.Power{+n}}: words_split(S.Power{n},b,ok,{==})
    case S.Good{S.Flags{+n}}: words_split(S.Flags{n},b,ok,{==})
    case S.Good{S.Int{+n,+m}}: words_split(S.Int{n,m},b,ok,{==})
    case S.Good{S.Float{+n,+m}}: words_split(S.Float{n,m},b,ok,{==})
    case S.Good{S.View{+n,+m,+k}}: words_split(S.View{n,m,k},b,ok,{==})
    case S.Good{S.Pair{+n,+m}}: words_split(S.Pair{n,m},b,ok,{==})
    case S.Good{S.Buffer{+n,+m}}: words_split(S.Buffer{n,m},b,ok,{==})
    case S.Good{S.Table{+n}}: words_split(S.Table{n},b,ok,{==})
    case S.Good{S.Row{+n}}: words_split(S.Row{n},b,ok,{==})
    case S.Good{S.PendingRow{+n}}: words_split(S.PendingRow{n},b,ok,{==})
    case S.Good{S.EmptyRecord{}}: words_split(S.EmptyRecord{},b,ok,{==})
    case S.Good{S.Field{+n,+m,+k}}: words_split(S.Field{n,m,k},b,ok,{==})

def truth(+b: Bool, +ok: Holds(S.bit(b))) -> On(b):
  match b:
    case True{}: {==}
    case False{}: Empty.absurd(On(False{}),T.yes(S.bit(False{}),ok))

def left(+a: S.Value, +b: S.Value, +p: Both(Holds(a),Holds(b))) -> Holds(a):
  match p:
    case (x,y): x

def right(+a: S.Value, +b: S.Value, +p: Both(Holds(a),Holds(b))) -> Holds(b):
  match p:
    case (x,y): y

def denied(+v: S.Value, +ok: Holds(S.invert(v))) -> {v == S.bit(False{}) : S.Value}:
  match v:
    case S.Good{S.Bit{False{}}}: {==}
    case S.Good{S.Bit{True{}}}: Empty.absurd({S.bit(True{}) == S.bit(False{}) : S.Value},T.yes(S.bit(False{}),ok))
    case S.Fault{}: Empty.absurd({S.Fault{} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Word{0n}}: Empty.absurd({S.Good{S.Word{0n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Word{1n+m}}: Empty.absurd({S.Good{S.Word{1n+m}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Limit{True{},0n}}: Empty.absurd({S.Good{S.Limit{True{},0n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Limit{True{},1n+m}}: Empty.absurd({S.Good{S.Limit{True{},1n+m}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Limit{False{},0n}}: Empty.absurd({S.Good{S.Limit{False{},0n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Limit{False{},1n+m}}: Empty.absurd({S.Good{S.Limit{False{},1n+m}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Power{+n}}: Empty.absurd({S.Good{S.Power{n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Flags{+n}}: Empty.absurd({S.Good{S.Flags{n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Int{+n,+m}}: Empty.absurd({S.Good{S.Int{n,m}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Float{+n,+m}}: Empty.absurd({S.Good{S.Float{n,m}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.View{+n,+m,+k}}: Empty.absurd({S.Good{S.View{n,m,k}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Pair{+n,+m}}: Empty.absurd({S.Good{S.Pair{n,m}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Buffer{+n,+m}}: Empty.absurd({S.Good{S.Buffer{n,m}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Table{+n}}: Empty.absurd({S.Good{S.Table{n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Row{+n}}: Empty.absurd({S.Good{S.Row{n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.PendingRow{+n}}: Empty.absurd({S.Good{S.PendingRow{n}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.EmptyRecord{}}: Empty.absurd({S.Good{S.EmptyRecord{}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))
    case S.Good{S.Field{+n,+m,+k}}: Empty.absurd({S.Good{S.Field{n,m,k}} == S.bit(False{}) : S.Value},T.yes(S.Fault{},ok))

def either(+a: Bool, +b: Bool, +ok: Holds(S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)))) -> On(Bool.or(a,b)):
  match a:
    case True{}: {==}
    case False{}: truth(b,ok)

def also(+a: Bool, +b: Bool, +ok: On(b)) -> On(Bool.or(a,b)):
  match a:
    case True{}: {==}
    case False{}: ok

def asked(+a: Bool, +b: Bool, +v: S.Value, +e: On(Bool.and(a,b)), +ok: Holds(S.binary(S.Or{},S.Exact{},S.invert(S.binary(S.And{},S.Exact{},S.bit(a),S.bit(b))),v))) -> Holds(v):
  match a b:
    case True{} True{}: ok
    case True{} False{}: Empty.absurd(Holds(v),T.yes(S.bit(False{}),%e : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case False{} b: Empty.absurd(Holds(v),T.yes(S.bit(False{}),%e : {S.bit(False{}) == S.bit(_) : S.Value} {==}))

def slot_ok(+c: D.Fixed, +l: D.Life, +s: Nat, +inside: On(Nat.is_lt(s,S.rows(D.places(c)))),
            +ok: Holds(slot_held(S.length(S.table(D.slots(l))),S.widen32(S.apply(~S.column,S.table(D.places(c)),S.apply(~S.pair,S.word(s),S.word(0n))))))) ->
  Y.Slotted(l,Y.place_at(c,s)):
  +i = Y.place_at(c,s)
  either(Bool.not(Y.at_least_zero(i)),Nat.is_lt(P.group(i),S.rows(D.slots(l))),
    %Equal.sym(S.Value,S.word(D.at(D.places(c),s,0n)),S.apply(~S.column,S.table(D.places(c)),S.apply(~S.pair,S.word(s),S.word(0n))),A.read_in(D.places(c),s,0n,inside)) :
      Holds(slot_held(S.length(S.table(D.slots(l))),S.widen32(_)))
    ok)

def placed_ok(+c: D.Fixed, +l: D.Life, +s: Nat, +e: On(Y.in_places(c,s)), +ok: Holds(symbol_held(S.table(D.places(c)),S.length(S.table(D.slots(l))),S.word(s)))) ->
  Y.Placed(c,l,s):
  +far = slot_held(S.length(S.table(D.slots(l))),S.widen32(S.apply(~S.column,S.table(D.places(c)),S.apply(~S.pair,S.word(s),S.word(0n)))))
  +there = S.binary(S.Lt{},S.Exact{},S.word(s),S.length(S.table(D.places(c))))
  +both : Holds(S.binary(S.And{},S.Exact{},there,far)) = asked(Y.at_least_zero(s),Cmp.is_lt(D.signed(s,S.rows(D.places(c)))),S.binary(S.And{},S.Exact{},there,far),e,ok)
  +a : Holds(there) = left(there,far,split(there,far,both))
  +b : Holds(far) = right(there,far,split(there,far,both))
  +a : On(Nat.is_lt(s,S.rows(D.places(c)))) = truth(Nat.is_lt(s,S.rows(D.places(c))),a)
  (a,slot_ok(c,l,s,a,b))

def word_there(+l: D.Life, +x: Nat, +k: Nat, +inside: On(Nat.is_lt(x,S.rows(D.cells(l))))) -> {field(l,x,k) == S.word(D.at(D.cells(l),x,k)) : S.Value}:
  Equal.sym(S.Value,S.word(D.at(D.cells(l),x,k)),field(l,x,k),A.read_in(D.cells(l),x,k,inside))

def symbol_ok(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +inside: On(Nat.is_lt(x,S.rows(D.cells(l)))), +ok: Holds(c_symbol(u,c,l,x,on))) -> Y.Symbol(c,l,x):
  e => placed_ok(c,l,D.symbol(l,x),e,%word_there(l,x,0n,inside) : Holds(symbol_held(S.table(D.places(c)),S.length(S.table(D.slots(l))),S.widen32(_))) ok)

def every(+a: Bool, +b: Bool, +x: On(a), +y: On(b)) -> On(Bool.and(a,b)):
  %Equal.sym(Bool,a,True{},x) : On(Bool.and(_,b))
  y

def frame_when(+b: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat,
               +ok: Holds(S.binary(S.Or{},S.Exact{},S.bit(Bool.not(b)),S.binary(S.And{},S.Exact{},S.bit(Nat.is_lt(i,S.rows(xs))),
                 S.calculate(S.Plus{},True{},S.Exact{},S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(95n))),S.word(1n)))))) ->
  On(Bool.or(Bool.not(b),Bool.and(Nat.is_lt(i,S.rows(xs)),S.safe(S.Plus{},63n,D.at(xs,i,95n),1n)))):
  match b:
    case False{}: {==}
    case True{}:
      +got = S.apply(~S.column,S.table(xs),S.apply(~S.pair,S.word(i),S.word(95n)))
      +here = S.bit(Nat.is_lt(i,S.rows(xs)))
      +more = S.calculate(S.Plus{},True{},S.Exact{},got,S.word(1n))
      +a : On(Nat.is_lt(i,S.rows(xs))) = truth(Nat.is_lt(i,S.rows(xs)),left(here,more,split(here,more,ok)))
      +b : Holds(more) = right(here,more,split(here,more,ok))
      +b : On(S.safe(S.Plus{},63n,D.at(xs,i,95n),1n)) = truth(S.safe(S.Plus{},63n,D.at(xs,i,95n),1n),
        %Equal.sym(S.Value,S.word(D.at(xs,i,95n)),got,A.read_in(xs,i,95n,a)) : Holds(S.calculate(S.Plus{},True{},S.Exact{},_,S.word(1n))) b)
      every(Nat.is_lt(i,S.rows(xs)),S.safe(S.Plus{},63n,D.at(xs,i,95n),1n),a,b)

def low_ok(+i: Nat, +ok: Holds(low_half(S.word(i)))) -> On(S.fits32(S.word(i))):
  +same = Nat.is_eq(B.extend(31n,32n,B.low(32n,i)),i)
  also(Bool.not(Z.high(31n,i)),same,truth(same,ok))

def again_ok(+n: Nat, +one: On(S.safe(S.Plus{},63n,n,1n)), +ok: Holds(S.calculate(S.Plus{},True{},S.Exact{},S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)),S.word(1n)))) ->
  On(S.safe(S.Plus{},63n,D.more(n),1n)):
  truth(S.safe(S.Plus{},63n,D.more(n),1n),
    %Equal.sym(S.Value,S.word(D.more(n)),S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)),A.next_in(n,one)) : Holds(S.calculate(S.Plus{},True{},S.Exact{},_,S.word(1n))) ok)

def raised_ok(+b: Bool, +n: Nat, +one: On(S.safe(S.Plus{},63n,n,1n)), +two: On(S.safe(S.Plus{},63n,D.more(n),1n))) -> On(S.safe(S.Plus{},63n,D.raised(b,n),1n)):
  match b:
    case True{}: two
    case False{}: one

# A count that is at least one can go down.
def fewer_when(+high: Bool, +n: Nat, +ok: On(Cmp.is_ge(Z.order(high,False{},n,1n)))) -> {S.debit(S.Exact{},high,n,1n) == S.word(D.fewer(n)) : S.Value}:
  match high n:
    case True{} n: Empty.absurd({S.debit(S.Exact{},True{},n,1n) == S.word(D.fewer(n)) : S.Value},T.yes(S.bit(False{}),%ok : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case False{} 0n: Empty.absurd({S.debit(S.Exact{},False{},0n,1n) == S.word(D.fewer(0n)) : S.Value},T.yes(S.bit(False{}),%ok : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case False{} 1n+0n: {==}
    case False{} 1n+1n+n: {==}

def key_there(+c: D.Fixed, +x: Nat, +inside: On(Nat.is_lt(x,S.rows(D.keys(c))))) ->
  {S.apply(~S.column,S.table(D.keys(c)),S.apply(~S.pair,S.word(x),S.word(5n))) == S.word(D.at(D.keys(c),x,5n)) : S.Value}:
  %Equal.sym(Bool,Nat.is_lt(x,S.rows(D.keys(c))),True{},inside) : {S.within(_,S.word(D.at(D.keys(c),x,5n))) == S.word(D.at(D.keys(c),x,5n)) : S.Value}
  {==}

def down_ok(+b: Bool, +a: Bool, +n: Nat, +was: On(V.differs(a,False{})),
            +down: Holds(S.binary(S.Or{},S.Exact{},S.invert(S.bit(b)),S.binary(S.Or{},S.Exact{},S.invert(S.bit(a)),S.binary(S.SignedGe{},S.Exact{},S.word(n),S.word(1n)))))) -> Y.Countable(False{},b,n):
  match b a:
    case True{} True{}: fewer_when(Z.high(63n,n),n,truth(Cmp.is_ge(Z.order(Z.high(63n,n),False{},n,1n)),down))
    case True{} False{}: Empty.absurd(Y.Countable(False{},True{},n),T.yes(S.bit(False{}),%was : {S.bit(False{}) == S.bit(_) : S.Value} {==}))
    case False{} a: Unit{}

def count_ok(+on: Bool, +b: Bool, +a: Bool, +n: Nat, +yes: On(V.differs(a,on)), +up: Holds(S.binary(S.Or{},S.Exact{},S.bit(Bool.not(on)),S.bit(S.safe(S.Plus{},63n,n,1n)))),
             +down: Holds(S.binary(S.Or{},S.Exact{},S.bit(on),S.binary(S.Or{},S.Exact{},S.invert(S.bit(b)),S.binary(S.Or{},S.Exact{},S.invert(S.bit(a)),S.binary(S.SignedGe{},S.Exact{},S.word(n),S.word(1n))))))) -> Y.Countable(on,b,n):
  match on:
    case True{}: truth(S.safe(S.Plus{},63n,n,1n),up)
    case False{}: down_ok(b,a,n,yes,down)

def rest_0(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_cells(u,c,l,x,on)): ok
def rest_1(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_keys(u,c,l,x,on)): right(c_cells(u,c,l,x,on),from_keys(u,c,l,x,on),split(c_cells(u,c,l,x,on),from_keys(u,c,l,x,on),rest_0(u,c,l,x,on,ok)))
def rest_2(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_long(u,c,l,x,on)): right(c_keys(u,c,l,x,on),from_long(u,c,l,x,on),split(c_keys(u,c,l,x,on),from_long(u,c,l,x,on),rest_1(u,c,l,x,on,ok)))
def rest_3(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_wide(u,c,l,x,on)): right(c_long(u,c,l,x,on),from_wide(u,c,l,x,on),split(c_long(u,c,l,x,on),from_wide(u,c,l,x,on),rest_2(u,c,l,x,on,ok)))
def rest_4(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_bits(u,c,l,x,on)): right(c_wide(u,c,l,x,on),from_bits(u,c,l,x,on),split(c_wide(u,c,l,x,on),from_bits(u,c,l,x,on),rest_3(u,c,l,x,on,ok)))
def rest_5(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_words(u,c,l,x,on)): right(c_bits(u,c,l,x,on),from_words(u,c,l,x,on),split(c_bits(u,c,l,x,on),from_words(u,c,l,x,on),rest_4(u,c,l,x,on,ok)))
def rest_6(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_holding(u,c,l,x,on)): right(c_words(u,c,l,x,on),from_holding(u,c,l,x,on),split(c_words(u,c,l,x,on),from_holding(u,c,l,x,on),rest_5(u,c,l,x,on,ok)))
def rest_7(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_groups(u,c,l,x,on)): right(c_holding(u,c,l,x,on),from_groups(u,c,l,x,on),split(c_holding(u,c,l,x,on),from_groups(u,c,l,x,on),rest_6(u,c,l,x,on,ok)))
def rest_8(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_local(u,c,l,x,on)): right(c_groups(u,c,l,x,on),from_local(u,c,l,x,on),split(c_groups(u,c,l,x,on),from_local(u,c,l,x,on),rest_7(u,c,l,x,on,ok)))
def rest_9(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_nearby(u,c,l,x,on)): right(c_local(u,c,l,x,on),from_nearby(u,c,l,x,on),split(c_local(u,c,l,x,on),from_nearby(u,c,l,x,on),rest_8(u,c,l,x,on,ok)))
def rest_10(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_holder(u,c,l,x,on)): right(c_nearby(u,c,l,x,on),from_holder(u,c,l,x,on),split(c_nearby(u,c,l,x,on),from_holder(u,c,l,x,on),rest_9(u,c,l,x,on,ok)))
def rest_11(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_symbol(u,c,l,x,on)): right(c_holder(u,c,l,x,on),from_symbol(u,c,l,x,on),split(c_holder(u,c,l,x,on),from_symbol(u,c,l,x,on),rest_10(u,c,l,x,on,ok)))
def rest_12(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_frame(u,c,l,x,on)): right(c_symbol(u,c,l,x,on),from_frame(u,c,l,x,on),split(c_symbol(u,c,l,x,on),from_frame(u,c,l,x,on),rest_11(u,c,l,x,on,ok)))
def rest_13(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_root(u,c,l,x,on)): right(c_frame(u,c,l,x,on),from_root(u,c,l,x,on),split(c_frame(u,c,l,x,on),from_root(u,c,l,x,on),rest_12(u,c,l,x,on,ok)))
def rest_14(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_low(u,c,l,x,on)): right(c_root(u,c,l,x,on),from_low(u,c,l,x,on),split(c_root(u,c,l,x,on),from_low(u,c,l,x,on),rest_13(u,c,l,x,on,ok)))
def rest_15(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_root_low(u,c,l,x,on)): right(c_low(u,c,l,x,on),from_root_low(u,c,l,x,on),split(c_low(u,c,l,x,on),from_root_low(u,c,l,x,on),rest_14(u,c,l,x,on,ok)))
def rest_16(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_mutated(u,c,l,x,on)): right(c_root_low(u,c,l,x,on),from_mutated(u,c,l,x,on),split(c_root_low(u,c,l,x,on),from_mutated(u,c,l,x,on),rest_15(u,c,l,x,on,ok)))
def rest_17(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_globals(u,c,l,x,on)): right(c_mutated(u,c,l,x,on),from_globals(u,c,l,x,on),split(c_mutated(u,c,l,x,on),from_globals(u,c,l,x,on),rest_16(u,c,l,x,on,ok)))
def rest_18(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_clock(u,c,l,x,on)): right(c_globals(u,c,l,x,on),from_clock(u,c,l,x,on),split(c_globals(u,c,l,x,on),from_clock(u,c,l,x,on),rest_17(u,c,l,x,on,ok)))
def rest_19(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_grown(u,c,l,x,on)): right(c_clock(u,c,l,x,on),from_grown(u,c,l,x,on),split(c_clock(u,c,l,x,on),from_grown(u,c,l,x,on),rest_18(u,c,l,x,on,ok)))
def rest_20(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_epoch(u,c,l,x,on)): right(c_grown(u,c,l,x,on),from_epoch(u,c,l,x,on),split(c_grown(u,c,l,x,on),from_epoch(u,c,l,x,on),rest_19(u,c,l,x,on,ok)))
def rest_21(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_again(u,c,l,x,on)): right(c_epoch(u,c,l,x,on),from_again(u,c,l,x,on),split(c_epoch(u,c,l,x,on),from_again(u,c,l,x,on),rest_20(u,c,l,x,on,ok)))
def rest_22(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(from_up(u,c,l,x,on)): right(c_again(u,c,l,x,on),from_up(u,c,l,x,on),split(c_again(u,c,l,x,on),from_up(u,c,l,x,on),rest_21(u,c,l,x,on,ok)))
def rest_23(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_down(u,c,l,x,on)): right(c_up(u,c,l,x,on),c_down(u,c,l,x,on),split(c_up(u,c,l,x,on),c_down(u,c,l,x,on),rest_22(u,c,l,x,on,ok)))
def h_cells(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_cells(u,c,l,x,on)): left(c_cells(u,c,l,x,on),from_keys(u,c,l,x,on),split(c_cells(u,c,l,x,on),from_keys(u,c,l,x,on),rest_0(u,c,l,x,on,ok)))
def h_keys(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_keys(u,c,l,x,on)): left(c_keys(u,c,l,x,on),from_long(u,c,l,x,on),split(c_keys(u,c,l,x,on),from_long(u,c,l,x,on),rest_1(u,c,l,x,on,ok)))
def h_long(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_long(u,c,l,x,on)): left(c_long(u,c,l,x,on),from_wide(u,c,l,x,on),split(c_long(u,c,l,x,on),from_wide(u,c,l,x,on),rest_2(u,c,l,x,on,ok)))
def h_wide(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_wide(u,c,l,x,on)): left(c_wide(u,c,l,x,on),from_bits(u,c,l,x,on),split(c_wide(u,c,l,x,on),from_bits(u,c,l,x,on),rest_3(u,c,l,x,on,ok)))
def h_bits(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_bits(u,c,l,x,on)): left(c_bits(u,c,l,x,on),from_words(u,c,l,x,on),split(c_bits(u,c,l,x,on),from_words(u,c,l,x,on),rest_4(u,c,l,x,on,ok)))
def h_words(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_words(u,c,l,x,on)): left(c_words(u,c,l,x,on),from_holding(u,c,l,x,on),split(c_words(u,c,l,x,on),from_holding(u,c,l,x,on),rest_5(u,c,l,x,on,ok)))
def h_holding(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_holding(u,c,l,x,on)): left(c_holding(u,c,l,x,on),from_groups(u,c,l,x,on),split(c_holding(u,c,l,x,on),from_groups(u,c,l,x,on),rest_6(u,c,l,x,on,ok)))
def h_groups(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_groups(u,c,l,x,on)): left(c_groups(u,c,l,x,on),from_local(u,c,l,x,on),split(c_groups(u,c,l,x,on),from_local(u,c,l,x,on),rest_7(u,c,l,x,on,ok)))
def h_local(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_local(u,c,l,x,on)): left(c_local(u,c,l,x,on),from_nearby(u,c,l,x,on),split(c_local(u,c,l,x,on),from_nearby(u,c,l,x,on),rest_8(u,c,l,x,on,ok)))
def h_nearby(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_nearby(u,c,l,x,on)): left(c_nearby(u,c,l,x,on),from_holder(u,c,l,x,on),split(c_nearby(u,c,l,x,on),from_holder(u,c,l,x,on),rest_9(u,c,l,x,on,ok)))
def h_holder(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_holder(u,c,l,x,on)): left(c_holder(u,c,l,x,on),from_symbol(u,c,l,x,on),split(c_holder(u,c,l,x,on),from_symbol(u,c,l,x,on),rest_10(u,c,l,x,on,ok)))
def h_symbol(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_symbol(u,c,l,x,on)): left(c_symbol(u,c,l,x,on),from_frame(u,c,l,x,on),split(c_symbol(u,c,l,x,on),from_frame(u,c,l,x,on),rest_11(u,c,l,x,on,ok)))
def h_frame(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_frame(u,c,l,x,on)): left(c_frame(u,c,l,x,on),from_root(u,c,l,x,on),split(c_frame(u,c,l,x,on),from_root(u,c,l,x,on),rest_12(u,c,l,x,on,ok)))
def h_root(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_root(u,c,l,x,on)): left(c_root(u,c,l,x,on),from_low(u,c,l,x,on),split(c_root(u,c,l,x,on),from_low(u,c,l,x,on),rest_13(u,c,l,x,on,ok)))
def h_low(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_low(u,c,l,x,on)): left(c_low(u,c,l,x,on),from_root_low(u,c,l,x,on),split(c_low(u,c,l,x,on),from_root_low(u,c,l,x,on),rest_14(u,c,l,x,on,ok)))
def h_root_low(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_root_low(u,c,l,x,on)): left(c_root_low(u,c,l,x,on),from_mutated(u,c,l,x,on),split(c_root_low(u,c,l,x,on),from_mutated(u,c,l,x,on),rest_15(u,c,l,x,on,ok)))
def h_mutated(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_mutated(u,c,l,x,on)): left(c_mutated(u,c,l,x,on),from_globals(u,c,l,x,on),split(c_mutated(u,c,l,x,on),from_globals(u,c,l,x,on),rest_16(u,c,l,x,on,ok)))
def h_globals(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_globals(u,c,l,x,on)): left(c_globals(u,c,l,x,on),from_clock(u,c,l,x,on),split(c_globals(u,c,l,x,on),from_clock(u,c,l,x,on),rest_17(u,c,l,x,on,ok)))
def h_clock(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_clock(u,c,l,x,on)): left(c_clock(u,c,l,x,on),from_grown(u,c,l,x,on),split(c_clock(u,c,l,x,on),from_grown(u,c,l,x,on),rest_18(u,c,l,x,on,ok)))
def h_grown(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_grown(u,c,l,x,on)): left(c_grown(u,c,l,x,on),from_epoch(u,c,l,x,on),split(c_grown(u,c,l,x,on),from_epoch(u,c,l,x,on),rest_19(u,c,l,x,on,ok)))
def h_epoch(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_epoch(u,c,l,x,on)): left(c_epoch(u,c,l,x,on),from_again(u,c,l,x,on),split(c_epoch(u,c,l,x,on),from_again(u,c,l,x,on),rest_20(u,c,l,x,on,ok)))
def h_again(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_again(u,c,l,x,on)): left(c_again(u,c,l,x,on),from_up(u,c,l,x,on),split(c_again(u,c,l,x,on),from_up(u,c,l,x,on),rest_21(u,c,l,x,on,ok)))
def h_up(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_up(u,c,l,x,on)): left(c_up(u,c,l,x,on),c_down(u,c,l,x,on),split(c_up(u,c,l,x,on),c_down(u,c,l,x,on),rest_22(u,c,l,x,on,ok)))
def h_down(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Holds(c_down(u,c,l,x,on)): rest_23(u,c,l,x,on,ok)

def in_cells(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> On(Nat.is_lt(x,S.rows(D.cells(l)))): truth(Nat.is_lt(x,S.rows(D.cells(l))),h_cells(u,c,l,x,on,ok))
def next_epoch(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> On(S.safe(S.Plus{},63n,D.epoch(l),1n)): truth(S.safe(S.Plus{},63n,D.epoch(l),1n),h_epoch(u,c,l,x,on,ok))

def root_there(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> K.Root(l,x):
  +i = K.root_of(l,x)
  every(Nat.is_lt(i,S.rows(D.roots(l))),S.fits32(S.word(i)),
    truth(Nat.is_lt(i,S.rows(D.roots(l))),%word_there(l,x,2n,in_cells(u,c,l,x,on,ok)) : Holds(S.binary(S.Lt{},S.Exact{},S.widen32(_),S.length(S.table(D.roots(l))))) h_root(u,c,l,x,on,ok)),
    low_ok(i,%word_there(l,x,2n,in_cells(u,c,l,x,on,ok)) : Holds(low_half(S.widen32(_))) h_root_low(u,c,l,x,on,ok)))

def moved(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +e: Nat, +listed: K.Listed(l,x), +inside: On(Nat.is_lt(x,S.rows(D.cells(l)))), +low: On(S.fits32(S.word(x))),
          +root: K.Root(l,x), +next: On(S.safe(S.Plus{},63n,e,1n)), +grown: On(S.safe(S.Plus{},63n,D.grown(l),1n)), +ruled: K.Ruled(c,l),
          +has: K.Held(c,x), +long: K.Long(l,x), +wide: K.Wide(u,l)) -> Y.Ready(u,c,D.with_epoch(l,e),x):
  match l:
    case D.Life{+roots,+cells,+frames,+clock,+globals,+bits,+words,+holding,+groups,+live,+grow,+epoch,+local,+nearby,+dirty,+marked,+slots,+mutated}:
      (listed,((inside,(low,(root,(next,(grown,ruled))))),(has,(long,wide))))

def ready(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Y.Ready(u,c,D.with_epoch(l,D.raised(D.visible(c,l,x),D.epoch(l))),x):
  +one = next_epoch(u,c,l,x,on,ok)
  +two = again_ok(D.epoch(l),one,h_again(u,c,l,x,on,ok))
  +g = P.group(x)
  +h = P.group(P.group(x))
  +listed : K.Listed(l,x) = ((truth(Nat.is_lt(g,S.rows(D.bits(l))),h_bits(u,c,l,x,on,ok)),truth(Nat.is_lt(h,S.rows(D.words(l))),h_words(u,c,l,x,on,ok))),
    ((truth(Nat.is_lt(g,S.rows(D.holding(l))),h_holding(u,c,l,x,on,ok)),truth(Nat.is_lt(h,S.rows(D.groups(l))),h_groups(u,c,l,x,on,ok))),
     (truth(Nat.is_lt(g,S.rows(D.local(l))),h_local(u,c,l,x,on,ok)),truth(Nat.is_lt(h,S.rows(D.nearby(l))),h_nearby(u,c,l,x,on,ok)))))
  +has : K.Held(c,x) = either(Bool.not(Cmp.is_lt(D.signed(g,S.rows(D.holders(c))))),Nat.is_lt(g,S.rows(D.holders(c))),h_holder(u,c,l,x,on,ok))
  moved(u,c,l,x,D.raised(D.visible(c,l,x),D.epoch(l)),listed,in_cells(u,c,l,x,on,ok),low_ok(x,h_low(u,c,l,x,on,ok)),root_there(u,c,l,x,on,ok),raised_ok(D.visible(c,l,x),D.epoch(l),one,two),
    truth(S.safe(S.Plus{},63n,D.grown(l),1n),h_grown(u,c,l,x,on,ok)),frame_when(K.ruled(c),D.frames(l),D.island(c),h_frame(u,c,l,x,on,ok)),has,
    denied(S.binary(S.SignedLe{},S.Exact{},S.length(S.table(D.bits(l))),S.word(g)),h_long(u,c,l,x,on,ok)),
    denied(S.binary(S.SignedLt{},S.Exact{},S.binary(S.SignedMul{False{}},S.Exact{},S.word(u),S.length(S.table(D.words(l)))),S.length(S.table(D.bits(l)))),h_wide(u,c,l,x,on,ok)))

def down_there(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) ->
  Holds(S.binary(S.Or{},S.Exact{},S.bit(on),count_held(S.word(D.at(D.keys(c),x,5n)),S.word(D.at(D.cells(l),x,13n)),D.live(l)))):
  %key_there(c,x,truth(Nat.is_lt(x,S.rows(D.keys(c))),h_keys(u,c,l,x,on,ok))) : Holds(S.binary(S.Or{},S.Exact{},S.bit(on),count_held(_,S.word(D.at(D.cells(l),x,13n)),D.live(l))))
  %word_there(l,x,13n,in_cells(u,c,l,x,on,ok)) : Holds(S.binary(S.Or{},S.Exact{},S.bit(on),count_held(S.apply(~S.column,S.table(D.keys(c)),S.apply(~S.pair,S.word(x),S.word(5n))),_,D.live(l))))
  h_down(u,c,l,x,on,ok)

def fits(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on)), +yes: On(D.changes(l,x,on))) -> Y.Fits(u,c,l,x,on):
  (in_cells(u,c,l,x,on,ok),(truth(Nat.is_lt(x,S.rows(D.keys(c))),h_keys(u,c,l,x,on,ok)),(truth(S.safe(S.Plus{},63n,D.globals(l),1n),h_globals(u,c,l,x,on,ok)),(count_ok(on,D.shared(c,x),Bool.not(Nat.is_eq(D.at(D.cells(l),x,13n),0n)),D.live(l),yes,h_up(u,c,l,x,on,ok),down_there(u,c,l,x,on,ok)),
    (next_epoch(u,c,l,x,on,ok),(truth(S.safe(S.Plus{},63n,D.clock(l),1n),h_clock(u,c,l,x,on,ok)),ready(u,c,l,x,on,ok)))))))

def next_change(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> On(S.safe(S.Plus{},63n,D.mutated(l),1n)): truth(S.safe(S.Plus{},63n,D.mutated(l),1n),h_mutated(u,c,l,x,on,ok))
def there(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> W.There(l,x):
  +g = P.group(x)
  (truth(Nat.is_lt(g,S.rows(D.bits(l))),h_bits(u,c,l,x,on,ok)),(truth(Nat.is_lt(g,S.rows(D.holding(l))),h_holding(u,c,l,x,on,ok)),truth(Nat.is_lt(g,S.rows(D.local(l))),h_local(u,c,l,x,on,ok))))
def symbol_there(+u: Nat, +c: D.Fixed, +l: D.Life, +x: Nat, +on: Bool, +ok: Holds(from_cells(u,c,l,x,on))) -> Y.Symbol(c,l,x): symbol_ok(u,c,l,x,on,in_cells(u,c,l,x,on,ok),h_symbol(u,c,l,x,on,ok))
