import Base
import ./Semantics.bend as S
import ./Goose.bend as G
import ./Signed.bend as Z
import ./Bits.bend as B
import ./Capture.bend as C
import ./Wasm.bend as W
import ./Target.bend as Target
import ./QueryByte.bend as Y


def partExpr0(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p5: Nat, +p6: S.Atom) -> S.Value:
  S.Good{S.Bit{S.answer_bit(S.recall(p6, S.Pair{S.Field{4n, S.Table{p0}, S.Field{5n, S.Table{p1}, S.Field{21n, S.Table{p2}, S.EmptyRecord{}}}}, S.Pair{S.Word{p5}, S.EmptyRecord{}}}))}}

def part0(+p4: List<&2, Nat>, +p5: Nat, decision: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(decision)}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(decision)}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, S.cell(p4, p5), 2n), 0n)))}}, S.Fault{})) == S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(decision), S.within(Cmp.is_lt(decision), S.Good{S.Word{S.cell(p4, p5)}})), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}) : S.Value}:
  match decision:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def part1(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p4: List<&2, Nat>, +p5: Nat, +p6: S.Atom, decision: Cmp) ->
  {S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(decision))}}, partExpr0(p0, p1, p2, p5, p6), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(p5, S.count(p4)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(p5, S.count(p4)))}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, S.cell(p4, p5), 2n), 0n)))}}, S.Fault{}))) == S.choose(S.Good{S.Bit{Cmp.is_lt(decision)}}, S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.Good{S.Word{S.cell(p4, p5)}})), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}), partExpr0(p0, p1, p2, p5, p6)) : S.Value}:
  match decision:
    case LT{}:
      part0(p4, p5, Nat.cmp(p5, S.count(p4)))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def part2(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Bool, +p4: List<&2, Nat>, +p5: Nat, +p6: S.Atom, decision: Bool) ->
  {S.choose(S.Good{S.Bit{decision}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(p5, S.count(p4))))}}, partExpr0(p0, p1, p2, p5, p6), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(p5, S.count(p4)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(p5, S.count(p4)))}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, S.cell(p4, p5), 2n), 0n)))}}, S.Fault{}))), partExpr0(p0, p1, p2, p5, p6)) == S.choose(S.choose(S.Good{S.Bit{decision}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, S.count(p4)))}}, S.Good{S.Bit{False{}}}), S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.Good{S.Word{S.cell(p4, p5)}})), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}), partExpr0(p0, p1, p2, p5, p6)) : S.Value}:
  match decision:
    case True{}:
      part1(p0, p1, p2, p4, p5, p6, Z.compare(p5, S.count(p4)))
    case False{}:
      {==}

def part3(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Bool, +p4: List<&2, Nat>, +p5: Nat, +p6: S.Atom, decision: Cmp) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(decision)}}, S.choose(S.Good{S.Bit{p3}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(p5, S.count(p4))))}}, partExpr0(p0, p1, p2, p5, p6), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(p5, S.count(p4)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(p5, S.count(p4)))}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, S.cell(p4, p5), 2n), 0n)))}}, S.Fault{}))), partExpr0(p0, p1, p2, p5, p6)), S.Good{S.Bit{False{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(decision)}}, S.Good{S.Bit{False{}}}, S.choose(S.choose(S.Good{S.Bit{p3}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, S.count(p4)))}}, S.Good{S.Bit{False{}}}), S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.Good{S.Word{S.cell(p4, p5)}})), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}), partExpr0(p0, p1, p2, p5, p6))) : S.Value}:
  match decision:
    case LT{}:
      {==}
    case EQ{}:
      part2(p0, p1, p2, p3, p4, p5, p6, p3)
    case GT{}:
      part2(p0, p1, p2, p3, p4, p5, p6, p3)

def part4(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Bool, +p4: List<&2, Nat>, +p5: Nat, +p6: S.Atom) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(p5, 0n))}}, S.choose(S.Good{S.Bit{p3}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(p5, S.count(p4))))}}, partExpr0(p0, p1, p2, p5, p6), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(p5, S.count(p4)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(p5, S.count(p4)))}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, S.cell(p4, p5), 2n), 0n)))}}, S.Fault{}))), partExpr0(p0, p1, p2, p5, p6)), S.Good{S.Bit{False{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, 0n))}}, S.Good{S.Bit{False{}}}, S.choose(S.choose(S.Good{S.Bit{p3}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, S.count(p4)))}}, S.Good{S.Bit{False{}}}), S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.fetch(p4, p5)), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}), partExpr0(p0, p1, p2, p5, p6))) : S.Value}:
  %Y.checked(p4, p5) : {S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(p5, 0n))}}, S.choose(S.Good{S.Bit{p3}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(p5, S.count(p4))))}}, partExpr0(p0, p1, p2, p5, p6), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(p5, S.count(p4)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(p5, S.count(p4)))}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, S.cell(p4, p5), 2n), 0n)))}}, S.Fault{}))), partExpr0(p0, p1, p2, p5, p6)), S.Good{S.Bit{False{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, 0n))}}, S.Good{S.Bit{False{}}}, S.choose(S.choose(S.Good{S.Bit{p3}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, S.count(p4)))}}, S.Good{S.Bit{False{}}}), S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), _), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}), partExpr0(p0, p1, p2, p5, p6))) : S.Value}
  part3(p0, p1, p2, p3, p4, p5, p6, Z.compare(p5, 0n))

def part5(+p0: List<&2, List<&2, Nat>>, +p1: List<&2, List<&2, Nat>>, +p2: List<&2, List<&2, Nat>>, +p3: Bool, +p4: List<&2, Nat>, +p5: Nat, +p6: S.Atom) ->
  {S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(p5, 0n))}}, S.choose(S.Good{S.Bit{p3}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(p5, S.count(p4))))}}, partExpr0(p0, p1, p2, p5, p6), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(p5, S.count(p4)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(p5, S.count(p4)))}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, W.byte(p4, p5), 2n), 0n)))}}, S.Fault{}))), partExpr0(p0, p1, p2, p5, p6)), S.Good{S.Bit{False{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, 0n))}}, S.Good{S.Bit{False{}}}, S.choose(S.choose(S.Good{S.Bit{p3}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, S.count(p4)))}}, S.Good{S.Bit{False{}}}), S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.fetch(p4, p5)), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}), partExpr0(p0, p1, p2, p5, p6))) : S.Value}:
  %Y.value(p4, p5) : {S.choose(S.Good{S.Bit{Cmp.is_ge(Z.compare(p5, 0n))}}, S.choose(S.Good{S.Bit{p3}}, S.choose(S.Good{S.Bit{Bool.not(Cmp.is_lt(Z.compare(p5, S.count(p4))))}}, partExpr0(p0, p1, p2, p5, p6), S.choose(S.Good{S.Bit{Cmp.is_ge(Nat.cmp(p5, S.count(p4)))}}, S.Fault{}, S.choose(S.Good{S.Bit{Cmp.is_lt(Nat.cmp(p5, S.count(p4)))}}, S.Good{S.Bit{Bool.not(Cmp.is_eq(Nat.cmp(B.masked(8n, _, 2n), 0n)))}}, S.Fault{}))), partExpr0(p0, p1, p2, p5, p6)), S.Good{S.Bit{False{}}}) == S.choose(S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, 0n))}}, S.Good{S.Bit{False{}}}, S.choose(S.choose(S.Good{S.Bit{p3}}, S.Good{S.Bit{Cmp.is_lt(Z.compare(p5, S.count(p4)))}}, S.Good{S.Bit{False{}}}), S.binary_with(S.Ne{}, S.Exact{}, S.binary_with(S.BitAnd{8n}, S.Exact{}, S.within(Cmp.is_lt(Nat.cmp(p5, S.count(p4))), S.fetch(p4, p5)), S.Good{S.Word{2n}}), S.Good{S.Word{0n}}), partExpr0(p0, p1, p2, p5, p6))) : S.Value}
  part4(p0, p1, p2, p3, p4, p5, p6)

def Target.execution(p0, p1, p2, p3, p4, p5, p6, record, record1, data0, header0, data1, header1, data2, header2, data4, header4, m):
  +p0 = p0
  +p1 = p1
  +p2 = p2
  +p3 = p3
  +p4 = p4
  +p5 = p5
  +p6 = p6
  +record = record
  +record1 = record1
  +data0 = data0
  +header0 = header0
  +data1 = data1
  +header1 = header1
  +data2 = data2
  +header2 = header2
  +data4 = data4
  +header4 = header4
  +m = m
  part5(p0, p1, p2, p3, p4, p5, p6)
