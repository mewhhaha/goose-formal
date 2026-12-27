import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(active: Bool, ids: Rows(), ops: Rows()) -> S.Atom:
  S.Field{158n,S.Bit{active},S.Field{163n,S.Table{ids},S.Field{164n,S.Table{ops},S.EmptyRecord{}}}}

def row(op: Nat, lf: Nat, rf: Nat, rt: Nat) -> List<&2,S.Cell>:
  [S.Scalar{B.low(32n,op)},S.Scalar{B.low(32n,lf)},S.Scalar{B.low(32n,rf)},S.Scalar{B.low(32n,rt)}]

def recorded(ids: Rows(), i: Nat) -> Bool:
  Cmp.is_ge(Z.compare32(S.cell(S.row_at(ids,i),0n),0n))

# The symbol table has already grown through i here. A nonnegative
# entry keeps its existing index and the entire list of operations.
def note(+ids: Rows(), +ops: Rows(), +i: Nat, op: Nat, lf: Nat, rf: Nat, rt: Nat) -> S.Atom:
  Bool.pick(S.Atom,recorded(ids,i),record(True{},ids,ops),
    record(True{},S.replaced(ids,i,0n,B.low(32n,S.rows(ops))),S.extend_cells(ops,row(op,lf,rf,rt))))

def final(+active: Bool, +ids: Rows(), +ops: Rows(), +i: Nat, op: Nat, lf: Nat, rf: Nat, rt: Nat) -> S.Atom:
  Bool.pick(S.Atom,Bool.or(Bool.not(active),Cmp.is_lt(Z.compare(i,0n))),record(active,ids,ops),
    note(T.extended(T.minus(),ids,i),ops,i,op,lf,rf,rt))

law operation:
  for +active: Bool
  for +ids: Rows()
  for +ops: Rows()
  for +i: Nat
  for +op: Nat
  for +lf: Nat
  for +rf: Nat
  for +rt: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(active,ids,ops,i,op,lf,rf,rt),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(active,ids,ops,i,op,lf,rf,rt) ==
   S.Good{final(active,ids,ops,S.bits64(i),S.bits64(op),S.bits64(lf),S.bits64(rf),S.bits64(rt))} : S.Value}
