import Base
import ./Capture.bend as C
import ./Enlarge.bend as E
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(discovery: Bool, stamps: Rows(), clock: Nat) -> S.Atom:
  S.Field{143n,S.Bit{discovery},S.Field{253n,S.Table{stamps},S.Field{254n,S.Word{clock},S.EmptyRecord{}}}}

def next(clock: Nat) -> Nat: S.sum(64n,clock,1n)

# The global clock and the selected cell receive the same new epoch.
# New rows before the selected cell are zero. Existing neighbours remain.
def changed(+stamps: Rows(), +clock: Nat, i: Nat) -> S.Atom:
  record(False{},T.written(E.zero(),stamps,i,next(clock)),next(clock))

def final(+discovery: Bool, +stamps: Rows(), +clock: Nat, +i: Nat) -> S.Atom:
  Bool.pick(S.Atom,Bool.and(Bool.not(discovery),Cmp.is_ge(Z.compare(i,0n))),
    changed(stamps,clock,i),record(discovery,stamps,clock))

law bumped:
  for +discovery: Bool
  for +stamps: Rows()
  for +clock: Nat
  for +cell: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(discovery,stamps,clock,cell),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(discovery,stamps,clock,cell) == S.Good{final(discovery,stamps,clock,S.bits64(cell))} : S.Value}
