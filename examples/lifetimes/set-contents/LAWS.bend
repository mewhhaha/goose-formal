import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./DirtyList.bend as I
import ./Goose.bend as G
import ./Model.bend as M
import ./Requires.bend as Entry
import ./RootTables.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z

def Rows() -> Data: List<&2,List<&2,Nat>>

def record(xs: Rows(), clock: Nat, stamps: Rows(), discovery: Bool, epoch: Nat, list: Rows(),
           reads: Rows(), act: Nat, dirty: Bool) -> S.Atom:
  S.Field{1n,S.Table{xs},S.Field{66n,S.Word{clock},S.Field{67n,S.Table{stamps},
    S.Field{143n,S.Bit{discovery},S.Field{181n,S.Word{epoch},S.Field{249n,S.Table{list},
    S.Field{255n,S.Table{reads},S.Field{257n,S.Word{act},S.Field{258n,S.Bit{dirty},S.EmptyRecord{}}}}}}}}}}

def changed(xs: Rows(), i: Nat, x: Nat) -> Bool:
  Nat.is_ne(B.extend(31n,32n,I.column(xs,i,4n)),x)

def seen(discovery: Bool, +reads: Rows(), +act: Nat, +i: Nat) -> Bool:
  Bool.and(Bool.and(Bool.and(discovery,Cmp.is_gt(Z.compare32(act,0n))),Nat.is_lt(i,S.rows(reads))),
    Nat.is_eq(I.column(reads,i,0n),act))

def publish(discovery: Bool, +xs: Rows(), +i: Nat) -> Bool:
  Bool.and(Bool.not(discovery),I.listed_in(Nat.is_eq(I.column(xs,i,1n),0n),I.sign(I.column(xs,i,13n)),
    Nat.is_eq(B.masked(8n,I.column(xs,i,16n),2n),0n),Nat.is_eq(I.column(xs,i,5n),I.column(xs,i,4n))))

def flagged(+xs: Rows(), +i: Nat) -> Rows():
  S.replaced(xs,i,16n,I.raised(I.column(xs,i,16n)))

def next(clock: Nat) -> Nat: S.sum(64n,clock,1n)

# The global dirty test reads the revised row. Its flag and list entry are
# published together. Every store, even one of the old value, stamps the row.
def finish(+xs: Rows(), +clock: Nat, stamps: Rows(), +discovery: Bool, epoch: Nat, +list: Rows(),
           reads: Rows(), act: Nat, dirty: Bool, +i: Nat) -> S.Atom:
  +push = publish(discovery,xs,i)
  record(Bool.pick(Rows(),push,flagged(xs,i),xs),next(clock),T.written([S.Scalar{0n}],stamps,i,next(clock)),
    discovery,epoch,Bool.pick(Rows(),push,I.appended(list,i),list),reads,act,dirty)

def final(+xs: Rows(), clock: Nat, stamps: Rows(), +discovery: Bool, +epoch: Nat, list: Rows(),
          +reads: Rows(), +act: Nat, dirty: Bool, +i: Nat, +x: Nat) -> S.Atom:
  +change = changed(xs,i,x)
  finish(S.replaced(xs,i,4n,B.low(32n,x)),clock,stamps,discovery,Bool.pick(Nat,change,next(epoch),epoch),
    list,reads,act,Bool.or(Bool.and(change,seen(discovery,reads,act,i)),dirty),i)

law contents:
  for +xs: Rows()
  for +clock: Nat
  for +stamps: Rows()
  for +discovery: Bool
  for +epoch: Nat
  for +list: Rows()
  for +reads: Rows()
  for +act: Nat
  for +dirty: Bool
  for +i: Nat
  for +x: Nat
  for ok: {G.eval(Entry.entry(),C.inputs(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x),S.Exact{}) == S.bit(True{}) : S.Value}
  {M.run(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,i,x) ==
   S.Good{final(xs,clock,stamps,discovery,epoch,list,reads,act,dirty,S.bits64(i),S.bits64(x))} : S.Value}
