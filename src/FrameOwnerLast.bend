import Base
import ./ByteClass.bend as D
import ./FrameOwner.bend as M
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeQuery.bend as K

# The storage tests after the walk, one test at a time as the program
# makes them.
def load(o: Cmp,v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(o)),v,S.Fault{})

def check(+o: Cmp,v: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(o)),S.Fault{},load(o,v))

def keep(b: Bool,record: S.Atom) -> S.Value:
  S.Good{S.Pair{S.Bit{b},record}}

def growing(+o: Cmp,three: Bool,four: Bool,+record: S.Atom) -> S.Value:
  check(o,S.choose(S.bit(three),keep(True{},record),load(o,keep(four,record))))

def tests(early: Bool,negative: Bool,past: Bool,+o: Cmp,five: Bool,one: Bool,two: Bool,+three: Bool,+four: Bool,fixed: Bool,
          +record: S.Atom) -> S.Value:
  +no = keep(False{},record)
  +yes = growing(o,three,four,record)
  sized = S.choose(S.bit(two),load(o,S.choose(S.bit(fixed),yes,no)),no)
  owned = S.choose(S.bit(one),yes,S.choose(S.bit(three),yes,S.choose(S.bit(four),yes,sized)))
  read = load(o,S.choose(S.bit(Bool.not(Bool.not(five))),check(o,owned),no))
  S.choose(S.bit(early),no,S.choose(S.bit(negative),no,S.choose(S.bit(Bool.not(past)),read,no)))

def table(+n: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) -> S.Value:
  +kind = D.cell(ys,j,9n)
  tests(D.early(j),Cmp.is_lt(Z.compare(j,0n)),Cmp.is_ge(Z.compare(j,n)),Nat.cmp(j,n),Nat.is_eq(D.cell(ys,j,0n),5n),
    Nat.is_eq(kind,1n),Nat.is_eq(kind,2n),Nat.is_eq(kind,3n),Nat.is_eq(kind,4n),
    Cmp.is_lt(Z.compare(D.cell(ys,j,2n),0n)),D.record(xs,ys))

# The source rule for a row that exists, over the same tests.
def rule(five: Bool,one: Bool,two: Bool,+three: Bool,+four: Bool,fixed: Bool,record: S.Atom) -> S.Value:
  any = S.binary(S.Or{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(one),S.bit(three)),S.bit(four))
  owns = S.choose(S.bit(Bool.not(five)),S.bit(False{}),S.binary(S.Or{},S.Exact{},any,S.binary(S.And{},S.Exact{},S.bit(two),S.bit(fixed))))
  S.apply(~S.pair,S.binary(S.And{},S.Exact{},owns,S.binary(S.Or{},S.Exact{},S.bit(three),S.bit(four))),S.Good{record})

def decided(+five: Bool,+one: Bool,+three: Bool,+four: Bool,+two: Bool,+fixed: Bool,+record: S.Atom) ->
  {tests(False{},False{},False{},LT{},five,one,two,three,four,fixed,record) == rule(five,one,two,three,four,fixed,record) : S.Value}:
  match five one three four two fixed:
    case False{} _ _ _ _ _: {==}
    case True{} True{} True{} _ _ _: {==}
    case True{} True{} False{} _ _ _: {==}
    case True{} False{} True{} _ _ _: {==}
    case True{} False{} False{} True{} _ _: {==}
    case True{} False{} False{} False{} True{} True{}: {==}
    case True{} False{} False{} False{} True{} False{}: {==}
    case True{} False{} False{} False{} False{} _: {==}

def model(early: Bool,negative: Bool,past: Bool,+inside: Bool,k: Nat,a: Nat,b: Nat,record: S.Atom) -> S.Value:
  +kind = S.within(inside,S.word(a))
  either = S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(1n)),S.binary(S.Eq{},S.Exact{},kind,S.word(3n)))
  any = S.binary(S.Or{},S.Exact{},either,S.binary(S.Eq{},S.Exact{},kind,S.word(4n)))
  fixed = S.binary(S.And{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(2n)),
    S.binary(S.SignedLt{},S.Exact{},S.within(inside,S.word(b)),S.word(0n)))
  owns = S.choose(S.choose(S.bit(early),S.bit(True{}),S.binary(S.Ne{},S.Exact{},K.lookup(negative,past,inside,k),S.word(5n))),
    S.bit(False{}),S.seq(kind,S.binary(S.Or{},S.Exact{},any,fixed)))
  grows = S.binary(S.Or{},S.Exact{},S.binary(S.Eq{},S.Exact{},kind,S.word(3n)),S.binary(S.Eq{},S.Exact{},kind,S.word(4n)))
  S.apply(~S.pair,S.binary(S.And{},S.Exact{},owns,grows),S.Good{record})

def same(+early: Bool,+negative: Bool,+past: Bool,+o: Cmp,+k: Nat,+a: Nat,+b: Nat,+record: S.Atom) ->
  {tests(early,negative,past,o,Nat.is_eq(k,5n),Nat.is_eq(a,1n),Nat.is_eq(a,2n),Nat.is_eq(a,3n),Nat.is_eq(a,4n),
    Cmp.is_lt(Z.compare(b,0n)),record) == model(early,negative,past,Cmp.is_lt(o),k,a,b,record) : S.Value}:
  match early negative past o:
    case True{} _ _ _: {==}
    case False{} True{} _ _: {==}
    case False{} False{} True{} _: {==}
    case False{} False{} False{} EQ{}: {==}
    case False{} False{} False{} GT{}: {==}
    case False{} False{} False{} LT{}:
      decided(Nat.is_eq(k,5n),Nat.is_eq(a,1n),Nat.is_eq(a,3n),Nat.is_eq(a,4n),Nat.is_eq(a,2n),Cmp.is_lt(Z.compare(b,0n)),record)

def execution(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+j: Nat) ->
  {table(S.rows(ys),xs,ys,j) == M.last(xs,ys,j) : S.Value}:
  +n = S.rows(ys)
  same(D.early(j),Cmp.is_lt(Z.compare(j,0n)),Cmp.is_ge(Z.compare(j,n)),Nat.cmp(j,n),D.cell(ys,j,0n),D.cell(ys,j,9n),D.cell(ys,j,2n),
    D.record(xs,ys))
