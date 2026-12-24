import Base
import ./Append.bend as A
import ./LAWS.bend as L
import ./PROOF.bend as User
import ./Goose.bend as G
import ./Capture.bend as C
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Wasm.bend as W

# The compiled code tests one excluded kind after the other. The names
# e1 to e8 stand for these tests.
def tested(+e1: Bool, +e2: Bool, +e3: Bool, +e4: Bool, +e5: Bool, +e6: Bool, +e7: Bool, +e8: Bool, +yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(e1),no,S.choose(S.bit(e2),no,S.choose(S.bit(e3),no,S.choose(S.bit(e4),no,S.choose(S.bit(e5),no,S.choose(S.bit(e6),no,S.choose(S.bit(e7),no,S.choose(S.bit(e8),no,yes))))))))

def agrees(+e1: Bool, +e2: Bool, +e3: Bool, +e4: Bool, +e5: Bool, +e6: Bool, +e7: Bool, +e8: Bool, +yes: S.Value, +no: S.Value) ->
  {tested(e1,e2,e3,e4,e5,e6,e7,e8,yes,no) == S.choose(S.bit(User.wanted(True{},e1,e2,e3,e4,e5,e6,e7,e8)),yes,no) : S.Value}:
  match e1 e2 e3 e4 e5 e6 e7 e8:
    case True{} _ _ _ _ _ _ _: {==}
    case False{} True{} _ _ _ _ _ _: {==}
    case False{} False{} True{} _ _ _ _ _: {==}
    case False{} False{} False{} True{} _ _ _ _: {==}
    case False{} False{} False{} False{} True{} _ _ _: {==}
    case False{} False{} False{} False{} False{} True{} _ _: {==}
    case False{} False{} False{} False{} False{} False{} True{} _: {==}
    case False{} False{} False{} False{} False{} False{} False{} True{}: {==}
    case False{} False{} False{} False{} False{} False{} False{} False{}: {==}

def excluded(+e1: Bool, +e2: Bool, +e3: Bool, +e4: Bool, +e5: Bool, +e6: Bool, +e7: Bool, +e8: Bool, +yes: S.Value, +no: S.Value) ->
  {no == S.choose(S.bit(User.wanted(False{},e1,e2,e3,e4,e5,e6,e7,e8)),yes,no) : S.Value}:
  {==}

# A kind outside 12 to 17 goes through all tests.
def compiled(+order: Cmp, +low: Cmp, +high: Cmp, +e1: Bool, +e2: Bool, +e3: Bool, +e4: Bool, +e5: Bool, +e6: Bool, +e7: Bool, +e8: Bool, +yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},S.choose(S.bit(Cmp.is_lt(order)),
    S.choose(S.bit(Cmp.is_lt(low)),tested(e1,e2,e3,e4,e5,e6,e7,e8,yes,no),S.choose(S.bit(Cmp.is_le(high)),no,tested(e1,e2,e3,e4,e5,e6,e7,e8,yes,no))),S.Fault{}))

def meant(+order: Cmp, +follow: Bool, +yes: S.Value, +no: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(order)),S.choose(S.bit(follow),yes,no),S.Fault{})

def same(+order: Cmp, +low: Cmp, +high: Cmp, +e1: Bool, +e2: Bool, +e3: Bool, +e4: Bool, +e5: Bool, +e6: Bool, +e7: Bool, +e8: Bool, +yes: S.Value, +no: S.Value) ->
  {compiled(order,low,high,e1,e2,e3,e4,e5,e6,e7,e8,yes,no) ==
   meant(order,User.wanted(Bool.or(Cmp.is_lt(low),Cmp.is_gt(high)),e1,e2,e3,e4,e5,e6,e7,e8),yes,no) : S.Value}:
  match order low high:
    case EQ{} _ _: {==}
    case GT{} _ _: {==}
    case LT{} LT{} _: agrees(e1,e2,e3,e4,e5,e6,e7,e8,yes,no)
    case LT{} EQ{} GT{}: agrees(e1,e2,e3,e4,e5,e6,e7,e8,yes,no)
    case LT{} GT{} GT{}: agrees(e1,e2,e3,e4,e5,e6,e7,e8,yes,no)
    case LT{} EQ{} LT{}: excluded(e1,e2,e3,e4,e5,e6,e7,e8,yes,no)
    case LT{} EQ{} EQ{}: excluded(e1,e2,e3,e4,e5,e6,e7,e8,yes,no)
    case LT{} GT{} LT{}: excluded(e1,e2,e3,e4,e5,e6,e7,e8,yes,no)
    case LT{} GT{} EQ{}: excluded(e1,e2,e3,e4,e5,e6,e7,e8,yes,no)

def source(+order: Cmp, +raw: Nat, +yes: S.Value, +no: S.Value) ->
  {meant(order,L.followed(L.extended(raw)),yes,no) == User.decided(S.within(Cmp.is_lt(order),S.word(raw)),yes,no) : S.Value}:
  match order:
    case LT{}:
      Equal.sym(S.Value,User.decided(S.word(raw),yes,no),S.choose(S.bit(L.followed(L.extended(raw))),yes,no),User.selected(raw,yes,no))
    case EQ{}: {==}
    case GT{}: {==}

def Target.execution(nodes,work,id,record,record1,data0,header0,data1,m):
  +nodes = nodes
  +work = work
  +id = id
  +n = S.rows(work)
  +order = Nat.cmp(id,S.rows(nodes))
  +raw = S.cell(S.row_at(nodes,id),2n)
  +k = L.extended(raw)
  +low = Z.compare(k,12n)
  +high = Z.compare(k,17n)
  +no = S.put(0n,S.table(work),S.blank())
  +yes = S.put(0n,S.table(S.extend_cells(work,[S.Scalar{id}])),S.blank())
  +goal = User.decided(S.within(Cmp.is_lt(order),S.word(raw)),yes,no)
  %Equal.sym(S.Value,A.settled(Nat.is_eq(n,n),yes),yes,A.appended(n,yes)) :
    {compiled(order,low,high,Nat.is_eq(k,47n),Nat.is_eq(k,35n),Nat.is_eq(k,52n),Nat.is_eq(k,3n),Nat.is_eq(k,5n),Nat.is_eq(k,7n),Nat.is_eq(k,9n),Nat.is_eq(k,1n),_,no) == goal : S.Value}
  Equal.trans(S.Value,compiled(order,low,high,Nat.is_eq(k,47n),Nat.is_eq(k,35n),Nat.is_eq(k,52n),Nat.is_eq(k,3n),Nat.is_eq(k,5n),Nat.is_eq(k,7n),Nat.is_eq(k,9n),Nat.is_eq(k,1n),yes,no),meant(order,L.followed(k),yes,no),goal,
    same(order,low,high,Nat.is_eq(k,47n),Nat.is_eq(k,35n),Nat.is_eq(k,52n),Nat.is_eq(k,3n),Nat.is_eq(k,5n),Nat.is_eq(k,7n),Nat.is_eq(k,9n),Nat.is_eq(k,1n),yes,no),source(order,raw,yes,no))
