import Base
import ./Semantics.bend as S
import ./Model.bend as Model
import ./LAWS.bend as Laws
import ./Safety.bend as Safety
import ./Finite.bend as F

# Give the negative sentinel a small code for the finite check. The
# permutation is reversible, so even an accidental zero is detectable.
def swap(v: S.Value) -> S.Value:
  match v:
    case S.Good{S.Limit{True{}, 0n}}:
      S.word(0n)
    case S.Good{S.Word{0n}}:
      S.boundary(True{},0n)
    case other:
      other

def inverse(v: S.Value) -> {swap(swap(v)) == v : S.Value}:
  match v:
    case S.Good{S.Limit{True{}, 0n}}:
      {==}
    case S.Good{S.Word{0n}}:
      {==}
    case S.Good{S.Limit{True{}, 1n+n}}:
      {==}
    case S.Good{S.Power{n}}:
      {==}
    case S.Good{S.Flags{xs}}:
      {==}
    case S.Good{S.Limit{False{}, n}}:
      {==}
    case S.Good{S.Word{1n+n}}:
      {==}
    case S.Good{S.Int{w,b}}:
      {==}
    case S.Good{S.Float{w,b}}:
      {==}
    case S.Good{S.Buffer{xs,ys}}:
      {==}
    case S.Good{S.View{o,n,d}}:
      {==}
    case S.Good{S.Bit{b}}:
      {==}
    case S.Good{S.Pair{a,b}}:
      {==}
    case S.Good{S.Field{o,v,r}}:
      {==}
    case S.Good{S.Table{rows}}:
      {==}
    case S.Good{S.Row{cells}}:
      {==}
    case S.Good{S.PendingRow{cells}}:
      {==}
    case S.Good{S.EmptyRecord{}}:
      {==}
    case S.Fault{}:
      {==}

def decoded(n: Nat) -> {swap(S.word(n)) == S.Good{Laws.result(n)} : S.Value}:
  match n:
    case 0n:
      {==}
    case 1n+k:
      {==}

def restore(+v: S.Value, +n: Nat, ok: {swap(v) == S.word(n) : S.Value}) ->
  {v == S.Good{Laws.result(n)} : S.Value}:
  %decoded(n) : {v == _ : S.Value}
  %ok : {v == swap(_) : S.Value}
  Equal.sym(S.Value, swap(swap(v)), v, inverse(v))

def Laws.token_type(i):
  +i = i
  restore(Model.run(i), Laws.code(i), F.words(~(+n => swap(Model.run(n))),
    ~Laws.code, 101n, i, rest => {==}))

def Safety.total(i):
  (Laws.result(Laws.code(i)), Laws.token_type(i))
