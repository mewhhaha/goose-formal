import Base
import ./Bounds.bend as A
import ./Semantics.bend as S

# Equality by corresponding elements. The compiler tests the lengths
# separately, but neither a length nor an index occurs in this definition.
def equal(xs: List<&2,Nat>, ys: List<&2,Nat>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> a y <> b:
      Bool.and(Nat.is_eq(x,y),equal(a,b))
    case _ _:
      False{}

def reflexive(n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+i:
      reflexive(i)

def same(xs: List<&2,Nat>) -> {equal(xs,xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      %Equal.sym(Bool,Nat.is_eq(x,x),True{},reflexive(x)) : {Bool.and(_,equal(rest,rest)) == True{} : Bool}
      same(rest)

def split(a: Bool, b: Bool, ok: A.Truth(Bool.and(a,b))) -> A.Truth(a) & A.Truth(b):
  match a:
    case False{}:
      match ok:
    case True{}:
      (Unit{},ok)

def identical(x: Nat, y: Nat, p: A.Truth(Nat.is_eq(x,y))) -> {x == y : Nat}:
  match x y:
    case 0n 0n:
      {==}
    case 0n 1n+j:
      match p:
    case 1n+i 0n:
      match p:
    case 1n+i 1n+j:
      %identical(i,j,p) : {1n+i == 1n+_ : Nat}
      {==}

def equal_heads(+x: Nat, +y: Nat, +a: List<&2,Nat>, +b: List<&2,Nat>,
                both: A.Truth(Nat.is_eq(x,y)) & A.Truth(equal(a,b)),
                tail: A.Truth(equal(a,b)) -> {a == b : List<&2,Nat>}) ->
  {x <> a == y <> b : List<&2,Nat>}:
  (h,t) = both
  %identical(x,y,h) : {x <> a == _ <> b : List<&2,Nat>}
  %tail(t) : {x <> a == x <> _ : List<&2,Nat>}
  {==}

def reflect(xs: List<&2,Nat>, ys: List<&2,Nat>, p: A.Truth(equal(xs,ys))) ->
  {xs == ys : List<&2,Nat>}:
  match xs ys:
    case Nil{} Nil{}:
      {==}
    case Nil{} y <> b:
      match p:
    case x <> a Nil{}:
      match p:
    case +x <> +a +y <> +b:
      equal_heads(x,y,a,b,split(Nat.is_eq(x,y),equal(a,b),p),t => reflect(a,b,t))

def length(+xs: List<&2,Nat>, +ys: List<&2,Nat>, p: A.Truth(equal(xs,ys))) ->
  A.Truth(Nat.is_eq(S.count(xs),S.count(ys))):
  %reflect(xs,ys,p) : A.Truth(Nat.is_eq(S.count(xs),S.count(_)))
  %Equal.sym(Bool,Nat.is_eq(S.count(xs),S.count(xs)),True{},reflexive(S.count(xs))) : A.Truth(_)
  Unit{}

def dispatch(+size: Bool, +result: Bool, +body: S.Value,
             aligned: A.Truth(result) -> A.Truth(size),
             proof: A.Truth(size) -> {body == S.bit(result) : S.Value}) ->
  {S.choose(S.bit(size),body,S.bit(False{})) == S.bit(result) : S.Value}:
  match size result:
    case True{} r:
      proof(Unit{})
    case False{} True{}:
      Empty.absurd({S.bit(False{}) == S.bit(True{}) : S.Value},aligned(Unit{}))
    case False{} False{}:
      {==}

def reverse(+b: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(Bool.not(b)),no,yes) == S.choose(S.bit(b),yes,no) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

def proceed(+b: Bool, +rest: Bool) ->
  {S.choose(S.bit(b),S.bit(rest),S.bit(False{})) == S.bit(Bool.and(b,rest)) : S.Value}:
  match b:
    case True{}:
      {==}
    case False{}:
      {==}

# The rest of the input after exactly i elements. This witness cannot
# be constructed past the end, even when the remaining list is empty.
def After(i: Nat, xs: List<&2,Nat>, rest: List<&2,Nat>) -> Type:
  match i xs:
    case 0n data:
      {data == rest : List<&2,Nat>}
    case 1n+j Nil{}:
      Empty
    case 1n+j h <> tail:
      After(j,tail,rest)

def read(+i: Nat, +xs: List<&2,Nat>, +x: Nat, +rest: List<&2,Nat>,
         at: After(i,xs,x <> rest)) ->
  {S.apply(~S.index,S.view(xs),S.word(i)) == S.word(x) : S.Value} & After(1n+i,xs,rest):
  match i xs:
    case 0n +data:
      %Equal.sym(List<&2,Nat>,data,x <> rest,at) :
        ({S.apply(~S.index,S.view(_),S.word(0n)) == S.word(x) : S.Value} & After(1n,_,rest))
      ({==},{==})
    case 1n+j Nil{}:
      match at:
    case 1n+j h <> tail:
      read(j,tail,x,rest,at)

# One interpreter step returns false immediately or passes the next
# index to its continuation. The generated recursion calls it directly.
def branch(+test: S.Value, +early: Bool, +carry: S.Atom, +i: Nat, +rest: S.Value,
           f: @+a:S.Value -> @+b:S.Value -> S.Value,
           ih: {f(S.Good{carry},S.word(1n+i)) == rest : S.Value}) ->
  {S.resume(S.choose(test,S.bit(early),S.Good{S.Pair{carry,S.Word{1n+i}}}),f) ==
   S.choose(test,S.bit(early),rest) : S.Value}:
  match test:
    case S.Good{S.Bit{True{}}}:
      {==}
    case S.Good{S.Bit{False{}}}:
      ih
    case S.Good{S.Word{x}}:
      {==}
    case S.Good{S.Limit{x,y}}:
      {==}
    case S.Good{S.Power{x}}:
      {==}
    case S.Good{S.Flags{x}}:
      {==}
    case S.Good{S.Int{x,y}}:
      {==}
    case S.Good{S.Float{x,y}}:
      {==}
    case S.Good{S.View{x,y,z}}:
      {==}
    case S.Good{S.Pair{x,y}}:
      {==}
    case S.Good{S.Buffer{x,y}}:
      {==}
    case S.Good{S.Table{x}}:
      {==}
    case S.Good{S.Row{x}}:
      {==}
    case S.Good{S.PendingRow{x}}:
      {==}
    case S.Good{S.EmptyRecord{}}:
      {==}
    case S.Good{S.Field{x,y,z}}:
      {==}
    case S.Fault{}:
      {==}

# A successful update supplies the next accumulator and index. In the
# generated recursion the same update is a strict, single-result let.
def carry_step(+update: S.Value, +i: Nat,
               f: @+a:S.Value -> @+b:S.Value -> S.Value,
               g: @+v:S.Value -> S.Value,
               ih: @+v:S.Value -> {f(v,S.word(1n+i)) == g(v) : S.Value}) ->
  {S.resume(S.apply(~S.pair,update,S.word(1n+i)),f) == S.bind(update,g) : S.Value}:
  match update:
    case S.Fault{}:
      {==}
    case S.Good{x}:
      ih(S.Good{x})

def carry(+item: S.Value, +i: Nat, update: @+x:S.Value -> S.Value,
          f: @+a:S.Value -> @+b:S.Value -> S.Value,
          g: @+v:S.Value -> S.Value,
          ih: @+v:S.Value -> {f(v,S.word(1n+i)) == g(v) : S.Value}) ->
  {S.resume(S.bind(item,+x => S.apply(~S.pair,update(x),S.word(1n+i))),f) ==
   S.bind(item,+x => S.bind(update(x),g)) : S.Value}:
  match item:
    case S.Fault{}:
      {==}
    case S.Good{x}:
      carry_step(update(S.Good{x}),i,f,g,ih)
