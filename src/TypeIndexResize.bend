import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./Wasm.bend as W

# The checks of a resize from zero to x rows, in the order of the
# optimized code. The filled rows are published only behind all of them.
def counted(+k: Nat, +size: Nat, +count: Nat, +done: S.Value) -> S.Value:
  S.choose(S.bit(Bool.and(Bool.and(Nat.is_eq(k,k),Nat.is_eq(k,k)),Nat.is_eq(k,count))),S.choose(S.bit(Nat.is_eq(size,count)),done,S.Fault{}),S.Fault{})

def enlarged(+size: Nat, +fill: S.Value, +done: S.Value) -> S.Value:
  +more = Nat.is_gt(size,0n)
  S.choose(S.bit(more),S.choose(S.bit(more),S.choose(S.bit(W.has_table(fill)),
    counted(S.shortfall(0n,size),size,S.rows(W.table_rows(fill)),done),S.Fault{}),S.Fault{}),S.Fault{})

def checks(+x: Nat, +fill: S.Value, +done: S.Value) -> S.Value:
  S.choose(S.bit(Cmp.is_lt(Z.compare(x,0n))),S.Fault{},S.choose(S.bit(Z.high(32n,x)),S.Fault{},enlarged(B.low(32n,x),fill,done)))

def all_rows(+n: Nat, +cells: List<&2,S.Cell>, +done: S.Value) ->
  {counted(n,n,S.rows(S.repeated_cells(n,cells)),done) == done : S.Value}:
  %Equal.sym(Nat,S.rows(S.repeated_cells(n,cells)),n,E.repeated(n,cells)) : {counted(n,n,_,done) == done : S.Value}
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) :
    {S.choose(S.bit(Bool.and(Bool.and(_,_),_)),S.choose(S.bit(_),done,S.Fault{}),S.Fault{}) == done : S.Value}
  {==}

def growth(+x: Nat, +cells: List<&2,S.Cell>, +done: S.Value) ->
  {enlarged(x,S.table(S.repeated_cells(S.shortfall(0n,x),cells)),done) == S.within(Nat.is_lt(0n,x),done) : S.Value}:
  match x:
    case 0n: {==}
    case 1n+j: all_rows(1n+j,cells,done)

def natural(x: Nat) -> {Nat.is_lt(x,0n) == False{} : Bool}:
  match x:
    case 0n: {==}
    case 1n+n: {==}

def refused(negative: Bool) -> {S.choose(S.bit(negative),S.Fault{},S.Fault{}) == S.Fault{} : S.Value}:
  match negative:
    case True{}: {==}
    case False{}: {==}

def signed(+x: Nat, +cells: List<&2,S.Cell>, +done: S.Value, +negative: Bool, +big: Bool,
           low: {big == False{} : Bool} -> {Z.high(32n,x) == False{} : Bool}, sign: {big == False{} : Bool} -> {negative == False{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_lt(Z.order(negative,False{},x,0n))),S.Fault{},S.choose(S.bit(big),S.Fault{},
     enlarged(B.low(32n,x),S.table(S.repeated_cells(S.shortfall(0n,B.low(32n,x)),cells)),done))) ==
   S.within(Bool.and(Bool.not(big),Nat.is_lt(0n,x)),done) : S.Value}:
  match big:
    case True{}: refused(Cmp.is_lt(Z.order(negative,False{},x,0n)))
    case False{}:
      +goal = S.within(Nat.is_lt(0n,x),done)
      %Equal.sym(Bool,negative,False{},sign({==})) : {S.choose(S.bit(Cmp.is_lt(Z.order(_,False{},x,0n))),S.Fault{},
        enlarged(B.low(32n,x),S.table(S.repeated_cells(S.shortfall(0n,B.low(32n,x)),cells)),done)) == goal : S.Value}
      %Equal.sym(Bool,Nat.is_lt(x,0n),False{},natural(x)) : {S.choose(S.bit(_),S.Fault{},
        enlarged(B.low(32n,x),S.table(S.repeated_cells(S.shortfall(0n,B.low(32n,x)),cells)),done)) == goal : S.Value}
      %Equal.sym(Nat,B.low(32n,x),x,E.bits(32n,x,low({==}))) :
        {enlarged(_,S.table(S.repeated_cells(S.shortfall(0n,_),cells)),done) == goal : S.Value}
      growth(x,cells,done)

# The optimized checks allow exactly the sizes of the source effect.
def allowed(+x: Nat, +cells: List<&2,S.Cell>, +done: S.Value) ->
  {checks(x,S.table(S.repeated_cells(S.shortfall(0n,B.low(32n,x)),cells)),done) == S.within(S.enlarges(0n,x),done) : S.Value}:
  signed(x,cells,done,Z.high(63n,x),Z.high(32n,x),low => low,low => E.above(31n,32n,x,low))

def shortened(+x: Nat, big: Bool, low: {big == False{} : Bool} -> {Z.high(32n,x) == False{} : Bool}, -done: Nat -> S.Value) ->
  {S.within(Bool.and(Bool.not(big),Nat.is_lt(0n,x)),done(B.low(32n,x))) == S.within(Bool.and(Bool.not(big),Nat.is_lt(0n,x)),done(x)) : S.Value}:
  match big:
    case True{}: {==}
    case False{}:
      %Equal.sym(Nat,B.low(32n,x),x,E.bits(32n,x,low({==}))) : {S.within(Nat.is_lt(0n,x),done(_)) == S.within(Nat.is_lt(0n,x),done(x)) : S.Value}
      {==}

# An admitted size loses nothing when it is narrowed to an u32.
def exact(+x: Nat, -done: Nat -> S.Value) ->
  {S.within(S.enlarges(0n,x),done(B.low(32n,x))) == S.within(S.enlarges(0n,x),done(x)) : S.Value}:
  shortened(x,Z.high(32n,x),low => low,done)
