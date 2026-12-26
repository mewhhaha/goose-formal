import Base
import ./Bits.bend as B
import ./Falling.bend as Falling
import ./Goose.bend as G
import ./Groups.bend as Groups
import ./Immediate.bend as IM
import ./Leb.bend as Leb
import ./Recursion.bend as Rec
import ./Residue.bend as Residue
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Threshold.bend as Threshold
import ./Unfolding.bend as Unfold

# The groups of seven bits that a short number is written with.
def zero(+q: Nat, ok: Rec.Yes(Nat.is_eq(q,0n))) -> {q == 0n : Nat}:
  match q:
    case 0n: {==}
    case 1n+k: Empty.absurd({1n+k == 0n : Nat},Rec.never(ok))

def stops(+k: Nat, +x: Nat, fit: Z.Below(x,Z.weight(k))) -> {B.high(k,x) == 0n : Nat}:
  zero(B.high(k,x),%Groups.small(k,x) : Rec.Yes(_) Residue.smaller(x,Z.weight(k),fit))

def last(+n: Nat, +x: Nat, stop: {B.high(7n,x) == 0n : Nat}) -> {Leb.encode(1n+n,x) == [B.low(7n,x)] : List<&2,Nat>}:
  %Equal.sym(Nat,B.high(7n,x),0n,stop) :
    {Leb.emit(B.low(7n,x),_,Leb.encode(n,B.high(7n,x))) == [B.low(7n,x)] : List<&2,Nat>}
  {==}

def single(+n: Nat, +x: Nat, +clear: {False{} == Z.high(7n,x) : Bool}) -> {[x] == Leb.encode(1n+n,x) : List<&2,Nat>}:
  +sign : {Z.high(7n,x) == False{} : Bool} = Equal.sym(Bool,False{},Z.high(7n,x),clear)
  %B.recover(7n,x,Falling.small(7n,x,sign)) : {[_] == Leb.encode(1n+n,x) : List<&2,Nat>}
  Equal.sym(List<&2,Nat>,Leb.encode(1n+n,x),[B.low(7n,x)],last(n,x,stops(7n,x,Falling.small(7n,x,sign))))

def one(+n: Nat, +x: Nat, fit: Z.Below(x,Z.weight(7n))) -> {[x] == Leb.encode(1n+n,x) : List<&2,Nat>}:
  single(n,x,Unfold.clear(7n,x,fit))

# A number that is not below 128 has more than one group.
def more(+n: Nat, +x: Nat, +q: Nat, same: {B.high(7n,x) == q : Nat}, over: {Nat.is_eq(B.high(7n,x),0n) == False{} : Bool}) ->
  {(128n+B.low(7n,x)) <> Leb.encode(n,B.high(7n,x)) == Leb.encode(1n+n,x) : List<&2,Nat>}:
  match q:
    case 0n: Empty.absurd({(128n+B.low(7n,x)) <> Leb.encode(n,B.high(7n,x)) == Leb.encode(1n+n,x) : List<&2,Nat>},
      Rec.never(%over : {_ == True{} : Bool} %Equal.sym(Nat,B.high(7n,x),0n,same) : {Nat.is_eq(_,0n) == True{} : Bool} {==}))
    case 1n+k:
      %Equal.sym(Nat,B.high(7n,x),1n+k,same) :
        {(128n+B.low(7n,x)) <> Leb.encode(n,B.high(7n,x)) == Leb.emit(B.low(7n,x),_,Leb.encode(n,B.high(7n,x))) : List<&2,Nat>}
      {==}

# What a test of the emitted code or of the source says about it.
def ordered(+c: Cmp, +d: Cmp, over: {Cmp.is_lt(c) == False{} : Bool}, order: {c == d : Cmp}) -> {Cmp.is_lt(d) == False{} : Bool}:
  %order : {Cmp.is_lt(_) == False{} : Bool}
  over

def above(+c: Cmp, over: {True{} == Cmp.is_ge(c) : Bool}) -> {Cmp.is_lt(c) == False{} : Bool}:
  match c:
    case LT{}: Equal.sym(Bool,False{},True{},Equal.sym(Bool,True{},False{},over))
    case EQ{}: {==}
    case GT{}: {==}

def under(+c: Cmp, below: {False{} == Cmp.is_ge(c) : Bool}) -> {Cmp.is_lt(c) == True{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: below
    case GT{}: below

def limited(+k: Nat, +x: Nat, +top: Nat, clear: {Z.high(k,top) == False{} : Bool}, below: {False{} == Cmp.is_ge(Nat.cmp(x,1n+top)) : Bool}) ->
  Z.Below(x,Z.weight(k)):
  Threshold.grow(x,1n+top,Z.weight(k),Falling.below(x,1n+top,under(Nat.cmp(x,1n+top),below)),Falling.small(k,top,clear))

def two(+n: Nat, +x: Nat, over: {Cmp.is_lt(Nat.cmp(x,128n)) == False{} : Bool}, fit: Z.Below(x,Z.weight(14n))) ->
  {[Unfold.mark(x),B.high(7n,x)] == Leb.encode(2n+n,x) : List<&2,Nat>}:
  +q = B.high(7n,x)
  %Equal.sym(Nat,Unfold.mark(x),128n+B.low(7n,x),Unfold.marked(x)) : {[_,q] == Leb.encode(2n+n,x) : List<&2,Nat>}
  %more(1n+n,x,q,{==},%Groups.small(7n,x) : {_ == False{} : Bool} over) :
    {[128n+B.low(7n,x),q] == _ : List<&2,Nat>}
  %one(n,q,Unfold.shifted(7n,7n,14n,x,{==},fit)) : {[128n+B.low(7n,x),q] == (128n+B.low(7n,x)) <> _ : List<&2,Nat>}
  {==}

# The writer of an instruction adds its opcode and the digits.
def bytes(+n: Nat, +xs: List<&2,Nat>, +tag: Nat, +a: Nat, +b: Nat, +run: S.Value, same: {a == b : Nat},
          ran: {run == S.Good{S.Buffer{xs,tag <> Leb.encode(n,a)}} : S.Value}) -> {run == S.Good{S.Buffer{xs,tag <> Leb.encode(n,b)}} : S.Value}:
  %same : {run == S.Good{S.Buffer{xs,tag <> Leb.encode(n,_)}} : S.Value}
  ran

# The same program with its values written in another way. It stays a variable, or a comparison would run it.
def placed(+run: G.Expr, +from: G.Env, +env: G.Env, +policy: S.Policy, +to: S.Value, same: {from == env : G.Env},
           ran: {G.execute(run,from,policy) == to : S.Value}) -> {G.execute(run,env,policy) == to : S.Value}:
  %same : {G.execute(run,_,policy) == to : S.Value}
  ran
