import Base
import ./Bounds.bend as A
import ./Packing.bend as P
import ./Semantics.bend as S
import ./Token.bend as T
import ./Wasm.bend as W

def Difference(+lo: Nat, +hi: Nat) -> Type:
  {S.difference(64n,hi,lo) == Nat.sub(hi,lo) : Nat} &
  {Nat.add(lo,S.difference(64n,hi,lo)) == hi : Nat}

def lift(+i: Nat, +j: Nat, pair: Difference(i,j)) -> Difference(1n+i,1n+j):
  (len,back) = pair
  (len,%back : {1n+Nat.add(i,S.difference(64n,j,i)) == 1n+_ : Nat} {==})

# For an ordered interval the low 64 bits of the difference are the
# exact length. Adding that length to its start recovers the endpoint.
def exact(+lo: Nat, +hi: Nat, p: A.Truth(Nat.is_le(lo,hi))) ->
  Difference(lo,hi):
  match lo hi:
    case 0n 0n:
      ({==},{==})
    case 0n 1n+n:
      ({==},{==})
    case 1n+i 0n:
      match p:
    case 1n+i 1n+j:
      +i = i
      +j = j
      lift(i,j,exact(i,j,p))

def region(+lo: Nat, +n: Nat, size: Nat, data: List<&2,Nat>) -> S.Value:
  S.choose(S.bit(Nat.is_le(Nat.add(lo,n),size)),S.Good{S.View{lo,n,data}},S.Fault{})

def test(rev: Bool, big: Bool, hit: S.Value) -> S.Value:
  S.choose(S.bit(Bool.or(rev,big)),S.Fault{},hit)

def finish(ok: Bool, a: S.Value, b: S.Value, eq: {a == b : S.Value}) ->
  {test(False{},Bool.not(ok),S.choose(S.bit(ok),a,S.Fault{})) == S.within(ok,b) : S.Value}:
  match ok:
    case True{}:
      eq
    case False{}:
      {==}

def view(+data: List<&2,Nat>, +lo: Nat, +a: Nat, +b: Nat, eq: {a == b : Nat}) ->
  {S.Good{S.View{lo,a,data}} == S.Good{S.View{lo,b,data}} : S.Value}:
  %eq : {S.Good{S.View{lo,a,data}} == S.Good{S.View{lo,_,data}} : S.Value} {==}

def bounded(+lo: Nat, +hi: Nat, +size: Nat, +data: List<&2,Nat>, pair: Difference(lo,hi)) ->
  {test(False{},Bool.not(Nat.is_le(hi,size)),region(lo,S.difference(64n,hi,lo),size,data)) ==
    S.within(Nat.is_le(hi,size),S.Good{S.View{lo,Nat.sub(hi,lo),data}}) : S.Value}:
  (len,back) = pair
  +n = S.difference(64n,hi,lo)
  +a : S.Value = S.Good{S.View{lo,n,data}}
  +b : S.Value = S.Good{S.View{lo,Nat.sub(hi,lo),data}}
  +big = Bool.not(Nat.is_le(hi,size))
  %Equal.sym(Nat,Nat.add(lo,n),hi,back) :
    {test(False{},big,S.choose(S.bit(Nat.is_le(_,size)),a,S.Fault{})) == S.within(Nat.is_le(hi,size),b) : S.Value}
  finish(Nat.is_le(hi,size),a,b,view(data,lo,n,Nat.sub(hi,lo),len))

def pack(+ok: Bool, +lo: Nat, +hi: Nat, +size: Nat, +data: List<&2,Nat>,
         proof: A.Truth(ok) -> Difference(lo,hi)) ->
  {test(Bool.not(ok),Bool.not(Nat.is_le(hi,size)),region(lo,S.difference(64n,hi,lo),size,data)) ==
    S.within(ok,S.within(Nat.is_le(hi,size),S.Good{S.View{lo,Nat.sub(hi,lo),data}})) : S.Value}:
  match ok:
    case False{}:
      {==}
    case True{}:
      bounded(lo,hi,size,data,proof(Unit{}))

def swap(a: Bool, b: Bool, v: S.Value) ->
  {S.within(a,S.within(b,v)) == S.within(b,S.within(a,v)) : S.Value}:
  match a b:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def checked(+data: List<&2,Nat>, +lo: Nat, +hi: Nat) -> S.Value:
  test(W.greater(lo,hi),W.greater(hi,S.count(data)),region(lo,S.difference(64n,hi,lo),S.count(data),data))

def slice(+data: List<&2,Nat>, +lo: Nat, +hi: Nat) ->
  {checked(data,lo,hi) == S.within(Nat.is_le(hi,S.count(data)),
    S.within(Nat.is_le(lo,hi),S.Good{S.View{lo,Nat.sub(hi,lo),data}})) : S.Value}:
  +n = S.count(data)
  +out : S.Value = S.Good{S.View{lo,Nat.sub(hi,lo),data}}
  +v = region(lo,S.difference(64n,hi,lo),n,data)
  +ok = Nat.is_le(lo,hi)
  +fits = Nat.is_le(hi,n)
  %swap(ok,fits,out) : {checked(data,lo,hi) == _ : S.Value}
  %Equal.sym(Bool,W.greater(lo,hi),Bool.not(ok),P.greater(lo,hi)) :
    {test(_,W.greater(hi,n),v) == S.within(ok,S.within(fits,out)) : S.Value}
  %Equal.sym(Bool,W.greater(hi,n),Bool.not(fits),P.greater(hi,n)) :
    {test(Bool.not(ok),_,v) == S.within(ok,S.within(fits,out)) : S.Value}
  pack(ok,lo,hi,n,data,p => exact(lo,hi,p))

def row(+order: Cmp, data: List<&2,Nat>, +r: List<&2,Nat>) -> S.Value:
  S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},
    S.choose(S.bit(Cmp.is_lt(order)),checked(data,T.start(r),T.stop(r)),S.Fault{}))

def indexed(+order: Cmp, +data: List<&2,Nat>, +r: List<&2,Nat>) ->
  {row(order,data,r) == T.read(data,r,Cmp.is_lt(order)) : S.Value}:
  match order:
    case LT{}:
      slice(data,T.start(r),T.stop(r))
    case EQ{}:
      {==}
    case GT{}:
      {==}

def branch(+neg: Bool, +past: Bool, +order: Cmp, +data: List<&2,Nat>, +r: List<&2,Nat>) ->
  {S.choose(S.bit(neg),S.view(Nil{}),S.choose(S.bit(Bool.not(past)),row(order,data,r),S.view(Nil{}))) ==
   S.choose(T.logic(neg,past),S.view(Nil{}),T.read(data,r,Cmp.is_lt(order))) : S.Value}:
  match neg past:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      indexed(order,data,r)

# Keeping the address as its three payloads in locals preserves the
# pointer and length projections and the value returned to Goose.
def eager(low: Nat, mid: Nat, high: Nat) -> W.Slot:
  W.Packed{W.number(W.Groups{low,W.number(W.Groups{mid,high})}),0n,Nil{}}

def pointer(x: W.Slot, ls: W.Locals, s: W.Stack, state: W.State, m: Nat) -> W.Flow:
  W.step(W.Wrap64{},W.Push{x,s},ls,state,m)

def length(x: W.Slot, ls: W.Locals, s: W.Stack, state: W.State, m: Nat) -> W.Flow:
  W.step(W.Shr64{},W.Push{W.Long{32n},W.Push{x,s}},ls,state,m)

law empty_slice:
  for +lo: Nat
  for +mid: Nat
  for +hi: Nat
  for +ls: W.Locals
  for +s: W.Stack
  for +state: W.State
  for +m: Nat
  for +a: Nat
  for +b: Nat
  {W.add64(a,b,W.EmptySlice{lo,mid,hi},ls,s,state) == W.add64(a,b,eager(lo,mid,hi),ls,s,state) : W.Flow} &
  {W.product(W.EmptySlice{lo,mid,hi},W.Long{a}) == W.product(eager(lo,mid,hi),W.Long{a}) : S.Value} &
  {pointer(W.EmptySlice{lo,mid,hi},ls,s,state,m) == pointer(eager(lo,mid,hi),ls,s,state,m) : W.Flow} &
  {length(W.EmptySlice{lo,mid,hi},ls,s,state,m) == length(eager(lo,mid,hi),ls,s,state,m) : W.Flow} &
  {W.result(W.Push{W.EmptySlice{lo,mid,hi},W.EmptyStack{}}) ==
   W.result(W.Push{eager(lo,mid,hi),W.EmptyStack{}}) : S.Value}

def empty_slice(lo,mid,hi,ls,s,state,m,a,b):
  ({==},{==},{==},{==},{==})
