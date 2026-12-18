import Base
import ./Semantics.bend as S
import ./Wasm.bend as W
import ./Bits.bend as B
import ./Signed.bend as Z
import ./Complement.bend as C
import ./CursorGroups.bend as P
import ./Leb.bend as D
import ./Sleb.bend as T

# Each nonterminal digit removes seven magnitude bits. The final
# digit carries either six or seven, depending on signedness.
def Room(n: Nat,w: Nat,x: Nat) -> Type:
  match n:
    case 0n: Empty
    case 1n+i: Z.Below(x,Z.weight(Nat.add(w,D.bits(i))))

def commute(w: Nat,+i: Nat) ->
  {Nat.add(w,7n+i) == 7n+Nat.add(w,i) : Nat}:
  match w:
    case 0n: {==}
    case 1n+j:
      +j = j
      %commute(j,i) : {1n+Nat.add(j,7n+i) == 1n+_ : Nat}
      {==}

def shrink(n: Nat,+w: Nat,+x: Nat,+y: Nat,
           eq: {B.high(w,x) == 1n+y : Nat},fit: Room(1n+n,w,x)) ->
  Room(n,w,B.high(7n,x)):
  match n:
    case 0n:
      D.positive(y,%eq : Z.Below(_,1n) D.quotient(w,0n,x,fit))
    case 1n+i:
      +k = D.bits(i)
      D.quotient(7n,Nat.add(w,k),x,%commute(w,k) : Z.Below(x,Z.weight(_)) fit)

def turn(+n: Nat,+w: Nat,+s: Bool,+x: Nat,+xs: List<&2,Nat>,+at: Nat,+q: Nat,
         eq: {B.high(w,x) == q : Nat},fit: Room(1n+n,w,x),
         ih: Room(n,w,B.high(7n,x)) ->
           {W.group_machine(n,w,s,B.high(7n,x),S.replace_byte(xs,at,128n+S.leb_word(7n,s,x)),1n+at) ==
            S.write_groups(S.group_tail(n,w,s,B.high(7n,x)),S.replace_byte(xs,at,128n+S.leb_word(7n,s,x)),1n+at) : S.Value}) ->
  {W.group_next(q,S.leb_word(7n,s,x),xs,at,
    W.group_machine(n,w,s,B.high(7n,x),S.replace_byte(xs,at,128n+S.leb_word(7n,s,x)),1n+at)) ==
   S.write_groups(S.group_byte(S.leb_word(7n,s,x),q,S.group_tail(n,w,s,B.high(7n,x))),xs,at) : S.Value}:
  match q:
    case 0n: {==}
    case 1n+y: ih(shrink(n,w,x,y,eq,fit))

def machine(+n: Nat,+w: Nat,+s: Bool,+x: Nat,+xs: List<&2,Nat>,+at: Nat,fit: Room(n,w,x)) ->
  {W.group_machine(n,w,s,x,xs,at) == S.write_groups(S.group_tail(n,w,s,x),xs,at) : S.Value}:
  match n:
    case 0n:
      match fit:
    case 1n+i:
      +i = i
      turn(i,w,s,x,xs,at,B.high(w,x),{==},fit,
        p => machine(i,w,s,B.high(7n,x),S.replace_byte(xs,at,128n+S.leb_word(7n,s,x)),1n+at,p))

# Avoid normalizing the weight of the entire 64-bit input.
def unsigned(n: Nat,x: Nat,fit: D.Fits(1n+n,x)) -> Room(1n+n,7n,x):
  fit

def signed(n: Nat,+s: Bool,+x: Nat,fit: T.Fits(1n+n,C.word(64n,s,x))) ->
  Room(1n+n,6n,S.leb_word(64n,s,x)):
  %Equal.sym(Nat,S.leb_word(64n,s,x),C.word(64n,s,x),P.word(64n,s,x)) :
    Room(1n+n,6n,_) fit

def execute(+mode: Bool,+x: Nat,+xs: List<&2,Nat>,+at: Nat) ->
  {W.group_entry(mode,x,xs,at) == S.write_groups(S.immediate(mode,x),xs,at) : S.Value}:
  match mode:
    case False{}:
      machine(10n,7n,False{},B.low(64n,x),xs,at,unsigned(9n,B.low(64n,x),D.word(x)))
    case True{}:
      +s = B.test(63n,x)
      machine(10n,6n,s,S.leb_word(64n,s,x),xs,at,signed(9n,s,x,T.capacity(x)))

def result(+mode: Bool,+xs: List<&2,Nat>,+at: Nat,+x: Nat) ->
  {S.within(Nat.is_lt(9n+at,S.count(xs)),W.group_entry(mode,x,xs,at)) ==
    S.slice_groups(mode,S.view(xs),S.word(at),S.word(x)) : S.Value}:
  %execute(mode,x,xs,at) :
    {S.within(Nat.is_lt(9n+at,S.count(xs)),W.group_entry(mode,x,xs,at)) ==
     S.within(Nat.is_lt(9n+at,S.count(xs)),_) : S.Value}
  {==}
