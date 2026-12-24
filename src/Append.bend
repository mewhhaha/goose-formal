import Base
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Token.bend as Token

# A push compares the end of the reservation, the cursor and the new
# length with the length that it read first. All of them are that length.
def settled(+same: Bool, +done: S.Value) -> S.Value:
  S.choose(S.bit(Bool.and(Bool.and(Bool.and(same,True{}),Bool.and(same,Bool.and(same,True{}))),Bool.and(same,True{}))),
    S.choose(S.bit(same),done,S.Fault{}),S.Fault{})

def appended(+n: Nat, +done: S.Value) -> {settled(Nat.is_eq(n,n),done) == done : S.Value}:
  %Equal.sym(Bool,Nat.is_eq(n,n),True{},Q.reflexive(n)) : {settled(_,done) == done : S.Value}
  {==}

def truth(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},Token.yes(S.bit(False{}),ok))
