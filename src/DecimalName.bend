import Base
import ./Bits.bend as B
import ./DecimalCaller.bend as Caller
import ./DecimalField.bend as F
import ./DecimalParts.bend as P
import ./Parts.bend as Parts
import ./Semantics.bend as S
import ./Target.bend as T
import ./Wasm.bend as W

# Writers that take the byte array itself append a prefix of any length
# and one number. The prefix leaves no closed count, so its space tests
# stay in the result of the run until the counts are known.
def called(+same: Bool,+wide: Bool) -> Bool:
  Bool.and(same,Bool.and(same,wide))

# The free bytes before any append and before the prefix decide the
# tests up to the call. The tests of a last append follow.
def tests(+all: Bool,+fits: Bool,+same: Bool,+wide: Bool,+last: List<&2,Bool>) -> List<&2,Bool>:
  all <> fits <> all <> fits <> fits <> same <> fits <> called(same,wide) <> last

# One last byte is written with six equal tests of the bytes that remain.
def byte_tests(+free: Nat) -> List<&2,Bool>:
  F.spaced(6n,1n,free,Nil{})

def Room(+n: Nat,+all: Nat,+fits: Nat) -> Type:
  {Nat.is_le(n,all) == True{} : Bool} & {Nat.is_le(n,fits) == True{} : Bool} & {Nat.is_le(Nat.add(n,64n),fits) == True{} : Bool}

def passed(+all: Bool,+fits: Bool,+same: Bool,+wide: Bool,+last: List<&2,Bool>,+end: W.Ended,
           room: {all == True{} : Bool} & {fits == True{} : Bool} & {wide == True{} : Bool},two: {True{} == same : Bool}) ->
  {F.guarded(tests(all,fits,same,wide,last),end) == F.guarded(last,end) : W.Ended}:
  (zero,one,three) = room
  +goal = F.guarded(last,end)
  %Equal.sym(Bool,all,True{},zero) : {F.guarded(tests(_,fits,same,wide,last),end) == goal : W.Ended}
  %Equal.sym(Bool,fits,True{},one) : {F.guarded(tests(True{},_,same,wide,last),end) == goal : W.Ended}
  %two : {F.guarded(tests(True{},True{},_,wide,last),end) == goal : W.Ended}
  %Equal.sym(Bool,wide,True{},three) : {F.guarded(tests(True{},True{},True{},_,last),end) == goal : W.Ended}
  {==}

def guarded(+n: Nat,+all: Nat,+fits: Nat,+last: List<&2,Bool>,+end: W.Ended) -> W.Ended:
  F.guarded(tests(Nat.is_le(n,all),Nat.is_le(n,fits),Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),fits),last),end)

def cleared(+n: Nat,+all: Nat,+fits: Nat,+last: List<&2,Bool>,+end: W.Ended,room: Room(n,all,fits)) ->
  {guarded(n,all,fits,last,end) == F.guarded(last,end) : W.Ended}:
  passed(Nat.is_le(n,all),Nat.is_le(n,fits),Nat.is_eq(n,n),Nat.is_le(Nat.add(n,64n),fits),last,end,room,Parts.valid(n))

def byte_left(+free: Nat,+end: W.Ended,one: {free == 1n : Nat}) -> {F.guarded(byte_tests(free),end) == end : W.Ended}:
  %Equal.sym(Nat,free,1n,one) : {F.guarded(byte_tests(_),end) == end : W.Ended}
  {==}

def ending(+calls: F.Calls,+last: List<&2,Nat>) -> W.Ended:
  W.Ended{F.slots(T.writer0(),calls),P.result(Nil{},last)}

def one(+before: List<&2,Nat>,+x: Nat,+header: Nat) -> F.Calls:
  F.Pending{B.low(64n,x),header,before,F.NoneLeft{}}

# The word of the call is already reduced to 64 bits.
def meaning(+before: List<&2,Nat>,+x: Nat,+header: Nat) ->
  {F.text(one(before,x,header)) == S.concat(before,S.signed_digits(B.low(64n,x))) : List<&2,Nat>}:
  +v = B.low(64n,x)
  %Equal.sym(Nat,B.low(64n,v),v,P.masked(64n,x)) :
    {S.concat(before,S.signed_digits(_)) == S.concat(before,S.signed_digits(v)) : List<&2,Nat>}
  {==}

# Every byte that the run and its call append, in order.
def written(+end: W.Ended,+before: List<&2,Nat>,+x: Nat,+header: Nat,+last: List<&2,Nat>,+xs: List<&2,Nat>,+m: Nat,
            same: {end == ending(one(before,x,header),last) : W.Ended}) ->
  {W.field_result_of(end,xs,m) == P.result(xs,S.concat(S.concat(before,S.signed_digits(B.low(64n,x))),last)) : S.Value}:
  +calls = one(before,x,header)
  %meaning(before,x,header) : {W.field_result_of(end,xs,m) == P.result(xs,S.concat(_,last)) : S.Value}
  F.finished(end,calls,T.writer0(),last,xs,m,same,Caller.written(calls,m))
