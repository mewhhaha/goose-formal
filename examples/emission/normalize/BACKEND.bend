import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./PROOF.bend as P
import ./Query.bend as Q
import ./Refine.bend as R
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./Trail.bend as T
import ./TrailRow.bend as F
import ./TypeQuery.bend as K
import ./Wasm.bend as W

# The compiled code reads the kind up to four times, the width and the flags
# once each, and checks the ID again for every read. A run through all of
# these tests at once is too large to compute. Each case below fixes the
# tests, and its route lists them. The numbers count the tests in between
# that the code settles itself, such as the stack checks.
def fork(skip: Nat, taken: Bool, rest: T.Route) -> T.Route:
  T.Turn{skip,taken,rest}

def row(skip: Nat, rest: T.Route) -> T.Route:
  fork(skip,False{},fork(5n,True{},fork(6n,True{},rest)))

# The kind is an integer's, and the width is read next.
def sized(rest: T.Route) -> T.Route:
  row(5n,fork(3n,True{},row(0n,fork(3n,True{},fork(5n,False{},fork(1n,True{},rest))))))

# The kind is neither a Boolean's nor a reference's, so the flags decide.
def signed(even: Bool, rest: T.Route) -> T.Route:
  row(0n,fork(3n,False{},row(0n,fork(3n,True{},row(0n,fork(3n,even,rest))))))

def Follows(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
            r: T.Route, ys: List<&2,Nat>) -> Type:
  T.Reaches(Target.code(),r,Target.inputs(types,out,id,ptr,record,data,header),
    W.initial(W.get(Target.inputs(types,out,id,ptr,record,data,header),1n)),m,56n,S.Good{S.Buffer{out,ys}})

def space() -> {56n == W.reservation(Target.code()) : Nat}:
  {==}

def Low(+id: Nat, b: Bool) -> Data: {Cmp.is_lt(Z.compare(id,0n)) == b : Bool}
def Past(+types: List<&2,List<&2,Nat>>, +id: Nat, b: Bool) -> Data: {Cmp.is_ge(Z.compare(id,S.rows(types))) == b : Bool}
def Inside(+types: List<&2,List<&2,Nat>>, +id: Nat, b: Bool) -> Data: {Nat.is_lt(id,S.rows(types)) == b : Bool}
def Is(+types: List<&2,List<&2,Nat>>, +id: Nat, field: Nat, n: Nat, b: Bool) -> Data: {Nat.is_eq(L.column(types,id,field),n) == b : Bool}
def Even(+types: List<&2,List<&2,Nat>>, +id: Nat, b: Bool) -> Data:
  {Bool.not(Bool.not(Nat.is_eq(B.push(B.odd(L.column(types,id,5n)),0n),0n))) == b : Bool}

# The proof of a case answers each fork of its route with an equation.
def negative_route() -> T.Route:
  fork(5n,True{},fork(2n,True{},T.Ahead{}))

def negative(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,True{})) ->
  Follows(types,out,id,ptr,record,data,header,m,negative_route(),[]):
  (n,(n,{==}))

def beyond_route() -> T.Route:
  fork(5n,False{},fork(5n,False{},fork(1n,False{},fork(5n,False{},T.Ahead{}))))

def beyond(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,True{})) ->
  Follows(types,out,id,ptr,record,data,header,m,beyond_route(),[]):
  (n,(F.affirmed(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(n,(F.affirmed(Cmp.is_ge(Z.compare(id,S.rows(types))),p),{==}))))

def boolean_route() -> T.Route:
  row(5n,fork(3n,False{},T.Ahead{}))

def boolean(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,False{}), +i: Inside(types,id,True{}), +two: Is(types,id,0n,2n,True{})) ->
  Follows(types,out,id,ptr,record,data,header,m,boolean_route(),[69n,69n]):
  (n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.affirmed(Nat.is_eq(L.column(types,id,0n),2n),two),{==}))))

def other_route() -> T.Route:
  row(5n,fork(3n,True{},row(0n,fork(3n,False{},T.Ahead{}))))

def other(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,False{}), +i: Inside(types,id,True{}), +two: Is(types,id,0n,2n,False{}), +three: Is(types,id,0n,3n,False{})) ->
  Follows(types,out,id,ptr,record,data,header,m,other_route(),[]):
  (n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),2n),two),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.affirmed(Bool.not(Nat.is_eq(L.column(types,id,0n),3n)),F.denied(Nat.is_eq(L.column(types,id,0n),3n),three)),{==}))))))))

def wide_route() -> T.Route:
  sized(fork(3n,True{},fork(0n,True{},T.Ahead{})))

def wide(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,False{}), +i: Inside(types,id,True{}), +two: Is(types,id,0n,2n,False{}), +three: Is(types,id,0n,3n,True{}), +byte: Is(types,id,2n,8n,False{}), +short: Is(types,id,2n,16n,False{})) ->
  Follows(types,out,id,ptr,record,data,header,m,wide_route(),[]):
  (n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),2n),two),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Bool.not(Nat.is_eq(L.column(types,id,0n),3n)),F.affirmed(Nat.is_eq(L.column(types,id,0n),3n),three)),(F.below(Nat.cmp(id,S.rows(types)),i),(i,(F.denied(Nat.is_eq(L.column(types,id,2n),8n),byte),(F.denied(Nat.is_eq(L.column(types,id,2n),16n),short),{==}))))))))))))

def signed_byte_route() -> T.Route:
  sized(fork(3n,False{},signed(True{},fork(11n,True{},T.Ahead{}))))

def signed_byte(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,False{}), +i: Inside(types,id,True{}), +two: Is(types,id,0n,2n,False{}), +three: Is(types,id,0n,3n,True{}), +seven: Is(types,id,0n,7n,False{}), +byte: Is(types,id,2n,8n,True{}), +short: Is(types,id,2n,16n,False{}), +even: Even(types,id,True{})) ->
  Follows(types,out,id,ptr,record,data,header,m,signed_byte_route(),[192n]):
  (n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),2n),two),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Bool.not(Nat.is_eq(L.column(types,id,0n),3n)),F.affirmed(Nat.is_eq(L.column(types,id,0n),3n),three)),(F.below(Nat.cmp(id,S.rows(types)),i),(i,(F.affirmed(Nat.is_eq(L.column(types,id,2n),8n),byte),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(two,(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),7n),seven),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(even,(F.denied(Nat.is_eq(L.column(types,id,2n),16n),short),{==}))))))))))))))))))))))))

def unsigned_byte_route() -> T.Route:
  sized(fork(3n,False{},signed(False{},fork(50n,True{},T.Ahead{}))))

def unsigned_byte(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,False{}), +i: Inside(types,id,True{}), +two: Is(types,id,0n,2n,False{}), +three: Is(types,id,0n,3n,True{}), +seven: Is(types,id,0n,7n,False{}), +byte: Is(types,id,2n,8n,True{}), +short: Is(types,id,2n,16n,False{}), +even: Even(types,id,False{})) ->
  Follows(types,out,id,ptr,record,data,header,m,unsigned_byte_route(),[65n,255n,1n,113n]):
  (n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),2n),two),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Bool.not(Nat.is_eq(L.column(types,id,0n),3n)),F.affirmed(Nat.is_eq(L.column(types,id,0n),3n),three)),(F.below(Nat.cmp(id,S.rows(types)),i),(i,(F.affirmed(Nat.is_eq(L.column(types,id,2n),8n),byte),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(two,(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),7n),seven),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(even,(F.denied(Nat.is_eq(L.column(types,id,2n),16n),short),{==}))))))))))))))))))))))))

def signed_short_route() -> T.Route:
  sized(fork(3n,True{},fork(0n,False{},signed(True{},T.Ahead{}))))

def signed_short(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,False{}), +i: Inside(types,id,True{}), +two: Is(types,id,0n,2n,False{}), +three: Is(types,id,0n,3n,True{}), +seven: Is(types,id,0n,7n,False{}), +byte: Is(types,id,2n,8n,False{}), +short: Is(types,id,2n,16n,True{}), +even: Even(types,id,True{})) ->
  Follows(types,out,id,ptr,record,data,header,m,signed_short_route(),[193n]):
  (n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),2n),two),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Bool.not(Nat.is_eq(L.column(types,id,0n),3n)),F.affirmed(Nat.is_eq(L.column(types,id,0n),3n),three)),(F.below(Nat.cmp(id,S.rows(types)),i),(i,(F.denied(Nat.is_eq(L.column(types,id,2n),8n),byte),(F.affirmed(Nat.is_eq(L.column(types,id,2n),16n),short),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(two,(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),7n),seven),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(even,{==}))))))))))))))))))))))))

def unsigned_short_route() -> T.Route:
  sized(fork(3n,True{},fork(0n,False{},signed(False{},T.Ahead{}))))

def unsigned_short(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
    +n: Low(id,False{}), +p: Past(types,id,False{}), +i: Inside(types,id,True{}), +two: Is(types,id,0n,2n,False{}), +three: Is(types,id,0n,3n,True{}), +seven: Is(types,id,0n,7n,False{}), +byte: Is(types,id,2n,8n,False{}), +short: Is(types,id,2n,16n,True{}), +even: Even(types,id,False{})) ->
  Follows(types,out,id,ptr,record,data,header,m,unsigned_short_route(),[65n,255n,255n,3n,113n]):
  (n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),2n),two),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Bool.not(Nat.is_eq(L.column(types,id,0n),3n)),F.affirmed(Nat.is_eq(L.column(types,id,0n),3n),three)),(F.below(Nat.cmp(id,S.rows(types)),i),(i,(F.denied(Nat.is_eq(L.column(types,id,2n),8n),byte),(F.affirmed(Nat.is_eq(L.column(types,id,2n),16n),short),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(two,(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(F.denied(Nat.is_eq(L.column(types,id,0n),7n),seven),(n,(F.denied(Cmp.is_ge(Z.compare(id,S.rows(types))),p),(i,(even,{==}))))))))))))))))))))))))

# The code that the source law gives, over the tests that the cases fix.
def shape(known: Bool, two: Bool, three: Bool, byte: Bool, short: Bool, +unsigned: Bool) -> List<&2,Nat>:
  Bool.pick(List<&2,Nat>,known,L.code(two,three,L.integer(byte,short,unsigned)),[])

# The compiled code shifts the flags left before it tests their lowest bit.
def even(+odd: Bool) -> {Bool.not(Bool.not(Nat.is_eq(B.push(odd,0n),0n))) == Bool.not(odd) : Bool}:
  match odd:
    case True{}: {==}
    case False{}: {==}

def evenness(+types: List<&2,List<&2,Nat>>, +id: Nat, +b: Bool, e: {L.unsigned(types,id) == b : Bool}) -> Even(types,id,Bool.not(b)):
  %e : Even(types,id,Bool.not(_))
  even(B.odd(L.column(types,id,5n)))

# Replace the tests in the source law by their values in one case.
def settled(+types: List<&2,List<&2,Nat>>, +id: Nat, -P: @ys: List<&2,Nat> -> Type,
    +known: Bool, +two: Bool, +three: Bool, +byte: Bool, +short: Bool, +unsigned: Bool,
    k: {L.known(types,id) == known : Bool},
    tw: {Nat.is_eq(L.column(types,id,0n),2n) == two : Bool},
    th: {Nat.is_eq(L.column(types,id,0n),3n) == three : Bool},
    b: {Nat.is_eq(L.column(types,id,2n),8n) == byte : Bool},
    s: {Nat.is_eq(L.column(types,id,2n),16n) == short : Bool},
    u: {L.unsigned(types,id) == unsigned : Bool},
    ok: P(shape(known,two,three,byte,short,unsigned))) -> P(L.normalize(types,id)):
  %Equal.sym(Bool,L.known(types,id),known,k) : P(shape(_,Nat.is_eq(L.column(types,id,0n),2n),Nat.is_eq(L.column(types,id,0n),3n),Nat.is_eq(L.column(types,id,2n),8n),Nat.is_eq(L.column(types,id,2n),16n),L.unsigned(types,id)))
  %Equal.sym(Bool,Nat.is_eq(L.column(types,id,0n),2n),two,tw) : P(shape(known,_,Nat.is_eq(L.column(types,id,0n),3n),Nat.is_eq(L.column(types,id,2n),8n),Nat.is_eq(L.column(types,id,2n),16n),L.unsigned(types,id)))
  %Equal.sym(Bool,Nat.is_eq(L.column(types,id,0n),3n),three,th) : P(shape(known,two,_,Nat.is_eq(L.column(types,id,2n),8n),Nat.is_eq(L.column(types,id,2n),16n),L.unsigned(types,id)))
  %Equal.sym(Bool,Nat.is_eq(L.column(types,id,2n),8n),byte,b) : P(shape(known,two,three,_,Nat.is_eq(L.column(types,id,2n),16n),L.unsigned(types,id)))
  %Equal.sym(Bool,Nat.is_eq(L.column(types,id,2n),16n),short,s) : P(shape(known,two,three,byte,_,L.unsigned(types,id)))
  %Equal.sym(Bool,L.unsigned(types,id),unsigned,u) : P(shape(known,two,three,byte,short,_))
  ok

# A known type's kind and width pick one of the cases.
def width(+types: List<&2,List<&2,Nat>>, +id: Nat, -P: @ys: List<&2,Nat> -> Type,
    +k: {L.known(types,id) == True{} : Bool}, +two: Is(types,id,0n,2n,False{}), +three: Is(types,id,0n,3n,True{}),
    signed_byte: @+w: Is(types,id,2n,8n,True{}) -> @+s: Is(types,id,2n,16n,False{}) -> @+e: Even(types,id,True{}) -> P([192n]),
    unsigned_byte: @+w: Is(types,id,2n,8n,True{}) -> @+s: Is(types,id,2n,16n,False{}) -> @+e: Even(types,id,False{}) -> P([65n,255n,1n,113n]),
    signed_short: @+w: Is(types,id,2n,8n,False{}) -> @+s: Is(types,id,2n,16n,True{}) -> @+e: Even(types,id,True{}) -> P([193n]),
    unsigned_short: @+w: Is(types,id,2n,8n,False{}) -> @+s: Is(types,id,2n,16n,True{}) -> @+e: Even(types,id,False{}) -> P([65n,255n,255n,3n,113n]),
    wide: @+w: Is(types,id,2n,8n,False{}) -> @+s: Is(types,id,2n,16n,False{}) -> P([])) -> P(L.normalize(types,id)):
  F.when(Nat.is_eq(L.column(types,id,2n),8n),P(L.normalize(types,id)),
    +w => F.when(L.unsigned(types,id),P(L.normalize(types,id)),
      +u => settled(types,id,P,True{},False{},True{},True{},False{},True{},k,two,three,w,F.apart(L.column(types,id,2n),8n,16n,w,{==}),u,
        unsigned_byte(w,F.apart(L.column(types,id,2n),8n,16n,w,{==}),evenness(types,id,True{},u))),
      +u => settled(types,id,P,True{},False{},True{},True{},False{},False{},k,two,three,w,F.apart(L.column(types,id,2n),8n,16n,w,{==}),u,
        signed_byte(w,F.apart(L.column(types,id,2n),8n,16n,w,{==}),evenness(types,id,False{},u)))),
    +w => F.when(Nat.is_eq(L.column(types,id,2n),16n),P(L.normalize(types,id)),
      +s => F.when(L.unsigned(types,id),P(L.normalize(types,id)),
        +u => settled(types,id,P,True{},False{},True{},False{},True{},True{},k,two,three,w,s,u,
          unsigned_short(w,s,evenness(types,id,True{},u))),
        +u => settled(types,id,P,True{},False{},True{},False{},True{},False{},k,two,three,w,s,u,
          signed_short(w,s,evenness(types,id,False{},u)))),
      +s => settled(types,id,P,True{},False{},True{},False{},False{},L.unsigned(types,id),k,two,three,w,s,{==},wide(w,s))))

def Known(+types: List<&2,List<&2,Nat>>, +id: Nat, b: Bool) -> Data: {L.known(types,id) == b : Bool}

def low(+types: List<&2,List<&2,Nat>>, +id: Nat, e: Known(types,id,True{})) -> Low(id,False{}):
  F.nonnegative(Z.high(63n,id),Z.high(63n,S.rows(types)),Nat.is_lt(id,S.rows(types)),id,e)

def past(+types: List<&2,List<&2,Nat>>, +id: Nat, e: Known(types,id,True{})) -> Past(types,id,False{}):
  F.before(Z.high(63n,id),Z.high(63n,S.rows(types)),id,S.rows(types),e)

def inside(+types: List<&2,List<&2,Nat>>, +id: Nat, e: Known(types,id,True{})) -> Inside(types,id,True{}):
  F.within(Z.high(63n,id),Z.high(63n,S.rows(types)),Nat.is_lt(id,S.rows(types)),e)

# An ID in the table: a Boolean, an integer or a type without code.
def kind(+types: List<&2,List<&2,Nat>>, +id: Nat, -P: @ys: List<&2,Nat> -> Type, +k: Known(types,id,True{}),
    boolean: @+two: Is(types,id,0n,2n,True{}) -> P([69n,69n]),
    other: @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,False{}) -> P([]),
    number: @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,True{}) -> P(L.normalize(types,id))) -> P(L.normalize(types,id)):
  F.when(Nat.is_eq(L.column(types,id,0n),2n),P(L.normalize(types,id)),
    +two => settled(types,id,P,True{},True{},Nat.is_eq(L.column(types,id,0n),3n),Nat.is_eq(L.column(types,id,2n),8n),Nat.is_eq(L.column(types,id,2n),16n),L.unsigned(types,id),k,two,{==},{==},{==},{==},boolean(two)),
    +two => F.when(Nat.is_eq(L.column(types,id,0n),3n),P(L.normalize(types,id)),
      +three => number(two,three),
      +three => settled(types,id,P,True{},False{},False{},Nat.is_eq(L.column(types,id,2n),8n),Nat.is_eq(L.column(types,id,2n),16n),L.unsigned(types,id),k,two,three,{==},{==},{==},other(two,three))))

# An ID outside the table is negative or too large.
def missing(+types: List<&2,List<&2,Nat>>, +id: Nat, -P: @ys: List<&2,Nat> -> Type, +k: Known(types,id,False{}),
    negative: @+n: Low(id,True{}) -> P([]),
    beyond: @+n: Low(id,False{}) -> @+p: Past(types,id,True{}) -> P([])) -> P(L.normalize(types,id)):
  settled(types,id,P,False{},Nat.is_eq(L.column(types,id,0n),2n),Nat.is_eq(L.column(types,id,0n),3n),Nat.is_eq(L.column(types,id,2n),8n),Nat.is_eq(L.column(types,id,2n),16n),L.unsigned(types,id),k,{==},{==},{==},{==},{==},
    F.when(Cmp.is_lt(Z.compare(id,0n)),P([]),+n => negative(n),
      +n => F.when(Cmp.is_ge(Z.compare(id,S.rows(types))),P([]),+p => beyond(n,p),
        +p => F.refuted(P([]),Equal.trans(Bool,False{},L.known(types,id),True{},Equal.sym(Bool,L.known(types,id),False{},k),
          F.named(Z.high(63n,id),Z.high(63n,S.rows(types)),id,S.rows(types),n,p))))))

# All cases together, for any claim about the code that comes out.
def cases(+types: List<&2,List<&2,Nat>>, +id: Nat, -P: @ys: List<&2,Nat> -> Type,
    negative: @+n: Low(id,True{}) -> P([]),
    beyond: @+n: Low(id,False{}) -> @+p: Past(types,id,True{}) -> P([]),
    boolean: @+n: Low(id,False{}) -> @+p: Past(types,id,False{}) -> @+i: Inside(types,id,True{}) -> @+two: Is(types,id,0n,2n,True{}) -> P([69n,69n]),
    other: @+n: Low(id,False{}) -> @+p: Past(types,id,False{}) -> @+i: Inside(types,id,True{}) -> @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,False{}) -> P([]),
    signed_byte: @+n: Low(id,False{}) -> @+p: Past(types,id,False{}) -> @+i: Inside(types,id,True{}) -> @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,True{}) ->
      @+seven: Is(types,id,0n,7n,False{}) -> @+w: Is(types,id,2n,8n,True{}) -> @+s: Is(types,id,2n,16n,False{}) -> @+e: Even(types,id,True{}) -> P([192n]),
    unsigned_byte: @+n: Low(id,False{}) -> @+p: Past(types,id,False{}) -> @+i: Inside(types,id,True{}) -> @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,True{}) ->
      @+seven: Is(types,id,0n,7n,False{}) -> @+w: Is(types,id,2n,8n,True{}) -> @+s: Is(types,id,2n,16n,False{}) -> @+e: Even(types,id,False{}) -> P([65n,255n,1n,113n]),
    signed_short: @+n: Low(id,False{}) -> @+p: Past(types,id,False{}) -> @+i: Inside(types,id,True{}) -> @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,True{}) ->
      @+seven: Is(types,id,0n,7n,False{}) -> @+w: Is(types,id,2n,8n,False{}) -> @+s: Is(types,id,2n,16n,True{}) -> @+e: Even(types,id,True{}) -> P([193n]),
    unsigned_short: @+n: Low(id,False{}) -> @+p: Past(types,id,False{}) -> @+i: Inside(types,id,True{}) -> @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,True{}) ->
      @+seven: Is(types,id,0n,7n,False{}) -> @+w: Is(types,id,2n,8n,False{}) -> @+s: Is(types,id,2n,16n,True{}) -> @+e: Even(types,id,False{}) -> P([65n,255n,255n,3n,113n]),
    wide: @+n: Low(id,False{}) -> @+p: Past(types,id,False{}) -> @+i: Inside(types,id,True{}) -> @+two: Is(types,id,0n,2n,False{}) -> @+three: Is(types,id,0n,3n,True{}) ->
      @+w: Is(types,id,2n,8n,False{}) -> @+s: Is(types,id,2n,16n,False{}) -> P([])) -> P(L.normalize(types,id)):
  F.when(L.known(types,id),P(L.normalize(types,id)),
    +k => kind(types,id,P,k,
      +two => boolean(low(types,id,k),past(types,id,k),inside(types,id,k),two),
      +two => +three => other(low(types,id,k),past(types,id,k),inside(types,id,k),two,three),
      +two => +three => width(types,id,P,k,two,three,
        +w => +s => +e => signed_byte(low(types,id,k),past(types,id,k),inside(types,id,k),two,three,F.apart(L.column(types,id,0n),3n,7n,three,{==}),w,s,e),
        +w => +s => +e => unsigned_byte(low(types,id,k),past(types,id,k),inside(types,id,k),two,three,F.apart(L.column(types,id,0n),3n,7n,three,{==}),w,s,e),
        +w => +s => +e => signed_short(low(types,id,k),past(types,id,k),inside(types,id,k),two,three,F.apart(L.column(types,id,0n),3n,7n,three,{==}),w,s,e),
        +w => +s => +e => unsigned_short(low(types,id,k),past(types,id,k),inside(types,id,k),two,three,F.apart(L.column(types,id,0n),3n,7n,three,{==}),w,s,e),
        +w => +s => wide(low(types,id,k),past(types,id,k),inside(types,id,k),two,three,w,s))),
    +k => missing(types,id,P,k,+n => negative(n),+n => +p => beyond(n,p)))

# The goal is written out here and in ran. Behind a name of its own, comparing
# it with the same goal runs the whole code.
def run(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat,
        +r: T.Route, +ys: List<&2,Nat>, ok: Follows(types,out,id,ptr,record,data,header,m,r,ys)) ->
  {W.observe(W.fixed_in(Target.code(),W.Run{Target.inputs(types,out,id,ptr,record,data,header),W.EmptyStack{},
    W.initial(W.get(Target.inputs(types,out,id,ptr,record,data,header),1n))},m,W.reservation(Target.code()))) == S.Good{S.Buffer{out,ys}} : S.Value}:
  T.reached(Target.code(),r,Target.inputs(types,out,id,ptr,record,data,header),
    W.initial(W.get(Target.inputs(types,out,id,ptr,record,data,header),1n)),m,56n,S.Good{S.Buffer{out,ys}},space(),ok)

def ran(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat, +ptr: Nat, +record: Nat, +data: Nat, +header: Nat, +m: Nat) ->
  {W.observe(W.fixed_in(Target.code(),W.Run{Target.inputs(types,out,id,ptr,record,data,header),W.EmptyStack{},
    W.initial(W.get(Target.inputs(types,out,id,ptr,record,data,header),1n))},m,W.reservation(Target.code()))) == S.Good{S.Buffer{out,L.normalize(types,id)}} : S.Value}:
  cases(types,id,ys => {W.observe(W.fixed_in(Target.code(),W.Run{Target.inputs(types,out,id,ptr,record,data,header),W.EmptyStack{},
    W.initial(W.get(Target.inputs(types,out,id,ptr,record,data,header),1n))},m,W.reservation(Target.code()))) == S.Good{S.Buffer{out,ys}} : S.Value},
    +n => run(types,out,id,ptr,record,data,header,m,negative_route(),[],
      negative(types,out,id,ptr,record,data,header,m,n)),
    +n => +p => run(types,out,id,ptr,record,data,header,m,beyond_route(),[],
      beyond(types,out,id,ptr,record,data,header,m,n,p)),
    +n => +p => +i => +two => run(types,out,id,ptr,record,data,header,m,boolean_route(),[69n,69n],
      boolean(types,out,id,ptr,record,data,header,m,n,p,i,two)),
    +n => +p => +i => +two => +three => run(types,out,id,ptr,record,data,header,m,other_route(),[],
      other(types,out,id,ptr,record,data,header,m,n,p,i,two,three)),
    +n => +p => +i => +two => +three => +seven => +w => +s => +e => run(types,out,id,ptr,record,data,header,m,signed_byte_route(),[192n],
      signed_byte(types,out,id,ptr,record,data,header,m,n,p,i,two,three,seven,w,s,e)),
    +n => +p => +i => +two => +three => +seven => +w => +s => +e => run(types,out,id,ptr,record,data,header,m,unsigned_byte_route(),[65n,255n,1n,113n],
      unsigned_byte(types,out,id,ptr,record,data,header,m,n,p,i,two,three,seven,w,s,e)),
    +n => +p => +i => +two => +three => +seven => +w => +s => +e => run(types,out,id,ptr,record,data,header,m,signed_short_route(),[193n],
      signed_short(types,out,id,ptr,record,data,header,m,n,p,i,two,three,seven,w,s,e)),
    +n => +p => +i => +two => +three => +seven => +w => +s => +e => run(types,out,id,ptr,record,data,header,m,unsigned_short_route(),[65n,255n,255n,3n,113n],
      unsigned_short(types,out,id,ptr,record,data,header,m,n,p,i,two,three,seven,w,s,e)),
    +n => +p => +i => +two => +three => +w => +s => run(types,out,id,ptr,record,data,header,m,wide_route(),[],
      wide(types,out,id,ptr,record,data,header,m,n,p,i,two,three,w,s)))

def evaluated(+types: List<&2,List<&2,Nat>>, +out: List<&2,Nat>, +id: Nat) ->
  {G.eval(C.tree(),C.inputs(types,out,id),S.Exact{}) == S.Good{S.Buffer{out,L.normalize(types,id)}} : S.Value}:
  Equal.trans(S.Value,G.eval(C.tree(),C.inputs(types,out,id),S.Exact{}),Model.run(types,out,id),S.Good{S.Buffer{out,L.normalize(types,id)}},
    Equal.sym(S.Value,Model.run(types,out,id),G.eval(C.tree(),C.inputs(types,out,id),S.Exact{}),P.translation(types,out,id)),L.emit(types,out,id))

def Target.execution(types,out,id,ptr,record,data,header,m):
  +types = types
  +out = out
  +id = id
  +m = m
  +ptr = ptr
  +record = record
  +data = data
  +header = header
  +result : S.Atom = S.Buffer{out,L.normalize(types,id)}
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(types,out,id),S.Modulo{m}),S.Good{result},
    R.returned(C.tree(),C.inputs(types,out,id),m,result,evaluated(types,out,id))) :
    {W.observe(W.fixed_in(Target.code(),W.Run{Target.inputs(types,out,id,ptr,record,data,header),W.EmptyStack{},
      W.initial(W.get(Target.inputs(types,out,id,ptr,record,data,header),1n))},m,W.reservation(Target.code()))) == _ : S.Value}
  ran(types,out,id,ptr,record,data,header,m)
