import Base
import ./Bits.bend as B
import ./Capture.bend as C
import ./Complement.bend as P
import ./Goose.bend as G
import ./ImageGraph.bend as H
import ./RegionGraph.bend as V
import ./RegionRule.bend as R
import ./Requires.bend as Q
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as A

def accepted(xs: List<&2,List<&2,Nat>>,ys: List<&2,List<&2,Nat>>,b: Bool) -> Data:
  {G.eval(Q.entry(),C.inputs(xs,ys,0n),S.Exact{}) == S.bit(b) : S.Value}

# The final next field is a signed i32 -1. Prove its sign with the
# checked complement lemmas to avoid enumerating a 32-bit literal.
def minus_one(+n: Nat,+extra: Nat) ->
  {Z.high(Nat.add(n,extra),B.extend(n,extra,P.word(1n+n,True{},0n))) == True{} : Bool}:
  +x = P.word(1n+n,True{},0n)
  +m = Nat.add(n,extra)
  %Equal.sym(Bool,Z.high(n,x),True{},P.sign(n,True{},0n,Unit{})) :
    {Z.high(m,B.fill(_,1n+n,extra,x)) == True{} : Bool}
  %Equal.sym(Nat,B.fill(True{},1n+n,extra,x),P.word(1n+m,True{},0n),P.widen(1n+n,extra,True{},0n,Unit{})) :
    {Z.high(m,_) == True{} : Bool}
  P.sign(m,True{},0n,Unit{})

def negative(+i: Nat,sign: {Z.high(63n,i) == True{} : Bool}) ->
  {D.nonnegative(i) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,i),True{},sign) : {Cmp.is_ge(Z.order(_,False{},i,0n)) == False{} : Bool}
  {==}

# Node 0 declares a single field at node 1. The tuple uses its own
# first link, and the record and enum follow the declaration.
def nodes(last: Nat) -> List<&2,List<&2,Nat>>:
  [[0n,0n,0n,0n,1n],[0n,0n,0n,0n,0n,0n,last,0n,0n,0n,1n]]

def types(kind: Nat) -> List<&2,List<&2,Nat>>:
  [[kind,0n,0n,0n,1n],[3n]]


# Close each of the three traversal predicates and the remaining cost
# at a negative link, with the ordinary BendTT normalization budget.
def final(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
          stop: {D.nonnegative(i) == False{} : Bool}) ->
  {V.valid(S.passes(2n,S.schedule(2n,3n)),m,xs,ys,D.At{i}) == True{} : Bool}:
  +s = S.schedule(2n,3n)
  +active = R.active(m,S.row_at(xs,i))
  %Equal.sym(Bool,D.nonnegative(i),False{},stop) :
    {Bool.pick(Bool,_,V.links(s,S.passes(1n,s),m,xs,ys,i,active),True{}) == True{} : Bool}
  {==}

def final_cost(+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,+m: Nat,
               stop: {D.nonnegative(i) == False{} : Bool}) ->
  {V.weight(S.passes(2n,S.schedule(2n,3n)),m,xs,ys,D.At{i}) == 0n : Nat}:
  +s = S.schedule(2n,3n)
  +k = V.child(S.row_at(xs,i))
  +j = V.rest(S.row_at(xs,i))
  +active = R.active(m,S.row_at(xs,i))
  +sub = Bool.pick(Nat,active,V.weight(s,1n,xs,ys,k),0n)
  +cost = S.region_join(Nat.is_eq(m,2n),sub,V.weight(S.passes(1n,s),m,xs,ys,j))
  %Equal.sym(Bool,D.nonnegative(i),False{},stop) : {Bool.pick(Nat,_,cost,0n) == 0n : Nat}
  {==}

def fields(+last: Nat,+k: Nat,+m: Nat,stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  {V.valid(S.passes(3n,S.schedule(2n,3n)),m,nodes(last),types(k),D.At{1n}) == True{} : Bool}:
  match m:
    case 0n: final(nodes(last),types(k),S.link(True{},last),0n,stop)
    case 1n++m: final(nodes(last),types(k),S.link(True{},last),1n+m,stop)

def contrib(+last: Nat,+k: Nat,+m: Nat,stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  {V.weight(S.passes(3n,S.schedule(2n,3n)),m,nodes(last),types(k),D.At{1n}) == S.region_join(Nat.is_eq(m,2n),1n,0n) : Nat}:
  match m:
    case 0n:
      %final_cost(nodes(last),types(k),S.link(True{},last),0n,stop) :
        {V.weight(S.passes(3n,S.schedule(2n,3n)),0n,nodes(last),types(k),D.At{1n}) == S.region_join(False{},1n,_) : Nat}
      {==}
    case 1n++n:
      %final_cost(nodes(last),types(k),S.link(True{},last),1n+n,stop) :
        {V.weight(S.passes(3n,S.schedule(2n,3n)),1n+n,nodes(last),types(k),D.At{1n}) == S.region_join(Nat.is_eq(1n+n,2n),1n,_) : Nat}
      {==}

def entry(+last: Nat,+k: Nat,rank: {V.valid(S.schedule(3n,3n),1n,nodes(last),types(k),D.At{0n}) == True{} : Bool},
          cost: {V.weight(S.schedule(3n,3n),1n,nodes(last),types(k),D.At{0n}) == 1n : Nat}) ->
  accepted(nodes(last),types(k),True{}):
  +s = S.schedule(3n,3n)
  +a = V.valid(s,1n,nodes(last),types(k),D.At{0n})
  +b = V.weight(s,1n,nodes(last),types(k),D.At{0n})
  %Equal.sym(Bool,a,True{},rank) : {S.bit(Bool.and(_,Bool.not(Z.high(31n,b)))) == S.bit(True{}) : S.Value}
  %Equal.sym(Nat,b,1n,cost) : {S.bit(Bool.not(Z.high(31n,_))) == S.bit(True{}) : S.Value}
  {==}

def finish(+xs: List<&2,List<&2,Nat>>,+i: Nat,+a: Bool,+b: Bool,
           stop: {D.nonnegative(i) == False{} : Bool}) -> {A.link(xs,i,a,b) == True{} : Bool}:
  +sub = Bool.pick(Bool,D.active(S.row_at(xs,i)),a,True{})
  %Equal.sym(Bool,D.nonnegative(i),False{},stop) :
    {Bool.pick(Bool,_,Bool.and(Nat.is_lt(i,S.rows(xs)),Bool.and(sub,b)),True{}) == True{} : Bool}
  {==}

def layout(+last: Nat,+k: Nat,stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  {A.valid(S.passes(3n,S.schedule(2n,3n)),nodes(last),types(k),D.At{1n}) == True{} : Bool}:
  +i = S.link(True{},last)
  +xs = nodes(last)
  +s = S.schedule(2n,3n)
  +row = S.row_at(xs,i)
  finish(xs,i,A.valid(s,xs,types(k),V.child(row)),A.valid(S.passes(1n,s),xs,types(k),V.rest(row)),stop)

def image(+last: Nat,+k: Nat,stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  {H.valid(S.passes(3n,S.schedule(2n,4n)),nodes(last),types(k),D.At{1n}) == True{} : Bool}:
  +i = S.link(True{},last)
  +xs = nodes(last)
  +s = S.schedule(2n,4n)
  +row = S.row_at(xs,i)
  finish(xs,i,H.valid(s,xs,types(k),V.child(row)),H.valid(S.passes(1n,s),xs,types(k),V.rest(row)),stop)

def combine(+a: Bool,+b: Bool,+c: Bool,x: {a == True{} : Bool},y: {b == True{} : Bool},z: {c == True{} : Bool}) ->
  {Bool.and(Bool.and(a,b),c) == True{} : Bool}:
  %Equal.sym(Bool,a,True{},x) : {Bool.and(Bool.and(_,b),c) == True{} : Bool}
  %Equal.sym(Bool,b,True{},y) : {Bool.and(_,c) == True{} : Bool}
  z

def declared(+last: Nat,+k: Nat,+m: Nat,+stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  {Bool.and(Bool.and(A.valid(S.passes(3n,S.schedule(2n,3n)),nodes(last),types(k),D.At{1n}),
    H.valid(S.passes(3n,S.schedule(2n,4n)),nodes(last),types(k),D.At{1n})),
    V.valid(S.passes(3n,S.schedule(2n,3n)),m,nodes(last),types(k),D.At{1n})) == True{} : Bool}:
  +s = S.passes(3n,S.schedule(2n,3n))
  +t = S.passes(3n,S.schedule(2n,4n))
  +xs = nodes(last)
  +ys = types(k)
  combine(A.valid(s,xs,ys,D.At{1n}),H.valid(t,xs,ys,D.At{1n}),V.valid(s,m,xs,ys,D.At{1n}),
    layout(last,k,stop),image(last,k,stop),fields(last,k,m,stop))

def outside() -> accepted([],[],True{}):
  {==}

def scalar() -> accepted([],[[3n]],True{}):
  {==}

def missing_tuple_head() -> accepted([],[[13n,0n,0n,0n,1n]],False{}):
  {==}

def missing_declaration() -> accepted([],[[9n,0n,0n,1n]],False{}):
  {==}

def tuple_cycle() -> accepted([[0n,0n,0n,0n,0n,0n,0n,0n,0n,0n,0n]],[[13n,0n,0n,0n,0n]],False{}):
  {==}

def open_array() -> accepted([],[[5n,0n,0n,0n,0n,0n,0n,0n,0n,1n]],True{}):
  {==}

def array_cycle() -> accepted([],[[5n,0n,0n,0n,0n,0n,0n,0n,0n,0n]],False{}):
  {==}

# Reuse the general cost decomposition. It keeps the maximum over an
# enum's children separate from the cache bound for its parent.
def amount(+last: Nat,+k: Nat,
           cost: {V.cost(S.passes(3n,S.schedule(2n,3n)),nodes(last),types(k),S.row_at(types(k),0n)) == 1n : Nat}) ->
  {V.weight(S.schedule(3n,3n),1n,nodes(last),types(k),D.At{0n}) == 1n : Nat}:
  +s = S.passes(3n,S.schedule(2n,3n))
  +xs = nodes(last)
  +ys = types(k)
  +n = V.weight(S.Query{s},1n,xs,ys,D.At{0n})
  +c = V.cost(s,xs,ys,S.row_at(ys,0n))
  %Equal.sym(Nat,n,S.region_max(V.cached(ys,0n),S.region_max(1n,c)),V.amount(s,1n,xs,ys,0n,{==})) :
    {_ == 1n : Nat}
  %Equal.sym(Nat,c,1n,cost) :
    {S.region_max(V.cached(ys,0n),S.region_max(1n,_)) == 1n : Nat}
  {==}

def record_end(+last: Nat,+stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  accepted(nodes(last),types(8n),True{}):
  entry(last,8n,declared(last,8n,0n,stop),amount(last,8n,contrib(last,8n,0n,stop)))

def tuple_end(+last: Nat,+stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  accepted(nodes(last),types(13n),True{}):
  entry(last,13n,fields(last,13n,1n,stop),amount(last,13n,contrib(last,13n,1n,stop)))

def enumeration_end(+last: Nat,+stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) ->
  accepted(nodes(last),types(9n),True{}):
  entry(last,9n,declared(last,9n,2n,stop),amount(last,9n,contrib(last,9n,2n,stop)))

# Check all three concrete examples at the same witnessed -1 link.
def Examples() -> Type:
  &last: Nat -> {last == P.word(32n,True{},0n) : Nat} &
    accepted(nodes(last),types(8n),True{}) &
    accepted(nodes(last),types(13n),True{}) &
    accepted(nodes(last),types(9n),True{})

def all(+last: Nat,eq: {last == P.word(32n,True{},0n) : Nat},
        +stop: {D.nonnegative(S.link(True{},last)) == False{} : Bool}) -> Examples():
  (last,eq,record_end(last,stop),tuple_end(last,stop),enumeration_end(last,stop))

def signed(+k: Nat,+extra: Nat,+x: Nat,
           key: {k == 31n : Nat},wide: {extra == 32n : Nat},
           eq: {x == P.word(1n+k,True{},0n) : Nat}) -> {D.nonnegative(S.link(True{},x)) == False{} : Bool}:
  negative(S.link(True{},x),
    %key : {Z.high(Nat.add(_,32n),B.extend(_,32n,x)) == True{} : Bool}
    %wide : {Z.high(Nat.add(k,_),B.extend(k,_,x)) == True{} : Bool}
    %Equal.sym(Nat,x,P.word(1n+k,True{},0n),eq) : {Z.high(Nat.add(k,extra),B.extend(k,extra,_)) == True{} : Bool}
    minus_one(k,extra))

def aggregates() -> Examples():
  +x = P.word(32n,True{},0n)
  all(x,{==},signed(31n,32n,x,{==},{==},{==}))
