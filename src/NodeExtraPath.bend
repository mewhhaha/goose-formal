import Base
import ./Bits.bend as B
import ./Edges.bend as Edge
import ./Enlarge.bend as E
import ./NodeExtraDirect.bend as D
import ./NodeExtraMachine.bend as N
import ./NodeExtras.bend as X
import ./NodeExtraSteps.bend as P
import ./ProbeTable.bend as T
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncSize.bend as Y
import ./Wasm.bend as W

# The compiled body for an id that is not negative. Each lemma follows one
# path and states its result with the values that the machine computes.

# The answer of a run: a row number and the record.
def answer(+row: Nat, +fs: W.Slot) -> S.Value:
  S.apply(~S.pair,S.word(row),W.index_fields(fs))

# The branches on the inputs, one equation for each.
def Signed(+a: Nat, +b: Nat, +less: Bool) -> Data:
  {Cmp.is_lt(Z.order(Z.high(63n,a),Z.high(63n,b),a,b)) == less : Bool}

def signed(+a: Nat, +b: Nat, +less: Bool, +low: P.Low(a), +small: P.Low(b), same: {Nat.is_lt(a,b) == less : Bool}) -> Signed(a,b,less):
  %Equal.sym(Cmp,Z.compare(a,b),Nat.cmp(a,b),Y.unsigned(a,b,low,small)) : {Cmp.is_lt(_) == less : Bool}
  same

def natural(+id: Nat, +low: P.Low(id)) -> {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == False{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,id),False{},low) : {Cmp.is_lt(Z.order(_,False{},id,0n)) == False{} : Bool}
  D.never(id)

def flipped(+a: Bool, +b: Bool, same: {a == b : Bool}) -> {Bool.not(a) == Bool.not(b) : Bool}:
  %same : {Bool.not(a) == Bool.not(_) : Bool}
  {==}

def reversed(+c: Cmp, less: {Cmp.is_lt(c) == True{} : Bool}) -> {Cmp.is_ge(c) == False{} : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: Empty.absurd({Cmp.is_ge(EQ{}) == False{} : Bool},E.conflict(less))
    case GT{}: Empty.absurd({Cmp.is_ge(GT{}) == False{} : Bool},E.conflict(less))

def hit_route() -> K.Route:
  K.Turn{5n,False{},K.Turn{5n,False{},K.Turn{6n,True{},K.Turn{1n,True{},K.Turn{0n,False{},K.Ahead{}}}}}}

def row_of(+direct: List<&2,List<&2,Nat>>, +id: Nat) -> Nat:
  B.extend(31n,32n,S.difference(32n,S.cell(S.row_at(direct,id),0n),1n))

# An entry that is in use names the row. Nothing is written.
def hit(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
        +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == False{} : Bool},
        +inside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == False{} : Bool},
        +below: {Nat.is_lt(id,S.rows(direct)) == True{} : Bool},
        +used: {Nat.is_eq(S.cell(S.row_at(direct,id),0n),0n) == False{} : Bool}) ->
  K.Reaches(N.code(),hit_route(),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,answer(row_of(direct,id),N.fields(nodes,slots,direct,extras,count,p))):
  (sign,(inside,(below,(below,(used,{==})))))

def miss_route() -> K.Route:
  K.Turn{5n,False{},K.Turn{5n,False{},K.Turn{6n,True{},K.Turn{1n,True{},K.Turn{0n,True{},
    K.Turn{10n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{35n,True{},K.Turn{0n,True{},K.Ahead{}}}}}}}}}}}

# The checks of the append compare the number of rows with itself.
def Current(+n: Nat) -> Data:
  {Bool.and(Bool.and(Bool.and(Nat.is_eq(n,n),True{}),Bool.and(Nat.is_eq(n,n),Nat.is_eq(n,n))),Bool.and(Nat.is_eq(n,n),True{})) == True{} : Bool}

def current(+n: Nat) -> Current(n):
  %Equal.sym(Cmp,Nat.cmp(n,n),EQ{},Edge.same(n)) :
    {Bool.and(Bool.and(Bool.and(Cmp.is_eq(_),True{}),Bool.and(Cmp.is_eq(_),Cmp.is_eq(_))),Bool.and(Cmp.is_eq(_),True{})) == True{} : Bool}
  {==}

def equal(+n: Nat) -> {Nat.is_eq(n,n) == True{} : Bool}:
  %Equal.sym(Cmp,Nat.cmp(n,n),EQ{},Edge.same(n)) : {Cmp.is_eq(_) == True{} : Bool}
  {==}

def entered(+direct: List<&2,List<&2,Nat>>, +id: Nat, +n: Nat) -> List<&2,List<&2,Nat>>:
  S.replaced(direct,id,0n,B.low(32n,S.sum(64n,n,1n)))

# A free entry gets the number of the new row.
def miss(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
         +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == False{} : Bool},
         +inside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == False{} : Bool},
         +below: {Nat.is_lt(id,S.rows(direct)) == True{} : Bool},
         +free: {Nat.is_eq(S.cell(S.row_at(direct,id),0n),0n) == True{} : Bool},
         +bound: {Nat.is_ge(id,S.rows(direct)) == False{} : Bool},
         +now: Current(S.rows(extras)), +same: {Nat.is_eq(S.rows(extras),S.rows(extras)) == True{} : Bool}) ->
  K.Reaches(N.code(),miss_route(),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,
    answer(S.rows(extras),N.fields(nodes,slots,entered(direct,id,S.rows(extras)),X.added(extras,id),count,p))):
  (sign,(inside,(below,(below,(free,(bound,(below,(below,(now,(same,{==}))))))))))

# The values that the machine computes are those of the source.
def previous(r: Nat) -> {S.difference(32n,1n+r,1n) == r : Nat}:
  match r:
    case 0n: {==}
    case 1n+k: {==}

def named(+r: Nat, +fit: {Z.high(31n,r) == False{} : Bool}) -> {B.extend(31n,32n,S.difference(32n,1n+r,1n)) == r : Nat}:
  %Equal.sym(Nat,S.difference(32n,1n+r,1n),r,previous(r)) : {B.extend(31n,32n,_) == r : Nat}
  %Equal.sym(Bool,Z.high(31n,r),False{},fit) : {B.fill(_,32n,32n,r) == r : Nat}
  {==}

def put(xs: List<&2,List<&2,Nat>>, i: Nat, +v: Nat) -> {S.replaced(xs,i,0n,v) == X.put(xs,i,v) : List<&2,List<&2,Nat>>}:
  match xs i:
    case Nil{} _: {==}
    case h <> t 0n: {==}
    case +h <> +t 1n+n:
      +n = n
      %put(t,n,v) : {h <> S.replaced(t,n,0n,v) == h <> _ : List<&2,List<&2,Nat>>}
      {==}

# The entry of row n is n plus one, which fits 32 bits.
def entry(+n: Nat, +few: P.Few(n)) -> {B.low(32n,S.sum(64n,n,1n)) == 1n+n : Nat}:
  %Equal.sym(Nat,S.sum(64n,n,1n),1n+n,E.successor(63n,n,P.low(n,few))) : {B.low(32n,_) == 1n+n : Nat}
  E.bits(32n,1n+n,E.next(31n,1n+n,P.successor(30n,n,few)))

def stored(+direct: List<&2,List<&2,Nat>>, +id: Nat, +n: Nat, +few: P.Few(n)) -> {entered(direct,id,n) == X.put(direct,id,1n+n) : List<&2,List<&2,Nat>>}:
  %Equal.sym(Nat,B.low(32n,S.sum(64n,n,1n)),1n+n,entry(n,few)) : {S.replaced(direct,id,0n,_) == X.put(direct,id,1n+n) : List<&2,List<&2,Nat>>}
  put(direct,id,1n+n)

def fields(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +p: N.Place) ->
  {W.index_fields(N.fields(nodes,slots,direct,extras,count,p)) == X.record(nodes,slots,direct,extras,count) : S.Value}:
  {==}

# The run of the whole body.
def ran(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat) -> S.Value:
  W.rebuilt_answer(K.run(~W.note_loop,N.code(),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,8288n,8288n))

def under(r: Nat, n: Nat, le: {Nat.is_le(1n+r,n) == True{} : Bool}) -> {Nat.is_lt(r,n) == True{} : Bool}:
  match n:
    case 0n: Empty.absurd({Nat.is_lt(r,0n) == True{} : Bool},E.conflict(le))
    case 1n+k:
      +r = r
      +k = k
      %Equal.sym(Bool,Nat.is_lt(r,1n+k),Nat.is_le(r,k),D.before(r,k)) : {_ == True{} : Bool}
      le

def inner(e: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
          +few: P.Few(S.rows(extras)), +small: P.Few(id), +low: P.Low(S.rows(direct)), +below: {Nat.is_lt(id,S.rows(direct)) == True{} : Bool},
          +same: {T.get(direct,id) == e : Nat}, +le: {Nat.is_le(e,S.rows(extras)) == True{} : Bool}) ->
  {ran(nodes,slots,direct,extras,count,id,p,m) == X.answer(e,S.rows(extras),X.record(nodes,slots,direct,extras,count),
    X.record(nodes,slots,X.put(direct,id,1n+S.rows(extras)),X.added(extras,id),count)) : S.Value}:
  match e:
    case 1n+ +r:
      +fit = D.lighter(r,S.rows(extras),D.weaker(r,S.rows(extras),under(r,S.rows(extras),le)),few)
      +v = answer(row_of(direct,id),N.fields(nodes,slots,direct,extras,count,p))
      %Equal.sym(S.Value,ran(nodes,slots,direct,extras,count,id,p,m),v,
          K.reached(N.code(),hit_route(),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,v,
            hit(nodes,slots,direct,extras,count,id,p,m,natural(id,P.low(id,small)),
              flipped(Cmp.is_lt(Z.compare(id,S.rows(direct))),True{},signed(id,S.rows(direct),True{},P.low(id,small),low,below)),below,
              %Equal.sym(Nat,T.get(direct,id),1n+r,same) : {Nat.is_eq(_,0n) == False{} : Bool} {==}))) :
        {_ == S.apply(~S.pair,S.word(r),X.record(nodes,slots,direct,extras,count)) : S.Value}
      %Equal.sym(Nat,T.get(direct,id),1n+r,same) :
        {answer(B.extend(31n,32n,S.difference(32n,_,1n)),N.fields(nodes,slots,direct,extras,count,p)) == S.apply(~S.pair,S.word(r),X.record(nodes,slots,direct,extras,count)) : S.Value}
      %Equal.sym(Nat,B.extend(31n,32n,S.difference(32n,1n+r,1n)),r,named(r,fit)) :
        {answer(_,N.fields(nodes,slots,direct,extras,count,p)) == S.apply(~S.pair,S.word(r),X.record(nodes,slots,direct,extras,count)) : S.Value}
      {==}
    case 0n:
      +n = S.rows(extras)
      +v = answer(n,N.fields(nodes,slots,entered(direct,id,n),X.added(extras,id),count,p))
      %Equal.sym(S.Value,ran(nodes,slots,direct,extras,count,id,p,m),v,
          K.reached(N.code(),miss_route(),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,v,
            miss(nodes,slots,direct,extras,count,id,p,m,natural(id,P.low(id,small)),
              flipped(Cmp.is_lt(Z.compare(id,S.rows(direct))),True{},signed(id,S.rows(direct),True{},P.low(id,small),low,below)),below,
              %Equal.sym(Nat,T.get(direct,id),0n,same) : {Nat.is_eq(_,0n) == True{} : Bool} {==},
              reversed(Nat.cmp(id,S.rows(direct)),below),current(n),equal(n)))) :
        {_ == S.apply(~S.pair,S.word(n),X.record(nodes,slots,X.put(direct,id,1n+n),X.added(extras,id),count)) : S.Value}
      %stored(direct,id,n,few) :
        {answer(n,N.fields(nodes,slots,entered(direct,id,n),X.added(extras,id),count,p)) == S.apply(~S.pair,S.word(n),X.record(nodes,slots,_,X.added(extras,id),count)) : S.Value}
      {==}
