import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./NodeExtraCapacity.bend as C
import ./NodeExtraDirect.bend as D
import ./NodeExtraHashed.bend as H
import ./NodeExtraInsert.bend as I
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./ProbeTable.bend as T
import ./RootKeys.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./TypeLinkResult.bend as L
import ./TypeSyncSize.bend as W
import ./TypeSyncTotal.bend as F

# The entry condition over the fields of the record. Each part has the form
# that the condition takes after it is evaluated.
def short(+n: Nat) -> Bool:
  Nat.is_eq(S.signed_shift(n,30n),0n)

def reused(+direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  S.binary(S.Le{},S.Exact{},S.within(Nat.is_lt(id,S.rows(direct)),S.word(T.get(direct,id))),S.word(S.rows(extras)))

def direct(+nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(short(id)),
    S.choose(S.bit(Cmp.is_lt(Z.compare(id,S.rows(direct)))),reused(direct,extras,id),
      S.binary(S.And{},S.Exact{},S.bit(short(S.rows(nodes))),S.bit(short(S.rows(direct))))))

def twice(+a: S.Value) -> S.Value:
  S.binary(S.SignedMul{False{}},S.Exact{},a,S.word(2n))

def space(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat) -> S.Value:
  S.choose(S.binary(S.SignedLt{},S.Exact{},twice(S.word(count)),S.word(S.rows(slots))),S.binary(S.SignedGt{},S.Exact{},S.word(S.rows(slots)),S.word(0n)),
    S.choose(S.bit(Nat.is_eq(S.rows(slots),0n)),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)),
      S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),twice(S.word(S.rows(slots))))))

def hashed(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(K.fit(id)),
    S.binary(S.And{},S.Exact{},S.bit(short(count)),
      S.binary(S.And{},S.Exact{},S.bit(short(S.rows(slots))),
        S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),
          space(slots,extras,count)))))

def bounds(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(short(S.rows(extras))),
    S.choose(S.bit(Cmp.is_ge(Z.compare(id,0n))),direct(nodes,index,extras,id),hashed(slots,extras,count,id)))

def allowed(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.binary(S.And{},S.Exact{},S.bit(S.single_rows(slots)),bounds(nodes,slots,index,extras,count,id))

def few(+n: Nat, +ok: {short(n) == True{} : Bool}) -> P.Few(n):
  F.short(n,ok)

def raised(b: Bool, +m: Nat, +n: Nat, le: {Nat.is_le(m,n) == True{} : Bool}) -> {Nat.is_le(Nat.add(Bool.pick(Nat,b,1n,0n),m),1n+n) == True{} : Bool}:
  match b:
    case True{}: le
    case False{}: D.weaker(m,1n+n,D.chained(m,1n+m,1n+n,%Equal.sym(Bool,Nat.is_lt(m,1n+m),Nat.is_le(m,m),D.before(m,m)) : {_ == True{} : Bool} D.self(m),le))

# No more rows are negative than there are rows.
def fewer(xs: List<&2,List<&2,Nat>>) -> {Nat.is_le(S.negative_rows(xs,0n),S.rows(xs)) == True{} : Bool}:
  match xs:
    case Nil{}: {==}
    case +h <> +t: raised(Z.high(31n,S.cell(h,0n)),S.negative_rows(t,0n),S.rows(t),fewer(t))

def lowered(+extras: List<&2,List<&2,Nat>>, +fits: P.Few(S.rows(extras))) -> P.Low(S.negative_rows(extras,0n)):
  E.above(32n,31n,S.negative_rows(extras,0n),D.lighter(S.negative_rows(extras,0n),S.rows(extras),fewer(extras),fits))

def refuted(-T: Type, ok: {S.bit(False{}) == S.bit(True{}) : S.Value}) -> T:
  Empty.absurd(T,E.conflict(L.truly(False{},ok)))

# An index below a length in the signed order.
def signed_low(high: Bool, +id: Nat, +n: Nat, +same: {Z.high(63n,n) == high : Bool}, less: {Cmp.is_lt(Z.order(False{},high,id,n)) == True{} : Bool}) -> P.Low(n):
  match high:
    case True{}: Empty.absurd(P.Low(n),E.conflict(less))
    case False{}: same

def lengths(c: Bool, +nodes: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +low: P.Low(id), +same: {Cmp.is_lt(Z.compare(id,S.rows(index))) == c : Bool},
            ok: {S.choose(S.bit(c),reused(index,extras,id),S.binary(S.And{},S.Exact{},S.bit(short(S.rows(nodes))),S.bit(short(S.rows(index))))) == S.bit(True{}) : S.Value}) -> P.Low(S.rows(index)):
  match c:
    case True{}:
      +less : {Cmp.is_lt(Z.order(False{},Z.high(63n,S.rows(index)),id,S.rows(index))) == True{} : Bool} =
        %low : {Cmp.is_lt(Z.order(_,Z.high(63n,S.rows(index)),id,S.rows(index))) == True{} : Bool} same
      signed_low(Z.high(63n,S.rows(index)),id,S.rows(index),{==},less)
    case False{}:
      P.low(S.rows(index),few(S.rows(index),L.truly(short(S.rows(index)),
        Pair.snd({short(S.rows(nodes)) == True{} : Bool},{S.bit(short(S.rows(index))) == S.bit(True{}) : S.Value},L.anded(short(S.rows(nodes)),S.bit(short(S.rows(index))),ok)))))

def shorter(+nodes: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, both: {short(S.rows(nodes)) == True{} : Bool} & {S.bit(short(S.rows(index))) == S.bit(True{}) : S.Value}) ->
  +Sigma<P.Few(S.rows(nodes)), _ => P.Few(S.rows(index))>:
  (one,two) = both
  (few(S.rows(nodes),one),few(S.rows(index),L.truly(short(S.rows(index)),two)))

def entered(b: Bool, +nodes: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat,
            ok: {S.choose(S.bit(b),S.binary(S.Le{},S.Exact{},S.within(b,S.word(T.get(index,id))),S.word(S.rows(extras))),S.binary(S.And{},S.Exact{},S.bit(short(S.rows(nodes))),S.bit(short(S.rows(index))))) == S.bit(True{}) : S.Value}) ->
  D.Entry(b,nodes,index,extras,id):
  match b:
    case True{}: L.truly(Nat.is_le(T.get(index,id),S.rows(extras)),ok)
    case False{}: shorter(nodes,index,L.anded(short(S.rows(nodes)),S.bit(short(S.rows(index))),ok))

# What the condition says when the id is not negative.
def Direct(+nodes: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat) -> Data:
  +Sigma<P.Few(id), _ => +Sigma<P.Low(S.rows(index)), _ => D.Entry(Nat.is_lt(id,S.rows(index)),nodes,index,extras,id)>>

def indexed(+nodes: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat,
            both: {short(id) == True{} : Bool} & {S.choose(S.bit(Cmp.is_lt(Z.compare(id,S.rows(index)))),reused(index,extras,id),
              S.binary(S.And{},S.Exact{},S.bit(short(S.rows(nodes))),S.bit(short(S.rows(index))))) == S.bit(True{}) : S.Value}) -> Direct(nodes,index,extras,id):
  (one,+rest) = both
  +small = few(id,one)
  +low = lengths(Cmp.is_lt(Z.compare(id,S.rows(index))),nodes,index,extras,id,P.low(id,small),{==},rest)
  (small,(low,entered(Nat.is_lt(id,S.rows(index)),nodes,index,extras,id,
    %W.unsigned(id,S.rows(index),P.low(id,small),low) : {S.choose(S.bit(Cmp.is_lt(_)),reused(index,extras,id),S.binary(S.And{},S.Exact{},S.bit(short(S.rows(nodes))),S.bit(short(S.rows(index))))) == S.bit(True{}) : S.Value}
    rest)))

# What it says about the hash table.
def open(slots: List<&2,List<&2,Nat>>, +n: Nat, ok: {S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,n))) == S.bit(True{}) : S.Value}) -> H.View(slots,n):
  match slots:
    case Nil{}: Unit{}
    case +h <> +t: F.ored(False{},S.ready(h <> t,n),ok)

def searchable(slots: List<&2,List<&2,Nat>>, +n: Nat, view: H.View(slots,n), some: {S.binary(S.SignedGt{},S.Exact{},S.word(S.rows(slots)),S.word(0n)) == S.bit(True{}) : S.Value}) -> Q.Ready(slots,n):
  match slots:
    case Nil{}: refuted(Q.Ready([],n),some)
    case +h <> +t: view

def smaller(+a: Nat, +b: Nat, +v: S.Value, +low: P.Low(a), +high: P.Low(b), +same: {v == S.word(b) : S.Value}, ok: {S.binary(S.SignedLt{},S.Exact{},S.word(a),v) == S.bit(True{}) : S.Value}) -> {Nat.is_lt(a,b) == True{} : Bool}:
  L.truly(Nat.is_lt(a,b),
    %P.less(a,b,low,high) : {_ == S.bit(True{}) : S.Value}
    %same : {S.binary(S.SignedLt{},S.Exact{},S.word(a),_) == S.bit(True{}) : S.Value}
    ok)

def empty(+extras: List<&2,List<&2,Nat>>, +low: P.Low(S.negative_rows(extras,0n)), ok: {S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)) == S.bit(True{}) : S.Value}) -> C.Room([],extras):
  ({==},({==},smaller(S.negative_rows(extras,0n),32n,S.word(32n),low,{==},{==},ok)))

def product(+m: Nat, +small: P.Few(m)) -> {twice(S.word(m)) == S.word(Z.twice(m)) : S.Value}:
  C.doubled(m,small)

def beneath(+x: Nat, +m: Nat, +low: P.Low(x), +small: P.Few(m), ok: {S.binary(S.SignedLt{},S.Exact{},S.word(x),twice(S.word(m))) == S.bit(True{}) : S.Value}) -> {Nat.is_lt(x,Z.twice(m)) == True{} : Bool}:
  smaller(x,Z.twice(m),twice(S.word(m)),low,I.wide(m,small),product(m,small),ok)

def some_room(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +k: Nat, +is_long: {S.rows(slots) == 1n+k : Nat}, +small: P.Few(S.rows(slots)), +power: {S.power_of_two(63n,S.rows(slots)) == True{} : Bool},
              +free: {Nat.is_lt(S.negative_rows(extras,0n),Z.twice(S.rows(slots))) == True{} : Bool}) -> C.Room(slots,extras):
  (small,(
    %Equal.sym(Nat,S.rows(slots),1n+k,is_long) : C.Shaped(_)
    %is_long : {S.power_of_two(63n,_) == True{} : Bool}
    power,
    %Equal.sym(Nat,S.rows(slots),1n+k,is_long) : {Nat.is_lt(S.negative_rows(extras,0n),X.capacity(_)) == True{} : Bool}
    %is_long : {Nat.is_lt(S.negative_rows(extras,0n),Z.twice(_)) == True{} : Bool}
    free))

def took(+x: S.Value, +y: S.Value, ok: {S.choose(S.bit(True{}),x,y) == S.bit(True{}) : S.Value}) -> {x == S.bit(True{}) : S.Value}:
  ok

def passed(+x: S.Value, +y: S.Value, ok: {S.choose(S.bit(False{}),x,y) == S.bit(True{}) : S.Value}) -> {y == S.bit(True{}) : S.Value}:
  ok

def yes(+c: Bool, +x: S.Value, +y: S.Value, +same: {c == True{} : Bool}, ok: {S.choose(S.bit(c),x,y) == S.bit(True{}) : S.Value}) -> {x == S.bit(True{}) : S.Value}:
  took(x,y,%same : {S.choose(S.bit(_),x,y) == S.bit(True{}) : S.Value} ok)

def no(+c: Bool, +x: S.Value, +y: S.Value, +same: {c == False{} : Bool}, ok: {S.choose(S.bit(c),x,y) == S.bit(True{}) : S.Value}) -> {y == S.bit(True{}) : S.Value}:
  passed(x,y,%same : {S.choose(S.bit(_),x,y) == S.bit(True{}) : S.Value} ok)

def roomy(slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +n: Nat, +low: P.Low(S.negative_rows(extras,0n)), +small: P.Few(S.rows(slots)), +view: H.View(slots,n),
          ok: {S.choose(S.bit(Nat.is_eq(S.rows(slots),0n)),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)),
            S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),twice(S.word(S.rows(slots))))) == S.bit(True{}) : S.Value}) -> C.Room(slots,extras):
  match slots:
    case Nil{}: empty(extras,low,yes(Nat.is_eq(S.rows([]),0n),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),twice(S.word(S.rows([])))),{==},ok))
    case +h <> +t:
      some_room(h <> t,extras,S.rows(t),{==},small,H.powered(h <> t,n,view),beneath(S.negative_rows(extras,0n),S.rows(h <> t),low,small,
        no(Nat.is_eq(S.rows(h <> t),0n),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),twice(S.word(S.rows(h <> t)))),{==},ok)))

def fitting(b: Bool, +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +low: P.Low(S.negative_rows(extras,0n)), +small: P.Few(S.rows(slots)), +view: H.View(slots,S.rows(extras)),
            ok: {S.choose(S.bit(b),S.binary(S.SignedGt{},S.Exact{},S.word(S.rows(slots)),S.word(0n)),
              S.choose(S.bit(Nat.is_eq(S.rows(slots),0n)),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)),
                S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),twice(S.word(S.rows(slots)))))) == S.bit(True{}) : S.Value}) -> I.Fit(Bool.not(b),slots,extras):
  match b:
    case True{}: searchable(slots,S.rows(extras),view,ok)
    case False{}: roomy(slots,extras,S.rows(extras),low,small,view,ok)

def filled(+slots: List<&2,List<&2,Nat>>, +count: Nat, +some: P.Few(count), +small: P.Few(S.rows(slots))) ->
  {S.binary(S.SignedLt{},S.Exact{},twice(S.word(count)),S.word(S.rows(slots))) == S.bit(Nat.is_lt(Z.twice(count),S.rows(slots))) : S.Value}:
  %Equal.sym(S.Value,twice(S.word(count)),S.word(Z.twice(count)),C.doubled(count,some)) : {S.binary(S.SignedLt{},S.Exact{},_,S.word(S.rows(slots))) == S.bit(Nat.is_lt(Z.twice(count),S.rows(slots))) : S.Value}
  P.less(Z.twice(count),S.rows(slots),I.wide(count,some),P.low(S.rows(slots),small))

def fourth(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +fits: P.Few(S.rows(extras)), +fit: {K.fit(id) == True{} : Bool}, +some: P.Few(count), +small: P.Few(S.rows(slots)),
           open_view: {S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))) == S.bit(True{}) : S.Value} & {space(slots,extras,count) == S.bit(True{}) : S.Value}) -> H.Facts(slots,extras,count,id):
  (one,rest) = open_view
  +view = open(slots,S.rows(extras),one)
  (fits,(some,(small,(fit,(fitting(Nat.is_lt(Z.twice(count),S.rows(slots)),slots,extras,lowered(extras,fits),small,view,
    %filled(slots,count,some,small) : {S.choose(_,S.binary(S.SignedGt{},S.Exact{},S.word(S.rows(slots)),S.word(0n)),
      S.choose(S.bit(Nat.is_eq(S.rows(slots),0n)),S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),S.word(32n)),
        S.binary(S.SignedLt{},S.Exact{},S.word(S.negative_rows(extras,0n)),twice(S.word(S.rows(slots)))))) == S.bit(True{}) : S.Value}
    rest),view)))))

def paired(+a: Bool, +b: Bool, +rest: S.Value, ok: {S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)),rest) == S.bit(True{}) : S.Value}) ->
  {S.binary(S.Or{},S.Exact{},S.bit(a),S.bit(b)) == S.bit(True{}) : S.Value} & {rest == S.bit(True{}) : S.Value}:
  match a b:
    case True{} _: ({==},ok)
    case False{} True{}: ({==},ok)
    case False{} False{}: refuted({S.binary(S.Or{},S.Exact{},S.bit(False{}),S.bit(False{})) == S.bit(True{}) : S.Value} & {rest == S.bit(True{}) : S.Value},ok)

def third(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +fits: P.Few(S.rows(extras)), +fit: {K.fit(id) == True{} : Bool}, +some: P.Few(count),
          both: {short(S.rows(slots)) == True{} : Bool} & {S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),space(slots,extras,count)) == S.bit(True{}) : S.Value}) -> H.Facts(slots,extras,count,id):
  (one,rest) = both
  fourth(slots,extras,count,id,fits,fit,some,few(S.rows(slots),one),
    paired(Nat.is_eq(S.rows(slots),0n),S.ready(slots,S.rows(extras)),space(slots,extras,count),rest))

def second(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +fits: P.Few(S.rows(extras)), +fit: {K.fit(id) == True{} : Bool},
           both: {short(count) == True{} : Bool} & {S.binary(S.And{},S.Exact{},S.bit(short(S.rows(slots))),S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),space(slots,extras,count))) == S.bit(True{}) : S.Value}) -> H.Facts(slots,extras,count,id):
  (one,rest) = both
  third(slots,extras,count,id,fits,fit,few(count,one),
    L.anded(short(S.rows(slots)),S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),space(slots,extras,count)),rest))

def first(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +fits: P.Few(S.rows(extras)),
          both: {K.fit(id) == True{} : Bool} & {S.binary(S.And{},S.Exact{},S.bit(short(count)),S.binary(S.And{},S.Exact{},S.bit(short(S.rows(slots))),S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),space(slots,extras,count)))) == S.bit(True{}) : S.Value}) -> H.Facts(slots,extras,count,id):
  (one,rest) = both
  second(slots,extras,count,id,fits,one,
    L.anded(short(count),S.binary(S.And{},S.Exact{},S.bit(short(S.rows(slots))),S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),space(slots,extras,count))),rest))

def Chosen(neg: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> Data:
  match neg:
    case True{}: H.Facts(slots,extras,count,id)
    case False{}: Direct(nodes,index,extras,id)

def chosen(neg: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +fits: P.Few(S.rows(extras)),
           ok: {S.choose(S.bit(Bool.not(neg)),direct(nodes,index,extras,id),hashed(slots,extras,count,id)) == S.bit(True{}) : S.Value}) -> Chosen(neg,nodes,slots,index,extras,count,id):
  match neg:
    case True{}:
      first(slots,extras,count,id,fits,L.anded(K.fit(id),S.binary(S.And{},S.Exact{},S.bit(short(count)),S.binary(S.And{},S.Exact{},S.bit(short(S.rows(slots))),S.binary(S.And{},S.Exact{},S.binary(S.Or{},S.Exact{},S.bit(Nat.is_eq(S.rows(slots),0n)),S.bit(S.ready(slots,S.rows(extras)))),space(slots,extras,count)))),
        passed(direct(nodes,index,extras,id),hashed(slots,extras,count,id),ok)))
    case False{}:
      indexed(nodes,index,extras,id,L.anded(short(id),S.choose(S.bit(Cmp.is_lt(Z.compare(id,S.rows(index)))),reused(index,extras,id),
        S.binary(S.And{},S.Exact{},S.bit(short(S.rows(nodes))),S.bit(short(S.rows(index))))),took(direct(nodes,index,extras,id),hashed(slots,extras,count,id),ok)))

# The two halves of the condition, for the sign of the id.
def Facts(+neg: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> Data:
  +Sigma<P.Few(S.rows(extras)), _ => Chosen(neg,nodes,slots,index,extras,count,id)>

def halves(+neg: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +same: {Z.high(63n,id) == neg : Bool},
           both: {short(S.rows(extras)) == True{} : Bool} & {S.choose(S.bit(Cmp.is_ge(Z.compare(id,0n))),direct(nodes,index,extras,id),hashed(slots,extras,count,id)) == S.bit(True{}) : S.Value}) -> Facts(neg,nodes,slots,index,extras,count,id):
  (one,rest) = both
  +fits = few(S.rows(extras),one)
  (fits,chosen(neg,nodes,slots,index,extras,count,id,fits,
    %K.sign(neg,id) : {S.choose(S.bit(_),direct(nodes,index,extras,id),hashed(slots,extras,count,id)) == S.bit(True{}) : S.Value}
    %same : {S.choose(S.bit(Cmp.is_ge(Z.order(_,False{},id,0n))),direct(nodes,index,extras,id),hashed(slots,extras,count,id)) == S.bit(True{}) : S.Value}
    rest))

# The program clears the old slots one by one, which keeps each row's width.
def single(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
           ok: {allowed(nodes,slots,index,extras,count,id) == S.bit(True{}) : S.Value}) -> {S.single_rows(slots) == True{} : Bool}:
  Pair.fst({S.single_rows(slots) == True{} : Bool},{bounds(nodes,slots,index,extras,count,id) == S.bit(True{}) : S.Value},L.anded(S.single_rows(slots),bounds(nodes,slots,index,extras,count,id),ok))

def facts(+neg: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +same: {Z.high(63n,id) == neg : Bool},
          ok: {allowed(nodes,slots,index,extras,count,id) == S.bit(True{}) : S.Value}) -> Facts(neg,nodes,slots,index,extras,count,id):
  halves(neg,nodes,slots,index,extras,count,id,same,L.anded(short(S.rows(extras)),S.choose(S.bit(Cmp.is_ge(Z.compare(id,0n))),direct(nodes,index,extras,id),hashed(slots,extras,count,id)),
    Pair.snd({S.single_rows(slots) == True{} : Bool},{bounds(nodes,slots,index,extras,count,id) == S.bit(True{}) : S.Value},L.anded(S.single_rows(slots),bounds(nodes,slots,index,extras,count,id),ok))))
