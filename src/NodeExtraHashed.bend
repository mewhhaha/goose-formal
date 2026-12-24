import Base
import ./Bounds.bend as A
import ./NodeExtraCapacity.bend as C
import ./NodeExtraInsert.bend as I
import ./NodeExtraModel.bend as M
import ./NodeExtraRebuild.bend as R
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./ProbeTable.bend as T
import ./RootKeys.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./IntervalTotal.bend as B
import ./TypeSyncSize.bend as W

def truth(+b: Bool, ok: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_)
  Unit{}

# Nothing is stored in an empty table.
def none(i: Nat) -> {T.get([],i) == 0n : Nat}:
  match i:
    case 0n: {==}
    case 1n+j: {==}

def positive(n: Nat, some: {Nat.is_lt(0n,n) == True{} : Bool}) -> {Cmp.is_gt(Nat.cmp(n,0n)) == True{} : Bool}:
  match n:
    case 0n: some
    case 1n+k: {==}

def filled(+n: Nat, +few: P.Few(n), +some: {Nat.is_lt(0n,n) == True{} : Bool}) -> {S.binary(S.SignedGt{},S.Exact{},S.word(n),S.word(0n)) == S.bit(True{}) : S.Value}:
  %Equal.sym(Cmp,Z.compare(n,0n),Nat.cmp(n,0n),W.unsigned(n,0n,P.low(n,few),N.unsigned_zero(63n))) : {S.bit(Cmp.is_gt(_)) == S.bit(True{}) : S.Value}
  %Equal.sym(Bool,Cmp.is_gt(Nat.cmp(n,0n)),True{},positive(n,some)) : {S.bit(_) == S.bit(True{}) : S.Value}
  {==}

# The entry in a slot of the table.
def loaded(+slots: List<&2,List<&2,Nat>>, +a: S.Value, +j: Nat, +found: {a == S.word(j) : S.Value}, +inside: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool}) ->
  {S.apply(~S.column,S.table(slots),S.apply(~S.pair,a,S.word(0n))) == S.word(T.get(slots,j)) : S.Value}:
  %Equal.sym(S.Value,a,S.word(j),found) : {S.apply(~S.column,S.table(slots),S.apply(~S.pair,_,S.word(0n))) == S.word(T.get(slots,j)) : S.Value}
  %Equal.sym(Bool,Nat.is_lt(j,S.rows(slots)),True{},inside) : {S.within(_,S.word(T.get(slots,j))) == S.word(T.get(slots,j)) : S.Value}
  {==}

def light(+xs: List<&2,List<&2,Nat>>, +count: Nat, +i: Nat, links: {S.references(xs,count) == True{} : Bool}, inside: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool}) -> {Z.high(31n,T.get(xs,i)) == False{} : Bool}:
  Pair.fst({Z.high(31n,T.get(xs,i)) == False{} : Bool},Z.Below(T.get(xs,i),1n+count),T.reference(xs,count,i,truth(S.references(xs,count),links),B.strict(i,S.rows(xs),inside)))

def linked(+slots: List<&2,List<&2,Nat>>, +n: Nat, ready: Q.Ready(slots,n)) -> {S.references(slots,n) == True{} : Bool}:
  N.last(S.power_of_two(63n,S.rows(slots)),S.vacancy(slots),S.references(slots,n),ready)

def program(+checked: Bool, +r: S.Value, +id: S.Value, +key: S.Value, +slots: S.Value, +made: S.Value, +here: {S.member(r,6n) == slots : S.Value}, +same: {M.inserted(checked,r,id,key) == made : S.Value}) ->
  {M.hashed(checked,r,id,key) == S.choose(S.binary(S.SignedGt{},S.Exact{},S.length(slots),S.word(0n)),
    S.bind(S.apply(~S.column,slots,S.apply(~S.pair,M.probe(checked,r,key),S.word(0n))),+entry => M.known(entry,r,made)),made) : S.Value}:
  %here : {M.hashed(checked,r,id,key) == S.choose(S.binary(S.SignedGt{},S.Exact{},S.length(_),S.word(0n)),
    S.bind(S.apply(~S.column,_,S.apply(~S.pair,M.probe(checked,r,key),S.word(0n))),+entry => M.known(entry,r,made)),made) : S.Value}
  %same : {M.hashed(checked,r,id,key) == S.choose(S.binary(S.SignedGt{},S.Exact{},S.length(S.member(r,6n)),S.word(0n)),
    S.bind(S.apply(~S.column,S.member(r,6n),S.apply(~S.pair,M.probe(checked,r,key),S.word(0n))),+entry => M.known(entry,r,_)),_) : S.Value}
  {==}

def looked(+c: S.Value, +a: S.Value, +e: Nat, +r: S.Value, +made: S.Value, +goal: S.Value, +some: {c == S.bit(True{}) : S.Value}, +found: {a == S.word(e) : S.Value}, +rest: {M.known(S.word(e),r,made) == goal : S.Value}) ->
  {S.choose(c,S.bind(a,+entry => M.known(entry,r,made)),made) == goal : S.Value}:
  %Equal.sym(S.Value,c,S.bit(True{}),some) : {S.choose(_,S.bind(a,+entry => M.known(entry,r,made)),made) == goal : S.Value}
  %Equal.sym(S.Value,a,S.word(e),found) : {S.bind(_,+entry => M.known(entry,r,made)) == goal : S.Value}
  rest

def absent(+a: S.Value, +r: S.Value, +made: S.Value) -> {S.choose(S.binary(S.SignedGt{},S.Exact{},S.length(S.table([])),S.word(0n)),S.bind(a,+entry => M.known(entry,r,made)),made) == made : S.Value}:
  {==}

# What the entry condition says when the id is negative.
def View(slots: List<&2,List<&2,Nat>>, +n: Nat) -> Data:
  match slots:
    case Nil{}: Unit
    case +h <> +t: Q.Ready(h <> t,n)

def fresher(+i: Nat, +fresh: Nat, +r: S.Value, +new: S.Value) -> {M.finished(S.word(fresh),new) == X.answer(T.get([],i),fresh,r,new) : S.Value}:
  %Equal.sym(Nat,T.get([],i),0n,none(i)) : {M.finished(S.word(fresh),new) == X.answer(_,fresh,r,new) : S.Value}
  {==}

def discovered(+checked: Bool, +nodes: List<&2,List<&2,Nat>>, +xs: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +j: Nat, +new: S.Value,
               +small: P.Few(S.rows(xs)), +some: {Nat.is_lt(0n,S.rows(xs)) == True{} : Bool}, +ready: Q.Ready(xs,S.rows(extras)),
               +made: {M.inserted(checked,X.record(nodes,xs,direct,extras,count),S.word(id),S.word(id)) == M.finished(S.word(S.rows(extras)),new) : S.Value},
               slot: +Sigma<{M.probe(checked,X.record(nodes,xs,direct,extras,count),S.word(id)) == S.word(j) : S.Value}, _ => {Nat.is_lt(j,S.rows(xs)) == True{} : Bool}>) ->
  {M.hashed(checked,X.record(nodes,xs,direct,extras,count),S.word(id),S.word(id)) == X.answer(T.get(xs,j),S.rows(extras),X.record(nodes,xs,direct,extras,count),new) : S.Value}:
  (+found,+inside) = slot
  +r = X.record(nodes,xs,direct,extras,count)
  +n = S.rows(extras)
  +done = M.finished(S.word(n),new)
  +goal = X.answer(T.get(xs,j),n,r,new)
  +body = S.choose(S.binary(S.SignedGt{},S.Exact{},S.length(S.table(xs)),S.word(0n)),S.bind(S.apply(~S.column,S.table(xs),S.apply(~S.pair,M.probe(checked,r,S.word(id)),S.word(0n))),+entry => M.known(entry,r,done)),done)
  %Equal.sym(S.Value,M.hashed(checked,r,S.word(id),S.word(id)),body,program(checked,r,S.word(id),S.word(id),S.table(xs),done,{==},made)) : {_ == goal : S.Value}
  looked(S.binary(S.SignedGt{},S.Exact{},S.length(S.table(xs)),S.word(0n)),S.apply(~S.column,S.table(xs),S.apply(~S.pair,M.probe(checked,r,S.word(id)),S.word(0n))),T.get(xs,j),r,done,goal,
    filled(S.rows(xs),small,some),loaded(xs,M.probe(checked,r,S.word(id)),j,found,inside),
    I.known(T.get(xs,j),r,n,new,light(xs,n,j,linked(xs,n,ready),inside),done,{==}))

def searched(slots: List<&2,List<&2,Nat>>, +checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +new: S.Value,
           +few: P.Few(S.rows(extras)), +small: P.Few(S.rows(slots)), +view: View(slots,S.rows(extras)),
           +made: {M.inserted(checked,X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) == M.finished(S.word(S.rows(extras)),new) : S.Value}) ->
  {M.hashed(checked,X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) ==
   X.answer(T.get(slots,X.position(h,slots,extras,id)),S.rows(extras),X.record(nodes,slots,direct,extras,count),new) : S.Value}:
  match slots:
    case Nil{}:
      +r = X.record(nodes,[],direct,extras,count)
      +n = S.rows(extras)
      +done = M.finished(S.word(n),new)
      %fresher(X.position(h,[],extras,id),n,r,new) : {M.hashed(checked,r,S.word(id),S.word(id)) == _ : S.Value}
      %absent(S.apply(~S.column,S.table([]),S.apply(~S.pair,M.probe(checked,r,S.word(id)),S.word(0n))),r,done) : {M.hashed(checked,r,S.word(id),S.word(id)) == _ : S.Value}
      program(checked,r,S.word(id),S.word(id),S.table([]),done,{==},made)
    case +a <> +t:
      discovered(checked,nodes,a <> t,direct,extras,count,id,X.position(h,a <> t,extras,id),new,small,{==},view,made,
        R.probed(checked,h,hash,nodes,a <> t,direct,extras,count,id,view))

# What the entry condition says about the record when the id is negative.
def Facts(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> Data:
  +Sigma<P.Few(S.rows(extras)), _ => +Sigma<P.Few(count), _ => +Sigma<P.Few(S.rows(slots)), _ => +Sigma<{K.fit(id) == True{} : Bool}, _ =>
    +Sigma<I.Fit(X.crowded(slots,count),slots,extras), _ => View(slots,S.rows(extras))>>>>>

# A negative id finds its row in the hash table or gets a new one.
def hashed(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
           facts: Facts(slots,extras,count,id)) ->
  {M.hashed(checked,X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) ==
   X.answer(T.get(slots,X.position(h,slots,extras,id)),S.rows(extras),X.record(nodes,slots,direct,extras,count),X.hashed(h,nodes,slots,direct,extras,count,id)) : S.Value}:
  (+few,(+some,(+small,(+whole,(+fit,+view))))) = facts
  searched(slots,checked,w,depth,h,hash,nodes,direct,extras,count,id,X.hashed(h,nodes,slots,direct,extras,count,id),few,small,view,
    I.inserted(X.crowded(slots,count),checked,w,depth,h,hash,nodes,slots,direct,extras,count,id,few,some,small,K.cast(id,whole),{==},fit))

def shaped(+a: Bool, +b: Bool, ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  N.both({a == True{} : Bool},a,b,ok,one => _ => one)

def powered(+slots: List<&2,List<&2,Nat>>, +n: Nat, ready: Q.Ready(slots,n)) -> {S.power_of_two(63n,S.rows(slots)) == True{} : Bool}:
  shaped(S.power_of_two(63n,S.rows(slots)),Bool.and(S.vacancy(slots),S.references(slots,n)),ready)
