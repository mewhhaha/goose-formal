import Base
import ./Bits.bend as B
import ./Enlarge.bend as E
import ./NodeExtraAllowed.bend as A
import ./NodeExtraCapacity.bend as C
import ./NodeExtraDirect.bend as D
import ./NodeExtraHashed.bend as H
import ./NodeExtraInsert.bend as I
import ./NodeExtraModel.bend as M
import ./NodeExtraRebuild.bend as R
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./ProbeTable.bend as T
import ./RootKeys.bend as K
import ./Semantics.bend as S
import ./Signed.bend as Z

def plain(+id: Nat, +small: P.Few(id)) -> I.Narrow(id):
  %Equal.sym(Nat,B.low(32n,id),id,E.bits(32n,id,E.above(2n,30n,id,small))) : {S.cast32(S.Exact{},S.word(id)) == S.word(_) : S.Value}
  P.narrow(id,E.next(30n,id,small))

def direct(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +few: P.Few(S.rows(extras)), facts: A.Direct(nodes,index,extras,id)) ->
  {M.indexed(X.record(nodes,slots,index,extras,count),S.word(id)) ==
   X.answer(T.get(index,id),S.rows(extras),X.record(nodes,slots,index,extras,count),X.indexed(nodes,slots,index,extras,count,id)) : S.Value}:
  (+small,(+low,+entry)) = facts
  D.indexed(nodes,slots,index,extras,count,id,Nat.is_lt(id,S.rows(index)),few,small,low,plain(id,small),{==},entry)

# The result for one sign of the id.
def outcome(+neg: Bool, +h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  X.answer(Bool.pick(Nat,neg,T.get(slots,X.position(h,slots,extras,id)),T.get(index,id)),S.rows(extras),X.record(nodes,slots,index,extras,count),
    S.choose(S.bit(neg),X.hashed(h,nodes,slots,index,extras,count,id),X.indexed(nodes,slots,index,extras,count,id)))

def program(+neg: Bool, +checked: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> S.Value:
  S.choose(S.bit(Bool.not(neg)),M.indexed(X.record(nodes,slots,index,extras,count),S.word(id)),M.hashed(checked,X.record(nodes,slots,index,extras,count),S.word(id),S.word(id)))

def solved(neg: Bool, +checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
           +few: P.Few(S.rows(extras)), facts: A.Chosen(neg,nodes,slots,index,extras,count,id)) ->
  {program(neg,checked,nodes,slots,index,extras,count,id) == outcome(neg,h,nodes,slots,index,extras,count,id) : S.Value}:
  match neg:
    case True{}: H.hashed(checked,w,depth,h,hash,nodes,slots,index,extras,count,id,facts)
    case False{}: direct(nodes,slots,index,extras,count,id,few,facts)

def split(+neg: Bool, +checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
          both: A.Facts(neg,nodes,slots,index,extras,count,id)) ->
  {program(neg,checked,nodes,slots,index,extras,count,id) == outcome(neg,h,nodes,slots,index,extras,count,id) : S.Value}:
  (+few,facts) = both
  solved(neg,checked,w,depth,h,hash,nodes,slots,index,extras,count,id,few,facts)

def opened(+checked: Bool, +x: S.Atom, +id: Nat) ->
  {M.whole(checked,S.Good{x},S.word(id),S.word(id)) == S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(id),S.word(0n)),M.indexed(S.Good{x},S.word(id)),M.hashed(checked,S.Good{x},S.word(id),S.word(id))) : S.Value}:
  {==}

def tested(+neg: Bool, +id: Nat, +same: {Z.high(63n,id) == neg : Bool}) -> {S.binary(S.SignedGe{},S.Exact{},S.word(id),S.word(0n)) == S.bit(Bool.not(neg)) : S.Value}:
  %K.sign(neg,id) : {S.binary(S.SignedGe{},S.Exact{},S.word(id),S.word(0n)) == S.bit(_) : S.Value}
  %same : {S.binary(S.SignedGe{},S.Exact{},S.word(id),S.word(0n)) == S.bit(Cmp.is_ge(Z.order(_,False{},id,0n))) : S.Value}
  {==}

def decided(+a: S.Value, +b: S.Value, +x: S.Value, +y: S.Value, +goal: S.Value, +same: {a == b : S.Value}, rest: {S.choose(b,x,y) == goal : S.Value}) -> {S.choose(a,x,y) == goal : S.Value}:
  %Equal.sym(S.Value,a,b,same) : {S.choose(_,x,y) == goal : S.Value}
  rest

# The program gives the result that the law names, for either sign.
def signed(+neg: Bool, +checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
           +same: {Z.high(63n,id) == neg : Bool}, +ok: {A.allowed(nodes,slots,index,extras,count,id) == S.bit(True{}) : S.Value}) ->
  {M.whole(checked,X.record(nodes,slots,index,extras,count),S.word(id),S.word(id)) == outcome(neg,h,nodes,slots,index,extras,count,id) : S.Value}:
  +r = X.record(nodes,slots,index,extras,count)
  +goal = outcome(neg,h,nodes,slots,index,extras,count,id)
  %Equal.sym(S.Value,M.whole(checked,r,S.word(id),S.word(id)),S.choose(S.binary(S.SignedGe{},S.Exact{},S.word(id),S.word(0n)),M.indexed(r,S.word(id)),M.hashed(checked,r,S.word(id),S.word(id))),
      opened(checked,C.content(nodes,slots,index,extras,count),id)) : {_ == goal : S.Value}
  decided(S.binary(S.SignedGe{},S.Exact{},S.word(id),S.word(0n)),S.bit(Bool.not(neg)),M.indexed(r,S.word(id)),M.hashed(checked,r,S.word(id),S.word(id)),goal,tested(neg,id,same),
    split(neg,checked,w,depth,h,hash,nodes,slots,index,extras,count,id,A.facts(neg,nodes,slots,index,extras,count,id,same,ok)))

def whole(+checked: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
          +ok: {A.allowed(nodes,slots,index,extras,count,id) == S.bit(True{}) : S.Value}) ->
  {M.whole(checked,X.record(nodes,slots,index,extras,count),S.word(id),S.word(id)) == X.result(h,nodes,slots,index,extras,count,id) : S.Value}:
  signed(Z.high(63n,id),checked,w,depth,h,hash,nodes,slots,index,extras,count,id,{==},ok)

# Every answer is a pair of a row and a record.
def defined(+h: X.Hash, found: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +index: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, neg: Bool) ->
  (&answer:S.Atom -> {X.answer(found,S.rows(extras),X.record(nodes,slots,index,extras,count),S.choose(S.bit(neg),X.hashed(h,nodes,slots,index,extras,count,id),X.indexed(nodes,slots,index,extras,count,id))) == S.Good{answer} : S.Value}):
  match found neg:
    case 1n+ +k _: (S.Pair{S.Word{k},C.content(nodes,slots,index,extras,count)},{==})
    case 0n True{}:
      +table = X.roomy(h,slots,extras,count)
      (S.Pair{S.Word{S.rows(extras)},C.content(nodes,X.put(table,X.position(h,table,extras,id),1n+S.rows(extras)),index,X.added(extras,id),1n+count)},{==})
    case 0n False{}:
      (S.Pair{S.Word{S.rows(extras)},C.content(nodes,slots,X.put(X.covering(index,S.rows(nodes),id),id,1n+S.rows(extras)),X.added(extras,id),count)},{==})
