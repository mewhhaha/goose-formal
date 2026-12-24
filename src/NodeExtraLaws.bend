import Base
import ./Bits.bend as B
import ./Bounds.bend as V
import ./Bucket.bend as K
import ./Enlarge.bend as E
import ./IntervalTotal.bend as F
import ./NodeExtraAllowed.bend as A
import ./NodeExtraCapacity.bend as C
import ./NodeExtraDirect.bend as D
import ./NodeExtraHashed.bend as H
import ./NodeExtraInsert.bend as I
import ./NodeExtraModel.bend as M
import ./NodeExtraReads.bend as Y
import ./NodeExtraRebuild.bend as R
import ./NodeExtraResult.bend as W
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as Q
import ./NodeExtraSteps.bend as P
import ./NodeExtraTable.bend as N
import ./ProbeTable.bend as T
import ./Probing.bend as J
import ./RootKeys.bend as G
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Write.bend as O

def shown(+h: X.Hash, v: S.Value, +id: Nat) -> Bool:
  match v:
    case S.Good{a}: X.names(h,a,id)
    case S.Fault{}: False{}

# An answer in which the entry and the row agree.
def paired(+h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +row: Nat,
           +entry: {X.entry(h,slots,direct,extras,id) == 1n+row : Nat}, +names: {J.accepts(1n+row,extras,id) == True{} : Bool}) ->
  {shown(h,S.apply(~S.pair,S.word(row),X.record(nodes,slots,direct,extras,count)),id) == True{} : Bool}:
  N.joined(Nat.is_eq(X.entry(h,slots,direct,extras,id),1n+row),J.accepts(1n+row,extras,id),Y.equal(X.entry(h,slots,direct,extras,id),1n+row,entry),names)

def small_fit(+id: Nat, +small: P.Few(id)) -> {G.fit(id) == True{} : Bool}:
  %Equal.sym(Nat,B.low(32n,id),id,E.bits(32n,id,E.above(2n,30n,id,small))) : {Nat.is_eq(B.extend(31n,32n,_),id) == True{} : Bool}
  %Equal.sym(Bool,Z.high(31n,id),False{},E.next(30n,id,small)) : {Nat.is_eq(B.fill(_,32n,32n,id),id) == True{} : Bool}
  Y.reflexive(id)

def negative(+h: X.Hash, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +e: Nat, +sign: {Z.high(63n,id) == True{} : Bool}, same: {T.get(slots,X.position(h,slots,extras,id)) == e : Nat}) ->
  {X.entry(h,slots,direct,extras,id) == e : Nat}:
  %Equal.sym(Bool,Z.high(63n,id),True{},sign) : {Bool.pick(Nat,_,T.get(slots,X.position(h,slots,extras,id)),T.get(direct,id)) == e : Nat}
  same

def natural(+h: X.Hash, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +e: Nat, +sign: {Z.high(63n,id) == False{} : Bool}, same: {T.get(direct,id) == e : Nat}) ->
  {X.entry(h,slots,direct,extras,id) == e : Nat}:
  %Equal.sym(Bool,Z.high(63n,id),False{},sign) : {Bool.pick(Nat,_,T.get(slots,X.position(h,slots,extras,id)),T.get(direct,id)) == e : Nat}
  same

def entered(+h: X.Hash, +hash: Q.Hashed(h), +t: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +sign: {Z.high(63n,id) == True{} : Bool}, +fit: {G.fit(id) == True{} : Bool}, +ready: Q.Ready(t,S.rows(extras)),
            slot: Q.Slot(h,t,extras,id)) ->
  {X.entry(h,X.put(t,X.position(h,t,extras,id),1n+S.rows(extras)),direct,X.added(extras,id),id) == 1n+S.rows(extras) : Nat}:
  (read,+inside) = slot
  +j = X.position(h,t,extras,id)
  +new = X.put(t,j,1n+S.rows(extras))
  negative(h,new,direct,X.added(extras,id),id,1n+S.rows(extras),sign,
    %Equal.sym(Nat,X.position(h,new,X.added(extras,id),id),j,Y.placed(h,t,extras,id,j,{==},H.linked(t,S.rows(extras),ready),fit,inside)) : {T.get(new,_) == 1n+S.rows(extras) : Nat}
    N.written(t,j,1n+S.rows(extras),F.strict(j,S.rows(t),inside)))

def fresh_hashed(+w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +sign: {Z.high(63n,id) == True{} : Bool},
                 facts: H.Facts(slots,extras,count,id)) ->
  {shown(h,S.apply(~S.pair,S.word(S.rows(extras)),X.hashed(h,nodes,slots,direct,extras,count,id)),id) == True{} : Bool}:
  (+few,(+some,(+small,(+fit,(+room,+view))))) = facts
  +t = X.roomy(h,slots,extras,count)
  +ready : Q.Ready(t,S.rows(extras)) = I.searchable(X.crowded(slots,count),w,depth,h,slots,extras,few,room)
  paired(h,nodes,X.put(t,X.position(h,t,extras,id),1n+S.rows(extras)),direct,X.added(extras,id),1n+count,id,S.rows(extras),
    entered(h,hash,t,direct,extras,id,sign,fit,ready,Q.answered(h,hash,t,extras,id,ready)),Y.accepted(extras,id,fit))

def reaches(b: Bool, +nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +id: Nat, +same: {Nat.is_lt(id,S.rows(direct)) == b : Bool}) ->
  {Nat.is_lt(id,S.rows(D.stretched(b,direct,S.rows(nodes),id))) == True{} : Bool}:
  match b:
    case True{}: same
    case False{}:
      +l = S.rows(direct)
      +size = X.reach(S.rows(nodes),l,id)
      +inside : {Nat.is_lt(id,size) == True{} : Bool} = D.chained(id,1n+id,size,%Equal.sym(Bool,Nat.is_lt(id,1n+id),Nat.is_le(id,id),D.before(id,id)) : {_ == True{} : Bool} D.self(id),D.covers(S.rows(nodes),l,id,64n))
      %Equal.sym(Nat,S.rows(X.longer(direct,size)),size,D.lengthened(direct,size,R.under(l,id,size,D.past(id,l,same),inside))) : {Nat.is_lt(id,_) == True{} : Bool}
      inside

def fresh_indexed(+h: X.Hash, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +sign: {Z.high(63n,id) == False{} : Bool}, +small: P.Few(id)) ->
  {shown(h,S.apply(~S.pair,S.word(S.rows(extras)),X.indexed(nodes,slots,direct,extras,count,id)),id) == True{} : Bool}:
  +long = X.covering(direct,S.rows(nodes),id)
  +new = X.put(long,id,1n+S.rows(extras))
  paired(h,nodes,slots,new,X.added(extras,id),count,id,S.rows(extras),
    natural(h,slots,new,X.added(extras,id),id,1n+S.rows(extras),sign,N.written(long,id,1n+S.rows(extras),F.strict(id,S.rows(long),reaches(Nat.is_lt(id,S.rows(direct)),nodes,direct,id,{==})))),
    Y.accepted(extras,id,small_fit(id,small)))

def clash(+k: Nat, same: {0n == 1n+k : Nat}) -> {False{} == True{} : Bool}:
  %same : {Nat.is_eq(0n,_) == True{} : Bool} {==}

# A slot in use belongs to a table that can be searched.
def present(slots: List<&2,List<&2,Nat>>, +n: Nat, +i: Nat, +k: Nat, view: H.View(slots,n), used: {T.get(slots,i) == 1n+k : Nat}) -> Q.Ready(slots,n):
  match slots:
    case Nil{}: Empty.absurd(Q.Ready([],n),E.conflict(clash(k,%H.none(i) : {_ == 1n+k : Nat} used)))
    case +a <> +t: view

def old_hashed(+h: X.Hash, +hash: Q.Hashed(h), +slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +k: Nat, facts: H.Facts(slots,extras,count,id), +used: {T.get(slots,X.position(h,slots,extras,id)) == 1n+k : Nat}) ->
  {J.accepts(1n+k,extras,id) == True{} : Bool}:
  (+few,(+some,(+small,(+fit,(+room,+view))))) = facts
  %used : {J.accepts(_,extras,id) == True{} : Bool}
  Y.passes(h,hash,slots,extras,id,present(slots,S.rows(extras),X.position(h,slots,extras,id),k,view,used))

def old_indexed(+direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, +k: Nat, +sign: {Z.high(63n,id) == False{} : Bool}, +used: {T.get(direct,id) == 1n+k : Nat}, +honest: {X.honest(direct,extras,id) == True{} : Bool}) ->
  {J.accepts(1n+k,extras,id) == True{} : Bool}:
  %used : {J.accepts(_,extras,id) == True{} : Bool}
  %sign : {Bool.or(_,J.accepts(T.get(direct,id),extras,id)) == True{} : Bool}
  honest

def first(+nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +id: Nat, facts: A.Direct(nodes,direct,extras,id)) -> P.Few(id):
  (small,rest) = facts
  small

# Every result names a row that holds the id.
def named(found: Nat, neg: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
          +sign: {Z.high(63n,id) == neg : Bool}, +used: {Bool.pick(Nat,neg,T.get(slots,X.position(h,slots,extras,id)),T.get(direct,id)) == found : Nat}, +honest: {X.honest(direct,extras,id) == True{} : Bool}, facts: A.Chosen(neg,nodes,slots,direct,extras,count,id)) ->
  {shown(h,X.answer(found,S.rows(extras),X.record(nodes,slots,direct,extras,count),S.choose(S.bit(neg),X.hashed(h,nodes,slots,direct,extras,count,id),X.indexed(nodes,slots,direct,extras,count,id))),id) == True{} : Bool}:
  match found neg:
    case 0n True{}: fresh_hashed(w,depth,h,hash,nodes,slots,direct,extras,count,id,sign,facts)
    case 0n False{}: fresh_indexed(h,nodes,slots,direct,extras,count,id,sign,first(nodes,direct,extras,id,facts))
    case 1n+ +k True{}: paired(h,nodes,slots,direct,extras,count,id,k,negative(h,slots,direct,extras,id,1n+k,sign,used),old_hashed(h,hash,slots,extras,count,id,k,facts,used))
    case 1n+ +k False{}: paired(h,nodes,slots,direct,extras,count,id,k,natural(h,slots,direct,extras,id,1n+k,sign,used),old_indexed(direct,extras,id,k,sign,used,honest))

def split(+neg: Bool, +w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
          +sign: {Z.high(63n,id) == neg : Bool}, +honest: {X.honest(direct,extras,id) == True{} : Bool}, both: A.Facts(neg,nodes,slots,direct,extras,count,id)) ->
  {shown(h,W.outcome(neg,h,nodes,slots,direct,extras,count,id),id) == True{} : Bool}:
  (few,facts) = both
  named(Bool.pick(Nat,neg,T.get(slots,X.position(h,slots,extras,id)),T.get(direct,id)),neg,w,depth,h,hash,nodes,slots,direct,extras,count,id,sign,{==},honest,facts)

def result(+w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
           +honest: {X.honest(direct,extras,id) == True{} : Bool}, +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}) ->
  {shown(h,X.result(h,nodes,slots,direct,extras,count,id),id) == True{} : Bool}:
  split(Z.high(63n,id),w,depth,h,hash,nodes,slots,direct,extras,count,id,{==},honest,A.facts(Z.high(63n,id),nodes,slots,direct,extras,count,id,{==},ok))

# The laws for any run that agrees with the source.
def Agrees(+run: S.Value, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat) -> Data:
  {run == M.whole(False{},X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) : S.Value}

def answers(+w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +run: S.Value, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
            +model: Agrees(run,nodes,slots,direct,extras,count,id), +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}) -> {run == X.result(h,nodes,slots,direct,extras,count,id) : S.Value}:
  Equal.trans(S.Value,run,M.whole(False{},X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)),X.result(h,nodes,slots,direct,extras,count,id),model,
    W.whole(False{},w,depth,h,hash,nodes,slots,direct,extras,count,id,ok))

def chosen(+e: Nat, +f: Nat, +fresh: Nat, +r: S.Value, +new: S.Value, same: {e == f : Nat}) -> {X.answer(e,fresh,r,new) == X.answer(f,fresh,r,new) : S.Value}:
  %same : {X.answer(e,fresh,r,new) == X.answer(_,fresh,r,new) : S.Value} {==}

def reused(+h: X.Hash, +run: S.Value, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +row: Nat,
           +same: {run == X.result(h,nodes,slots,direct,extras,count,id) : S.Value}, +found: {X.entry(h,slots,direct,extras,id) == 1n+row : Nat}) ->
  {run == S.apply(~S.pair,S.word(row),X.record(nodes,slots,direct,extras,count)) : S.Value}:
  %Equal.sym(S.Value,run,X.result(h,nodes,slots,direct,extras,count,id),same) : {_ == S.apply(~S.pair,S.word(row),X.record(nodes,slots,direct,extras,count)) : S.Value}
  chosen(X.entry(h,slots,direct,extras,id),1n+row,S.rows(extras),X.record(nodes,slots,direct,extras,count),X.inserted(h,nodes,slots,direct,extras,count,id),found)

def renamed(+h: X.Hash, +run: S.Value, +after: S.Atom, +goal: S.Value, +id: Nat, +ran: {run == S.Good{after} : S.Value}, +same: {run == goal : S.Value}, ok: {shown(h,goal,id) == True{} : Bool}) -> {X.names(h,after,id) == True{} : Bool}:
  %ran : {shown(h,_,id) == True{} : Bool}
  %Equal.sym(S.Value,run,goal,same) : {shown(h,_,id) == True{} : Bool}
  ok

# The laws with the hash that the compiler uses.
def law_result(+run: S.Value, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
               +model: Agrees(run,nodes,slots,direct,extras,count,id), +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}) -> {run == X.result(X.Hash{64n,K.first()},nodes,slots,direct,extras,count,id) : S.Value}:
  answers(63n,{==},X.Hash{64n,K.first()},{==},run,nodes,slots,direct,extras,count,id,model,ok)

def law_names(+run: S.Value, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +after: S.Atom,
              +model: Agrees(run,nodes,slots,direct,extras,count,id), +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}, +honest: {X.honest(direct,extras,id) == True{} : Bool}, +ran: {run == S.Good{after} : S.Value}) ->
  {X.names(X.Hash{64n,K.first()},after,id) == True{} : Bool}:
  renamed(X.Hash{64n,K.first()},run,after,X.result(X.Hash{64n,K.first()},nodes,slots,direct,extras,count,id),id,ran,law_result(run,nodes,slots,direct,extras,count,id,model,ok),
    result(63n,{==},X.Hash{64n,K.first()},{==},nodes,slots,direct,extras,count,id,honest,ok))

def total(+h: X.Hash, +run: S.Value, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +same: {run == X.result(h,nodes,slots,direct,extras,count,id) : S.Value}) ->
  (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  %Equal.sym(S.Value,run,X.result(h,nodes,slots,direct,extras,count,id),same) : (&answer:S.Atom -> {_ == S.Good{answer} : S.Value})
  W.defined(h,X.entry(h,slots,direct,extras,id),nodes,slots,direct,extras,count,id,Z.high(63n,id))

def law_total(+run: S.Value, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
              +model: Agrees(run,nodes,slots,direct,extras,count,id), +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}) -> (&answer:S.Atom -> {run == S.Good{answer} : S.Value}):
  total(X.Hash{64n,K.first()},run,nodes,slots,direct,extras,count,id,law_result(run,nodes,slots,direct,extras,count,id,model,ok))

# Testing the table before each search changes nothing.
def checked(+w: Nat, +depth: R.Depth(w), +h: X.Hash, +hash: Q.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
            +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}) ->
  {M.whole(True{},X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) == M.whole(False{},X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) : S.Value}:
  +r = X.record(nodes,slots,direct,extras,count)
  +goal = X.result(h,nodes,slots,direct,extras,count,id)
  Equal.trans(S.Value,M.whole(True{},r,S.word(id),S.word(id)),goal,M.whole(False{},r,S.word(id),S.word(id)),W.whole(True{},w,depth,h,hash,nodes,slots,direct,extras,count,id,ok),
    Equal.sym(S.Value,M.whole(False{},r,S.word(id),S.word(id)),goal,W.whole(False{},w,depth,h,hash,nodes,slots,direct,extras,count,id,ok)))

def law_calls(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat,
              +ok: {A.allowed(nodes,slots,direct,extras,count,id) == S.bit(True{}) : S.Value}) ->
  {M.whole(True{},X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) == M.whole(False{},X.record(nodes,slots,direct,extras,count),S.word(id),S.word(id)) : S.Value}:
  checked(63n,{==},X.Hash{64n,K.first()},{==},nodes,slots,direct,extras,count,id,ok)

# The program converts the id to a word again for the search.
def keyed(+w: Nat, +p: Nat) -> {S.word(B.low(w,B.low(w,p))) == S.word(B.low(w,p)) : S.Value}:
  %Equal.sym(Nat,B.low(w,B.low(w,p)),B.low(w,p),O.reduced(w,p)) : {S.word(_) == S.word(B.low(w,p)) : S.Value}
  {==}

def agrees(+run: S.Value, +r: S.Value, +id: S.Value, +key: S.Value, +same: {key == id : S.Value}, model: {run == M.whole(False{},r,id,key) : S.Value}) -> {run == M.whole(False{},r,id,id) : S.Value}:
  %same : {run == M.whole(False{},r,id,_) : S.Value}
  model
