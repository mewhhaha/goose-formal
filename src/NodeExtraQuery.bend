import Base
import ./Bucket.bend as H
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraProbe.bend as Q
import ./NodeExtras.bend as X
import ./NodeExtraSearch.bend as T
import ./ProbeResult.bend as D
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./Wasm.bend as W

# The compiled search finds the slot that the source searches for. Its
# arithmetic wraps, and the model of the source checks every step.
def agreed(+slots: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +key: Nat, +p: S.Policy, +j: Nat, exact: {D.start(1n+S.rows(slots),slots,extras,key,S.Exact{}) == S.word(j) : S.Value}, answer: D.Answer(slots,extras,key)) ->
  {D.start(1n+S.rows(slots),slots,extras,key,p) == S.word(j) : S.Value}:
  (+m,size,+d,+i,room,small,path,read,again) = answer
  +n : Nat = 1n+S.rows(slots)
  Equal.trans(S.Value,D.start(n,slots,extras,key,p),D.quota(n,d,i),S.word(j),read(n,p),
    Equal.trans(S.Value,D.quota(n,d,i),D.start(n,slots,extras,key,S.Exact{}),S.word(j),Equal.sym(S.Value,D.start(n,slots,extras,key,S.Exact{}),D.quota(n,d,i),again(n,S.Exact{})),exact))

def rest(+nodes: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +count: Nat, +p: N.Place) -> Q.Other:
  Q.Other{nodes,direct,count,p}

def Reply(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +key: Nat, +p: N.Place, +m: Nat, +j: Nat) -> Type:
  +rec = Q.record(slots,extras,rest(nodes,direct,count,p))
  {W.run_with(query,Q.layout(rec,key),m,W.record_visits(rec,W.queried_field(query))) == S.word(j) : S.Value}

def found(+h: X.Hash, +same: T.Hashed(h), +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +key: Nat, +p: N.Place, +m: Nat, +ready: T.Ready(slots,S.rows(extras)),
          slot: T.Slot(h,slots,extras,key), answer: D.Answer(slots,extras,key)) ->
  Reply(N.search(),nodes,slots,direct,extras,count,key,p,m,X.position(h,slots,extras,key)):
  (exact,inside) = slot
  Equal.trans(S.Value,W.run_with(N.search(),Q.layout(Q.record(slots,extras,rest(nodes,direct,count,p)),key),m,1n+S.rows(slots)),D.start(1n+S.rows(slots),slots,extras,key,S.Modulo{m}),S.word(X.position(h,slots,extras,key)),
    Q.budget(1n+S.rows(slots),slots,extras,rest(nodes,direct,count,p),key,m),
    agreed(slots,extras,key,S.Modulo{m},X.position(h,slots,extras,key),exact,answer))

# The flow behind the call.
def pushed(+value: S.Value, +j: Nat, +ls: W.Locals, +s: W.Stack, +st: W.State, same: {value == S.word(j) : S.Value}) -> {F.path(W.note_query(value,ls,s,st)) == W.Run{ls,W.Push{W.Long{j},s},st} : W.Flow}:
  %Equal.sym(S.Value,value,S.word(j),same) : {F.path(W.note_query(_,ls,s,st)) == W.Run{ls,W.Push{W.Long{j},s},st} : W.Flow}
  {==}

def used_route(+reply: W.Flow) -> K.Route:
  K.Turn{5n,True{},K.Turn{5n,False{},K.Cut{12n,reply,K.Turn{0n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{0n,False{},K.Ahead{}}}}}}}}

# An entry in the hash table that is in use names the row.
def used(+query: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +j: Nat,
         +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == True{} : Bool},
         +some: {Bool.not(Cmp.is_gt(Z.order(Z.high(63n,S.rows(slots)),False{},S.rows(slots),0n))) == False{} : Bool},
         reply: Reply(query,nodes,slots,direct,extras,count,id,p,m,j),
         +bound: {Nat.is_ge(j,S.rows(slots)) == False{} : Bool}, +below: {Nat.is_lt(j,S.rows(slots)) == True{} : Bool},
         +entry: {Nat.is_eq(S.cell(S.row_at(slots,j),0n),0n) == False{} : Bool}) ->
  K.Reaches(L.ask(N.code(),query),used_route(L.replied(id,p,N.fields(nodes,slots,direct,extras,count,p),slots,j)),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,
    R.answer(R.row_of(slots,j),N.fields(nodes,slots,direct,extras,count,p))):
  +fs = N.fields(nodes,slots,direct,extras,count,p)
  +rec = Q.record(slots,extras,rest(nodes,direct,count,p))
  +table : W.Slot = W.Header{N.head(p,1n),L.slot_rows(p,slots)}
  (sign,(some,(pushed(W.run_with(query,Q.layout(rec,id),m,W.record_visits(rec,W.queried_field(query))),j,
      W.SetAt{6n,L.slot_rows(p,slots),W.SetAt{16n,table,W.SetAt{16n,table,L.ready(id,p,fs)}}},W.EmptyStack{},W.Linking{W.Copying{W.Saved{},8288n,W.Unknown{}},fs,Nil{},W.Unknown{}},reply),
    (bound,(below,(below,(entry,{==})))))))
