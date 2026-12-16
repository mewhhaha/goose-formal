import Base
import ./Buckets.bend as Buckets
import ./Bounds.bend as A
import ./Capture.bend as C
import ./Goose.bend as G
import ./Refine.bend as R
import ./Requires.bend as Requires
import ./Token.bend as T
import ./TokenWindow.bend as X
import ./Window.bend as V
import ./Model.bend as Model
import ./Names.bend as N
import ./Intern.bend as I
import ./Rehash.bend as H
import ./Relocation.bend as U
import ./Capacity.bend as D
import ./Occupancy.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z

law comparison:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  {Model.run(data,rows,i,j) == S.predicate(N.same(data,rows,i,j)) : Maybe<&2,Bool>}

law necessary:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for done: R.HasAnswer(Model.run(data,rows,i,j))
  {G.eval(Requires.entry(),C.inputs(data,rows,i,j),S.Exact{}) == S.bit(True{}) : S.Value}

# Equality of the actual byte lists when the table's interned keys
# agree exactly with identifier spelling and both texts can be read.
law spelling:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for keys: N.Interned(data,rows)
  for left: A.Truth(T.valid(data,rows,i))
  for right: A.Truth(T.valid(data,rows,j))
  {Model.run(data,rows,i,j) == Some{V.same(X.selected(data,rows,i),X.selected(data,rows,j))} : Maybe<&2,Bool>}

# Obtain the invariant from successful insertion records, including
# collisions. The producer's mutation of the Goose arrays is separate.
law interned:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +log: List<&2,Nat>
  for +plan: I.Plan
  for checked: A.Truth(I.audit(log,plan,data,rows))
  for left: A.Truth(T.valid(data,rows,i))
  for right: A.Truth(T.valid(data,rows,j))
  {Model.run(data,rows,i,j) == Some{V.same(X.selected(data,rows,i),X.selected(data,rows,j))} : Maybe<&2,Bool>}

# A resize can change both the probe plan and the insertion order.
# Only the two compared tokens need links to the relocated representatives.
law rehashed:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +ids: List<&2,Nat>
  for +plan: I.Plan
  for ok: A.Truth(H.ready(ids,plan,I.Source{data,rows}))
  for a: H.reference(ids,data,rows,i)
  for b: H.reference(ids,data,rows,j)
  for left: A.Truth(T.valid(data,rows,i))
  for right: A.Truth(T.valid(data,rows,j))
  {Model.run(data,rows,i,j) == Some{V.same(X.selected(data,rows,i),X.selected(data,rows,j))} : Maybe<&2,Bool>}

# Derive both links from the original insertions and the masked probe plan.
law resized:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +log: List<&2,Nat>
  for +steps: Nat
  for +mask: Nat
  for +plan: I.Plan
  for a: I.Recorded(log,I.Masked{steps,mask},data,rows,i)
  for b: I.Recorded(log,I.Masked{steps,mask},data,rows,j)
  for ok: A.Truth(H.ready(H.moves(1n+mask,I.replay(log,I.Masked{steps,mask},I.Source{data,rows})),plan,I.Source{data,rows}))
  for left: A.Truth(T.valid(data,rows,i))
  for right: A.Truth(T.valid(data,rows,j))
  {Model.run(data,rows,i,j) == Some{V.same(X.selected(data,rows,i),X.selected(data,rows,j))} : Maybe<&2,Bool>}

# For a larger power-of-two table the relocation succeeds by capacity.
# Neither a successful probe nor the new table contents are premises.
law enlarged:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +log: List<&2,Nat>
  for +steps: Nat
  for +mask: Nat
  for +k: Nat
  for a: I.Recorded(log,I.Masked{steps,mask},data,rows,i)
  for b: I.Recorded(log,I.Masked{steps,mask},data,rows,j)
  for capacity: Z.Below(k,63n)
  for larger: Z.Below(1n+mask,Z.weight(k))
  for ok: A.Truth(U.separate(H.moves(1n+mask,I.replay(log,I.Masked{steps,mask},I.Source{data,rows})),I.Source{data,rows}))
  for left: A.Truth(T.valid(data,rows,i))
  for right: A.Truth(T.valid(data,rows,j))
  {Model.run(data,rows,i,j) == Some{V.same(X.selected(data,rows,i),X.selected(data,rows,j))} : Maybe<&2,Bool>}

# Compare a newly published identifier with an earlier one. The earlier
# token's key was valid before the insertion. No relation between their
# spellings or keys is assumed.
law inserted:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +h: Nat
  for +k: Nat
  for +plan: I.Plan
  for +t: I.Table
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for valid: I.Writable(S.row_at(rows,i))
  for issued: I.Issued(I.lookup(plan,t,I.Source{data,rows},I.word(I.Source{data,rows},i)),i,k)
  for prior: I.Index(plan,t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))
  for left: A.Truth(T.valid(data,I.update(rows,i,h,k),i))
  for right: A.Truth(T.valid(data,I.update(rows,i,h,k),j))
  {Model.run(data,I.update(rows,i,h,k),i,j) ==
   Some{V.same(X.selected(data,I.update(rows,i,h,k),i),X.selected(data,I.update(rows,i,h,k),j))} : Maybe<&2,Bool>}

# Appending source files cannot change an already defined comparison.
# This includes the fast paths that never need to access either spelling.
law extended:
  for +data: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for done: R.HasAnswer(Model.run(data,rows,i,j))
  {Model.run(S.concat(data,extra),rows,i,j) == Model.run(data,rows,i,j) : Maybe<&2,Bool>}

# Carry both previously issued IDs through text growth. The span check
# ranges over the OLD rows and text, including collision candidates.
law grown:
  for +data: List<&2,Nat>
  for +extra: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +plan: I.Plan
  for +t: I.Table
  for checked: A.Truth(I.spans(S.count(data),rows))
  for first: I.Index(plan,t,I.Source{data,rows},I.word(I.Source{data,rows},i),N.key(N.load(rows,i)))
  for second: I.Index(plan,t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))
  {Model.run(S.concat(data,extra),rows,i,j) ==
   Some{V.same(X.selected(S.concat(data,extra),rows,i),X.selected(S.concat(data,extra),rows,j))} : Maybe<&2,Bool>}

# Unlike inserted, this law computes the pending key. A repeated spelling
# keeps the representative's ID, and a fresh spelling takes i + 1.
def written(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, h: Nat,
            ids: List<&2,Nat>, k: Nat) -> List<&2,List<&2,Nat>>:
  r = U.result(ids,k,I.Source{data,rows},i)
  I.update(rows,i,h,U.assigned(r,i))

def publish(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, h: Nat,
            +log: List<&2,Nat>, steps: Nat, +mask: Nat, k: Nat) -> List<&2,List<&2,Nat>>:
  +c : I.Corpus = I.Source{data,rows}
  t = I.replay(log,I.Masked{steps,mask},c)
  written(data,rows,i,h,H.moves(1n+mask,t),k)

law published:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +h: Nat
  for +log: List<&2,Nat>
  for +steps: Nat
  for +mask: Nat
  for +k: Nat
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for valid: I.Writable(S.row_at(rows,i))
  for prior: I.Recorded(log,I.Masked{steps,mask},data,rows,j)
  for capacity: Z.Below(k,63n)
  for larger: Z.Below(1n+mask,Z.weight(k))
  for names: A.Truth(U.separate(H.moves(1n+mask,I.replay(log,I.Masked{steps,mask},I.Source{data,rows})),I.Source{data,rows}))
  for left: A.Truth(T.valid(data,publish(data,rows,i,h,log,steps,mask,k),i))
  for right: A.Truth(T.valid(data,publish(data,rows,i,h,log,steps,mask,k),j))
  {Model.run(data,publish(data,rows,i,h,log,steps,mask,k),i,j) ==
   Some{V.same(X.selected(data,publish(data,rows,i,h,log,steps,mask,k),i),
               X.selected(data,publish(data,rows,i,h,log,steps,mask,k),j))} : Maybe<&2,Bool>}

# Read the stored ident_count. Compute both the FNV
# field and the representative ID on the selected table.
def scheduled(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat,
              +k: Nat, +t: I.Table, +n: Nat) -> List<&2,List<&2,Nat>>:
  +c : I.Corpus = I.Source{data,rows}
  +grow = D.resize(Z.weight(k),n)
  +w = I.word(c,i)
  search = I.lookup(D.plan(grow,k),D.table(grow,k,t,c),c,w)
  I.update(rows,i,I.digest(w),U.assigned(search,i))

def Accurate(+grow: Bool, +k: Nat, +t: I.Table, +c: I.Corpus, +i: Nat, n: Nat) -> Type:
  {O.next(grow,k,t,c,i,n) == D.used(O.level(grow,k),I.add(D.plan(grow,k),D.table(grow,k,t,c),c,i)) : Nat}

law interned_at_capacity:
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +k: Nat
  for +t: I.Table
  for +n: Nat
  for stored: {n == D.used(k,t) : Nat}
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for valid: I.Writable(S.row_at(rows,i))
  for prior: I.Index(U.plan(k),t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))
  for capacity: Z.Below(k,62n)
  for names: A.Truth(U.separate(H.moves(Z.weight(k),t),I.Source{data,rows}))
  for left: A.Truth(T.valid(data,scheduled(data,rows,i,k,t,n),i))
  for right: A.Truth(T.valid(data,scheduled(data,rows,i,k,t,n),j))
  {Model.run(data,scheduled(data,rows,i,k,t,n),i,j) ==
   Some{V.same(X.selected(data,scheduled(data,rows,i,k,t,n),i),
               X.selected(data,scheduled(data,rows,i,k,t,n),j))} : Maybe<&2,Bool>} &
  Accurate(D.resize(Z.weight(k),n),k,t,I.Source{data,rows},i,n)

def produced(+k: Nat, +m: Buckets.Memory, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, n: Nat) ->
  List<&2,List<&2,Nat>>:
  Buckets.written_rows(data,rows,i,Buckets.pending(Buckets.growth(k,n),k,m,data,rows,i))

law producer:
  for +k: Nat
  for +m: Buckets.Memory
  for +t: I.Table
  for +data: List<&2,Nat>
  for +rows: List<&2,List<&2,Nat>>
  for +i: Nat
  for +j: Nat
  for +n: Nat
  for image: Buckets.Represents(H.buckets(Z.weight(k)),m,t,I.Source{data,rows})
  for stored: {n == D.used(k,t) : Nat}
  for valid: I.Writable(S.row_at(rows,i))
  for apart: A.Truth(Bool.not(Nat.is_eq(i,j)))
  for prior: I.Index(U.plan(k),t,I.Source{data,rows},I.word(I.Source{data,rows},j),N.key(N.load(rows,j)))
  for capacity: Z.Below(k,62n)
  for names: A.Truth(U.separate(H.moves(Z.weight(k),t),I.Source{data,rows}))
  for left: A.Truth(T.valid(data,produced(k,m,data,rows,i,n),i))
  for right: A.Truth(T.valid(data,produced(k,m,data,rows,i,n),j))
  {Model.run(data,produced(k,m,data,rows,i,n),i,j) ==
   Some{V.same(X.selected(data,produced(k,m,data,rows,i,n),i),
               X.selected(data,produced(k,m,data,rows,i,n),j))} : Maybe<&2,Bool>}
