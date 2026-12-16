import Base
import ./Buckets.bend as Buckets
import ./Complement.bend as J
import ./Links.bend as K
import ./Token.bend as T
import ./Bounds.bend as A
import ./Signed.bend as Z
import ./Capture.bend as C
import ./Each.bend as E
import ./Goose.bend as G
import ./LAWS.bend as L
import ./Model.bend as Model
import ./Names.bend as N
import ./Intern.bend as I
import ./Rehash.bend as H
import ./Relocation.bend as U
import ./Capacity.bend as D
import ./Occupancy.bend as O
import ./Refine.bend as R
import ./Safety.bend as Safety
import ./Semantics.bend as S
import ./TokenWindow.bend as X
import ./Window.bend as V

def shallow(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {Model.run(data,rows,i,j) == S.predicate(N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j))) : Maybe<&2,Bool>}:
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +x = N.text(data,a)
  +y = N.text(data,b)
  +u = N.take(data,a)
  +v = N.take(data,b)
  %N.replace(Nat.is_eq(i,j),data,a,b,Model.callee0(x,y),Model.callee2(u,v),
    E.shallow(~Model.traverse3,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),x,y),
    E.shallow(~Model.traverse1,~(+x => +y => +j => {==}),~(+n => +x => +y => +j => {==}),u,v)) :
    {Model.run(data,rows,i,j) == S.predicate(_) : Maybe<&2,Bool>}
  {==}

def deep(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) -> S.Value:
  +base = C.inputs(data,rows,i,j)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  scope : G.Env = G.Bind{11n,N.token(b),G.Bind{10n,N.token(a),base}}
  N.choose(Nat.is_eq(i,j),a,b,E.deep(~3n,p,N.text(data,a),N.text(data,b),base),
    E.deep(~12n,p,N.take(data,a),N.take(data,b),scope))

def opened(p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {G.eval(C.tree(),C.inputs(data,rows,i,j),p) == deep(p,data,rows,i,j) : S.Value}:
  match p:
    case S.Exact{}:
      {==}
    case S.Modulo{m}:
      {==}

def exact(+p: S.Policy, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {G.eval(C.tree(),C.inputs(data,rows,i,j),p) == N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)) : S.Value}:
  +base = C.inputs(data,rows,i,j)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +x = N.text(data,a)
  +y = N.text(data,b)
  +u = N.take(data,a)
  +v = N.take(data,b)
  +scope : G.Env = G.Bind{11n,N.token(b),G.Bind{10n,N.token(a),base}}
  %Equal.sym(S.Value,G.eval(C.tree(),base,p),deep(p,data,rows,i,j),opened(p,data,rows,i,j)) :
    {_ == N.plain(Nat.is_eq(i,j),data,a,b) : S.Value}
  N.replace(Nat.is_eq(i,j),data,a,b,E.deep(~3n,p,x,y,base),E.deep(~12n,p,u,v,scope),
    E.call(~3n,~(+q => +k => +t => +e => E.proof(~3n,q,k,t,e,{==})),~(+t => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,x,y,base,N.input(data,a)),
    E.call(~12n,~(+q => +k => +t => +e => E.proof(~12n,q,k,t,e,{==})),~(+t => +z => ({==},{==})),
      ~(+q => +lo => +n => +xs => +y => +e => ({==},{==},{==})),p,u,v,scope,
      X.argument(data,N.inside(a),N.row(a))))

def translation(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat) ->
  {Model.run(data,rows,i,j) == S.predicate(G.eval(C.tree(),C.inputs(data,rows,i,j),S.Exact{})) : Maybe<&2,Bool>}:
  %Equal.sym(S.Value,G.eval(C.tree(),C.inputs(data,rows,i,j),S.Exact{}),
    N.plain(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j)),exact(S.Exact{},data,rows,i,j)) :
    {Model.run(data,rows,i,j) == S.predicate(_) : Maybe<&2,Bool>}
  shallow(data,rows,i,j)

def Safety.satisfiable():
  ([111n,107n],[[0n,1n,2n],[0n,0n,2n]],0n,1n,{==})

def L.comparison(data,rows,i,j):
  +data = data
  +rows = rows
  +i = i
  +j = j
  %N.reduced(Nat.is_eq(i,j),data,N.load(rows,i),N.load(rows,j),N.ready(rows,i),N.ready(rows,j)) :
    {Model.run(data,rows,i,j) == S.predicate(_) : Maybe<&2,Bool>}
  shallow(data,rows,i,j)

def Safety.total(data,rows,i,j,ok):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +eq = Nat.is_eq(i,j)
  +size = S.count(data)
  +word = N.answer(eq,data,a,b)
  (word,
    %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,i,j),S.predicate(N.same(data,rows,i,j)),
      L.comparison(data,rows,i,j)) : {_ == Some{word} : Maybe<&2,Bool>}
    N.total(N.safe(eq,size,a,b),word,
      %N.condition(eq,size,a,b,N.ready(rows,i),N.ready(rows,j),
        N.shortcut_test(a,b,N.ready(rows,i),N.ready(rows,j))) : {_ == S.bit(True{}) : S.Value}
      ok))

def L.necessary(data,rows,i,j,done):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +eq = Nat.is_eq(i,j)
  +n = S.count(data)
  %Equal.sym(S.Value,N.contract(eq,n,a,b),S.bit(N.safe(eq,n,a,b)),
    N.condition(eq,n,a,b,N.ready(rows,i),N.ready(rows,j),N.shortcut_test(a,b,N.ready(rows,i),N.ready(rows,j)))) :
    {_ == S.bit(True{}) : S.Value}
  N.required(N.safe(eq,n,a,b),N.answer(eq,data,a,b),
    %L.comparison(data,rows,i,j) : R.HasAnswer(_) done)

def L.spelling(data,rows,i,j,keys,left,right):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +n = S.count(data)
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,i,j),S.predicate(N.same(data,rows,i,j)),
    L.comparison(data,rows,i,j)) : {_ == Some{N.bytes(data,a,b)} : Maybe<&2,Bool>}
  N.agree(Nat.is_eq(i,j),N.shortcut(a,b),N.valid(n,a),N.valid(n,b),Nat.is_eq(N.key(a),N.key(b)),
    N.bytes(data,a,b),left,right,p => N.reflexive(data,rows,i,j,p),keys(i)(j))

def L.interned(data,rows,i,j,log,plan,checked,left,right):
  +data = data
  +rows = rows
  L.spelling(data,rows,i,j,I.certified(log,plan,data,rows,checked),left,right)

def L.rehashed(data,rows,i,j,ids,plan,ok,a,b,left,right):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +x = N.load(rows,i)
  +y = N.load(rows,j)
  +n = S.count(data)
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,i,j),S.predicate(N.same(data,rows,i,j)),
    L.comparison(data,rows,i,j)) : {_ == Some{N.bytes(data,x,y)} : Maybe<&2,Bool>}
  N.agree(Nat.is_eq(i,j),N.shortcut(x,y),N.valid(n,x),N.valid(n,y),Nat.is_eq(N.key(x),N.key(y)),
    N.bytes(data,x,y),left,right,p => N.reflexive(data,rows,i,j,p),
    fast => H.compare(ids,plan,data,rows,i,j,ok,a,b))

def L.resized(data,rows,i,j,log,steps,mask,plan,a,b,ok,left,right):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +log = log
  +steps = steps
  +mask = mask
  +prior : I.Plan = I.Masked{steps,mask}
  +n : Nat = 1n+mask
  +c : I.Corpus = I.Source{data,rows}
  +t = I.replay(log,prior,c)
  +ka = N.key(N.load(rows,i))
  +kb = N.key(N.load(rows,j))
  L.rehashed(data,rows,i,j,H.moves(n,t),plan,ok,
    H.gathered(I.path(prior,I.word(c,i)),H.buckets(n),t,c,I.word(c,i),ka,
      H.masked_path(steps,mask,I.word(c,i)),I.indexed(log,prior,c,i,ka,a)),
    H.gathered(I.path(prior,I.word(c,j)),H.buckets(n),t,c,I.word(c,j),kb,
      H.masked_path(steps,mask,I.word(c,j)),I.indexed(log,prior,c,j,kb,b)),
    left,right)

def L.enlarged(data,rows,i,j,log,steps,mask,k,a,b,capacity,larger,ok,left,right):
  +data = data
  +rows = rows
  +log = log
  +steps = steps
  +mask = mask
  +k = k
  +c : I.Corpus = I.Source{data,rows}
  +t = I.replay(log,I.Masked{steps,mask},c)
  +n : Nat = 1n+mask
  +ids = H.moves(n,t)
  L.resized(data,rows,i,j,log,steps,mask,U.plan(k),a,b,
    Pair.fst(A.Truth(H.ready(ids,U.plan(k),c)),U.EmptySlot(Z.weight(k),H.rebuild(ids,U.plan(k),c)),
      U.growth(n,t,k,c,capacity,larger,ok)),left,right)

def L.inserted(data,rows,i,j,h,k,plan,t,apart,valid,issued,prior,left,right):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +h = h
  +k = k
  +plan = plan
  +t = t
  +next = I.update(rows,i,h,k)
  +c : I.Corpus = I.Source{data,next}
  +table = I.add(plan,t,I.Source{data,rows},i)
  +x = N.load(next,i)
  +y = N.load(next,j)
  +n = S.count(data)
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,next,i,j),S.predicate(N.same(data,next,i,j)),
    L.comparison(data,next,i,j)) : {_ == Some{N.bytes(data,x,y)} : Maybe<&2,Bool>}
  N.agree(Nat.is_eq(i,j),N.shortcut(x,y),N.valid(n,x),N.valid(n,y),Nat.is_eq(N.key(x),N.key(y)),
    N.bytes(data,x,y),left,right,p => N.reflexive(data,next,i,j,p),
    fast => I.canonical(plan,table,c,N.key(x),N.key(y),I.word(c,i),I.word(c,j),
      I.linked(plan,table,data,next,i,h,k,I.insert_token(data,rows,plan,t,i,h,k,valid,issued)),
      I.retained_link(plan,table,data,next,S.row_at(rows,j),j,
        I.previous_token(data,rows,plan,t,i,h,k,j,N.key(N.load(rows,j)),apart,prior))))

def L.extended(data,extra,rows,i,j,done):
  +data = data
  +extra = extra
  +rows = rows
  +i = i
  +j = j
  +new = S.concat(data,extra)
  %Equal.sym(Maybe<&2,Bool>,Model.run(new,rows,i,j),S.predicate(N.same(new,rows,i,j)),
    L.comparison(new,rows,i,j)) : {_ == Model.run(data,rows,i,j) : Maybe<&2,Bool>}
  %Equal.sym(S.Value,N.same(new,rows,i,j),N.same(data,rows,i,j),
    N.extended(data,extra,rows,i,j,%L.comparison(data,rows,i,j) : R.HasAnswer(_) done)) :
    {S.predicate(_) == Model.run(data,rows,i,j) : Maybe<&2,Bool>}
  Equal.sym(Maybe<&2,Bool>,Model.run(data,rows,i,j),S.predicate(N.same(data,rows,i,j)),
    L.comparison(data,rows,i,j))

def L.grown(data,extra,rows,i,j,plan,t,checked,first,second):
  +data = data
  +extra = extra
  +rows = rows
  +i = i
  +j = j
  +plan = plan
  +t = t
  +new = S.concat(data,extra)
  +a = N.load(rows,i)
  +b = N.load(rows,j)
  +n = S.count(new)
  +c : I.Corpus = I.Source{new,rows}
  +valid = I.spans(S.count(data),rows)
  %Equal.sym(Maybe<&2,Bool>,Model.run(new,rows,i,j),S.predicate(N.same(new,rows,i,j)),
    L.comparison(new,rows,i,j)) : {_ == Some{N.bytes(new,a,b)} : Maybe<&2,Bool>}
  V.again(valid,{S.predicate(N.same(new,rows,i,j)) == Some{N.bytes(new,a,b)} : Maybe<&2,Bool>},checked,
    spans => links =>
    V.again(valid,{S.predicate(N.same(new,rows,i,j)) == Some{N.bytes(new,a,b)} : Maybe<&2,Bool>},spans,
      left => right =>
      N.agree(Nat.is_eq(i,j),N.shortcut(a,b),N.valid(n,a),N.valid(n,b),Nat.is_eq(N.key(a),N.key(b)),
        N.bytes(new,a,b),N.still_valid(data,extra,a,I.readable(data,rows,i,left)),
        N.still_valid(data,extra,b,I.readable(data,rows,j,right)),p => N.reflexive(new,rows,i,j,p),
        fast => V.again(valid,{Nat.is_eq(N.key(a),N.key(b)) == N.bytes(new,a,b) : Bool},links,
          x => y => I.canonical(plan,t,c,N.key(a),N.key(b),I.word(c,i),I.word(c,j),
            I.extend_text(data,extra,rows,plan,t,i,N.key(a),x,first),
            I.extend_text(data,extra,rows,plan,t,j,N.key(b),y,second))))))

def committed(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat, +h: Nat,
              +ids: List<&2,Nat>, +k: Nat, apart: A.Truth(Bool.not(Nat.is_eq(i,j))),
              valid: I.Writable(S.row_at(rows,i)), prior: H.reference(ids,data,rows,j),
              done: A.Truth(H.ready(ids,U.plan(k),I.Source{data,rows})) &
                    U.Success(U.result(ids,k,I.Source{data,rows},i),i),
              left: A.Truth(T.valid(data,L.written(data,rows,i,h,ids,k),i)),
              right: A.Truth(T.valid(data,L.written(data,rows,i,h,ids,k),j))) ->
  {Model.run(data,L.written(data,rows,i,h,ids,k),i,j) ==
   Some{V.same(X.selected(data,L.written(data,rows,i,h,ids,k),i),
               X.selected(data,L.written(data,rows,i,h,ids,k),j))} : Maybe<&2,Bool>}:
  (ready,issued) = done
  +c : I.Corpus = I.Source{data,rows}
  +plan = U.plan(k)
  key = U.assigned(U.result(ids,k,c,i),i)
  L.inserted(data,rows,i,j,h,key,plan,H.rebuild(ids,plan,c),apart,valid,issued,
    H.located(ids,plan,c,I.word(c,j),N.key(N.load(rows,j)),ready,prior),left,right)

def L.published(data,rows,i,j,h,log,steps,mask,k,apart,valid,prior,capacity,larger,names,left,right):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +log = log
  +steps = steps
  +mask = mask
  +k = k
  +plan : I.Plan = I.Masked{steps,mask}
  +n : Nat = 1n+mask
  +c : I.Corpus = I.Source{data,rows}
  +t = I.replay(log,plan,c)
  +key = N.key(N.load(rows,j))
  committed(data,rows,i,j,h,H.moves(n,t),k,apart,valid,
    H.gathered(I.path(plan,I.word(c,j)),H.buckets(n),t,c,I.word(c,j),key,
      H.masked_path(steps,mask,I.word(c,j)),I.indexed(log,plan,c,j,key,prior)),
    U.pending(n,t,k,c,i,capacity,larger,names),left,right)

def admit(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
          +k: Nat, +t: I.Table, +n: Nat, apart: A.Truth(Bool.not(Nat.is_eq(i,j))),
          valid: I.Writable(S.row_at(rows,i)),
          done: D.Ready(D.resize(Z.weight(k),n),k,t,I.Source{data,rows},i,j,N.key(N.load(rows,j))),
          left: A.Truth(T.valid(data,L.scheduled(data,rows,i,k,t,n),i)),
          right: A.Truth(T.valid(data,L.scheduled(data,rows,i,k,t,n),j))) ->
  {Model.run(data,L.scheduled(data,rows,i,k,t,n),i,j) ==
   Some{V.same(X.selected(data,L.scheduled(data,rows,i,k,t,n),i),
               X.selected(data,L.scheduled(data,rows,i,k,t,n),j))} : Maybe<&2,Bool>}:
  (issued,prior) = done
  +c : I.Corpus = I.Source{data,rows}
  +grow = D.resize(Z.weight(k),n)
  +p = D.plan(grow,k)
  +out = D.table(grow,k,t,c)
  +w = I.word(c,i)
  key = U.assigned(I.lookup(p,out,c,w),i)
  L.inserted(data,rows,i,j,I.digest(w),key,p,out,apart,valid,issued,prior,left,right)

def Counted(+data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>, +i: Nat, +j: Nat,
           +k: Nat, +t: I.Table, +n: Nat) -> Type:
  {Model.run(data,L.scheduled(data,rows,i,k,t,n),i,j) ==
   Some{V.same(X.selected(data,L.scheduled(data,rows,i,k,t,n),i),
               X.selected(data,L.scheduled(data,rows,i,k,t,n),j))} : Maybe<&2,Bool>} &
  L.Accurate(D.resize(Z.weight(k),n),k,t,I.Source{data,rows},i,n)

def L.interned_at_capacity(data,rows,i,j,k,t,n,stored,apart,valid,prior,capacity,names,left,right):
  +data = data
  +rows = rows
  +i = i
  +j = j
  +k = k
  +t = t
  +n = n
  +stored = stored
  +c : I.Corpus = I.Source{data,rows}
  +grow = D.resize(Z.weight(k),n)
  +distinct = U.separate(H.moves(Z.weight(k),t),c)
  K.twice(Z.Below(k,62n),Counted(data,rows,i,j,k,t,n),J.twice(k,62n,capacity),a => b =>
    K.twice(A.Truth(distinct),Counted(data,rows,i,j,k,t,n),K.duplicate(distinct,names),x => y =>
      (admit(data,rows,i,j,k,t,n,apart,valid,
        D.branch(grow,k,t,c,i,j,N.key(N.load(rows,j)),
          %stored : {D.resize(Z.weight(k),_) == grow : Bool} {==},a,x,prior),left,right),
       O.counter(grow,k,t,c,i,n,stored,b,y))))

def use_producer(+k: Nat, +m: Buckets.Memory, +t: I.Table, +data: List<&2,Nat>, +rows: List<&2,List<&2,Nat>>,
                 +i: Nat, +j: Nat, +n: Nat, done: Buckets.Contract(k,m,t,data,rows,i,j,n)) ->
  Buckets.EqualKeys(data,L.produced(k,m,data,rows,i,n),i,j):
  (published,(issued,(count,(written,(retained,equal))))) = done
  equal

def L.producer(k,m,t,data,rows,i,j,n,image,stored,valid,apart,prior,capacity,names,left,right):
  +k = k
  +m = m
  +t = t
  +data = data
  +rows = rows
  +i = i
  +j = j
  +n = n
  +out = L.produced(k,m,data,rows,i,n)
  +a = N.load(out,i)
  +b = N.load(out,j)
  +size = S.count(data)
  %Equal.sym(Maybe<&2,Bool>,Model.run(data,out,i,j),S.predicate(N.same(data,out,i,j)),
    L.comparison(data,out,i,j)) : {_ == Some{N.bytes(data,a,b)} : Maybe<&2,Bool>}
  N.agree(Nat.is_eq(i,j),N.shortcut(a,b),N.valid(size,a),N.valid(size,b),Nat.is_eq(N.key(a),N.key(b)),
    N.bytes(data,a,b),left,right,p => N.reflexive(data,out,i,j,p),
    fast => use_producer(k,m,t,data,rows,i,j,n,
      Buckets.intern(k,m,t,data,rows,i,j,n,image,stored,valid,apart,prior,capacity,names)))
