import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./SizeClass.bend as D
import ./SizeGraph.bend as A
import ./SizeTotal.bend as U
import ./SizeBounds.bend as B
import ./SizeGuarded.bend as G
import ./SizeFresh.bend as V
import ./FreshSchedule.bend as J
import ./FreshStore.bend as K
import ./ClassInvariant.bend as H

# A failed bounds check produces no updated table. SizeSafety rules
# this branch out on admitted inputs, independently of memo validity.
def publish(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +want: D.Class, +c: D.Class, +inside: Bool,
            test: {Nat.is_lt(i,S.rows(ys)) == inside : Bool}, +eq: {c == want : D.Class},
            correct: {want == V.fresh(xs,ys,i) : D.Class}, valid: H.Valid(xs,ys)) ->
  H.Correct(xs,want,Bool.pick(D.Reply,inside,D.Sized{c,D.changed(ys,i,c)},D.Failed{})):
  match inside:
    case False{}: Unit{}
    case True{}:
      (eq,H.update(xs,ys,i,c,test,Equal.trans(D.Class,c,want,V.fresh(xs,ys,i),eq,correct),valid))

def commit(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +want: D.Class, +c: D.Class,
           eq: {c == want : D.Class}, correct: {want == V.fresh(xs,ys,i) : D.Class}, valid: H.Valid(xs,ys)) ->
  H.Correct(xs,want,D.write(i,D.Sized{c,ys})):
  publish(xs,ys,i,want,c,Nat.is_lt(i,S.rows(ys)),{==},eq,correct,valid)

def promoted(+c: D.Class, none: Bool, active: Bool, value: Bool) -> D.Class:
  Bool.pick(D.Class,none,c,Bool.pick(D.Class,active,Bool.pick(D.Class,value,D.Class2{},c),c))

def root(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +want: D.Class, +a: D.Class, +none: Bool,
         +key: Bool, +active: Bool, +inside: Bool, +value: Bool,
         eq: {promoted(a,none,active,value) == want : D.Class},
         correct: {want == V.fresh(xs,ys,i) : D.Class}, valid: H.Valid(xs,ys)) ->
  H.Correct(xs,want,D.write(i,Bool.pick(D.Reply,none,D.Sized{a,ys},
    Bool.pick(D.Reply,key,Bool.pick(D.Reply,active,Bool.pick(D.Reply,inside,
      D.Sized{Bool.pick(D.Class,value,D.Class2{},a),ys},D.Failed{}),D.Sized{a,ys}),D.Failed{})))):
  match none key active inside:
    case True{} _ _ _: commit(xs,ys,i,want,a,eq,correct,valid)
    case False{} False{} _ _: Unit{}
    case False{} True{} False{} _: commit(xs,ys,i,want,a,eq,correct,valid)
    case False{} True{} True{} False{}: Unit{}
    case False{} True{} True{} True{}:
      commit(xs,ys,i,want,Bool.pick(D.Class,value,D.Class2{},a),eq,correct,valid)

# The root override reads the table returned by the fields. Its
# structural columns and the uncached result survive every child.
def finish(+s: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +j: D.Cursor, +a: D.Class, +r: D.Reply,
           +done: {U.answer(s,xs,ys,j,a) == r : D.Reply},
           correct: {V.promote(xs,S.row_at(ys,i),V.eval(s,xs,ys,j,a)) == V.fresh(xs,ys,i) : D.Class},
           pass: H.Correct(xs,V.eval(s,xs,ys,j,a),r)) ->
  H.Correct(xs,V.promote(xs,S.row_at(ys,i),V.eval(s,xs,ys,j,a)),D.write(i,D.override(xs,i,r))):
  match r:
    case D.Failed{}: Unit{}
    case D.Sized{+c,+zs}:
      (eq,valid) = pass
      +op : A.Change = A.Run{s,S.Exact{},j,a}
      +row = S.row_at(zs,i)
      +d = S.cell(row,3n)
      +want = V.promote(xs,S.row_at(ys,i),V.eval(s,xs,ys,j,a))
      same : {V.promote(xs,row,c) == want : D.Class} =
        %eq : {V.promote(xs,row,c) == V.promote(xs,S.row_at(ys,i),_) : D.Class}
          K.promoted(op,xs,ys,zs,c,i,c,done)
      fresh : {want == V.fresh(xs,zs,i) : D.Class} =
        %Equal.sym(D.Class,V.fresh(xs,zs,i),V.fresh(xs,ys,i),K.fresh(op,xs,ys,zs,c,i,done)) :
          {want == _ : D.Class} correct
      root(xs,zs,i,want,c,Nat.is_eq(D.size(c),0n),Nat.is_lt(i,S.rows(zs)),B.active(row),
        Nat.is_lt(d,S.rows(xs)),D.root(S.row_at(xs,d)),same,fresh,valid)

def compute(+s: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +kind: D.Decision, ih: H.Goal(False{},s,xs),
            correct: {J.route(s,xs,ys,i,kind) == V.fresh(xs,ys,i) : D.Class},
            valid: H.Valid(xs,ys), budget: G.Covers(s,xs,ys), ready: B.Ready(s,xs,ys,i),
            used: B.Uses(A.start(xs,S.row_at(ys,i)),kind)) ->
  H.Correct(xs,J.route(s,xs,ys,i,kind),D.write(i,D.path(s,S.Exact{},xs,ys,i,kind))):
  match kind:
    case D.Direct{+c}: commit(xs,ys,i,c,c,{==},correct,valid)
    case D.Fields{+j,+a}:
      ok = B.permitted(s,xs,ys,i,j,ready,used)
      finish(s,xs,ys,i,j,a,U.answer(s,xs,ys,j,a),{==},correct,ih(ys,j,a,valid,budget,{==},ok))

def cached(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +want: D.Class, +hit: Maybe<&2,D.Class>, +r: D.Reply,
           correct: {want == V.fresh(xs,ys,i) : D.Class}, valid: H.Valid(xs,ys),
           agrees: {H.agrees(hit,V.fresh(xs,ys,i)) == True{} : Bool}, miss: H.Correct(xs,want,D.write(i,r))) ->
  H.Correct(xs,want,D.select(hit,ys,i,r)):
  match hit:
    case None{}: miss
    case Some{+c}:
      eq = H.reflect(c,V.fresh(xs,ys,i),agrees)
      (Equal.trans(D.Class,c,V.fresh(xs,ys,i),want,eq,Equal.sym(D.Class,want,V.fresh(xs,ys,i),correct)),valid)

def check(+xs: List<&2,List<&2,Nat>>, +want: D.Class, +r: D.Reply, ok: Bool, proof: H.Correct(xs,want,r)) ->
  H.Correct(xs,want,Bool.pick(D.Reply,ok,r,D.Failed{})):
  match ok:
    case False{}: Unit{}
    case True{}: proof

def query(+s: S.Schedule, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +neg: Bool, ih: H.Goal(False{},s,xs),
          +sign: {Cmp.is_lt(Z.compare(i,0n)) == neg : Bool}, +valid: H.Valid(xs,ys), budget: G.Covers(s,xs,ys),
          +correct: {J.run(s,xs,ys,i,neg) == V.fresh(xs,ys,i) : D.Class}, ok: U.safe(S.Query{s},xs,ys,D.At{i})) ->
  H.Correct(xs,J.run(s,xs,ys,i,neg),Bool.pick(D.Reply,neg,D.Sized{D.Class0{},ys},
    Bool.pick(D.Reply,Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
      D.select(D.lookup(ys,i),ys,i,D.path(s,S.Exact{},xs,ys,i,D.choose(xs,S.row_at(ys,i)))),D.Failed{}))):
  match neg:
    case True{}: ({==},valid)
    case False{}:
      +row = S.row_at(ys,i)
      +kind = D.choose(xs,row)
      +r = D.path(s,S.Exact{},xs,ys,i,kind)
      +hit = D.lookup(ys,i)
      +want = J.route(s,xs,ys,i,kind)
      +ready = B.ready(s,xs,ys,i,sign,ok)
      prior = H.get(S.rows(ys),xs,ys,i,B.inside(s,xs,ys,i,ready),valid)
      miss = compute(s,xs,ys,i,kind,ih,correct,valid,budget,ready,B.chosen(xs,row))
      check(xs,want,D.select(hit,ys,i,r),Bool.and(Nat.is_lt(i,S.rows(ys)),D.valid_key(S.Exact{},i)),
        cached(xs,ys,i,want,hit,r,correct,valid,prior,miss))

def enter(+s: S.Schedule, +xs: List<&2,List<&2,Nat>>, ih: H.Goal(False{},s,xs),
          +ys: List<&2,List<&2,Nat>>, +at: D.Cursor, +a: D.Class, valid: H.Valid(xs,ys), budget: G.Covers(s,xs,ys),
          fit: H.Fits(True{},S.Query{s},xs,ys), +ok: U.safe(S.Query{s},xs,ys,at)) ->
  H.Correct(xs,V.eval(S.Query{s},xs,ys,at,a),U.answer(S.Query{s},xs,ys,at,a)):
  match at:
    case D.At{+i}:
      correct = J.same(S.Query{s},G.root(xs,ys),xs,ys,fit)(D.At{i},D.Class0{},ok)
      query(s,xs,ys,i,Cmp.is_lt(Z.compare(i,0n)),ih,{==},valid,budget,correct,ok)
    case D.NoFields{}: Unit{}
    case D.Outside{}: Unit{}
