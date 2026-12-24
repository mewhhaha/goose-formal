import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./BitmapMath.bend as BM
import ./RowBound.bend as H
import ./ProbeStep.bend as Pr
import ./Token.bend as Tk
import ./PrefixSearch.bend as P
import ./RowSlot.bend as R
import ./SlotAppend.bend as A
import ./SlotLaws.bend as N
import ./SlotSafety.bend as F
import ./LengthRow.bend as Q
import ./GuardRowLaws.bend as K

# The entry condition: the count fits the table, unless the relation is
# void and the function returns first.
def entry(l: Q.Relation, +n: Nat, +len: Nat) -> S.Value:
  S.choose(S.bit(Q.void(l)),S.bit(True{}),F.room(n,len))

def below(+n: Nat, +a: Bool, clear: {a == False{} : Bool}, small: {Cmp.is_ge(Z.order(a,False{},n,8n)) == False{} : Bool}) ->
  {Nat.is_lt(n,8n) == True{} : Bool}:
  match a:
    case True{}: Empty.absurd({Nat.is_lt(n,8n) == True{} : Bool},Tk.yes(S.bit(False{}),%clear : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case False{}: F.order(Nat.cmp(n,8n),small)

# A count below 8 can always be incremented.
def increment(+n: Nat, clear: {Z.high(63n,n) == False{} : Bool}, small: {Q.full(n) == False{} : Bool}) ->
  {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}:
  Pr.plus_one(63n,n,BM.widen_step(3n,63n,n,H.less(n,8n,below(n,Z.high(63n,n),clear,small)),Unit{}))

def counted(+t: List<&2,List<&2,Nat>>, +n: Nat,
            next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}) ->
  {Q.count(Q.record(S.table(t),n),S.Exact{}) == Q.record(S.table(t),1n+n) : S.Value}:
  +r = Q.record(S.table(t),n)
  %Equal.sym(S.Value,S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)),S.word(1n+n),next) :
    {S.update(_,r,17n) == Q.record(S.table(t),1n+n) : S.Value}
  {==}

def landed(+b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +here: {Nat.is_lt(n,S.rows(xs)) == b : Bool},
           next: {S.calculate(S.Plus{},False{},S.Exact{},S.word(n),S.word(1n)) == S.word(1n+n) : S.Value}) ->
  {Q.edited(S.update(Q.store(b,R.revised(cs,S.table(xs),n,0n),S.table(R.appended(xs,cs))),Q.record(S.table(xs),n),4n),S.Exact{}) ==
   Q.record(S.table(R.placed(b,xs,n,cs)),1n+n) : S.Value}:
  match b:
    case True{}:
      +ys = R.put(cs,xs,n,0n)
      %Equal.sym(S.Value,R.revised(cs,S.table(xs),n,0n),S.table(ys),R.written(cs,xs,n,0n,here)) :
        {Q.edited(S.update(_,Q.record(S.table(xs),n),4n),S.Exact{}) == Q.record(S.table(ys),1n+n) : S.Value}
      counted(ys,n,next)
    case False{}: counted(R.appended(xs,cs),n,next)

def outcome(skip: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation) -> S.Value:
  +skip = skip
  Q.record(S.table(Bool.pick(List<&2,List<&2,Nat>>,skip,xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,Q.cells(l)))),Bool.pick(Nat,skip,n,1n+n))

def stored(+top: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation, +full: {Q.full(n) == top : Bool}, fits: F.Fits(n,S.rows(xs))) ->
  {S.choose(S.bit(top),Q.record(S.table(xs),n),Q.written(xs,n,Q.cells(l),S.Exact{})) == outcome(top,xs,n,l) : S.Value}:
  match top:
    case True{}: {==}
    case False{}:
      (clear,rest) = fits
      (top,le) = rest
      +clear = clear
      +len = S.rows(xs)
      %Equal.sym(Bool,A.spare(n,len),Nat.is_lt(n,len),N.unsigned(n,len,clear,top)) :
        {Q.edited(S.update(Q.store(_,R.revised(Q.cells(l),S.table(xs),n,0n),S.table(R.appended(xs,Q.cells(l)))),Q.record(S.table(xs),n),4n),S.Exact{}) ==
         outcome(False{},xs,n,l) : S.Value}
      landed(Nat.is_lt(n,len),xs,n,Q.cells(l),{==},increment(n,clear,full))

def searched(+seen: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation, fits: F.Fits(n,S.rows(xs))) ->
  {S.choose(S.bit(seen),Q.record(S.table(xs),n),S.choose(S.bit(Q.full(n)),Q.record(S.table(xs),n),Q.written(xs,n,Q.cells(l),S.Exact{}))) ==
   outcome(Bool.or(seen,Q.full(n)),xs,n,l) : S.Value}:
  match seen:
    case True{}: {==}
    case False{}: stored(Q.full(n),xs,n,l,{==},fits)

def allowed(+void: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation,
            ok: {S.choose(S.bit(void),S.bit(True{}),F.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {Q.guarded(void,P.start(Q.rule(l),xs,n,[],S.Exact{}),Q.full(n),Q.record(S.table(xs),n),Q.written(xs,n,Q.cells(l),S.Exact{})) ==
   outcome(Bool.or(void,Bool.or(Q.known(xs,n,l),Q.full(n))),xs,n,l) : S.Value}:
  match void:
    case True{}: {==}
    case False{}:
      +fine = ok
      +seen = Q.known(xs,n,l)
      +old = Q.record(S.table(xs),n)
      %Equal.sym(S.Value,P.start(Q.rule(l),xs,n,[],S.Exact{}),S.bit(seen),
          P.total(Q.rule(l),xs,n,[],K.admitted(xs,n,F.fits(n,S.rows(xs),fine)))) :
        {S.choose(_,old,S.choose(S.bit(Q.full(n)),old,Q.written(xs,n,Q.cells(l),S.Exact{}))) == outcome(Bool.or(seen,Q.full(n)),xs,n,l) : S.Value}
      searched(seen,xs,n,l,F.fits(n,S.rows(xs),fine))

def result(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation, ok: {entry(l,n,S.rows(xs)) == S.bit(True{}) : S.Value}) ->
  {Q.result(xs,n,l,S.Exact{}) == Q.record(S.table(Q.after(xs,n,l)),Q.size(xs,n,l)) : S.Value}:
  allowed(Q.void(l),xs,n,l,ok)

# The stored row matches the relation that was stored.
def marked(b: Bool) -> {P.differs(Q.flag(b),b) == False{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: {==}

def paired(+a: Nat, +f: Nat, +b: Nat, +g: Nat, +o: Bool, +s: Bool, +other: Bool) ->
  {Bool.and(Bool.not(Bool.or(P.differs(Q.flag(o),o),P.differs(Q.flag(s),s))),
    Bool.or(Bool.and(Nat.is_eq(a,a),Bool.and(Nat.is_eq(f,f),Bool.and(Nat.is_eq(b,b),Nat.is_eq(g,g)))),other)) == True{} : Bool}:
  +both = Bool.and(Nat.is_eq(a,a),Bool.and(Nat.is_eq(f,f),Bool.and(Nat.is_eq(b,b),Nat.is_eq(g,g))))
  %Equal.sym(Bool,P.differs(Q.flag(o),o),False{},marked(o)) : {Bool.and(Bool.not(Bool.or(_,P.differs(Q.flag(s),s))),Bool.or(both,other)) == True{} : Bool}
  %Equal.sym(Bool,P.differs(Q.flag(s),s),False{},marked(s)) : {Bool.and(Bool.not(_),Bool.or(both,other)) == True{} : Bool}
  %Equal.sym(Bool,both,True{},K.same(a,f,b,g)) : {Bool.or(_,other) == True{} : Bool}
  {==}

def fresh(+l: Q.Relation) -> {P.hit(Q.rule(l),[],Q.cells(l)) == True{} : Bool}:
  match l:
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),b,g,a,f)))

def filled(+l: Q.Relation, row: List<&2,Nat>) -> {P.hit(Q.rule(l),[],R.filled(Q.cells(l),row,0n)) == True{} : Bool}:
  match l row:
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> +c1 <> Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> c1 <> Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> +c1 <> +c2 <> Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> c1 <> c2 <> Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> +c1 <> +c2 <> +c3 <> Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> c1 <> c2 <> c3 <> Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> +c1 <> +c2 <> +c3 <> +c4 <> Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> c1 <> c2 <> c3 <> c4 <> Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> +c1 <> +c2 <> +c3 <> +c4 <> +c5 <> Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> c1 <> c2 <> c3 <> c4 <> c5 <> Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> +c1 <> +c2 <> +c3 <> +c4 <> +c5 <> +c6 <> Nil{}: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> c1 <> c2 <> c3 <> c4 <> c5 <> c6 <> Nil{},0n),b,g,a,f)))
    case Q.Relation{+a,+f,+i,+b,+g,+j,+o,+s} +c0 <> +c1 <> +c2 <> +c3 <> +c4 <> +c5 <> +c6 <> +c7 <> +t: paired(a,f,b,g,o,s,Bool.and(Bool.not(o),P.joins(R.filled(Q.cells(Q.Relation{a,f,i,b,g,j,o,s}),c0 <> c1 <> c2 <> c3 <> c4 <> c5 <> c6 <> c7 <> t,0n),b,g,a,f)))

def matches(b: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation, +here: {Nat.is_lt(n,S.rows(xs)) == b : Bool},
            le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {P.hit(Q.rule(l),[],S.row_at(R.placed(b,xs,n,Q.cells(l)),n)) == True{} : Bool}:
  match b:
    case True{}:
      %Equal.sym(List<&2,Nat>,S.row_at(R.put(Q.cells(l),xs,n,0n),n),R.filled(Q.cells(l),S.row_at(xs,n),0n),R.reused(Q.cells(l),xs,n,0n,here)) :
        {P.hit(Q.rule(l),[],_) == True{} : Bool}
      filled(l,S.row_at(xs,n))
    case False{}:
      %Equal.sym(Nat,n,S.rows(xs),N.level(n,S.rows(xs),here,le)) : {P.hit(Q.rule(l),[],S.row_at(R.appended(xs,Q.cells(l)),_)) == True{} : Bool}
      %Equal.sym(List<&2,Nat>,S.row_at(R.appended(xs,Q.cells(l)),S.rows(xs)),Q.cells(l),R.fresh(xs,Q.cells(l))) :
        {P.hit(Q.rule(l),[],_) == True{} : Bool}
      fresh(l)

def held(+top: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation, full: {top == False{} : Bool},
         +le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {Q.known(Bool.pick(List<&2,List<&2,Nat>>,top,xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,Q.cells(l))),Bool.pick(Nat,top,n,1n+n),l) == True{} : Bool}:
  match top:
    case True{}: Empty.absurd({Q.known(xs,n,l) == True{} : Bool},Tk.yes(S.bit(False{}),%full : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case False{}:
      +b = Nat.is_lt(n,S.rows(xs))
      +ys = R.placed(b,xs,n,Q.cells(l))
      P.present(Q.rule(l),S.rows(ys),n,0n,1n+n,ys,[],K.inside(b,xs,n,Q.cells(l),{==},le),
        %Equal.sym(Nat,Nat.add(n,0n),n,K.zero(n)) : {Nat.is_lt(_,1n+n) == True{} : Bool} K.succ(n),
        %Equal.sym(Nat,Nat.add(n,0n),n,K.zero(n)) : {P.hit(Q.rule(l),[],S.row_at(ys,_)) == True{} : Bool} matches(b,xs,n,l,{==},le))

def found(+seen: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation, here: {Q.known(xs,n,l) == seen : Bool},
          lost: {Bool.and(Bool.not(seen),Q.full(n)) == False{} : Bool}, +le: {Cmp.is_le(Nat.cmp(n,S.rows(xs))) == True{} : Bool}) ->
  {Q.known(Bool.pick(List<&2,List<&2,Nat>>,Bool.or(seen,Q.full(n)),xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,Q.cells(l))),
    Bool.pick(Nat,Bool.or(seen,Q.full(n)),n,1n+n),l) == True{} : Bool}:
  match seen:
    case True{}: here
    case False{}: held(Q.full(n),xs,n,l,lost,le)

def noted(+void: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation,
          lost: {Bool.or(void,Bool.and(Bool.not(Q.known(xs,n,l)),Q.full(n))) == False{} : Bool},
          ok: {S.choose(S.bit(void),S.bit(True{}),F.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {Q.known(Bool.pick(List<&2,List<&2,Nat>>,Bool.or(void,Bool.or(Q.known(xs,n,l),Q.full(n))),xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,Q.cells(l))),
    Bool.pick(Nat,Bool.or(void,Bool.or(Q.known(xs,n,l),Q.full(n))),n,1n+n),l) == True{} : Bool}:
  match void:
    case True{}: Empty.absurd({Q.known(xs,n,l) == True{} : Bool},Tk.yes(S.bit(False{}),%lost : {S.bit(_) == S.bit(True{}) : S.Value} {==}))
    case False{}: found(Q.known(xs,n,l),xs,n,l,{==},lost,N.order(n,S.rows(xs),F.fits(n,S.rows(xs),ok)))

def recorded(+xs: List<&2,List<&2,Nat>>, +n: Nat, +l: Q.Relation, +lost: {Q.lost(xs,n,l) == False{} : Bool},
             ok: {entry(l,n,S.rows(xs)) == S.bit(True{}) : S.Value}) ->
  {Q.known(Q.after(xs,n,l),Q.size(xs,n,l),l) == True{} : Bool}:
  noted(Q.void(l),xs,n,l,lost,ok)

def unchanged(+void: Bool, +more: Bool, +xs: List<&2,List<&2,Nat>>, +n: Nat, +cs: List<&2,Nat>, +i: Nat, +below: {Nat.is_lt(i,n) == True{} : Bool},
              ok: {S.choose(S.bit(void),S.bit(True{}),F.room(n,S.rows(xs))) == S.bit(True{}) : S.Value}) ->
  {S.row_at(Bool.pick(List<&2,List<&2,Nat>>,Bool.or(void,more),xs,R.placed(Nat.is_lt(n,S.rows(xs)),xs,n,cs)),i) == S.row_at(xs,i) : List<&2,Nat>}:
  K.unchanged(void,more,xs,n,cs,i,below,ok)
