import Base
import ./Bits.bend as B
import ./BucketIndex.bend as I
import ./Bounds.bend as A
import ./Enlarge.bend as E
import ./Links.bend as K
import ./MemoRows.bend as M
import ./OrderedLink.bend as O
import ./RootTables.bend as R
import ./Semantics.bend as S
import ./Sequence.bend as Q
import ./Signed.bend as Z
import ./TypeLink.bend as T

def atom(p: Maybe<&2,Nat>) -> S.Atom:
  match p:
    case None{}: S.Limit{True{},0n}
    case Some{q}: S.Word{q}

def value(g: O.Gap) -> S.Value:
  match g:
    case O.Gap{p,at}: S.Good{S.Pair{atom(p),S.Word{at}}}

def conflict(-P: Type, bad: {False{} == True{} : Bool}) -> P:
  Empty.absurd(P,E.conflict(bad))

def lesser(c: Cmp, ok: {Cmp.is_lt(c) == True{} : Bool}) -> {c == LT{} : Cmp}:
  match c:
    case LT{}: {==}
    case EQ{}: conflict({EQ{} == LT{} : Cmp},ok)
    case GT{}: conflict({GT{} == LT{} : Cmp},ok)

def equal(n: Nat) -> {Nat.cmp(n,n) == EQ{} : Cmp}:
  match n:
    case 0n: {==}
    case 1n+k: equal(k)

def unordered(+s: Bool, +n: Nat) -> {Z.order(s,s,n,n) == EQ{} : Cmp}:
  match s:
    case True{}: equal(n)
    case False{}: equal(n)

def truth(b: Bool, ok: {b == True{} : Bool}) -> A.Truth(b):
  %Equal.sym(Bool,b,True{},ok) : A.Truth(_) Unit{}

def distinct(+e: Bool, +i: Nat, +at: Nat, same: {Nat.is_eq(i,at) == e : Bool}, ok: {Z.compare(at,i) == LT{} : Cmp}) -> {e == False{} : Bool}:
  match e:
    case False{}: {==}
    case True{}:
      +eq : {i == at : Nat} = Q.identical(i,at,truth(Nat.is_eq(i,at),same))
      +less : {EQ{} == LT{} : Cmp} =
        %unordered(Z.high(63n,at),at) : {_ == LT{} : Cmp}
        %eq : {Z.compare(at,_) == LT{} : Cmp} ok
      conflict({True{} == False{} : Bool},%less : {Cmp.is_lt(EQ{}) == Cmp.is_lt(_) : Bool} {==})

# A new row is never in the part of the chain in front of it, so marking
# it as the end of a chain first cannot change the search.
def turned(+low: Cmp, +last: Cmp, +inside: Bool, +fresh: Bool, +more: Bool, +later: S.Value, +next: O.Gap, +stay: O.Gap,
           ok: {Bool.or(Cmp.is_lt(low),Bool.and(inside,Bool.and(fresh,more))) == True{} : Bool},
           rest: {last == LT{} : Cmp} -> {more == True{} : Bool} -> {later == value(next) : S.Value}) ->
  {Bool.pick(S.Value,Bool.and(Cmp.is_ge(low),Cmp.is_lt(last)),S.within(inside,later),value(stay)) ==
   value(Bool.pick(O.Gap,Bool.and(Cmp.is_ge(low),Cmp.is_lt(last)),next,stay)) : S.Value}:
  match low last inside fresh more:
    case LT{} _ _ _ _: {==}
    case EQ{} EQ{} _ _ _: {==}
    case EQ{} GT{} _ _ _: {==}
    case GT{} EQ{} _ _ _: {==}
    case GT{} GT{} _ _ _: {==}
    case EQ{} LT{} True{} True{} True{}: rest({==},{==})
    case GT{} LT{} True{} True{} True{}: rest({==},{==})
    case EQ{} LT{} False{} _ _: conflict({S.Fault{} == value(next) : S.Value},ok)
    case GT{} LT{} False{} _ _: conflict({S.Fault{} == value(next) : S.Value},ok)
    case EQ{} LT{} True{} False{} _: conflict({later == value(next) : S.Value},ok)
    case GT{} LT{} True{} False{} _: conflict({later == value(next) : S.Value},ok)
    case EQ{} LT{} True{} True{} False{}: conflict({later == value(next) : S.Value},ok)
    case GT{} LT{} True{} True{} False{}: conflict({later == value(next) : S.Value},ok)

def walked(n: Nat, +b: List<&2,List<&2,Nat>>, +i: Nat, +v: Nat, +ids: List<&2,Nat>, +p: Maybe<&2,Nat>, +at: Nat,
           ok: {S.acyclic(n,b,0n,False{},S.Always{},ids,at) == True{} : Bool}) ->
  {S.trail_from(n,S.replaced(b,i,0n,v),0n,True{},i,atom(p),at) == value(O.gap(n,b,i,p,at)) : S.Value}:
  match n:
    case 0n: conflict({S.Fault{} == value(O.Gap{p,at}) : S.Value},ok)
    case 1n+k:
      +k = k
      +ys = S.replaced(b,i,0n,v)
      +next = S.cell(S.row_at(b,at),0n)
      +goal = value(O.gap(1n+k,b,i,p,at))
      %Equal.sym(Nat,S.rows(ys),S.rows(b),M.length(b,i,0n,v)) :
        {Bool.pick(S.Value,S.ahead(True{},i,at),S.within(Nat.is_lt(at,_),
           S.trail_from(k,ys,0n,True{},i,S.Word{at},S.cell(S.row_at(ys,at),0n))),value(O.Gap{p,at})) == goal : S.Value}
      turned(Z.compare(at,0n),Z.compare(at,i),Nat.is_lt(at,S.rows(b)),Bool.not(S.seen(ids,at)),
        S.acyclic(k,b,0n,False{},S.Always{},at <> ids,next),
        S.trail_from(k,ys,0n,True{},i,S.Word{at},S.cell(S.row_at(ys,at),0n)),O.gap(k,b,i,Some{at},next),O.Gap{p,at},ok,
        less => more =>
          %Equal.sym(List<&2,Nat>,S.row_at(ys,at),S.row_at(b,at),
             R.other_row(b,i,at,0n,v,distinct(Nat.is_eq(i,at),i,at,{==},less))) :
            {S.trail_from(k,ys,0n,True{},i,S.Word{at},S.cell(_,0n)) == value(O.gap(k,b,i,Some{at},next)) : S.Value}
          walked(k,b,i,v,at <> ids,Some{at},next,more))

# The row before the gap is one that the search has read.
def Before(p: Maybe<&2,Nat>, +b: List<&2,List<&2,Nat>>) -> Type:
  match p:
    case None{}: Unit
    case Some{+q}: {Cmp.is_ge(Z.compare(q,0n)) == True{} : Bool} & {Nat.is_lt(q,S.rows(b)) == True{} : Bool}

def Known(g: O.Gap, +b: List<&2,List<&2,Nat>>) -> Type:
  match g:
    case O.Gap{p,at}: Before(p,b)

def carried(+low: Cmp, +last: Cmp, +inside: Bool, +fresh: Bool, +more: Bool, +next: O.Gap, +stay: O.Gap, +b: List<&2,List<&2,Nat>>,
            ok: {Bool.or(Cmp.is_lt(low),Bool.and(inside,Bool.and(fresh,more))) == True{} : Bool},
            here: Known(stay,b),
            rest: {Cmp.is_ge(low) == True{} : Bool} -> {inside == True{} : Bool} -> {more == True{} : Bool} -> Known(next,b)) ->
  Known(Bool.pick(O.Gap,Bool.and(Cmp.is_ge(low),Cmp.is_lt(last)),next,stay),b):
  match low last inside fresh more:
    case LT{} _ _ _ _: here
    case EQ{} EQ{} _ _ _: here
    case EQ{} GT{} _ _ _: here
    case GT{} EQ{} _ _ _: here
    case GT{} GT{} _ _ _: here
    case EQ{} LT{} True{} True{} True{}: rest({==},{==},{==})
    case GT{} LT{} True{} True{} True{}: rest({==},{==},{==})
    case EQ{} LT{} False{} _ _: conflict(Known(next,b),ok)
    case GT{} LT{} False{} _ _: conflict(Known(next,b),ok)
    case EQ{} LT{} True{} False{} _: conflict(Known(next,b),ok)
    case GT{} LT{} True{} False{} _: conflict(Known(next,b),ok)
    case EQ{} LT{} True{} True{} False{}: conflict(Known(next,b),ok)
    case GT{} LT{} True{} True{} False{}: conflict(Known(next,b),ok)

def known(n: Nat, +b: List<&2,List<&2,Nat>>, +i: Nat, +ids: List<&2,Nat>, +p: Maybe<&2,Nat>, +at: Nat,
          ok: {S.acyclic(n,b,0n,False{},S.Always{},ids,at) == True{} : Bool}, here: Before(p,b)) ->
  Known(O.gap(n,b,i,p,at),b):
  match n:
    case 0n: here
    case 1n+k:
      +k = k
      +next = S.cell(S.row_at(b,at),0n)
      carried(Z.compare(at,0n),Z.compare(at,i),Nat.is_lt(at,S.rows(b)),Bool.not(S.seen(ids,at)),
        S.acyclic(k,b,0n,False{},S.Always{},at <> ids,next),O.gap(k,b,i,Some{at},next),O.Gap{p,at},b,ok,here,
        low => inside => more => known(k,b,i,at <> ids,Some{at},next,more,(low,inside)))

def overwritten(row: List<&2,Nat>, k: Nat, +v: Nat, +w: Nat) ->
  {S.set_cell(S.set_cell(row,k,v),k,w) == S.set_cell(row,k,w) : List<&2,Nat>}:
  match row k:
    case Nil{} 0n: {==}
    case Nil{} 1n++n:
      %overwritten(Nil{},n,v,w) : {0n <> S.set_cell(S.set_cell(Nil{},n,v),n,w) == 0n <> _ : List<&2,Nat>} {==}
    case _ <> _ 0n: {==}
    case +h <> +t 1n++n:
      %overwritten(t,n,v,w) : {h <> S.set_cell(S.set_cell(t,n,v),n,w) == h <> _ : List<&2,Nat>} {==}

def twice(xs: List<&2,List<&2,Nat>>, i: Nat, +k: Nat, +v: Nat, +w: Nat) ->
  {S.replaced(S.replaced(xs,i,k,v),i,k,w) == S.replaced(xs,i,k,w) : List<&2,List<&2,Nat>>}:
  match xs i:
    case Nil{} _: {==}
    case +h <> +t 0n:
      %overwritten(h,k,v,w) : {S.set_cell(S.set_cell(h,k,v),k,w) <> t == _ <> t : List<&2,List<&2,Nat>>} {==}
    case +h <> +t 1n++n:
      %twice(t,n,k,v,w) : {h <> S.replaced(S.replaced(t,n,k,v),n,k,w) == h <> _ : List<&2,List<&2,Nat>>} {==}

def fitted(+ys: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat, +q: Nat, ok: {Nat.is_lt(q,S.rows(ys)) == True{} : Bool}) ->
  {Nat.is_lt(q,S.rows(S.replaced(ys,i,k,v))) == True{} : Bool}:
  %Equal.sym(Nat,S.rows(S.replaced(ys,i,k,v)),S.rows(ys),M.length(ys,i,k,v)) : {Nat.is_lt(q,_) == True{} : Bool} ok

# With every row in range the explicit tests all succeed.
def before(+a: List<&2,List<&2,Nat>>, +zs: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +q: Nat, +sign: Cmp, +fits: Cmp, +inside: Bool,
           front: {Cmp.is_ge(sign) == True{} : Bool}, fit: {Cmp.is_lt(fits) == True{} : Bool}) ->
  {T.before(a,zs,i,k,q,sign,fits,inside) == S.Good{O.owner(a,S.replaced(zs,q,0n,i))} : S.Value}:
  match sign fits:
    case LT{} _: conflict({T.before(a,zs,i,k,q,LT{},fits,inside) == S.Good{O.owner(a,S.replaced(zs,q,0n,i))} : S.Value},front)
    case EQ{} LT{}: {==}
    case GT{} LT{}: {==}
    case EQ{} EQ{}: conflict({S.Fault{} == S.Good{O.owner(a,S.replaced(zs,q,0n,i))} : S.Value},fit)
    case EQ{} GT{}: conflict({S.Fault{} == S.Good{O.owner(a,S.replaced(zs,q,0n,i))} : S.Value},fit)
    case GT{} EQ{}: conflict({S.Fault{} == S.Good{O.owner(a,S.replaced(zs,q,0n,i))} : S.Value},fit)
    case GT{} GT{}: conflict({S.Fault{} == S.Good{O.owner(a,S.replaced(zs,q,0n,i))} : S.Value},fit)

def needed(+ok: Bool, +v: S.Value, +w: S.Value, yes: {ok == True{} : Bool}, same: {v == w : S.Value}) ->
  {T.need(ok,v) == w : S.Value}:
  %Equal.sym(Bool,ok,True{},yes) : {T.need(_,v) == w : S.Value} same

def filled(g: O.Gap, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat,
           +row: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}, +slot: {Nat.is_lt(k,S.rows(a)) == True{} : Bool}, here: Known(g,b)) ->
  {T.ending(S.Good{O.owner(a,S.replaced(b,i,0n,v))},S.word(i),S.word(k),value(g)) == S.Good{O.joined(g,a,b,i,k)} : S.Value}:
  match g:
    case O.Gap{None{},+at}:
      +ys = S.replaced(b,i,0n,v)
      %Equal.sym(S.Value,T.ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),S.Good{S.Pair{S.Limit{True{},0n},S.Word{at}}}),
        T.closed(a,ys,i,k,S.Limit{True{},0n},at),T.ends_none(a,ys,i,k,at)) :
        {_ == S.Good{O.owner(S.replaced(a,k,0n,i),S.replaced(b,i,0n,at))} : S.Value}
      %twice(b,i,0n,v,at) :
        {T.closed(a,ys,i,k,S.Limit{True{},0n},at) == S.Good{O.owner(S.replaced(a,k,0n,i),_)} : S.Value}
      +goal : S.Value = S.Good{O.owner(S.replaced(a,k,0n,i),S.replaced(ys,i,0n,at))}
      needed(Nat.is_lt(i,S.rows(ys)),T.need(Nat.is_lt(k,S.rows(a)),goal),goal,fitted(b,i,0n,v,i,row),
        needed(Nat.is_lt(k,S.rows(a)),goal,goal,slot,{==}))
    case O.Gap{Some{+q},+at}:
      (front,fit) = here
      +ys = S.replaced(b,i,0n,v)
      +zs = S.replaced(ys,i,0n,at)
      %Equal.sym(S.Value,T.ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),S.Good{S.Pair{S.Word{q},S.Word{at}}}),
        T.closed(a,ys,i,k,S.Word{q},at),T.ends_row(a,ys,i,k,q,at)) :
        {_ == S.Good{O.owner(a,S.replaced(S.replaced(b,i,0n,at),q,0n,i))} : S.Value}
      %twice(b,i,0n,v,at) :
        {T.closed(a,ys,i,k,S.Word{q},at) == S.Good{O.owner(a,S.replaced(_,q,0n,i))} : S.Value}
      needed(Nat.is_lt(i,S.rows(ys)),
        T.before(a,zs,i,k,q,Z.compare(q,0n),Nat.cmp(q,S.rows(zs)),Nat.is_lt(k,S.rows(a))),
        S.Good{O.owner(a,S.replaced(zs,q,0n,i))},fitted(b,i,0n,v,i,row),
        before(a,zs,i,k,q,Z.compare(q,0n),Nat.cmp(q,S.rows(zs)),Nat.is_lt(k,S.rows(a)),front,
          fitted(ys,i,0n,at,q,fitted(b,i,0n,v,q,fit))))

# A search from the first row of a finite chain finds the gap.
def searched(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +v: Nat, +at: Nat,
             row: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}, slot: {Nat.is_lt(k,S.rows(a)) == True{} : Bool},
             +ok: {S.acyclic(1n+S.rows(b),b,0n,False{},S.Always{},Nil{},at) == True{} : Bool}) ->
  {T.ending(S.Good{O.owner(a,S.replaced(b,i,0n,v))},S.word(i),S.word(k),
     S.trail_from(1n+S.rows(S.replaced(b,i,0n,v)),S.replaced(b,i,0n,v),0n,True{},i,S.Limit{True{},0n},at)) ==
   S.Good{O.joined(O.gap(1n+S.rows(b),b,i,None{},at),a,b,i,k)} : S.Value}:
  +ys = S.replaced(b,i,0n,v)
  +g = O.gap(1n+S.rows(b),b,i,None{},at)
  %Equal.sym(Nat,S.rows(ys),S.rows(b),M.length(b,i,0n,v)) :
    {T.ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),S.trail_from(1n+_,ys,0n,True{},i,S.Limit{True{},0n},at)) ==
     S.Good{O.joined(g,a,b,i,k)} : S.Value}
  %Equal.sym(S.Value,S.trail_from(1n+S.rows(b),ys,0n,True{},i,S.Limit{True{},0n},at),value(g),
    walked(1n+S.rows(b),b,i,v,Nil{},None{},at,ok)) :
    {T.ending(S.Good{O.owner(a,ys)},S.word(i),S.word(k),_) == S.Good{O.joined(g,a,b,i,k)} : S.Value}
  filled(g,a,b,i,k,v,row,slot,known(1n+S.rows(b),b,i,Nil{},None{},at,ok,Unit{}))

def truly(b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: Empty.absurd({False{} == True{} : Bool},I.impossible(ok))

def anded(x: Bool, +y: S.Value, ok: {S.binary(S.And{},S.Exact{},S.bit(x),y) == S.bit(True{}) : S.Value}) ->
  {x == True{} : Bool} & {y == S.bit(True{}) : S.Value}:
  match x:
    case True{}: ({==},ok)
    case False{}: Empty.absurd({False{} == True{} : Bool} & {y == S.bit(True{}) : S.Value},I.impossible(ok))

def reached(+fits: Cmp, +v: S.Value, ok: {Cmp.is_lt(fits) == True{} : Bool}) ->
  {S.choose(S.bit(Cmp.is_ge(fits)),S.Fault{},T.need(Cmp.is_lt(fits),T.need(True{},v))) == v : S.Value}:
  match fits:
    case LT{}: {==}
    case EQ{}: conflict({S.Fault{} == v : S.Value},ok)
    case GT{}: conflict({S.Fault{} == v : S.Value},ok)

def Tests(+empty: Bool, +inside: Bool, +behind: Bool, +path: Bool) -> Type:
  {S.binary(S.Or{},S.Exact{},S.bit(empty),S.binary(S.And{},S.Exact{},S.bit(inside),
     S.binary(S.Or{},S.Exact{},S.bit(behind),S.bit(path)))) == S.bit(True{}) : S.Value}

def later(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +last: Cmp, +fits: Cmp,
          +inside: Bool, +path: Bool, +gap: S.Value,
          ok: Tests(False{},inside,Cmp.is_lt(last),path),
          fit: {inside == True{} : Bool} -> {Cmp.is_lt(fits) == True{} : Bool},
          search: {path == True{} : Bool} -> {gap == S.Good{O.joined(O.gap(1n+S.rows(b),b,i,None{},S.cell(S.row_at(a,k),0n)),a,b,i,k)} : S.Value}) ->
  {T.chosen(a,S.replaced(b,i,0n,S.all_ones(b)),i,k,True{},EQ{},last,S.cell(S.row_at(a,k),1n),fits,gap) ==
   S.Good{O.placed(a,b,i,k,False{},Cmp.is_lt(last))} : S.Value}:
  match last inside:
    case LT{} True{}:
      reached(fits,S.Good{O.owner(S.replaced(a,k,1n,i),
        S.replaced(S.replaced(b,i,0n,S.all_ones(b)),S.cell(S.row_at(a,k),1n),0n,i))},fit({==}))
    case EQ{} True{}: search(truly(path,ok))
    case GT{} True{}: search(truly(path,ok))
    case _ False{}:
      Empty.absurd({T.chosen(a,S.replaced(b,i,0n,S.all_ones(b)),i,k,True{},EQ{},last,S.cell(S.row_at(a,k),1n),fits,gap) ==
        S.Good{O.placed(a,b,i,k,False{},Cmp.is_lt(last))} : S.Value},I.impossible(ok))

def picked(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +k: Nat, +empty: Cmp, +last: Cmp, +fits: Cmp,
           +inside: Bool, +path: Bool, +gap: S.Value,
           ok: Tests(Cmp.is_lt(empty),inside,Cmp.is_lt(last),path),
           slot: {Nat.is_lt(k,S.rows(S.replaced(a,k,0n,i))) == True{} : Bool},
           fit: {inside == True{} : Bool} -> {Cmp.is_lt(fits) == True{} : Bool},
           search: {path == True{} : Bool} -> {gap == S.Good{O.joined(O.gap(1n+S.rows(b),b,i,None{},S.cell(S.row_at(a,k),0n)),a,b,i,k)} : S.Value}) ->
  {T.chosen(a,S.replaced(b,i,0n,S.all_ones(b)),i,k,True{},empty,last,S.cell(S.row_at(a,k),1n),fits,gap) ==
   S.Good{O.placed(a,b,i,k,Cmp.is_lt(empty),Cmp.is_lt(last))} : S.Value}:
  match empty:
    case LT{}:
      +goal : S.Value = S.Good{O.owner(S.replaced(S.replaced(a,k,0n,i),k,1n,i),S.replaced(b,i,0n,S.all_ones(b)))}
      needed(Nat.is_lt(k,S.rows(S.replaced(a,k,0n,i))),goal,goal,slot,{==})
    case EQ{}: later(a,b,i,k,last,fits,inside,path,gap,ok,fit,search)
    case GT{}: later(a,b,i,k,last,fits,inside,path,gap,ok,fit,search)


# A positive number of buckets less one is the mask of the hash. The
# count is a successor, so the subtraction never wraps around.
def nonzero(n: Nat, ok: I.Positive(63n,n)) -> {n == 1n+I.previous(n) : Nat}:
  match n:
    case 0n: Empty.absurd({0n == 1n : Nat},I.impossible(ok))
    case 1n+t: {==}

def less(+t: Nat) -> {S.difference(64n,1n+t,1n) == t : Nat}:
  I.same(64n,t)

def counted(+t: Nat, ok: I.Positive(63n,1n+t)) -> {I.subtract(63n,1n+t) == S.word(t) : S.Value}:
  I.predecessor(61n,t,Pair.fst({Z.high(63n,1n+t) == False{} : Bool},
    {S.bit(Bool.not(Z.high(63n,1n+t))) == S.bit(True{}) : S.Value},I.signs(Z.high(63n,1n+t),t,ok)))

def count(+n: Nat, +ok: {S.bit(Cmp.is_gt(Z.compare(n,0n))) == S.bit(True{}) : S.Value}) -> {I.subtract(63n,n) == S.word(S.difference(64n,n,1n)) : S.Value}:
  +t = I.previous(n)
  +same = nonzero(n,ok)
  +mask : {S.difference(64n,n,1n) == t : Nat} =
    %Equal.sym(Nat,n,1n+t,same) : {S.difference(64n,_,1n) == t : Nat} less(t)
  %Equal.sym(Nat,S.difference(64n,n,1n),t,mask) : {I.subtract(63n,n) == S.word(_) : S.Value}
  %Equal.sym(Nat,n,1n+t,same) : {I.subtract(63n,_) == S.word(t) : S.Value}
  counted(t,%same : I.Positive(63n,_) ok)

def selected(+n: Nat, +x: Nat, +ok: {S.bit(Cmp.is_gt(Z.compare(n,0n))) == S.bit(True{}) : S.Value}) ->
  {Nat.is_lt(B.masked(64n,x,S.difference(64n,n,1n)),n) == True{} : Bool}:
  +t = I.previous(n)
  +same = nonzero(n,ok)
  +mask : {S.difference(64n,n,1n) == t : Nat} =
    %Equal.sym(Nat,n,1n+t,same) : {S.difference(64n,_,1n) == t : Nat} less(t)
  %Equal.sym(Nat,S.difference(64n,n,1n),t,mask) : {Nat.is_lt(B.masked(64n,x,_),n) == True{} : Bool}
  %Equal.sym(Nat,n,1n+t,same) : {Nat.is_lt(B.masked(64n,x,t),_) == True{} : Bool}
  K.smaller(B.masked(64n,x,t),1n+t,I.at_most(64n,x,t))

def linked_in(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +order: Cmp, +place: Cmp, +gap: S.Value,
              row: {Cmp.is_lt(order) == True{} : Bool}, slot: {Cmp.is_lt(place) == True{} : Bool},
              body: {T.chosen(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i),True{},
                  Z.compare(S.cell(S.row_at(a,O.bucket(a,b,i)),1n),0n),Z.compare(S.cell(S.row_at(a,O.bucket(a,b,i)),1n),i),
                  S.cell(S.row_at(a,O.bucket(a,b,i)),1n),
                  Nat.cmp(S.cell(S.row_at(a,O.bucket(a,b,i)),1n),S.rows(S.replaced(b,i,0n,S.all_ones(b)))),gap) ==
                S.Good{O.linked(a,b,i)} : S.Value}) ->
  {S.choose(S.bit(Cmp.is_ge(order)),S.Fault{},T.need(Cmp.is_lt(order),T.need(Cmp.is_lt(order),
     T.placed(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i),place,gap)))) == S.Good{O.linked(a,b,i)} : S.Value}:
  match order place:
    case LT{} LT{}: body
    case LT{} EQ{}: conflict({S.Fault{} == S.Good{O.linked(a,b,i)} : S.Value},slot)
    case LT{} GT{}: conflict({S.Fault{} == S.Good{O.linked(a,b,i)} : S.Value},slot)
    case EQ{} _: conflict({S.Fault{} == S.Good{O.linked(a,b,i)} : S.Value},row)
    case GT{} _: conflict({S.Fault{} == S.Good{O.linked(a,b,i)} : S.Value},row)

def ready(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +row: {Nat.is_lt(i,S.rows(b)) == True{} : Bool},
          +some: {S.bit(Cmp.is_gt(Z.compare(S.rows(a),0n))) == S.bit(True{}) : S.Value}, +slot: {Nat.is_lt(O.bucket(a,b,i),S.rows(a)) == True{} : Bool},
          ok: {O.ready(b,i,O.cell(a,O.chosen(a,b,i),0n),O.cell(a,O.chosen(a,b,i),1n)) == S.bit(True{}) : S.Value}) ->
  Tests(Cmp.is_lt(Z.compare(S.cell(S.row_at(a,O.bucket(a,b,i)),1n),0n)),Nat.is_lt(S.cell(S.row_at(a,O.bucket(a,b,i)),1n),S.rows(b)),
    Cmp.is_lt(Z.compare(S.cell(S.row_at(a,O.bucket(a,b,i)),1n),i)),
    S.acyclic(1n+S.rows(b),b,0n,False{},S.Always{},Nil{},S.cell(S.row_at(a,O.bucket(a,b,i)),0n))):
  +k = O.bucket(a,b,i)
  %slot : {O.ready(b,i,S.within(_,S.word(S.cell(S.row_at(a,k),0n))),S.within(_,S.word(S.cell(S.row_at(a,k),1n)))) == S.bit(True{}) : S.Value}
  +chosen : {O.chosen(a,b,i) == S.word(k) : S.Value} =
    %Equal.sym(S.Value,I.subtract(63n,S.rows(a)),S.word(S.difference(64n,S.rows(a),1n)),count(S.rows(a),some)) :
      {S.binary(S.BitAnd{64n},S.Exact{},S.within(Nat.is_lt(i,S.rows(b)),S.word(S.cell(S.row_at(b,i),1n))),_) == S.word(k) : S.Value}
    %Equal.sym(Bool,Nat.is_lt(i,S.rows(b)),True{},row) :
      {S.binary(S.BitAnd{64n},S.Exact{},S.within(_,S.word(S.cell(S.row_at(b,i),1n))),S.word(S.difference(64n,S.rows(a),1n))) == S.word(k) : S.Value}
    {==}
  %chosen : {O.ready(b,i,O.cell(a,_,0n),O.cell(a,_,1n)) == S.bit(True{}) : S.Value}
  ok

# Linking a row under the admitted conditions always succeeds.
def linked_at(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat,
              +row: {Nat.is_lt(i,S.rows(b)) == True{} : Bool}, +some: {S.bit(Cmp.is_gt(Z.compare(S.rows(a),0n))) == S.bit(True{}) : S.Value},
              tests: {O.ready(b,i,O.cell(a,O.chosen(a,b,i),0n),O.cell(a,O.chosen(a,b,i),1n)) == S.bit(True{}) : S.Value}) ->
  {T.source(S.Good{O.owner(a,b)},S.word(i),S.Exact{}) == S.Good{O.linked(a,b,i)} : S.Value}:
  +k = O.bucket(a,b,i)
  +v = S.all_ones(b)
  +ys = S.replaced(b,i,0n,v)
  +t = S.cell(S.row_at(a,k),1n)
  +head = S.cell(S.row_at(a,k),0n)
  +path = S.acyclic(1n+S.rows(b),b,0n,False{},S.Always{},Nil{},head)
  +slot = selected(S.rows(a),S.cell(S.row_at(b,i),1n),some)
  +size : {T.mask(S.Exact{},S.Good{O.owner(a,b)}) == S.word(S.difference(64n,S.rows(a),1n)) : S.Value} = count(S.rows(a),some)
  %Equal.sym(S.Value,T.source(S.Good{O.owner(a,b)},S.word(i),S.Exact{}),
    T.inserted(a,b,i,v,Nat.cmp(i,S.rows(b)),T.search(a,ys,i,k)),
    T.opened(a,b,i,v,T.mask(S.Exact{},S.Good{O.owner(a,b)}),size)) : {_ == S.Good{O.linked(a,b,i)} : S.Value}
  linked_in(a,b,i,Nat.cmp(i,S.rows(b)),Nat.cmp(k,S.rows(a)),T.search(a,ys,i,k),row,slot,
    picked(a,b,i,k,Z.compare(t,0n),Z.compare(t,i),Nat.cmp(t,S.rows(ys)),Nat.is_lt(t,S.rows(b)),path,T.search(a,ys,i,k),
      ready(a,b,i,row,some,slot,tests),fitted(a,k,0n,i,k,slot),
      inside => fitted(b,i,0n,v,t,inside),
      finite => searched(a,b,i,k,v,head,row,slot,finite)))

def written(x: Bool, yes: {x == True{} : Bool}) -> {S.bit(x) == S.bit(True{}) : S.Value}:
  %Equal.sym(Bool,x,True{},yes) : {S.bit(_) == S.bit(True{}) : S.Value} {==}

def signed(+x: Bool, +rest: S.Value, both: {x == True{} : Bool} & {rest == S.bit(True{}) : S.Value}) ->
  {S.bit(x) == S.bit(True{}) : S.Value} & {rest == S.bit(True{}) : S.Value}:
  (yes,more) = both
  (written(x,yes),more)

def positive(+row: Bool, +a: List<&2,List<&2,Nat>>, +rest: S.Value,
             both: {row == True{} : Bool} & {S.binary(S.And{},S.Exact{},S.binary(S.SignedGt{},S.Exact{},S.length(S.table(a)),S.word(0n)),rest) == S.bit(True{}) : S.Value}) ->
  {row == True{} : Bool} & (I.Positive(63n,S.rows(a)) & {rest == S.bit(True{}) : S.Value}):
  (yes,more) = both
  (yes,signed(Cmp.is_gt(Z.compare(S.rows(a),0n)),rest,anded(Cmp.is_gt(Z.compare(S.rows(a),0n)),rest,more)))

def split(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +rest: S.Value,
          ok: {S.binary(S.And{},S.Exact{},S.binary(S.Lt{},S.Exact{},S.word(i),S.length(S.table(b))),
            S.binary(S.And{},S.Exact{},S.binary(S.SignedGt{},S.Exact{},S.length(S.table(a)),S.word(0n)),rest)) == S.bit(True{}) : S.Value}) ->
  {Nat.is_lt(i,S.rows(b)) == True{} : Bool} & (I.Positive(63n,S.rows(a)) & {rest == S.bit(True{}) : S.Value}):
  positive(Nat.is_lt(i,S.rows(b)),a,rest,anded(Nat.is_lt(i,S.rows(b)),
    S.binary(S.And{},S.Exact{},S.binary(S.SignedGt{},S.Exact{},S.length(S.table(a)),S.word(0n)),rest),ok))

def parts(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat,
          all: {Nat.is_lt(i,S.rows(b)) == True{} : Bool} & (I.Positive(63n,S.rows(a)) &
            {O.ready(b,i,O.cell(a,O.chosen(a,b,i),0n),O.cell(a,O.chosen(a,b,i),1n)) == S.bit(True{}) : S.Value})) ->
  {T.source(S.Good{O.owner(a,b)},S.word(i),S.Exact{}) == S.Good{O.linked(a,b,i)} : S.Value}:
  (row,(some,tests)) = all
  linked_at(a,b,i,row,some,tests)

def linked(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, ok: {O.allowed(a,b,i) == S.bit(True{}) : S.Value}) ->
  {T.source(S.Good{O.owner(a,b)},S.word(i),S.Exact{}) == S.Good{O.linked(a,b,i)} : S.Value}:
  parts(a,b,i,split(a,b,i,O.ready(b,i,O.cell(a,O.chosen(a,b,i),0n),O.cell(a,O.chosen(a,b,i),1n)),ok))
