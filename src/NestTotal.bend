import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Bounds.bend as A
import ./Cursor32.bend as D
import ./LinkedGuard.bend as K
import ./Residue.bend as R
import ./Arithmetic.bend as M
import ./Positive.bend as P
import ./Threshold.bend as T
import ./CloneDepth.bend as Q
import ./NestSpec.bend as L

def absurd(-P: Type,bad: Empty) -> P:
  match bad:

def impossible(-P: Type,bad: {False{} == True{} : Bool}) -> P:
  absurd(P,(%Equal.sym(Bool,False{},True{},bad) : A.Truth(_) Unit{}))

def left(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: impossible({False{} == True{} : Bool},ok)

def right(+a: Bool,+b: Bool,ok: {Bool.and(a,b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case True{}: ok
    case False{}: impossible({b == True{} : Bool},ok)

# A search answers when it neither leaves the table nor runs out of plan.
def Answers(+r: Maybe<&2,Bool>) -> Type:
  (&b:Bool -> {r == Some{b} : Maybe<&2,Bool>})

def first(a: Bool, +w: Maybe<&2,Bool>, q: Answers(w)) -> Answers(L.either(Some{a},w)):
  match a:
    case True{}: (True{},{==})
    case False{}: q

def either(+v: Maybe<&2,Bool>, +w: Maybe<&2,Bool>, p: Answers(v), q: Answers(w)) -> Answers(L.either(v,w)):
  (a,ok) = p
  %Equal.sym(Maybe<&2,Bool>,v,Some{a},ok) : Answers(L.either(_,w))
  first(a,w,q)

def named(row: List<&2,Nat>, limit: Nat) -> Bool:
  S.named_children([7n,8n,9n],row,limit)

def sound(+xs: List<&2,List<&2,Nat>>, +row: List<&2,Nat>) -> Bool:
  Bool.and(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(row,4n))),named(row,S.rows(xs)))

def family(+xs: List<&2,List<&2,Nat>>) -> Bool:
  S.child_rows(xs,xs,4n,6n,[7n,8n,9n])

def fetch(ys: List<&2,List<&2,Nat>>, i: Nat, +xs: List<&2,List<&2,Nat>>,
          +ok: {S.child_rows(ys,xs,4n,6n,[7n,8n,9n]) == True{} : Bool}, inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool}) ->
  {sound(xs,S.row_at(ys,i)) == True{} : Bool}:
  match ys i:
    case Nil{} 0n: impossible({sound(xs,S.row_at(Nil{},0n)) == True{} : Bool},inside)
    case Nil{} 1n+ +j: impossible({sound(xs,S.row_at(Nil{},1n+j)) == True{} : Bool},inside)
    case +row <> +more 0n: left(sound(xs,row),S.child_rows(more,xs,4n,6n,[7n,8n,9n]),ok)
    case +row <> +more 1n+ +j: fetch(more,j,xs,right(sound(xs,row),S.child_rows(more,xs,4n,6n,[7n,8n,9n]),ok),inside)

def plus(+d: Nat) -> {Nat.add(d,1n) == 1n+d : Nat}:
  %A.right_zero(d) : {Nat.add(d,1n) == 1n+_ : Nat}
  A.right_succ(d,0n)

# The cutoff keeps the depth far below the end of i64. Work at a
# symbolic width so the word modulus stays compact.
def step_at(+k: Nat, +d: Nat, wide: Z.Below(130n,Z.weight(k)), inside: Z.Below(d,130n)) -> {S.sum(k,d,1n) == 1n+d : Nat}:
  %plus(d) : {S.sum(k,d,1n) == _ : Nat}
  %R.exact(Z.mask(k),Nat.add(d,1n),%Equal.sym(Nat,Nat.add(d,1n),1n+d,plus(d)) : Z.Below(_,Z.weight(k))
     T.grow(1n+d,131n,Z.weight(k),inside,wide)) : {S.sum(k,d,1n) == _ : Nat}
  M.addition(k,d,1n)

def deeper(+d: Nat, inside: {Nat.is_lt(d,130n) == True{} : Bool}) -> {S.sum(64n,d,1n) == 1n+d : Nat}:
  step_at(64n,d,P.widen(56n,8n,130n,Unit{}),R.below(d,130n,%Equal.sym(Bool,Nat.is_lt(d,130n),True{},inside) : A.Truth(_) Unit{}))

def cut(d: Nat) -> Bool:
  Cmp.is_gt(Z.compare(d,128n))

def fits(+d: Nat, inside: {Nat.is_lt(d,130n) == True{} : Bool}, no: {cut(d) == False{} : Bool}) -> {S.safe(S.Plus{},63n,d,1n) == True{} : Bool}:
  Q.valid_at(63n,d,128n,T.grow(d,130n,Z.weight(64n),R.below(d,130n,%Equal.sym(Bool,Nat.is_lt(d,130n),True{},inside) : A.Truth(_) Unit{}),
      P.widen(56n,8n,129n,Unit{})),no,
    (P.widen(55n,8n,128n,Unit{}),P.widen(55n,8n,128n,Unit{})),P.widen(55n,8n,1n,Unit{}),P.widen(55n,8n,129n,Unit{}))

def last(d: Nat, n: Nat, inside: {Nat.is_lt(d,1n+n) == True{} : Bool}, no: {Nat.is_lt(d,n) == False{} : Bool}) -> {n == d : Nat}:
  match d n:
    case 0n 0n: {==}
    case 0n 1n+ +k: impossible({1n+k == 0n : Nat},Equal.sym(Bool,True{},False{},no))
    case 1n 0n: impossible({0n == 1n : Nat},inside)
    case 2n+ +e 0n: impossible({0n == 2n+e : Nat},inside)
    case 1n+ +e 1n+ +k:
      %last(e,k,inside,no) : {1n+k == 1n+_ : Nat}
      {==}

def settle(b: Bool, +d: Nat, same: {Nat.is_lt(d,129n) == b : Bool}, inside: {Nat.is_lt(d,130n) == True{} : Bool}, no: {cut(d) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: impossible({False{} == True{} : Bool},Equal.sym(Bool,True{},False{},%Equal.sym(Nat,129n,d,last(d,129n,inside,same)) : {cut(_) == False{} : Bool} no))

def open(+d: Nat, inside: {Nat.is_lt(d,130n) == True{} : Bool}, no: {cut(d) == False{} : Bool}) -> {Nat.is_lt(d,129n) == True{} : Bool}:
  settle(Nat.is_lt(d,129n),d,{==},inside,no)

def Root(i: Nat, +xs: List<&2,List<&2,Nat>>) -> Type:
  {S.optional_link(i,S.rows(xs)) == True{} : Bool}

# A call answers at once at the cutoff. Below it, its walk answers.
def begun(neg: Bool, +deep: Bool, +inside: Bool, scope: Bool, hit: Bool, +walk: Maybe<&2,Bool>,
          root: {Bool.or(neg,inside) == True{} : Bool},
          go: @no: {deep == False{} : Bool} -> @yes: {inside == True{} : Bool} -> Answers(walk)) ->
  Answers(L.begin(Bool.or(neg,deep),inside,scope,hit,walk)):
  match neg deep inside scope hit:
    case True{} _ _ _ _: (False{},{==})
    case False{} True{} _ _ _: (False{},{==})
    case False{} False{} False{} _ _: impossible(Answers(None{}),root)
    case False{} False{} True{} True{} _: (False{},{==})
    case False{} False{} True{} False{} True{}: (True{},{==})
    case False{} False{} True{} False{} False{}: go({==},{==})

# The list ends or has a further row. Every child in it is a row.
def visited(neg: Bool, +inside: Bool, hit: Bool, +child: Maybe<&2,Bool>, +next: Maybe<&2,Bool>, +tail: Maybe<&2,Bool>, +more: Bool,
            ok: {Bool.or(neg,Bool.and(inside,more)) == True{} : Bool},
            c: @yes: {inside == True{} : Bool} -> Answers(child), n: @yes: {more == True{} : Bool} -> Answers(next), t: Answers(tail)) ->
  Answers(L.visit(neg,inside,hit,child,next,tail)):
  match neg inside hit:
    case True{} _ _: t
    case False{} False{} _: impossible(Answers(None{}),ok)
    case False{} True{} True{}: (True{},{==})
    case False{} True{} False{}: either(child,next,c({==}),n(ok))

# The remaining calls and the depth always reach the cutoff together.
def Fuel(n: Nat, d: Nat) -> Type:
  {Nat.is_lt(129n,Nat.add(n,d)) == True{} : Bool}

def Depth(d: Nat) -> Type:
  {Nat.is_lt(d,130n) == True{} : Bool}

def Search(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat) -> Type:
  Answers(L.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,d,L.Enter{}))

def between(-P: Type, k: Nat, d: Nat, low: {Nat.is_lt(k,d) == True{} : Bool}, high: {Nat.is_lt(d,1n+k) == True{} : Bool}) -> P:
  match k d:
    case 0n 0n: impossible(P,low)
    case 1n+ +j 0n: impossible(P,low)
    case 0n 1n: impossible(P,high)
    case 0n 2n+ +e: impossible(P,high)
    case 1n+ +j 1n+ +e: between(P,j,e,low,high)

def spend(+n: Nat, +d: Nat, fuel: Fuel(1n+n,d)) -> Fuel(n,1n+d):
  %Equal.sym(Nat,Nat.add(n,1n+d),1n+Nat.add(n,d),A.right_succ(n,d)) : {Nat.is_lt(129n,_) == True{} : Bool}
  fuel

def reach(+neg: Bool, +b: Bool, ok: {b == True{} : Bool}) -> {Bool.or(neg,b) == True{} : Bool}:
  match neg:
    case True{}: {==}
    case False{}: ok

def weaker(d: Nat, n: Nat, ok: {Nat.is_lt(d,n) == True{} : Bool}) -> {Nat.is_lt(d,1n+n) == True{} : Bool}:
  match d n:
    case 0n _: {==}
    case 1n+ +e 0n: impossible({Nat.is_lt(1n+e,1n) == True{} : Bool},ok)
    case 1n+ +e 1n+ +k: weaker(e,k,ok)

def lesser(b: Bool, +d: Nat, +n: Nat, same: {Nat.is_lt(d,n) == b : Bool}, no: {Nat.is_lt(d,1n+n) == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}: {==}
    case True{}: impossible({True{} == False{} : Bool},%weaker(d,n,same) : {False{} == _ : Bool} Equal.sym(Bool,Nat.is_lt(d,1n+n),False{},no))

def shorter(+d: Nat, +n: Nat, no: {Nat.is_lt(d,2n+n) == False{} : Bool}) -> {Nat.is_lt(d,1n+n) == False{} : Bool}:
  lesser(Nat.is_lt(d,1n+n),d,1n+n,{==},no)

def under(d: Nat, n: Nat, ok: {Nat.is_lt(d,1n+n) == True{} : Bool}) -> {Cmp.is_gt(Nat.cmp(d,n)) == False{} : Bool}:
  match d n:
    case 0n 0n: {==}
    case 0n 1n+ +k: {==}
    case 1n 0n: impossible({True{} == False{} : Bool},ok)
    case 2n+ +e 0n: impossible({True{} == False{} : Bool},ok)
    case 1n+ +e 1n+ +k: under(e,k,ok)

def signed(top: Bool, +d: Nat, ok: {Cmp.is_gt(Nat.cmp(d,128n)) == False{} : Bool}) -> {Cmp.is_gt(Z.order(top,False{},d,128n)) == False{} : Bool}:
  match top:
    case True{}: {==}
    case False{}: ok

def above(+d: Nat, inside: {Nat.is_lt(d,129n) == True{} : Bool}) -> {cut(d) == False{} : Bool}:
  signed(Z.high(63n,d),d,under(d,128n,inside))

def enter(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, root: Root(i,xs),
          go: @no: {cut(d) == False{} : Bool} -> @yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} ->
            Answers(L.find(S.passes(1n+S.rows(xs),S.schedule(n,2n+S.rows(xs))),S.Exact{},xs,i,x,d,L.At{S.row_at(xs,i),S.cell(S.row_at(xs,i),4n)}))) ->
  Search(1n+n,xs,i,x,d):
  +row = S.row_at(xs,i)
  begun(Cmp.is_lt(Z.compare(i,0n)),cut(d),Nat.is_lt(i,S.rows(xs)),L.scope(row),L.binds(row,x),
    L.find(S.passes(1n+S.rows(xs),S.schedule(n,2n+S.rows(xs))),S.Exact{},xs,i,x,d,L.At{row,S.cell(row,4n)}),root,go)

# A call one level down, where the depth cannot overflow.
def nested(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +inside: {Nat.is_lt(d,129n) == True{} : Bool}, ok: Search(n,xs,i,x,1n+d)) ->
  Answers(L.within(L.deeper(S.Exact{},d),L.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,S.sum(64n,d,1n),L.Enter{}))):
  %Equal.sym(Nat,S.sum(64n,d,1n),1n+d,deeper(d,weaker(d,129n,inside))) :
    Answers(L.within(L.deeper(S.Exact{},d),L.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,_,L.Enter{})))
  %Equal.sym(Bool,S.safe(S.Plus{},63n,d,1n),True{},fits(d,weaker(d,129n,inside),above(d,inside))) :
    Answers(L.within(_,L.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,1n+d,L.Enter{})))
  ok

def walk(n: Nat, k: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +c: Nat, +r: List<&2,Nat>, +ids: List<&2,Nat>,
         +all: {family(xs) == True{} : Bool},
         +chain: {S.acyclic(k,xs,6n,True{},S.Always{},ids,D.wide(c)) == True{} : Bool},
         +kids: {named(r,S.rows(xs)) == True{} : Bool},
         +inside: {Nat.is_lt(d,129n) == True{} : Bool}, +fuel: {Nat.is_lt(129n,Nat.add(n,1n+d)) == True{} : Bool}) ->
  Answers(L.find(S.passes(k,S.schedule(n,2n+S.rows(xs))),S.Exact{},xs,i,x,d,L.At{r,c})):
  match n k:
    case _ 0n: impossible(Answers(None{}),chain)
    case 0n 1n+ +j: between(Answers(L.find(S.passes(1n+j,S.schedule(0n,2n+S.rows(xs))),S.Exact{},xs,i,x,d,L.At{r,c})),129n,1n+d,fuel,inside)
    case 1n+ +q 1n+ +j:
      +w = D.wide(c)
      +here = S.row_at(xs,w)
      +n1 = S.rows(xs)
      +more = Bool.and(Bool.not(S.seen(ids,w)),S.acyclic(j,xs,6n,True{},S.Always{},w <> ids,D.wide(S.cell(here,6n))))
      +k7 = S.optional_link(D.wide(S.cell(r,7n)),n1)
      +k8 = S.optional_link(D.wide(S.cell(r,8n)),n1)
      +k9 = S.optional_link(D.wide(S.cell(r,9n)),n1)
      +rest = right(k7,Bool.and(k8,Bool.and(k9,True{})),kids)
      %Equal.sym(Cmp,Z.compare32(c,0n),Z.compare(w,0n),K.zero(c)) :
        Answers(L.visit(Cmp.is_lt(_),Nat.is_lt(w,n1),Bool.and(L.names(here,x),L.is_kind(r,10n)),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,w,x,S.sum(64n,d,1n),L.Enter{})),
          L.find(S.passes(j,S.schedule(1n+q,2n+S.rows(xs))),S.Exact{},xs,i,x,d,L.At{r,S.cell(here,6n)}),
          L.either(L.either(L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),L.Enter{})),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),L.Enter{}))),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),L.Enter{})))))
      visited(Cmp.is_lt(Z.compare(w,0n)),Nat.is_lt(w,n1),Bool.and(L.names(here,x),L.is_kind(r,10n)),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,w,x,S.sum(64n,d,1n),L.Enter{})),
        L.find(S.passes(j,S.schedule(1n+q,2n+S.rows(xs))),S.Exact{},xs,i,x,d,L.At{r,S.cell(here,6n)}),
        L.either(L.either(L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),L.Enter{})),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),L.Enter{}))),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),L.Enter{}))),more,chain,
        yes => nested(1n+q,xs,w,x,d,inside,enter(q,xs,w,x,1n+d,reach(Cmp.is_lt(Z.compare(w,0n)),Nat.is_lt(w,n1),yes),+no => +near => walk(q,1n+S.rows(xs),xs,w,x,1n+d,S.cell(S.row_at(xs,w),4n),S.row_at(xs,w),Nil{},all,left(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,w),4n))),named(S.row_at(xs,w),S.rows(xs)),fetch(xs,w,xs,all,near)),right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,w),4n))),named(S.row_at(xs,w),S.rows(xs)),fetch(xs,w,xs,all,near)),open(1n+d,inside,no),spend(q,1n+d,fuel)))),
        yes => walk(1n+q,j,xs,i,x,d,S.cell(here,6n),r,w <> ids,all,right(Bool.not(S.seen(ids,w)),S.acyclic(j,xs,6n,True{},S.Always{},w <> ids,D.wide(S.cell(here,6n))),yes),kids,inside,fuel),
        either(L.either(L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),L.Enter{})),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),L.Enter{}))),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,9n)),x,S.sum(64n,d,1n),L.Enter{})),either(L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,7n)),x,S.sum(64n,d,1n),L.Enter{})),L.within(L.deeper(S.Exact{},d),L.find(S.schedule(1n+q,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(r,8n)),x,S.sum(64n,d,1n),L.Enter{})),nested(1n+q,xs,D.wide(S.cell(r,7n)),x,d,inside,enter(q,xs,D.wide(S.cell(r,7n)),x,1n+d,left(k7,Bool.and(k8,Bool.and(k9,True{})),kids),+no => +near => walk(q,1n+S.rows(xs),xs,D.wide(S.cell(r,7n)),x,1n+d,S.cell(S.row_at(xs,D.wide(S.cell(r,7n))),4n),S.row_at(xs,D.wide(S.cell(r,7n))),Nil{},all,left(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,D.wide(S.cell(r,7n))),4n))),named(S.row_at(xs,D.wide(S.cell(r,7n))),S.rows(xs)),fetch(xs,D.wide(S.cell(r,7n)),xs,all,near)),right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,D.wide(S.cell(r,7n))),4n))),named(S.row_at(xs,D.wide(S.cell(r,7n))),S.rows(xs)),fetch(xs,D.wide(S.cell(r,7n)),xs,all,near)),open(1n+d,inside,no),spend(q,1n+d,fuel)))),nested(1n+q,xs,D.wide(S.cell(r,8n)),x,d,inside,enter(q,xs,D.wide(S.cell(r,8n)),x,1n+d,left(k8,Bool.and(k9,True{}),rest),+no => +near => walk(q,1n+S.rows(xs),xs,D.wide(S.cell(r,8n)),x,1n+d,S.cell(S.row_at(xs,D.wide(S.cell(r,8n))),4n),S.row_at(xs,D.wide(S.cell(r,8n))),Nil{},all,left(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,D.wide(S.cell(r,8n))),4n))),named(S.row_at(xs,D.wide(S.cell(r,8n))),S.rows(xs)),fetch(xs,D.wide(S.cell(r,8n)),xs,all,near)),right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,D.wide(S.cell(r,8n))),4n))),named(S.row_at(xs,D.wide(S.cell(r,8n))),S.rows(xs)),fetch(xs,D.wide(S.cell(r,8n)),xs,all,near)),open(1n+d,inside,no),spend(q,1n+d,fuel))))),nested(1n+q,xs,D.wide(S.cell(r,9n)),x,d,inside,enter(q,xs,D.wide(S.cell(r,9n)),x,1n+d,left(k9,True{},right(k8,Bool.and(k9,True{}),rest)),+no => +near => walk(q,1n+S.rows(xs),xs,D.wide(S.cell(r,9n)),x,1n+d,S.cell(S.row_at(xs,D.wide(S.cell(r,9n))),4n),S.row_at(xs,D.wide(S.cell(r,9n))),Nil{},all,left(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,D.wide(S.cell(r,9n))),4n))),named(S.row_at(xs,D.wide(S.cell(r,9n))),S.rows(xs)),fetch(xs,D.wide(S.cell(r,9n)),xs,all,near)),right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,D.wide(S.cell(r,9n))),4n))),named(S.row_at(xs,D.wide(S.cell(r,9n))),S.rows(xs)),fetch(xs,D.wide(S.cell(r,9n)),xs,all,near)),open(1n+d,inside,no),spend(q,1n+d,fuel))))))

# From the entry condition to an answer for every admitted input.
def unsigned(+top: Bool, +d: Nat, ok: {Bool.not(Cmp.is_lt(Z.order(top,False{},d,0n))) == True{} : Bool}) ->
  {top == False{} : Bool}:
  match top:
    case False{}: {==}
    case True{}: impossible({True{} == False{} : Bool},ok)

def far(d: Nat, n: Nat, no: {Nat.is_lt(d,1n+n) == False{} : Bool}) -> {Cmp.is_gt(Nat.cmp(d,n)) == True{} : Bool}:
  match d n:
    case 0n _: impossible({Cmp.is_gt(Nat.cmp(0n,n)) == True{} : Bool},Equal.sym(Bool,True{},False{},no))
    case 1n+ +e 0n: {==}
    case 1n+ +e 1n+ +k: far(e,k,no)

def paced(k: Nat, +n: Nat) -> {S.paced(k,n) == n : Nat}:
  match k:
    case 0n: {==}
    case 1n+j: paced(j,n)

def bit(v: S.Value) -> Bool:
  match v:
    case S.Good{S.Bit{b}}: b
    case _: False{}

def truth(+b: Bool, ok: {S.bit(b) == S.bit(True{}) : S.Value}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: impossible({False{} == True{} : Bool},%ok : {False{} == bit(_) : Bool} {==})

# What the entry condition says about one input.
def entry(+xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat) -> Bool:
  Bool.and(Bool.not(Cmp.is_lt(Z.compare(d,0n))),Bool.and(S.optional_link(i,S.rows(xs)),family(xs)))

def deep(+d: Nat, sign: {Z.high(63n,d) == False{} : Bool}, no: {Nat.is_lt(d,130n) == False{} : Bool}) -> {cut(d) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,d),False{},sign) : {Cmp.is_gt(Z.order(_,False{},d,128n)) == True{} : Bool}
  far(d,128n,shorter(d,128n,no))

def started(+n: Nat, near: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +root: {S.optional_link(i,S.rows(xs)) == True{} : Bool},
            +all: {family(xs) == True{} : Bool}, +sign: {Z.high(63n,d) == False{} : Bool}, +same: {Nat.is_lt(d,130n) == near : Bool},
            +fuel: {Nat.is_lt(129n,Nat.add(1n+n,d)) == True{} : Bool}) -> Search(1n+n,xs,i,x,d):
  match near:
    case True{}:
      +row = S.row_at(xs,i)
      +a = S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(row,4n)))
      +b = named(row,S.rows(xs))
      enter(n,xs,i,x,d,root,+no => +inside => walk(n,1n+S.rows(xs),xs,i,x,d,S.cell(row,4n),row,Nil{},all,
        left(a,b,fetch(xs,i,xs,all,inside)),right(a,b,fetch(xs,i,xs,all,inside)),open(d,same,no),spend(n,d,fuel)))
    case False{}:
      +row = S.row_at(xs,i)
      enter(n,xs,i,x,d,root,+no => +inside => impossible(Answers(L.find(S.passes(1n+S.rows(xs),S.schedule(n,2n+S.rows(xs))),S.Exact{},xs,i,x,d,L.At{row,S.cell(row,4n)})),
        %deep(d,sign,same) : {False{} == _ : Bool} Equal.sym(Bool,cut(d),False{},no)))

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +root: {S.optional_link(i,S.rows(xs)) == True{} : Bool},
           +all: {family(xs) == True{} : Bool}, +sign: {Z.high(63n,d) == False{} : Bool}, +same: {n == 130n : Nat}) -> Search(n,xs,i,x,d):
  match n:
    case 0n: impossible(Search(0n,xs,i,x,d),%Equal.sym(Nat,0n,130n,same) : {Nat.is_lt(0n,_) == True{} : Bool} {==})
    case 1n+ +q:
      started(q,Nat.is_lt(d,130n),xs,i,x,d,root,all,sign,{==},%Equal.sym(Nat,1n+q,130n,same) : {Nat.is_lt(129n,Nat.add(_,d)) == True{} : Bool} {==})

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +e: {entry(xs,i,d) == True{} : Bool}) ->
  Answers(L.find(S.schedule(S.paced(1n+S.rows(xs),130n),2n+S.rows(xs)),S.Exact{},xs,i,x,d,L.Enter{})):
  +a = Bool.not(Cmp.is_lt(Z.compare(d,0n)))
  +b = S.optional_link(i,S.rows(xs))
  +f = family(xs)
  +rest = right(a,Bool.and(b,f),e)
  finite(S.paced(1n+S.rows(xs),130n),xs,i,x,d,left(b,f,rest),right(b,f,rest),
    unsigned(Z.high(63n,d),d,left(a,Bool.and(b,f),e)),paced(1n+S.rows(xs),130n))
