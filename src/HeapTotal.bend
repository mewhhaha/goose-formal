import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LinkedGuard.bend as K
import ./Arithmetic.bend as M
import ./Bounds.bend as A
import ./NestSpec.bend as L
import ./NestTotal.bend as T
import ./HeapSpec.bend as H

def cut(d: Nat) -> Bool:
  Cmp.is_gt(Z.compare(d,24n))

def grow(k: Nat, +d: Nat, +n: Nat, ok: {Nat.is_lt(d,n) == True{} : Bool}) -> {Nat.is_lt(d,Nat.add(k,n)) == True{} : Bool}:
  match k:
    case 0n: ok
    case 1n+ +j: T.weaker(d,Nat.add(j,n),grow(j,d,n,ok))

def settle(b: Bool, +d: Nat, same: {Nat.is_lt(d,25n) == b : Bool}, inside: {Nat.is_lt(d,26n) == True{} : Bool}, no: {cut(d) == False{} : Bool}) -> {b == True{} : Bool}:
  match b:
    case True{}: {==}
    case False{}: T.impossible({False{} == True{} : Bool},Equal.sym(Bool,True{},False{},%Equal.sym(Nat,25n,d,T.last(d,25n,inside,same)) : {cut(_) == False{} : Bool} no))

# A depth that passed the cutoff leaves room for one more call.
def open(+d: Nat, inside: {Nat.is_lt(d,26n) == True{} : Bool}, no: {cut(d) == False{} : Bool}) -> {Nat.is_lt(d,25n) == True{} : Bool}:
  settle(Nat.is_lt(d,25n),d,{==},inside,no)

def below(+a: Bool, +b: Bool, ok: {Bool.or(a,b) == True{} : Bool}, no: {a == False{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}: ok
    case True{}: T.impossible({b == True{} : Bool},Equal.sym(Bool,True{},False{},no))

def split(+a: Bool, +b: Bool, go: @no: {a == False{} : Bool} -> {b == True{} : Bool}) -> {Bool.or(a,b) == True{} : Bool}:
  match a:
    case True{}: {==}
    case False{}: go({==})

def Search(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat) -> Type:
  T.Answers(H.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,d,H.Enter{}))

def spend(+n: Nat, +d: Nat, fuel: {Nat.is_lt(25n,Nat.add(1n+n,d)) == True{} : Bool}) -> {Nat.is_lt(25n,Nat.add(n,1n+d)) == True{} : Bool}:
  %Equal.sym(Nat,Nat.add(n,1n+d),1n+Nat.add(n,d),A.right_succ(n,d)) : {Nat.is_lt(25n,_) == True{} : Bool}
  fuel

# A call one level down, where the depth cannot overflow.
def nested(+n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +inside: {Nat.is_lt(d,25n) == True{} : Bool}, ok: Search(n,xs,i,x,1n+d)) ->
  T.Answers(L.within(L.deeper(S.Exact{},d),H.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,S.sum(64n,d,1n),H.Enter{}))):
  +near = grow(104n,d,25n,inside)
  %Equal.sym(Nat,S.sum(64n,d,1n),1n+d,T.deeper(d,T.weaker(d,129n,near))) :
    T.Answers(L.within(L.deeper(S.Exact{},d),H.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,_,H.Enter{})))
  %Equal.sym(Bool,S.safe(S.Plus{},63n,d,1n),True{},T.fits(d,T.weaker(d,129n,near),T.above(d,near))) :
    T.Answers(L.within(_,H.find(S.schedule(n,2n+S.rows(xs)),S.Exact{},xs,i,x,1n+d,H.Enter{})))
  ok

# A call answers at once past the cutoff. Below it, its children answer.
def begun(neg: Bool, +deep: Bool, +inside: Bool, name: Bool, +hit: Bool, plain: Bool, +kids: Maybe<&2,Bool>,
          root: {Bool.or(neg,inside) == True{} : Bool},
          go: @no: {deep == False{} : Bool} -> @yes: {inside == True{} : Bool} -> T.Answers(kids)) ->
  T.Answers(H.begin(Bool.or(neg,deep),inside,name,hit,plain,kids)):
  match neg deep inside name plain:
    case True{} _ _ _ _: (True{},{==})
    case False{} True{} _ _ _: (True{},{==})
    case False{} False{} False{} _ _: T.impossible(T.Answers(None{}),root)
    case False{} False{} True{} True{} _: (hit,{==})
    case False{} False{} True{} False{} True{}: (False{},{==})
    case False{} False{} True{} False{} False{}: go({==},{==})

def operand(g: Bool, +v: Maybe<&2,Bool>, ok: T.Answers(v)) -> T.Answers(H.operand(g,v)):
  match g:
    case True{}: ok
    case False{}: (False{},{==})

def visited(neg: Bool, +inside: Bool, +child: Maybe<&2,Bool>, +next: Maybe<&2,Bool>, +more: Bool,
            ok: {Bool.or(neg,Bool.and(inside,more)) == True{} : Bool},
            c: @yes: {inside == True{} : Bool} -> T.Answers(child), n: @yes: {more == True{} : Bool} -> T.Answers(next)) ->
  T.Answers(H.visit(Bool.not(neg),inside,child,next)):
  match neg inside:
    case True{} _: (False{},{==})
    case False{} False{}: T.impossible(T.Answers(L.either(child,None{})),ok)
    case False{} True{}: T.either(child,next,c({==}),n(ok))

def positive(+c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

# The same, from the 32-bit test that the function makes.
def listed(+c: Nat, +inside: Bool, +child: Maybe<&2,Bool>, +next: Maybe<&2,Bool>, +more: Bool,
           ok: {Bool.or(Cmp.is_lt(Z.compare(D.wide(c),0n)),Bool.and(inside,more)) == True{} : Bool},
           a: @yes: {inside == True{} : Bool} -> T.Answers(child), n: @yes: {more == True{} : Bool} -> T.Answers(next)) ->
  T.Answers(H.visit(H.linked(c),inside,child,next)):
  +w = D.wide(c)
  %Equal.sym(Cmp,Z.compare32(c,0n),Z.compare(w,0n),K.zero(c)) : T.Answers(H.visit(Cmp.is_ge(_),inside,child,next))
  %Equal.sym(Bool,Cmp.is_ge(Z.compare(w,0n)),Bool.not(Cmp.is_lt(Z.compare(w,0n))),positive(Z.compare(w,0n))) : T.Answers(H.visit(_,inside,child,next))
  visited(Cmp.is_lt(Z.compare(w,0n)),inside,child,next,more,ok,a,n)

# The three operands and the walk, in the order the function takes them.
def called(+m: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, root: T.Root(i,xs), +depth: {Bool.or(cut(d),Nat.is_lt(d,25n)) == True{} : Bool},
           a: @no: {cut(d) == False{} : Bool} -> @yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} -> Search(m,xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,1n+d),
           b: @no: {cut(d) == False{} : Bool} -> @yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} -> Search(m,xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,1n+d),
           c: @no: {cut(d) == False{} : Bool} -> @yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} -> Search(m,xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,1n+d),
           w: @no: {cut(d) == False{} : Bool} -> @yes: {Nat.is_lt(i,S.rows(xs)) == True{} : Bool} -> T.Answers(H.find(S.passes(1n+S.rows(xs),S.schedule(m,2n+S.rows(xs))),S.Exact{},xs,i,x,d,H.At{S.cell(S.row_at(xs,i),4n)}))) ->
  Search(1n+m,xs,i,x,d):
  +row = S.row_at(xs,i)
  +o7 = H.operand(H.linked(S.cell(S.row_at(xs,i),7n)),L.within(L.deeper(S.Exact{},d),H.find(S.schedule(m,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,S.sum(64n,d,1n),H.Enter{})))
  +o8 = H.operand(H.linked(S.cell(S.row_at(xs,i),8n)),L.within(L.deeper(S.Exact{},d),H.find(S.schedule(m,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,S.sum(64n,d,1n),H.Enter{})))
  +o9 = H.operand(H.linked(S.cell(S.row_at(xs,i),9n)),L.within(L.deeper(S.Exact{},d),H.find(S.schedule(m,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,S.sum(64n,d,1n),H.Enter{})))
  +walk = H.find(S.passes(1n+S.rows(xs),S.schedule(m,2n+S.rows(xs))),S.Exact{},xs,i,x,d,H.At{S.cell(S.row_at(xs,i),4n)})
  begun(Cmp.is_lt(Z.compare(i,0n)),cut(d),Nat.is_lt(i,S.rows(xs)),H.is_kind(row,17n),H.names(row,x),H.plain(row),
    L.either(o7,L.either(o8,L.either(o9,walk))),root,
    +no => +yes => T.either(o7,L.either(o8,L.either(o9,walk)),
      operand(H.linked(S.cell(row,7n)),L.within(L.deeper(S.Exact{},d),H.find(S.schedule(m,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,S.sum(64n,d,1n),H.Enter{})),nested(m,xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,d,below(cut(d),Nat.is_lt(d,25n),depth,no),a(no,yes))),
      T.either(o8,L.either(o9,walk),operand(H.linked(S.cell(row,8n)),L.within(L.deeper(S.Exact{},d),H.find(S.schedule(m,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,S.sum(64n,d,1n),H.Enter{})),nested(m,xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,d,below(cut(d),Nat.is_lt(d,25n),depth,no),b(no,yes))),
        T.either(o9,walk,operand(H.linked(S.cell(row,9n)),L.within(L.deeper(S.Exact{},d),H.find(S.schedule(m,2n+S.rows(xs)),S.Exact{},xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,S.sum(64n,d,1n),H.Enter{})),nested(m,xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,d,below(cut(d),Nat.is_lt(d,25n),depth,no),c(no,yes))),w(no,yes)))))

# Zero stands for a whole call, and a successor for a walk with that many
# visits left.
def Goal(k: Nat, n: Nat, +xs: List<&2,List<&2,Nat>>, i: Nat, x: Nat, d: Nat, c: Nat) -> Type:
  match k:
    case 0n: Search(n,xs,i,x,d)
    case 1n+j: T.Answers(H.find(S.passes(j,S.schedule(n,2n+S.rows(xs))),S.Exact{},xs,i,x,d,H.At{c}))

# A call needs a row or a negative link. A walk needs an end to its list.
def Start(k: Nat, +xs: List<&2,List<&2,Nat>>, i: Nat, c: Nat, ids: List<&2,Nat>) -> Bool:
  match k:
    case 0n: S.optional_link(i,S.rows(xs))
    case 1n+j: S.acyclic(j,xs,6n,True{},S.Always{},ids,D.wide(c))

def Depth(k: Nat, d: Nat) -> Bool:
  match k:
    case 0n: Nat.is_lt(d,26n)
    case 1n+j: Nat.is_lt(d,25n)

# The remaining calls and the depth always reach the cutoff together.
def Fuel(k: Nat, n: Nat, d: Nat) -> Bool:
  match k:
    case 0n: Nat.is_lt(25n,Nat.add(n,d))
    case 1n+j: Nat.is_lt(25n,Nat.add(n,1n+d))

def inside(+d: Nat, +ok: {Nat.is_lt(d,26n) == True{} : Bool}) -> {Bool.or(cut(d),Nat.is_lt(d,25n)) == True{} : Bool}:
  split(cut(d),Nat.is_lt(d,25n),no => open(d,ok,no))

# Name the depth, so that the two types are compared before it is known.
def walked(+m: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, ok: Goal(2n+S.rows(xs),m,xs,i,x,d,S.cell(S.row_at(xs,i),4n))) ->
  T.Answers(H.find(S.passes(1n+S.rows(xs),S.schedule(m,2n+S.rows(xs))),S.Exact{},xs,i,x,d,H.At{S.cell(S.row_at(xs,i),4n)})):
  ok

def answers(n: Nat, k: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +c: Nat, +ids: List<&2,Nat>,
            +all: {T.family(xs) == True{} : Bool}, +start: {Start(k,xs,i,c,ids) == True{} : Bool},
            +depth: {Depth(k,d) == True{} : Bool}, +fuel: {Fuel(k,n,d) == True{} : Bool}) ->
  Goal(k,n,xs,i,x,d,c):
  match n k:
    case 0n 0n: T.between(Search(0n,xs,i,x,d),25n,d,fuel,depth)
    case _ 1n: T.impossible(T.Answers(None{}),start)
    case 0n 2n+ +j: T.between(Goal(2n+j,0n,xs,i,x,d,c),25n,1n+d,fuel,depth)
    case 1n+ +m 0n:
      called(m,xs,i,x,d,start,inside(d,depth),
        +no => +near => answers(m,0n,xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,1n+d,0n,Nil{},all,T.left(S.optional_link(D.wide(S.cell(S.row_at(xs,i),7n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),9n)),S.rows(xs)),True{})),T.right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,i),4n))),T.named(S.row_at(xs,i),S.rows(xs)),T.fetch(xs,i,xs,all,near))),below(cut(d),Nat.is_lt(d,25n),inside(d,depth),no),spend(m,d,fuel)),
        +no => +near => answers(m,0n,xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,1n+d,0n,Nil{},all,T.left(S.optional_link(D.wide(S.cell(S.row_at(xs,i),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),9n)),S.rows(xs)),True{}),T.right(S.optional_link(D.wide(S.cell(S.row_at(xs,i),7n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),9n)),S.rows(xs)),True{})),T.right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,i),4n))),T.named(S.row_at(xs,i),S.rows(xs)),T.fetch(xs,i,xs,all,near)))),below(cut(d),Nat.is_lt(d,25n),inside(d,depth),no),spend(m,d,fuel)),
        +no => +near => answers(m,0n,xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,1n+d,0n,Nil{},all,T.left(S.optional_link(D.wide(S.cell(S.row_at(xs,i),9n)),S.rows(xs)),True{},T.right(S.optional_link(D.wide(S.cell(S.row_at(xs,i),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),9n)),S.rows(xs)),True{}),T.right(S.optional_link(D.wide(S.cell(S.row_at(xs,i),7n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,i),9n)),S.rows(xs)),True{})),T.right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,i),4n))),T.named(S.row_at(xs,i),S.rows(xs)),T.fetch(xs,i,xs,all,near))))),below(cut(d),Nat.is_lt(d,25n),inside(d,depth),no),spend(m,d,fuel)),
        +no => +near => walked(m,xs,i,x,d,answers(m,2n+S.rows(xs),xs,i,x,d,S.cell(S.row_at(xs,i),4n),Nil{},all,T.left(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,i),4n))),T.named(S.row_at(xs,i),S.rows(xs)),T.fetch(xs,i,xs,all,near)),below(cut(d),Nat.is_lt(d,25n),inside(d,depth),no),spend(m,d,fuel))))
    case 1n+ +m 2n+ +j:
      +w = D.wide(c)
      +ok = S.row_at(xs,w)
      +tail = S.acyclic(j,xs,6n,True{},S.Always{},w <> ids,D.wide(S.cell(ok,6n)))
      +next = H.find(S.passes(j,S.schedule(1n+m,2n+S.rows(xs))),S.Exact{},xs,i,x,d,H.At{S.cell(ok,6n)})
      listed(c,Nat.is_lt(w,S.rows(xs)),L.within(L.deeper(S.Exact{},d),H.find(S.schedule(1n+m,2n+S.rows(xs)),S.Exact{},xs,w,x,S.sum(64n,d,1n),H.Enter{})),next,Bool.and(Bool.not(S.seen(ids,w)),tail),start,
        +yes => nested(1n+m,xs,w,x,d,depth,called(m,xs,w,x,1n+d,T.reach(Cmp.is_lt(Z.compare(w,0n)),Nat.is_lt(w,S.rows(xs)),yes),inside(1n+d,depth),
          +no => +near => answers(m,0n,xs,D.wide(S.cell(S.row_at(xs,w),7n)),x,1n+1n+d,0n,Nil{},all,T.left(S.optional_link(D.wide(S.cell(S.row_at(xs,w),7n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),9n)),S.rows(xs)),True{})),T.right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,w),4n))),T.named(S.row_at(xs,w),S.rows(xs)),T.fetch(xs,w,xs,all,near))),below(cut(1n+d),Nat.is_lt(1n+d,25n),inside(1n+d,depth),no),spend(m,1n+d,fuel)),
          +no => +near => answers(m,0n,xs,D.wide(S.cell(S.row_at(xs,w),8n)),x,1n+1n+d,0n,Nil{},all,T.left(S.optional_link(D.wide(S.cell(S.row_at(xs,w),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),9n)),S.rows(xs)),True{}),T.right(S.optional_link(D.wide(S.cell(S.row_at(xs,w),7n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),9n)),S.rows(xs)),True{})),T.right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,w),4n))),T.named(S.row_at(xs,w),S.rows(xs)),T.fetch(xs,w,xs,all,near)))),below(cut(1n+d),Nat.is_lt(1n+d,25n),inside(1n+d,depth),no),spend(m,1n+d,fuel)),
          +no => +near => answers(m,0n,xs,D.wide(S.cell(S.row_at(xs,w),9n)),x,1n+1n+d,0n,Nil{},all,T.left(S.optional_link(D.wide(S.cell(S.row_at(xs,w),9n)),S.rows(xs)),True{},T.right(S.optional_link(D.wide(S.cell(S.row_at(xs,w),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),9n)),S.rows(xs)),True{}),T.right(S.optional_link(D.wide(S.cell(S.row_at(xs,w),7n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),8n)),S.rows(xs)),Bool.and(S.optional_link(D.wide(S.cell(S.row_at(xs,w),9n)),S.rows(xs)),True{})),T.right(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,w),4n))),T.named(S.row_at(xs,w),S.rows(xs)),T.fetch(xs,w,xs,all,near))))),below(cut(1n+d),Nat.is_lt(1n+d,25n),inside(1n+d,depth),no),spend(m,1n+d,fuel)),
          +no => +near => walked(m,xs,w,x,1n+d,answers(m,2n+S.rows(xs),xs,w,x,1n+d,S.cell(S.row_at(xs,w),4n),Nil{},all,T.left(S.acyclic(1n+S.rows(xs),xs,6n,True{},S.Always{},Nil{},D.wide(S.cell(S.row_at(xs,w),4n))),T.named(S.row_at(xs,w),S.rows(xs)),T.fetch(xs,w,xs,all,near)),below(cut(1n+d),Nat.is_lt(1n+d,25n),inside(1n+d,depth),no),spend(m,1n+d,fuel))))),
        yes => answers(1n+m,1n+j,xs,i,x,d,S.cell(ok,6n),w <> ids,all,T.right(Bool.not(S.seen(ids,w)),tail,yes),depth,fuel))

# What the entry condition says about one input.
def entry(+xs: List<&2,List<&2,Nat>>, +i: Nat, +d: Nat) -> Bool:
  Bool.and(Bool.not(Cmp.is_lt(Z.compare(d,0n))),Bool.and(S.optional_link(i,S.rows(xs)),T.family(xs)))

def deep(+d: Nat, sign: {Z.high(63n,d) == False{} : Bool}, no: {Nat.is_lt(d,26n) == False{} : Bool}) -> {cut(d) == True{} : Bool}:
  %Equal.sym(Bool,Z.high(63n,d),False{},sign) : {Cmp.is_gt(Z.order(_,False{},d,24n)) == True{} : Bool}
  T.far(d,24n,T.shorter(d,24n,no))

def beyond(+d: Nat, sign: {Z.high(63n,d) == False{} : Bool}, far: {Nat.is_lt(d,26n) == False{} : Bool}, no: {cut(d) == False{} : Bool}) ->
  {False{} == True{} : Bool}:
  %deep(d,sign,far) : {False{} == _ : Bool}
  Equal.sym(Bool,cut(d),False{},no)

def started(+n: Nat, near: Bool, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +root: {S.optional_link(i,S.rows(xs)) == True{} : Bool},
            +all: {T.family(xs) == True{} : Bool}, +sign: {Z.high(63n,d) == False{} : Bool}, +same: {Nat.is_lt(d,26n) == near : Bool},
            +fuel: {Nat.is_lt(25n,Nat.add(1n+n,d)) == True{} : Bool}) -> Search(1n+n,xs,i,x,d):
  match near:
    case True{}: answers(1n+n,0n,xs,i,x,d,0n,Nil{},all,root,same,fuel)
    case False{}:
      called(n,xs,i,x,d,root,split(cut(d),Nat.is_lt(d,25n),no => T.impossible({Nat.is_lt(d,25n) == True{} : Bool},beyond(d,sign,same,no))),
        no => yes => T.impossible(Search(n,xs,D.wide(S.cell(S.row_at(xs,i),7n)),x,1n+d),beyond(d,sign,same,no)),
        no => yes => T.impossible(Search(n,xs,D.wide(S.cell(S.row_at(xs,i),8n)),x,1n+d),beyond(d,sign,same,no)),
        no => yes => T.impossible(Search(n,xs,D.wide(S.cell(S.row_at(xs,i),9n)),x,1n+d),beyond(d,sign,same,no)),
        no => yes => T.impossible(T.Answers(H.find(S.passes(1n+S.rows(xs),S.schedule(n,2n+S.rows(xs))),S.Exact{},xs,i,x,d,H.At{S.cell(S.row_at(xs,i),4n)})),beyond(d,sign,same,no)))

def finite(n: Nat, +xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +root: {S.optional_link(i,S.rows(xs)) == True{} : Bool},
           +all: {T.family(xs) == True{} : Bool}, +sign: {Z.high(63n,d) == False{} : Bool}, +same: {n == 26n : Nat}) -> Search(n,xs,i,x,d):
  match n:
    case 0n: T.impossible(Search(0n,xs,i,x,d),%Equal.sym(Nat,0n,26n,same) : {Nat.is_lt(0n,_) == True{} : Bool} {==})
    case 1n+ +q:
      started(q,Nat.is_lt(d,26n),xs,i,x,d,root,all,sign,{==},%Equal.sym(Nat,1n+q,26n,same) : {Nat.is_lt(25n,Nat.add(_,d)) == True{} : Bool} {==})

def total(+xs: List<&2,List<&2,Nat>>, +i: Nat, +x: Nat, +d: Nat, +e: {entry(xs,i,d) == True{} : Bool}) ->
  T.Answers(H.find(S.schedule(S.paced(1n+S.rows(xs),26n),2n+S.rows(xs)),S.Exact{},xs,i,x,d,H.Enter{})):
  +a = Bool.not(Cmp.is_lt(Z.compare(d,0n)))
  +b = S.optional_link(i,S.rows(xs))
  +f = T.family(xs)
  +rest = T.right(a,Bool.and(b,f),e)
  finite(S.paced(1n+S.rows(xs),26n),xs,i,x,d,T.left(b,f,rest),T.right(b,f,rest),
    T.unsigned(Z.high(63n,d),d,T.left(a,Bool.and(b,f),e)),T.paced(1n+S.rows(xs),26n))
