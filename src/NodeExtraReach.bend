import Base
import ./Enlarge.bend as E
import ./NodeExtraCapacity.bend as A
import ./NodeExtraChunk.bend as C
import ./NodeExtraDirect.bend as D
import ./NodeExtraGrowth.bend as G
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtras.bend as X
import ./NodeExtraSteps.bend as P
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trek.bend as K
import ./TypeSyncSize.bend as T
import ./Wasm.bend as W

# The program computes the new length of the direct index with three tests.
# Each of the eight ways has its own route to the loop.
def one(b: Bool, +n: Nat, +id: Nat) -> Nat:
  Bool.pick(Nat,b,n,S.sum(64n,id,1n))

def two(b: Bool, +s: Nat, +l: Nat) -> Nat:
  Bool.pick(Nat,b,s,S.multiply(64n,l,2n))

def three(b: Bool, +s: Nat) -> Nat:
  Bool.pick(Nat,b,s,64n)

def size(a: Bool, b: Bool, c: Bool, +n: Nat, +l: Nat, +id: Nat) -> Nat:
  three(c,two(b,one(a,n,id),l))

def rows(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>) -> Nat:
  Nat.add(S.rows(nodes),Nat.add(S.rows(slots),Nat.add(S.rows(direct),Nat.add(S.rows(extras),0n))))

def after(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +size: Nat, +long: List<&2,List<&2,Nat>>) -> W.Flow:
  W.Run{L.behind(size,id,p,N.fields(nodes,slots,direct,extras,count,p),long),W.EmptyStack{},L.state(N.fields(nodes,slots,long,extras,count,p))}

def route(a: Bool, +b: Bool, c: Bool, +loop: W.Flow) -> K.Route:
  K.Turn{5n,True{},K.Turn{5n,a,K.Turn{5n,b,K.Turn{Bool.pick(Nat,b,0n,5n),c,K.Cut{9n,loop,K.Ahead{}}}}}}

def Tests(+a: Bool, +b: Bool, +c: Bool, +n: Nat, +l: Nat, +id: Nat) -> Data:
  +Sigma<{Cmp.is_gt(Z.order(Z.high(63n,n),Z.high(63n,id),n,id)) == a : Bool}, _ =>
    +Sigma<{Bool.not(Cmp.is_lt(Z.order(Z.high(63n,one(a,n,id)),Z.high(63n,S.multiply(64n,l,2n)),one(a,n,id),S.multiply(64n,l,2n)))) == b : Bool}, _ =>
      {Cmp.is_ge(Z.order(Z.high(63n,two(b,one(a,n,id),l)),False{},two(b,one(a,n,id),l),64n)) == c : Bool}>>

def Followed(k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +x: Nat) -> Type:
  {F.path(G.laps(k,G.visit(nodes,slots,direct,direct,extras,count,id,size,p,m),nodes,slots,direct,extras,count,id,size,p,m)) ==
   G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size,p) : W.Flow}

def followed(+k: Nat, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat, +x: Nat,
             ok: G.Enlarged(k,nodes,slots,direct,direct,extras,count,id,size,p,m,x)) -> Followed(k,nodes,slots,direct,extras,count,id,size,p,m,x):
  +end = G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size,p)
  %Equal.sym(W.Flow,G.laps(k,G.visit(nodes,slots,direct,direct,extras,count,id,size,p,m),nodes,slots,direct,extras,count,id,size,p,m),end,ok) : {F.path(_) == end : W.Flow}
  {==}

# Each way is a lemma of its own, so that a check follows one path.
def grows_ttt(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(True{},True{},True{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(True{},True{},True{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(True{},True{},True{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(True{},True{},True{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(True{},True{},True{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(True{},True{},True{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows_ttf(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(True{},True{},False{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(True{},True{},False{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(True{},True{},False{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(True{},True{},False{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(True{},True{},False{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(True{},True{},False{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows_tft(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(True{},False{},True{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(True{},False{},True{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(True{},False{},True{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(True{},False{},True{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(True{},False{},True{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(True{},False{},True{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows_tff(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(True{},False{},False{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(True{},False{},False{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(True{},False{},False{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(True{},False{},False{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(True{},False{},False{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(True{},False{},False{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows_ftt(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(False{},True{},True{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(False{},True{},True{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(False{},True{},True{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(False{},True{},True{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(False{},True{},True{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(False{},True{},True{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows_ftf(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(False{},True{},False{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(False{},True{},False{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(False{},True{},False{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(False{},True{},False{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(False{},True{},False{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(False{},True{},False{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows_fft(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(False{},False{},True{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(False{},False{},True{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(False{},False{},True{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(False{},False{},True{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(False{},False{},True{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(False{},False{},True{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows_fff(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(False{},False{},False{},S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(False{},False{},False{},S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(False{},False{},False{},S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(False{},False{},False{},G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(False{},False{},False{},S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(False{},False{},False{},S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  (+t,+r) = tests
  (+u,+v) = r
  (outside,(t,(u,(v,(loop,{==})))))

def grows(a: Bool, b: Bool, c: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +x: Nat,
          +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
          +tests: Tests(a,b,c,S.rows(nodes),S.rows(direct),id),
          loop: Followed(1n+Nat.add(size(a,b,c,S.rows(nodes),S.rows(direct),id),rows(nodes,slots,direct,extras)),nodes,slots,direct,extras,count,id,size(a,b,c,S.rows(nodes),S.rows(direct),id),p,m,x)) ->
  K.Leads(~W.note_loop,L.direct(),route(a,b,c,G.behind(nodes,slots,direct,S.join_rows(direct,X.zeros(x)),extras,count,id,size(a,b,c,S.rows(nodes),S.rows(direct),id),p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
    after(nodes,slots,direct,extras,count,id,p,size(a,b,c,S.rows(nodes),S.rows(direct),id),S.join_rows(direct,X.zeros(x)))):
  match a b c:
    case True{} True{} True{}: grows_ttt(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)
    case True{} True{} False{}: grows_ttf(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)
    case True{} False{} True{}: grows_tft(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)
    case True{} False{} False{}: grows_tff(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)
    case False{} True{} True{}: grows_ftt(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)
    case False{} True{} False{}: grows_ftf(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)
    case False{} False{} True{}: grows_fft(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)
    case False{} False{} False{}: grows_fff(nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)

# The three tests choose the length that the source computes.
def flipped(b: Bool, +x: Nat, +y: Nat) -> {Bool.pick(Nat,Bool.not(b),x,y) == Bool.pick(Nat,b,y,x) : Nat}:
  match b:
    case True{}: {==}
    case False{}: {==}

def past(i: Nat) -> {Nat.is_gt(1n+i,0n) == Bool.not(Nat.is_lt(i,0n)) : Bool}:
  match i:
    case 0n: {==}
    case 1n+k: {==}

def against(n: Nat, k: Nat) -> {Nat.is_gt(n,k) == Bool.not(Nat.is_lt(n,1n+k)) : Bool}:
  match n k:
    case 0n 0n: {==}
    case 0n 1n+j: {==}
    case 1n+i 0n: past(i)
    case 1n+i 1n+j: against(i,j)

def Longer(+a: Nat, +b: Nat) -> Bool:
  Bool.not(Cmp.is_lt(Z.order(Z.high(63n,a),Z.high(63n,b),a,b)))

def first(+n: Nat, +id: Nat, +some: P.Few(n), +small: P.Few(id)) -> {one(Cmp.is_gt(Z.order(Z.high(63n,n),Z.high(63n,id),n,id)),n,id) == X.most(n,1n+id) : Nat}:
  %Equal.sym(Bool,Z.high(63n,n),False{},P.low(n,some)) : {one(Cmp.is_gt(Z.order(_,Z.high(63n,id),n,id)),n,id) == X.most(n,1n+id) : Nat}
  %Equal.sym(Bool,Z.high(63n,id),False{},P.low(id,small)) : {one(Cmp.is_gt(Z.order(False{},_,n,id)),n,id) == X.most(n,1n+id) : Nat}
  %Equal.sym(Nat,S.sum(64n,id,1n),1n+id,E.successor(63n,id,P.low(id,small))) : {Bool.pick(Nat,Nat.is_gt(n,id),n,_) == X.most(n,1n+id) : Nat}
  %Equal.sym(Bool,Nat.is_gt(n,id),Bool.not(Nat.is_lt(n,1n+id)),against(n,id)) : {Bool.pick(Nat,_,n,1n+id) == X.most(n,1n+id) : Nat}
  flipped(Nat.is_lt(n,1n+id),n,1n+id)

def second(+s: Nat, +l: Nat, +half: D.Half(s), +some: P.Few(l)) -> {two(Longer(s,S.multiply(64n,l,2n)),s,l) == X.most(s,Z.twice(l)) : Nat}:
  +fits : D.Half(Z.twice(l)) = T.doubled(30n,l,some)
  %Equal.sym(Nat,S.multiply(64n,l,2n),Z.twice(l),A.multiplied(64n,l,E.above(33n,31n,Z.twice(l),fits))) : {Bool.pick(Nat,Longer(s,_),s,_) == X.most(s,Z.twice(l)) : Nat}
  %Equal.sym(Bool,Z.high(63n,s),False{},D.wide(s,half)) : {Bool.pick(Nat,Bool.not(Cmp.is_lt(Z.order(_,Z.high(63n,Z.twice(l)),s,Z.twice(l)))),s,Z.twice(l)) == X.most(s,Z.twice(l)) : Nat}
  %Equal.sym(Bool,Z.high(63n,Z.twice(l)),False{},D.wide(Z.twice(l),fits)) : {Bool.pick(Nat,Bool.not(Cmp.is_lt(Z.order(False{},_,s,Z.twice(l)))),s,Z.twice(l)) == X.most(s,Z.twice(l)) : Nat}
  flipped(Nat.is_lt(s,Z.twice(l)),s,Z.twice(l))

def opposite(c: Cmp) -> {Cmp.is_ge(c) == Bool.not(Cmp.is_lt(c)) : Bool}:
  match c:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def third(+s: Nat, +c: Nat, +half: D.Half(s)) -> {Bool.pick(Nat,Cmp.is_ge(Z.order(Z.high(63n,s),False{},s,c)),s,c) == X.most(s,c) : Nat}:
  %Equal.sym(Bool,Z.high(63n,s),False{},D.wide(s,half)) : {Bool.pick(Nat,Cmp.is_ge(Z.order(_,False{},s,c)),s,c) == X.most(s,c) : Nat}
  %Equal.sym(Bool,Cmp.is_ge(Nat.cmp(s,c)),Bool.not(Nat.is_lt(s,c)),opposite(Nat.cmp(s,c))) : {Bool.pick(Nat,_,s,c) == X.most(s,c) : Nat}
  flipped(Nat.is_lt(s,c),s,c)

def test_one(+n: Nat, +id: Nat) -> Bool:
  Cmp.is_gt(Z.order(Z.high(63n,n),Z.high(63n,id),n,id))

def test_two(+s: Nat, +l: Nat) -> Bool:
  Longer(s,S.multiply(64n,l,2n))

def test_three(+s: Nat) -> Bool:
  Cmp.is_ge(Z.order(Z.high(63n,s),False{},s,64n))

def reached(+n: Nat, +l: Nat, +id: Nat, +s: Nat, +t: Nat, +few: P.Few(n), +some: P.Few(l), +small: P.Few(id), +same: {one(test_one(n,id),n,id) == s : Nat}, +next: {two(test_two(s,l),s,l) == t : Nat}) ->
  {size(test_one(n,id),test_two(s,l),test_three(t),n,l,id) == X.reach(n,l,id) : Nat}:
  +least : {s == X.most(n,1n+id) : Nat} = %same : {_ == X.most(n,1n+id) : Nat} first(n,id,few,small)
  +half_one : D.Half(s) = %Equal.sym(Nat,s,X.most(n,1n+id),least) : D.Half(_)
    D.limited(Nat.is_lt(n,1n+id),31n,n,1n+id,E.next(30n,n,few),P.successor(30n,id,small))
  +next_two : {t == X.most(s,Z.twice(l)) : Nat} = %next : {_ == X.most(s,Z.twice(l)) : Nat} second(s,l,half_one,some)
  +half_two : D.Half(t) = %Equal.sym(Nat,t,X.most(s,Z.twice(l)),next_two) : D.Half(_)
    D.limited(Nat.is_lt(s,Z.twice(l)),31n,s,Z.twice(l),half_one,T.doubled(30n,l,some))
  %Equal.sym(Nat,one(test_one(n,id),n,id),s,same) : {three(test_three(t),two(test_two(s,l),_,l)) == X.reach(n,l,id) : Nat}
  %Equal.sym(Nat,two(test_two(s,l),s,l),t,next) : {three(test_three(t),_) == X.reach(n,l,id) : Nat}
  %least : {three(test_three(t),t) == X.most(X.most(_,Z.twice(l)),64n) : Nat}
  %next_two : {three(test_three(t),t) == X.most(_,64n) : Nat}
  third(t,64n,half_two)
