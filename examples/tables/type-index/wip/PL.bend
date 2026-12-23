import Base
import ./CodeSplit.bend as C
import ./OrderedLink.bend as O
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Target.bend as Target
import ./TypeIndex.bend as I
import ./TypeIndexAfter.bend as F
import ./TypeIndexLink.bend as K
import ./TypeIndexMachine.bend as X
import ./TypeIndexStep.bend as E
import ./TypeLink.bend as T
import ./Wasm.bend as W
import ./PA.bend as A
import ./PB.bend as D
import ./PN.bend as N

# The optimized callee and the source of type_link give one result.
def nested(+a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +i: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +m: Nat) ->
  {T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),S.Modulo{m}) == X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m) : S.Value}:
  +end = T.inserted(a,b,i,S.all_ones(b),Nat.cmp(i,S.rows(b)),T.search(a,S.replaced(b,i,0n,S.all_ones(b)),i,O.bucket(a,b,i)))
  Equal.trans(S.Value,T.source(K.pair(S.Table{a},S.Table{b}),S.word(i),S.Modulo{m}),end,X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m),
    N.called(a,b,i,m),Equal.sym(S.Value,X.nested(Target.callee180(),a,b,i,r,d0,h0,d1,h1,m),end,N.linked(a,b,i,r,d0,h0,d1,h1,m)))

def turns(k: Nat, body: W.Code, r: Nat, old: W.Slot, m: Nat, turn: W.IndexTurn) -> W.IndexTurn:
  W.index_turns(k,turn,body,W.Mutable{r,0n,old},32n,m)

def stops(+k: Nat, +body: W.Code, +r: Nat, +old: W.Slot, +m: Nat) -> {W.BadIndex{} == turns(k,body,r,old,m,W.BadIndex{}) : W.IndexTurn}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

def leaves(+k: Nat, +body: W.Code, +r: Nat, +old: W.Slot, +m: Nat, +fs: W.Slot, +x: W.Slot, +y: W.Slot) ->
  {W.LeaveIndex{fs,x,y} == turns(k,body,r,old,m,W.LeaveIndex{fs,x,y}) : W.IndexTurn}:
  match k:
    case 0n: {==}
    case 1n+j: {==}

# One more visit. The body stays opaque.
def again(+k: Nat, +body: W.Code, +r: Nat, +old: W.Slot, +m: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: Nat, +y: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat) ->
  {turns(k,body,r,old,m,W.index_visit(body,W.Mutable{r,0n,old},W.Long{x},W.Long{y},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)) ==
   turns(1n+k,body,r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{x},W.Long{y}}) : W.IndexTurn}:
  {==}

def sorted(c: Cmp, o: Cmp, array: Bool, +leave: W.IndexTurn, +one: W.IndexTurn, +two: W.IndexTurn, +left: S.Value, +s1: S.Value, +s2: S.Value, -h: W.IndexTurn -> S.Value,
           ends: {h(leave) == left : S.Value}, bad: {h(W.BadIndex{}) == S.Fault{} : S.Value}, first: {h(one) == s1 : S.Value}, second: {h(two) == s2 : S.Value}) ->
  {h(Bool.pick(W.IndexTurn,Bool.not(Cmp.is_lt(c)),leave,Bool.pick(W.IndexTurn,Cmp.is_ge(o),W.BadIndex{},Bool.pick(W.IndexTurn,Cmp.is_lt(o),
     Bool.pick(W.IndexTurn,Bool.not(array),one,two),W.BadIndex{})))) ==
   S.choose(S.bit(Cmp.is_lt(c)),S.within(Cmp.is_lt(o),S.choose(S.bit(Bool.not(array)),s1,s2)),left) : S.Value}:
  match c o array:
    case EQ{} _ _: ends
    case GT{} _ _: ends
    case LT{} LT{} False{}: first
    case LT{} LT{} True{}: second
    case LT{} EQ{} _: bad
    case LT{} GT{} _: bad

def ends(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.finished(Target.code(),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old,m,limit) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}:
  {==}

def stopped(+k: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) -> {X.finished(Target.code(),turns(k,X.append(Target.code()),r,old,m,W.BadIndex{}),r,old,m,limit) == S.Fault{} : S.Value}:
  %stops(k,X.append(Target.code()),r,old,m) : {X.finished(Target.code(),_,r,old,m,limit) == S.Fault{} : S.Value}
  {==}

def ended(+k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.finished(Target.code(),turns(k,X.append(Target.code()),r,old,m,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y}),r,old,m,limit) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}:
  %leaves(k,X.append(Target.code()),r,old,m,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y) : {X.finished(Target.code(),_,r,old,m,limit) == K.full(t,n,S.Table{a},S.Table{b}) : S.Value}
  ends(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,limit)

def more(+j: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +value: S.Value,
    next: {X.finished(Target.code(),turns(j,X.append(Target.code()),r,old,m,W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},W.Long{n},W.Long{16n},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,limit) == value : S.Value}) ->
  {X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{n},W.Long{16n}}),r,old,m,limit) == value : S.Value}:
  %again(j,X.append(Target.code()),r,old,m,t,a,b,n,n,16n,d0,h0,d1,h1,d2,h2) : {X.finished(Target.code(),_,r,old,m,limit) == value : S.Value}
  next

# The append loop, from the visit with k more visits to go.
def adds(k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.finished(Target.code(),turns(k,X.append(Target.code()),r,old,m,W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},x,y,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,limit) == I.adds(False{},1n+k,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  match k:
    case 0n:
      %A.appended(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m) : {X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,_),r,old,m,limit) == I.adds(False{},1n,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      %Equal.sym(S.Value,S.chain(I.added(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},0n,S.Modulo{m},r)),
         S.within(Nat.is_lt(n,S.rows(t)),S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)))),E.added(t,n,a,b,m,+r => I.adds(False{},0n,S.Modulo{m},r))) :
        {X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,X.visited(t,n,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2))),r,old,m,limit) ==
         S.choose(S.bit(Cmp.is_lt(Z.compare(n,S.rows(t)))),_,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      sorted(Z.compare(n,S.rows(t)),Nat.cmp(n,S.rows(t)),Nat.is_eq(X.part(t,n,0n),5n),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},
        X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),K.full(t,n,S.Table{a},S.Table{b}),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},0n,S.Modulo{m},r)),v => X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,v),r,old,m,limit),
        ended(0n,t,a,b,n,W.index_long(x),W.index_long(y),r,d0,h0,d1,h1,d2,h2,old,m,limit),stopped(0n,r,d0,h0,d1,h1,d2,h2,old,m,limit),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.plain(t,n))),n,S.Modulo{m},
        nested(a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},0n,S.Modulo{m},r)),stopped(0n,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => {==}),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.array(t,n))),n,S.Modulo{m},
        nested(a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(0n,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},0n,S.Modulo{m},r)),stopped(0n,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => {==}))

    case 1n+j:
      +j = j
      %A.appended(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m) : {X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,_),r,old,m,limit) == I.adds(False{},1n+1n+j,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      %Equal.sym(S.Value,S.chain(I.added(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})),+r => I.adds(False{},1n+j,S.Modulo{m},r)),
         S.within(Nat.is_lt(n,S.rows(t)),S.choose(S.bit(Bool.not(Nat.is_eq(X.part(t,n,0n),5n))),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)))),E.added(t,n,a,b,m,+r => I.adds(False{},1n+j,S.Modulo{m},r))) :
        {X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,X.visited(t,n,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2))),r,old,m,limit) ==
         S.choose(S.bit(Cmp.is_lt(Z.compare(n,S.rows(t)))),_,K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
      sorted(Z.compare(n,S.rows(t)),Nat.cmp(n,S.rows(t)),Nat.is_eq(X.part(t,n,0n),5n),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.index_long(x),W.index_long(y)},
        X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),X.counted(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,d0,h0,d1,h1,d2,h2),K.full(t,n,S.Table{a},S.Table{b}),E.step(t,n,a,X.behind(b,X.result(X.plain(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)),E.step(t,n,a,X.behind(b,X.result(X.array(t,n))),S.Modulo{m},+r => I.adds(False{},1n+j,S.Modulo{m},r)),v => X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,v),r,old,m,limit),
        ended(1n+j,t,a,b,n,W.index_long(x),W.index_long(y),r,d0,h0,d1,h1,d2,h2,old,m,limit),stopped(1n+j,r,d0,h0,d1,h1,d2,h2,old,m,limit),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.plain(t,n))),n,S.Modulo{m},
        nested(a,X.behind(b,X.result(X.plain(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},1n+j,S.Modulo{m},r)),stopped(1n+j,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => more(j,t,a,b,S.sum(64n,n,1n),r,d0,h0,d1,h1,d2,h2,old,m,limit,I.adds(False{},1n+j,S.Modulo{m},K.full(t,S.sum(64n,n,1n),S.Table{a},S.Table{b})),adds(j,t,a,b,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},r,d0,h0,d1,h1,d2,h2,old,m,limit))),
        F.after(X.nested(Target.callee180(),a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),a,X.behind(b,X.result(X.array(t,n))),n,S.Modulo{m},
        nested(a,X.behind(b,X.result(X.array(t,n))),n,r,d1,h1,d2,h2,m),t,n,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},d0,h0,d1,h1,d2,h2,
        v => X.finished(Target.code(),turns(1n+j,X.append(Target.code()),r,old,m,v),r,old,m,limit),+r => S.chain(E.counting(S.Modulo{m},r),+r => I.adds(False{},1n+j,S.Modulo{m},r)),stopped(1n+j,r,d0,h0,d1,h1,d2,h2,old,m,limit),+a => +b => more(j,t,a,b,S.sum(64n,n,1n),r,d0,h0,d1,h1,d2,h2,old,m,limit,I.adds(False{},1n+j,S.Modulo{m},K.full(t,S.sum(64n,n,1n),S.Table{a},S.Table{b})),adds(j,t,a,b,S.sum(64n,n,1n),W.Long{S.sum(64n,n,1n)},W.Long{16n},r,d0,h0,d1,h1,d2,h2,old,m,limit))))

