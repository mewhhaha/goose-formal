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
import ./PL.bend as L

def idle(f: W.Flow, +m: Nat, +limit: Nat) -> {f == X.all(W.End{},f,m,limit) : W.Flow}:
  match f:
    case W.Run{ls,s,st}: {==}
    case W.Jump{d,ls,st}: {==}
    case W.Exited{x,st}: {==}
    case W.Fork{b,l,r}: {==}
    case W.Trap{}: {==}

# Enter a loop whose body starts like that of the append loop.
def looped(+rest: W.Code, +next: W.Code, +first: W.IndexTurn, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +k: Nat,
    same: {W.index_visit(X.scanning(rest),W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) == first : W.IndexTurn}) ->
  {X.all(next,X.left(L.turns(k,X.scanning(rest),r,old,m,first),r,old),m,1n+k) ==
   X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old),m,1n+k) : W.Flow}:
  %same : {X.all(next,X.left(L.turns(k,X.scanning(rest),r,old,m,_),r,old),m,1n+k) ==
    X.all(W.Block{W.Loop{X.scanning(rest),W.End{}},next},X.left(W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old),m,1n+k) : W.Flow}
  +turn = L.turns(k,X.scanning(rest),r,old,m,W.index_visit(X.scanning(rest),W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m))
  %idle(W.index_left(turn,W.Mutable{r,0n,old},32n),m,1n+k) : {X.all(next,X.left(turn,r,old),m,1n+k) == X.all(next,W.restore(W.EmptyStack{},W.leave(_)),m,1n+k) : W.Flow}
  {==}

def last_loop() -> {W.Block{W.Loop{X.scanning(C.after(2n,X.append(Target.code()))),W.End{}},C.after(3n,X.main(Target.code()))} == C.after(2n,X.main(Target.code())) : W.Code}:
  {==}

def append_code() -> {X.append(Target.code()) == X.scanning(C.after(2n,X.append(Target.code()))) : W.Code}:
  {==}

# Both states leave the relink loop in the same way.
def twice(+c: W.Code, turn: W.IndexTurn, +r: Nat, +old: W.Slot, +m: Nat, +limit: Nat) ->
  {X.all(c,X.left(turn,r,old),m,limit) == X.all(c,W.restore(W.EmptyStack{},W.leave(X.left(turn,r,old))),m,limit) : W.Flow}:
  match turn:
    case W.LeaveIndex{fs,x,y}: {==}
    case W.AgainIndex{fs,x,y}: {==}
    case W.BadIndex{}: {==}

def appends(+t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.linked(Target.code(),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y},r,old,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  +limit : Nat = 1n+S.rows(t)
  +turn : W.IndexTurn = W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y}
  +rest = C.after(2n,X.append(Target.code()))
  +next = C.after(3n,X.main(Target.code()))
  +visit = W.index_visit(X.append(Target.code()),W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)
  %twice(C.after(2n,X.main(Target.code())),turn,r,old,m,limit) : {X.ending(Target.code(),_,m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %last_loop() : {X.ending(Target.code(),X.all(_,X.left(turn,r,old),m,limit),m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %looped(rest,next,visit,t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m,S.rows(t),
     %append_code() : {W.index_visit(_,W.Mutable{r,0n,old},W.index_long(x),W.index_long(y),X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m) == visit : W.IndexTurn} {==}) :
    {X.ending(Target.code(),_,m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  %append_code() : {X.ending(Target.code(),X.all(next,X.left(L.turns(S.rows(t),_,r,old,m,visit),r,old),m,limit),m,limit) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  L.adds(S.rows(t),t,a,b,n,W.index_long(x),W.index_long(y),r,d0,h0,d1,h1,d2,h2,old,m,limit)

def stopped(+k: Nat, +t: List<&2,List<&2,Nat>>, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) -> {X.linked(Target.code(),L.turns(k,X.relink(Target.code()),r,old,m,W.BadIndex{}),r,old,m,1n+S.rows(t)) == S.Fault{} : S.Value}:
  %L.stops(k,X.relink(Target.code()),r,old,m) : {X.linked(Target.code(),_,r,old,m,1n+S.rows(t)) == S.Fault{} : S.Value}
  {==}

def ended(+k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +x: W.Slot, +y: W.Slot, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.linked(Target.code(),L.turns(k,X.relink(Target.code()),r,old,m,W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y}),r,old,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}:
  %L.leaves(k,X.relink(Target.code()),r,old,m,X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),x,y) : {X.linked(Target.code(),_,r,old,m,1n+S.rows(t)) == I.adds(False{},1n+S.rows(t),S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b})) : S.Value}
  appends(t,a,b,n,x,y,r,d0,h0,d1,h1,d2,h2,old,m)

def sorted(c: Cmp, +leave: W.IndexTurn, +next: W.IndexTurn, v: S.Value, +stay: S.Atom, -f: @+v:S.Value -> S.Value, -g: @+v:S.Value -> S.Value, -h: W.IndexTurn -> S.Value,
           ends: {h(leave) == g(S.Good{stay}) : S.Value}, more: {h(next) == S.chain(v,+x => S.chain(f(x),g)) : S.Value}) ->
  {h(Bool.pick(W.IndexTurn,Cmp.is_ge(c),leave,next)) == S.chain(S.choose(S.bit(Cmp.is_lt(c)),S.chain(v,f),S.Good{stay}),g) : S.Value}:
  match c:
    case LT{}:
      %Equal.sym(S.Value,S.chain(S.chain(v,f),g),S.chain(v,+x => S.chain(f(x),g)),E.flat(v,f,g)) : {h(next) == _ : S.Value}
      more
    case EQ{}: ends
    case GT{}: ends

def more(+j: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +i: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat, +limit: Nat, +value: S.Value,
    next: {X.linked(Target.code(),L.turns(j,X.relink(Target.code()),r,old,m,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,limit) == value : S.Value}) ->
  {X.linked(Target.code(),L.turns(1n+j,X.relink(Target.code()),r,old,m,W.AgainIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}}),r,old,m,limit) == value : S.Value}:
  %L.again(j,X.relink(Target.code()),r,old,m,t,a,b,n,i,q,d0,h0,d1,h1,d2,h2) : {X.linked(Target.code(),_,r,old,m,limit) == value : S.Value}
  next

# The relink loop, from the visit with k more visits to go.
def relinks(k: Nat, +t: List<&2,List<&2,Nat>>, +a: List<&2,List<&2,Nat>>, +b: List<&2,List<&2,Nat>>, +n: Nat, +i: Nat, +q: Nat, +r: Nat, +d0: Nat, +h0: Nat, +d1: Nat, +h1: Nat, +d2: Nat, +h2: Nat, +old: W.Slot, +m: Nat) ->
  {X.linked(Target.code(),L.turns(k,X.relink(Target.code()),r,old,m,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m)),r,old,m,1n+S.rows(t)) ==
   S.chain(I.relinks(False{},1n+k,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}:
  match k:
    case 0n:
      %Equal.sym(W.IndexTurn,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),
          Bool.pick(W.IndexTurn,Cmp.is_ge(Z.compare(i,q)),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q})),D.relinked(t,a,b,n,i,q,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.linked(Target.code(),L.turns(0n,X.relink(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.chain(I.relinks(False{},1n,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
      sorted(Z.compare(i,q),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},
        X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q}),
        I.link(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i)),I.record(t,S.Table{a},S.Table{b},S.Word{n}),+r => S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},0n,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r),
        v => X.linked(Target.code(),L.turns(0n,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),ended(0n,t,a,b,n,W.Long{i},W.Long{q},r,d0,h0,d1,h1,d2,h2,old,m),
        F.after(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m),a,b,i,S.Modulo{m},L.nested(a,b,i,r,d1,h1,d2,h2,m),t,n,n,W.Long{S.sum(64n,i,1n)},W.Long{q},d0,h0,d1,h1,d2,h2,
          v => X.linked(Target.code(),L.turns(0n,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),+r => S.chain(S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},0n,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),stopped(0n,t,r,d0,h0,d1,h1,d2,h2,old,m),+a => +b => {==}))
    case 1n+j:
      +j = j
      %Equal.sym(W.IndexTurn,W.index_visit(X.relink(Target.code()),W.Mutable{r,0n,old},W.Long{i},W.Long{q},X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),32n,m),
          Bool.pick(W.IndexTurn,Cmp.is_ge(Z.compare(i,q)),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q})),D.relinked(t,a,b,n,i,q,r,d0,h0,d1,h1,d2,h2,old,m)) :
        {X.linked(Target.code(),L.turns(1n+j,X.relink(Target.code()),r,old,m,_),r,old,m,1n+S.rows(t)) == S.chain(I.relinks(False{},1n+1n+j,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)) : S.Value}
      sorted(Z.compare(i,q),W.LeaveIndex{X.fields(t,a,b,n,d0,h0,d1,h1,d2,h2),W.Long{i},W.Long{q}},
        X.again(X.both(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.fields(t,X.buckets(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),X.links(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m)),n,d0,h0,d1,h1,d2,h2),W.Long{S.sum(64n,i,1n)},W.Long{q}),
        I.link(False{},S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(i)),I.record(t,S.Table{a},S.Table{b},S.Word{n}),+r => S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},1n+j,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r),
        v => X.linked(Target.code(),L.turns(1n+j,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),ended(1n+j,t,a,b,n,W.Long{i},W.Long{q},r,d0,h0,d1,h1,d2,h2,old,m),
        F.after(X.nested(Target.callee180(),a,b,i,r,d1,h1,d2,h2,m),a,b,i,S.Modulo{m},L.nested(a,b,i,r,d1,h1,d2,h2,m),t,n,n,W.Long{S.sum(64n,i,1n)},W.Long{q},d0,h0,d1,h1,d2,h2,
          v => X.linked(Target.code(),L.turns(1n+j,X.relink(Target.code()),r,old,m,v),r,old,m,1n+S.rows(t)),+r => S.chain(S.bind(I.next(S.Modulo{m},S.word(i)), +i => I.relinks(False{},1n+j,S.Modulo{m},r,i,S.word(q))),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),stopped(1n+j,t,r,d0,h0,d1,h1,d2,h2,old,m),+a => +b => more(j,t,a,b,n,S.sum(64n,i,1n),q,r,d0,h0,d1,h1,d2,h2,old,m,1n+S.rows(t),S.chain(I.relinks(False{},1n+j,S.Modulo{m},K.full(t,n,S.Table{a},S.Table{b}),S.word(S.sum(64n,i,1n)),S.word(q)),+r => I.adds(False{},1n+S.rows(t),S.Modulo{m},r)),relinks(j,t,a,b,n,S.sum(64n,i,1n),q,r,d0,h0,d1,h1,d2,h2,old,m))))
