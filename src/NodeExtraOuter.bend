import Base
import ./Enlarge.bend as E
import ./NodeExtraChunk.bend as C
import ./NodeExtraDirect.bend as D
import ./NodeExtraGrowth.bend as G
import ./NodeExtraLoops.bend as L
import ./NodeExtraMachine.bend as N
import ./NodeExtraPath.bend as R
import ./NodeExtraReach.bend as Q
import ./NodeExtras.bend as X
import ./NodeExtraRebuild.bend as Y
import ./NodeExtraSteps.bend as P
import ./RootTables.bend as M
import ./SelectedFlow.bend as F
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Trail.bend as T
import ./Trek.bend as K
import ./Wasm.bend as W

# The compiled body for an id past the end of the direct index. The part
# that enlarges the index is cut out, and the append follows it.
def route(+after: W.Flow) -> K.Route:
  K.Turn{5n,False{},K.Cut{0n,after,K.Turn{10n,False{},K.Turn{1n,True{},K.Turn{1n,True{},K.Turn{35n,True{},K.Turn{0n,True{},K.Ahead{}}}}}}}}

def block(+inner: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat) -> W.Flow:
  K.run(~W.note_loop,inner,L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n)

def left(+f: W.Flow, +ls: W.Locals, +st: W.State, ok: {F.path(f) == W.Run{ls,W.EmptyStack{},st} : W.Flow}) -> {F.path(W.restore(W.EmptyStack{},W.leave(f))) == W.Run{ls,W.EmptyStack{},st} : W.Flow}:
  %Equal.sym(W.Flow,F.path(W.restore(W.EmptyStack{},W.leave(f))),F.path(W.restore(W.EmptyStack{},W.leave(F.path(f)))),T.arms(W.EmptyStack{},f)) : {_ == W.Run{ls,W.EmptyStack{},st} : W.Flow}
  %Equal.sym(W.Flow,F.path(f),W.Run{ls,W.EmptyStack{},st},ok) : {F.path(W.restore(W.EmptyStack{},W.leave(_))) == W.Run{ls,W.EmptyStack{},st} : W.Flow}
  {==}

def outer(+inner: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +long: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat,
          +sign: {Cmp.is_lt(Z.order(Z.high(63n,id),False{},id,0n)) == False{} : Bool},
          cut: {F.path(W.restore(W.EmptyStack{},W.leave(block(inner,nodes,slots,direct,extras,count,id,p,m)))) == Q.after(nodes,slots,direct,extras,count,id,p,size,long) : W.Flow},
          +bound: {Nat.is_ge(id,S.rows(long)) == False{} : Bool}, +below: {Nat.is_lt(id,S.rows(long)) == True{} : Bool}) ->
  K.Reaches(L.swap(inner),route(Q.after(nodes,slots,direct,extras,count,id,p,size,long)),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,
    R.answer(S.rows(extras),N.fields(nodes,slots,R.entered(long,id,S.rows(extras)),X.added(extras,id),count,p))):
  (sign,(cut,(bound,(below,(below,(R.current(S.rows(extras)),(R.equal(S.rows(extras)),{==})))))))

def under(n: Nat, t: Nat) -> {Nat.is_le(S.shortfall(n,t),t) == True{} : Bool}:
  match n t:
    case 0n 0n: {==}
    case 1n+i 0n: {==}
    case 0n 1n+j: D.self(1n+j)
    case 1n+ +i 1n+ +j: C.loose(S.shortfall(i,j),j,under(i,j))

# The run up to the append, for one way through the three tests.
def widened(+a: Bool, +b: Bool, +c: Bool, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat, +size: Nat,
            +same: {Q.size(a,b,c,S.rows(nodes),S.rows(direct),id) == size : Nat}, +half: D.Half(size), +more: {Nat.is_lt(S.rows(direct),size) == True{} : Bool},
            +outside: {Bool.not(Cmp.is_lt(Z.order(Z.high(63n,id),Z.high(63n,S.rows(direct)),id,S.rows(direct)))) == True{} : Bool},
            +tests: Q.Tests(a,b,c,S.rows(nodes),S.rows(direct),id)) ->
  {F.path(W.restore(W.EmptyStack{},W.leave(block(L.direct(),nodes,slots,direct,extras,count,id,p,m)))) == Q.after(nodes,slots,direct,extras,count,id,p,size,X.longer(direct,size)) : W.Flow}:
  +z = Q.size(a,b,c,S.rows(nodes),S.rows(direct),id)
  +x = S.shortfall(S.rows(direct),size)
  +fuel : Nat = 1n+Nat.add(z,Q.rows(nodes,slots,direct,extras))
  +long = X.longer(direct,size)
  +room : {Nat.is_le(x,Nat.add(z,Q.rows(nodes,slots,direct,extras))) == True{} : Bool} =
    %Equal.sym(Nat,z,size,same) : {Nat.is_le(x,Nat.add(_,Q.rows(nodes,slots,direct,extras))) == True{} : Bool}
    C.wide(x,size,Q.rows(nodes,slots,direct,extras),under(S.rows(direct),size))
  +sum : {Nat.add(S.rows(direct),x) == z : Nat} = Equal.trans(Nat,Nat.add(S.rows(direct),x),size,z,E.filled(S.rows(direct),size,more),Equal.sym(Nat,z,size,same))
  +low : D.Half(z) = %Equal.sym(Nat,z,size,same) : D.Half(_) half
  loop : Q.Followed(fuel,nodes,slots,direct,extras,count,id,z,p,m,x) =
    Q.followed(fuel,nodes,slots,direct,extras,count,id,z,p,m,x,
      G.enlarges(fuel,nodes,slots,direct,direct,extras,count,id,z,p,m,x,sum,low,C.loose(x,Nat.add(z,Q.rows(nodes,slots,direct,extras)),room)))
  %same : {F.path(W.restore(W.EmptyStack{},W.leave(block(L.direct(),nodes,slots,direct,extras,count,id,p,m)))) == Q.after(nodes,slots,direct,extras,count,id,p,_,long) : W.Flow}
  left(block(L.direct(),nodes,slots,direct,extras,count,id,p,m),L.behind(z,id,p,N.fields(nodes,slots,direct,extras,count,p),long),L.state(N.fields(nodes,slots,long,extras,count,p)),
    K.led(~W.note_loop,L.direct(),Q.route(a,b,c,G.behind(nodes,slots,direct,long,extras,count,id,z,p)),L.opened(id,p,N.fields(nodes,slots,direct,extras,count,p)),m,8288n,8288n,8288n,
      Q.after(nodes,slots,direct,extras,count,id,p,z,long),Q.grows(a,b,c,nodes,slots,direct,extras,count,id,p,m,x,outside,tests,loop)))

def ran(+code: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat) -> S.Value:
  W.rebuilt_answer(K.run(~W.note_loop,code,N.start(nodes,slots,direct,extras,count,id,p),m,8288n,8288n,8288n))

def appended(+inner: W.Code, +nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +long: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +size: Nat, +p: N.Place, +m: Nat,
             +few: P.Few(S.rows(extras)), +small: P.Few(id), +below: {Nat.is_lt(id,S.rows(long)) == True{} : Bool},
             cut: {F.path(W.restore(W.EmptyStack{},W.leave(block(inner,nodes,slots,direct,extras,count,id,p,m)))) == Q.after(nodes,slots,direct,extras,count,id,p,size,long) : W.Flow}) ->
  {ran(L.swap(inner),nodes,slots,direct,extras,count,id,p,m) == S.apply(~S.pair,S.word(S.rows(extras)),X.record(nodes,slots,X.put(long,id,1n+S.rows(extras)),X.added(extras,id),count)) : S.Value}:
  +n = S.rows(extras)
  +v = R.answer(n,N.fields(nodes,slots,R.entered(long,id,n),X.added(extras,id),count,p))
  %Equal.sym(S.Value,ran(L.swap(inner),nodes,slots,direct,extras,count,id,p,m),v,
      K.reached(L.swap(inner),route(Q.after(nodes,slots,direct,extras,count,id,p,size,long)),N.start(nodes,slots,direct,extras,count,id,p),m,8288n,v,
        outer(inner,nodes,slots,direct,long,extras,count,id,size,p,m,R.natural(id,P.low(id,small)),cut,R.reversed(Nat.cmp(id,S.rows(long)),below),below))) :
    {_ == S.apply(~S.pair,S.word(n),X.record(nodes,slots,X.put(long,id,1n+n),X.added(extras,id),count)) : S.Value}
  %R.stored(long,id,n,few) :
    {R.answer(n,N.fields(nodes,slots,R.entered(long,id,n),X.added(extras,id),count,p)) == S.apply(~S.pair,S.word(n),X.record(nodes,slots,_,X.added(extras,id),count)) : S.Value}
  {==}

def outside(+nodes: List<&2,List<&2,Nat>>, +slots: List<&2,List<&2,Nat>>, +direct: List<&2,List<&2,Nat>>, +extras: List<&2,List<&2,Nat>>, +count: Nat, +id: Nat, +p: N.Place, +m: Nat,
            +few: P.Few(S.rows(extras)), +small: P.Few(id), +some: P.Few(S.rows(nodes)), +short: P.Few(S.rows(direct)), +out: {Nat.is_lt(id,S.rows(direct)) == False{} : Bool}) ->
  {ran(L.swap(L.direct()),nodes,slots,direct,extras,count,id,p,m) ==
   S.apply(~S.pair,S.word(S.rows(extras)),X.record(nodes,slots,X.put(X.longer(direct,X.reach(S.rows(nodes),S.rows(direct),id)),id,1n+S.rows(extras)),X.added(extras,id),count)) : S.Value}:
  +n = S.rows(nodes)
  +l = S.rows(direct)
  +size = X.reach(n,l,id)
  +long = X.longer(direct,size)
  +s = Q.one(Q.test_one(n,id),n,id)
  +t = Q.two(Q.test_two(s,l),s,l)
  +half : D.Half(size) = D.fits(n,l,id,64n,{==},some,short,small)
  +inside : {Nat.is_lt(id,size) == True{} : Bool} = D.chained(id,1n+id,size,%Equal.sym(Bool,Nat.is_lt(id,1n+id),Nat.is_le(id,id),D.before(id,id)) : {_ == True{} : Bool} D.self(id),D.covers(n,l,id,64n))
  +more : {Nat.is_lt(l,size) == True{} : Bool} = Y.under(l,id,size,D.past(id,l,out),inside)
  appended(L.direct(),nodes,slots,direct,long,extras,count,id,size,p,m,few,small,
    %Equal.sym(Nat,S.rows(long),size,D.lengthened(direct,size,more)) : {Nat.is_lt(id,_) == True{} : Bool} inside,
    widened(Q.test_one(n,id),Q.test_two(s,l),Q.test_three(t),nodes,slots,direct,extras,count,id,p,m,size,Q.reached(n,l,id,s,t,some,short,small,{==},{==}),half,more,
      C.unsigned(63n,id,l,False{},P.low(id,small),P.low(l,short),out),({==},({==},{==}))))
