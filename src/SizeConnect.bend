import Base
import ./SizeDecision.bend as Q
import ./SizeDispatch.bend as G
import ./SizeLoad.bend as Y
import ./SizeProbe.bend as K
import ./Wasm.bend as W
import ./Semantics.bend as S
import ./SelectedFlow.bend as F
import ./SizeCode.bend as C
import ./CodeSplit.bend as A
import ./SizeReturn.bend as R
import ./SizeClass.bend as D
import ./SizeLive.bend as L
import ./SizeFrame.bend as H
import ./CodeJoin.bend as J
import ./CallPath.bend as P
import ./Signed.bend as Z
import ./SizePublish.bend as V

# The sole remaining premise is the part that walks the fields, starting
# after the fixed enum case with cursor -1 and class zero.
def rest(loop: W.Code) -> W.Code:
  A.after(3n,A.swap(5n,C.fields(),W.Block{loop,W.End{}}))

def branch(s: S.Schedule) -> W.Code:
  G.dispatch(rest(C.code(s)))

def tail(s: S.Schedule) -> W.Code:
  A.after(11n,Y.main(branch(s)))

def decide(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat) -> D.Reply:
  Q.path(s,S.Modulo{m},xs,ys,i,D.choose(xs,S.row_at(ys,i)))

def Fields(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+ls: W.Locals ->
  @rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot} ->
  @key: {W.get(ls,1n) == W.Long{i} : W.Slot} ->
  @sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool} ->
  @inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool} ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {G.fallback(rest(C.code(s)),R.owner(a,xs),i,ls,ys,m) ==
   L.goal(R.owner(a,xs),i,Q.path(s,S.Modulo{m},xs,ys,i,G.request(xs,S.row_at(ys,i)))) : L.View}

def count(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  V.same_length(a,decide(s,m,xs,ys,i)):
  +q : H.Probe = H.Count{}
  +p : S.Policy = S.Modulo{m}
  %length : H.Held(q,_,decide(s,m,xs,ys,i))
  H.decide(q,s,p,xs,ys,i,D.choose(xs,S.row_at(ys,i)),
    +j => +z => H.frame(s,q,p,xs,ys,j,z,{==}))

def write(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat,
          +ls: W.Locals,ih: Fields(s,a,xs,m),+rec: {W.get(ls,0n) == R.owner(a,xs) : W.Slot},
          +key: {W.get(ls,1n) == W.Long{i} : W.Slot},sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},
          inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
          +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(V.leave(Y.run_class(branch(s),R.owner(a,xs),i,ls,ys,m),m)) ==
   R.end(D.write(i,decide(s,m,xs,ys,i))) : W.Flow}:
  +f = W.leave(W.exec(branch(s),R.start(Y.ready(R.owner(a,xs),i,ls),ys),m))
  V.simulate(a,xs,i,f,m,decide(s,m,xs,ys,i),
    G.simulate(a,xs,ys,ls,i,m,rest(C.code(s)),s,rec,key,ih(ys,i,ls,rec,key,sign,inside,length)),
    count(s,a,xs,m,ys,i,length))

def miss(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat,
         +f: W.Flow,ih: Fields(s,a,xs,m),ok: K.Holds(K.NeedSize{R.owner(a,xs),W.Long{i},R.state(ys)},f),
         sign: {Cmp.is_lt(Z.compare(i,0n)) == False{} : Bool},+inside: {Nat.is_lt(i,S.rows(ys)) == True{} : Bool},
         +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {R.finish(V.leave(W.exec(tail(s),f,m),m)) == R.end(D.write(i,decide(s,m,xs,ys,i))) : W.Flow}:
  (same,rec,key) = ok
  +ls = K.frame(f)
  +rec : {W.get(ls,0n) == R.owner(a,xs) : W.Slot} = rec
  +key : {W.get(ls,1n) == W.Long{i} : W.Slot} = key
  +out = R.end(D.write(i,decide(s,m,xs,ys,i)))
  +g = W.exec(tail(s),R.start(ls,ys),m)
  +h = Y.run_class(branch(s),R.owner(a,xs),i,ls,ys,m)
  +bound : {Nat.is_lt(i,S.rows(R.initial(a))) == True{} : Bool} =
    (%length : {Nat.is_lt(i,_) == True{} : Bool} inside)
  %Equal.sym(W.Flow,f,R.start(ls,ys),same) :
    {R.finish(V.leave(W.exec(tail(s),_,m),m)) == out : W.Flow}
  R.use(V.leave(g,m),V.leave(h,m),out,
    P.block(V.last(),g,h,m,Y.simulate(a,xs,ys,ls,m,branch(s),i,rec,key,bound)),
    write(s,a,xs,m,ys,i,ls,ih,rec,key,sign,inside,length))

def answer(+s: S.Schedule,+m: Nat,+xs: List<&2,List<&2,Nat>>,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           sign: Cmp,bound: Cmp,hit: Maybe<&2,D.Class>) -> D.Reply:
  Bool.pick(D.Reply,Cmp.is_lt(sign),D.Sized{D.Class0{},ys},
    Bool.pick(D.Reply,Bool.and(Cmp.is_lt(bound),True{}),
      D.select(hit,ys,i,decide(s,m,xs,ys,i)),D.Failed{}))

def finish(s: S.Schedule,+m: Nat,f: W.Flow) -> W.Flow:
  R.finish(V.leave(W.exec(tail(s),f,m),m))

def hit(+s: S.Schedule,+m: Nat,+ys: List<&2,List<&2,Nat>>,+f: W.Flow,+x: W.Slot,+c: D.Class,
        ok: K.Holds(K.FoundSize{x,R.state(ys)},f),
        actual: {R.finish(W.push(x,K.frame(f),W.EmptyStack{},R.state(ys))) == R.end(D.Sized{c,ys}) : W.Flow}) ->
  {finish(s,m,f) == R.end(D.Sized{c,ys}) : W.Flow}:
  (same,e) = ok
  +st = R.state(ys)
  +ls = K.frame(f)
  +out = R.end(D.Sized{c,ys})
  %Equal.sym(W.Flow,f,W.Jump{0n,ls,st},same) : {finish(s,m,_) == out : W.Flow}
  %Equal.sym(W.Flow,W.exec(W.End{},W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m),W.push(W.get(ls,2n),ls,W.EmptyStack{},st),
    F.end_in(W.push(W.get(ls,2n),ls,W.EmptyStack{},st),m,W.scratch())) :
    {R.finish(_) == out : W.Flow}
  %Equal.sym(W.Slot,W.get(ls,2n),x,e) :
    {R.finish(W.push(_,ls,W.EmptyStack{},st)) == out : W.Flow}
  actual

def abort(+s: S.Schedule,+m: Nat,+f: W.Flow,ok: {f == W.Trap{} : W.Flow}) ->
  {finish(s,m,f) == W.Trap{} : W.Flow}:
  %Equal.sym(W.Flow,f,W.Trap{},ok) : {finish(s,m,_) == W.Trap{} : W.Flow}
  {==}

def choose(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,+ys: List<&2,List<&2,Nat>>,+i: Nat,
           +f: W.Flow,+sign: Cmp,+bound: Cmp,+found: Maybe<&2,D.Class>,ih: Fields(s,a,xs,m),
           ok: K.Holds(K.answer(R.owner(a,xs),i,R.state(ys),sign,bound,found),f),
           negative: {Cmp.is_lt(Z.compare(i,0n)) == Cmp.is_lt(sign) : Bool},
           inside: {Nat.is_lt(i,S.rows(ys)) == Cmp.is_lt(bound) : Bool},
           length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {finish(s,m,f) == R.end(answer(s,m,xs,ys,i,sign,bound,found)) : W.Flow}:
  match sign bound found:
    case LT{} _ _: hit(s,m,ys,f,W.Long{0n},D.Class0{},ok,{==})
    case EQ{} EQ{} _: abort(s,m,f,ok)
    case EQ{} GT{} _: abort(s,m,f,ok)
    case EQ{} LT{} Some{+v}: hit(s,m,ys,f,W.Extended{D.size(v)},v,ok,{==})
    case EQ{} LT{} None{}: miss(s,a,xs,m,ys,i,f,ih,ok,negative,inside,length)
    case GT{} EQ{} _: abort(s,m,f,ok)
    case GT{} GT{} _: abort(s,m,f,ok)
    case GT{} LT{} Some{+v}: hit(s,m,ys,f,W.Extended{D.size(v)},v,ok,{==})
    case GT{} LT{} None{}: miss(s,a,xs,m,ys,i,f,ih,ok,negative,inside,length)

def compile(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,+ys: List<&2,List<&2,Nat>>,
            +i: Nat,+top: Bool,+ls: W.Locals,ih: Fields(s,a,xs,m),
            +length: {S.rows(ys) == S.rows(R.initial(a)) : Nat}) ->
  {finish(s,m,K.run(a,xs,ys,i,top,ls,m)) ==
    R.end(D.run(S.Query{s},S.Modulo{m},xs,ys,D.At{i},D.Class0{})) : W.Flow}:
  +f = K.run(a,xs,ys,i,top,ls,m)
  +g = F.path(f)
  +sign = Z.compare(i,0n)
  +bound = Nat.cmp(i,S.rows(ys))
  +found = D.lookup(ys,i)
  +k = K.answer(R.owner(a,xs),i,R.state(ys),sign,bound,found)
  +t = tail(s)
  R.use(V.leave(W.exec(t,f,m),m),V.leave(W.exec(t,g,m),m),R.end(answer(s,m,xs,ys,i,sign,bound,found)),
    P.block(V.last(),W.exec(t,f,m),W.exec(t,g,m),m,F.through(t,f,m)),
    choose(s,a,xs,m,ys,i,g,sign,bound,found,ih,
      K.evidence(f,k,K.simulate(top,a,xs,ys,i,ls,m,length)),{==},{==},length))

def Query(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat) -> Type:
  @+ys: List<&2,List<&2,Nat>> -> @+i: Nat -> @+top: Bool -> @+ls: W.Locals ->
  @length: {S.rows(ys) == S.rows(R.initial(a)) : Nat} ->
  {R.finish(W.exec(C.code(s),R.start(K.params(top,R.owner(a,xs),i,ls),ys),m)) ==
   R.end(D.run(s,S.Modulo{m},xs,ys,D.At{i},D.Class0{})) : W.Flow}

def simulate(+s: S.Schedule,+a: R.ABI,+xs: List<&2,List<&2,Nat>>,+m: Nat,ih: Fields(s,a,xs,m)) ->
  Query(S.Query{s},a,xs,m):
  +ys => +i => +top => +ls => length =>
    +f = R.start(K.params(top,R.owner(a,xs),i,ls),ys)
    +c = J.prefix(K.body())
    +t = tail(s)
    +lhs = W.exec(J.emit(c,t),f,m)
    +rhs = W.exec(t,K.run(a,xs,ys,i,top,ls,m),m)
    +out = R.end(D.run(S.Query{s},S.Modulo{m},xs,ys,D.At{i},D.Class0{}))
    %Equal.sym(W.Flow,lhs,rhs,J.compose(c,t,f,m)) :
      {R.finish(V.leave(_,m)) == out : W.Flow}
    compile(s,a,xs,m,ys,i,top,ls,ih,length)
