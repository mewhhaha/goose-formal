import Base
import ./Iteration.bend as I
import ./ParserBounds.bend as H
import ./Refine.bend as R
import ./SelectedFlow.bend as P
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./StaticViews.bend as F
import ./TokenBranch.bend as B
import ./TokenCall.bend as C
import ./TokenLoop.bend as L
import ./TokenSite.bend as D
import ./Wasm.bend as W
import ./WindowMachine.bend as M

type Cursor is Data:
  From{pos: Nat, end: Nat, kinds: List<&2,List<&2,Nat>>, kind: Nat, half: Bool, record: Nat, ptr: Nat}

def pos(u: Cursor) -> Nat:
  match u:
    case From{i,n,xs,k,h,r,t}: i

def end(u: Cursor) -> Nat:
  match u:
    case From{i,n,xs,k,h,r,t}: n

def kinds(u: Cursor) -> List<&2,List<&2,Nat>>:
  match u:
    case From{i,n,xs,k,h,r,t}: xs

def kind(u: Cursor) -> Nat:
  match u:
    case From{i,n,xs,k,h,r,t}: k

def half(u: Cursor) -> Bool:
  match u:
    case From{i,n,xs,k,h,r,t}: h

def record(u: Cursor) -> Nat:
  match u:
    case From{i,n,xs,k,h,r,t}: r

def ptr(u: Cursor) -> Nat:
  match u:
    case From{i,n,xs,k,h,r,t}: t

def table(+u: Cursor) -> W.Slot:
  W.Rows{ptr(u),32n,W.Column{30n,7n,W.Byte{},W.Unknown{}},kinds(u)}

def slot(+u: Cursor) -> W.Slot:
  W.Record{record(u),0n,W.Cell{8n,W.Long{pos(u)},W.Cell{16n,W.Long{end(u)},
    W.Cell{24n,table(u),W.Cell{32n,W.Small{kind(u)},W.Cell{37n,W.Flag{half(u)},W.Unknown{}}}}}}}

def position(tail: W.Code) -> W.Code:
  D.resolve(W.Small32{86n},D.ops([W.Small32{8n},W.Add32{}],
    D.access(8n,D.ops([W.Load64{},W.Const64{1n},W.Add64{}],tail))))

def code(+r: L.Site, z: F.Address, tail: W.Code) -> W.Code:
  B.load(r,position(B.key(r,z,tail)))

def plus(r: L.Site, x: C.Input, +c: M.Context, u: Cursor, +tail: W.Code, ls: W.Locals,
         first: W.Slot) -> W.Flow:
  W.exec(tail,W.add64(pos(u),1n,first,B.assigned(r,x,c,ls),W.EmptyStack{},W.Plain{W.Saved{}}),M.policy(c))

def loaded(+r: L.Site, +x: C.Input, +c: M.Context, +u: Cursor, +tail: W.Code, +ls: W.Locals) ->
  {P.path(B.second(r,x,c,position(tail),ls,slot(u))) == P.path(plus(r,x,c,u,tail,ls,W.get(ls,0n))) : W.Flow}:
  match r:
    case L.Source{}: {==}
    case L.SourceNext{}: {==}
    case L.SourceThird{}: {==}
    case L.SourceLast{}: {==}
    case L.Assert{}: {==}
    case L.Parser{}: {==}
    case L.ParserNext{}: {==}
    case L.ParserThird{}: {==}
    case L.ParserFourth{}: {==}
    case L.ParserLast{}: {==}

def entered(+r: L.Site, +x: C.Input, +c: M.Context, +u: Cursor, +tail: W.Code, +ls: W.Locals,
            program: {W.get(ls,0n) == C.program(x,c) : W.Slot} & {W.get(ls,0n) == C.program(x,c) : W.Slot},
            cursor: {W.get(ls,1n) == slot(u) : W.Slot},
            id: {C.id(x) == H.offset(pos(u),1n) : Nat}) ->
  {P.path(W.exec(B.load(r,position(tail)),L.run(ls),M.policy(c))) ==
   P.path(B.second(r,x,c,tail,ls,W.Long{C.id(x)})) : W.Flow}:
  (p,q) = program
  +first = B.load(r,position(tail))
  +m = M.policy(c)
  +out = B.second(r,x,c,tail,ls,W.Long{H.offset(pos(u),1n)})
  +arg = B.second(r,x,c,position(tail),ls,slot(u))
  %Equal.sym(Nat,C.id(x),H.offset(pos(u),1n),id) :
    {P.path(W.exec(first,L.run(ls),m)) == P.path(B.second(r,x,c,tail,ls,W.Long{_})) : W.Flow}
  %Equal.sym(W.Flow,W.exec(first,L.run(ls),m),arg,B.start(r,x,c,position(tail),ls,slot(u),p,cursor)) :
    {P.path(_) == P.path(out) : W.Flow}
  %q : {P.path(arg) == P.path(plus(r,x,c,u,tail,ls,_)) : W.Flow}
  loaded(r,x,c,u,tail,ls)

def through(+sp: Nat, +base: W.Locals, +ok: Bool, +b: Bool, +tail: W.Code, +m: Nat,
            +f: W.Flow, +g: W.Flow, eq: {P.path(f) == P.path(g) : W.Flow},
            proof: B.Suffix(sp,base,S.within(ok,S.bit(b)),tail,m,g)) ->
  B.Suffix(sp,base,S.within(ok,S.bit(b)),tail,m,f):
  match ok:
    case True{}: B.then(sp,base,b,tail,m,f,g,eq,proof)
    case False{}: Equal.trans(W.Flow,P.path(f),P.path(g),W.Trap{},eq,proof)

def branch(+r: L.Site, +x: C.Input, +c: M.Context, +u: Cursor, +y: Nat, +ys: List<&2,Nat>, +z: F.Address,
           +tail: W.Code, +ls: W.Locals, program: {W.get(M.saved(c),0n) == C.program(x,c) : W.Slot},
           cursor: {W.get(M.saved(c),1n) == slot(u) : W.Slot},
           id: {C.id(x) == H.offset(pos(u),1n) : Nat},
           image: {F.read(z,W.shared(M.saved(c))) == I.packed(M.right(c),y <> ys) : W.Slot},
           ok: C.Held(L.sp(L.Flat{r}),M.saved(c),ls) & C.Held(L.sp(L.Flat{r}),M.saved(c),ls) &
               C.Held(L.sp(L.Flat{r}),M.saved(c),ls) & C.Held(L.sp(L.Flat{r}),M.saved(c),ls)) ->
  B.Suffix(L.sp(L.Flat{r}),M.saved(c),S.within(B.valid(x),S.bit(B.hit(x,y <> ys))),tail,M.policy(c),
         W.exec(code(r,z,tail),L.run(ls),M.policy(c))):
  (a,b,d,e) = ok
  +key : List<&2,Nat> = y <> ys
  +value = S.within(B.valid(x),S.bit(B.hit(x,key)))
  +base = M.saved(c)
  +m = M.policy(c)
  +sp = L.sp(L.Flat{r})
  +after = B.key(r,z,tail)
  +f = C.evaluate(L.Flat{r},x,c,key,ls)
  +v = B.second(r,x,c,after,ls,W.Long{C.id(x)})
  through(sp,base,B.valid(x),B.hit(x,key),tail,m,W.exec(code(r,z,tail),L.run(ls),m),v,
    entered(r,x,c,u,after,ls,
      R.duplicate(W.Slot,W.get(ls,0n),C.program(x,c),B.parameter(sp,base,ls,0n,C.program(x,c),a,program)),
      B.parameter(sp,base,ls,1n,slot(u),b,cursor),id),
    %Equal.sym(W.Flow,v,W.exec(B.get(r,tail),f,m),
      B.view(r,x,c,key,z,tail,ls,F.bind(z,ls,W.shared(base),I.packed(M.right(c),key),
        B.globals(sp,base,ls,d),image))) :
      B.Suffix(sp,base,value,tail,m,_)
    B.resume(r,c,B.valid(x),B.hit(x,key),tail,f,C.execute(L.Flat{r},x,c,y,ys,ls,e)))

def apply(+r: L.Site, +x: C.Input, +u: Cursor, +p: Nat, +q: Nat, +m: Nat, +base: W.Locals,
          +y: Nat, +ys: List<&2,Nat>, +z: F.Address, +tail: W.Code, +ls: W.Locals,
          program: {W.get(base,0n) == C.program(x,M.State{p,q,m,base}) : W.Slot},
          cursor: {W.get(base,1n) == slot(u) : W.Slot}, id: {C.id(x) == H.offset(pos(u),1n) : Nat},
          bytes: {F.read(z,W.shared(base)) == I.packed(q,y <> ys) : W.Slot},
          ok: C.Held(L.sp(L.Flat{r}),base,ls)) ->
  B.Suffix(L.sp(L.Flat{r}),base,S.within(B.valid(x),S.bit(B.hit(x,y <> ys))),tail,m,
           W.exec(code(r,z,tail),L.run(ls),m)):
  branch(r,x,M.State{p,q,m,base},u,y,ys,z,tail,ls,program,cursor,id,bytes,B.more(L.sp(L.Flat{r}),base,ls,ok))
