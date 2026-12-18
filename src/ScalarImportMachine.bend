import Base
import ./Semantics.bend as S
import ./Signed.bend as Z
import ./Cursor32.bend as D
import ./LAWS.bend as L
import ./Wasm.bend as W
import ./Query.bend as Q
import ./Iteration.bend as I
import ./Backedge.bend as B
import ./LinkFrame.bend as F
import ./Target.bend as T
import ./TypeQuery.bend as K

def ops() -> W.Code:
  B.body(T.code())

def record(xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, p: Nat, a: Nat, h: Nat, b: Nat, g: Nat) -> W.Slot:
  W.get(T.inputs(xs,ys,0n,p,a,h,b,g),0n)

def header(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,head,_}}: head
    case _: W.Unknown{}

def rows(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,W.Header{_,data},_}}: data
    case _: W.Unknown{}

def entry(+p: W.Slot, +i: Nat, j: Nat) -> W.Locals:
  +ls : W.Locals = W.SetAt{3n,W.Saved{},W.SetAt{1n,W.Long{i},W.SetAt{0n,p,W.BaseLocals{}}}}
  W.SetAt{4n,W.Full32{j},W.SetAt{11n,rows(p),W.SetAt{4n,header(p),ls}}}

def ready(p: W.Slot, j: Nat, +ls: W.Locals) -> W.Locals:
  W.SetAt{8n,W.get(ls,8n),W.SetAt{7n,W.get(ls,7n),W.SetAt{6n,W.get(ls,6n),
    W.SetAt{5n,W.get(ls,5n),W.SetAt{4n,W.Full32{j},W.SetAt{3n,W.Saved{},
    W.SetAt{2n,W.get(ls,2n),W.SetAt{1n,W.get(ls,1n),W.SetAt{0n,p,ls}}}}}}}}}

def miss() -> W.Code:
  W.Step{W.True32{},W.Step{W.Set{2n},W.Step{W.Br{0n},W.End{}}}}

def run(+limit: Nat, n: Nat, p: W.Slot, j: Nat, ls: W.Locals, +m: Nat) -> S.Value:
  F.leave(limit,I.run(n,ops(),ready(p,j,ls),m),miss(),3n,2n,m)

def load(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) ==
    Q.load(1n,Nat.cmp(i,S.rows(xs)),run(1n+S.rows(xs),S.rows(xs),record(xs,ys,p,a,h,b,g),D.value(xs,i,4n),
      entry(record(xs,ys,p,a,h,b,g),i,D.value(xs,i,4n)),m)) : S.Value}:
  +j = D.value(xs,i,4n)
  +r = record(xs,ys,p,a,h,b,g)
  +ls = ready(r,j,entry(r,i,j))
  +limit : Nat = 1n+S.rows(xs)
  %I.ended_with(I.run(S.rows(xs),ops(),ls,m),m,limit) :
    {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) ==
     Q.load(1n,Nat.cmp(i,S.rows(xs)),F.leave(limit,_,miss(),3n,2n,m)) : S.Value}
  {==}

def scalar(+k: Nat, +yes: S.Value, no: S.Value) -> S.Value:
  S.choose(S.bit(Nat.is_eq(k,3n)),yes,S.choose(S.bit(Nat.is_eq(k,4n)),yes,S.choose(S.bit(Nat.is_eq(k,2n)),yes,no)))

# Both inlined kind queries return unknown on a signed miss.
def lookup(neg: Bool, past: Bool, order: Cmp, yes: S.Value) -> S.Value:
  K.branches(neg,past,S.bit(False{}),Q.load(0n,order,yes))

def read(+id: Nat, +size: Nat, found: S.Value) -> S.Value:
  lookup(Cmp.is_lt(Z.compare(id,0n)),Cmp.is_ge(Z.compare(id,size)),Nat.cmp(id,size),found)

def param(+order: Cmp, +kind: Nat, neg: Bool, elem: S.Value, more: S.Value) -> S.Value:
  scalar(kind,more,S.choose(S.bit(Nat.is_eq(kind,7n)),
    Q.load(1n,order,S.choose(S.bit(Bool.not(neg)),S.bit(False{}),Q.load(1n,order,elem))),S.bit(False{})))

def decision(+ys: List<&2,List<&2,Nat>>, +id: Nat, more: S.Value, via: S.Value) -> S.Value:
  +n = S.rows(ys)
  +elem = D.value(ys,id,1n)
  read(id,n,param(Nat.cmp(id,n),D.value(ys,id,0n),Cmp.is_lt(Z.compare(D.value(ys,id,11n),0n)),
    read(elem,n,scalar(D.value(ys,elem,0n),via,S.bit(False{}))),more))

def one(+xs: List<&2,List<&2,Nat>>, ys: List<&2,List<&2,Nat>>, +j: Nat, more: S.Value, via: S.Value) -> S.Value:
  +order = Nat.cmp(D.wide(j),S.rows(xs))
  S.choose(S.bit(Cmp.is_lt(Z.compare32(j,0n))),S.bit(True{}),Q.load(1n,order,
    decision(ys,L.id(xs,j),Q.load(0n,order,more),Q.load(0n,order,via))))

def stop(+limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,0n,record(xs,ys,p,a,h,b,g),j,ls,m) == one(xs,ys,j,S.Fault{},S.Fault{}) : S.Value}:
  {==}

def types(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,head,_}}}: head
    case _: W.Unknown{}

def values(p: W.Slot) -> W.Slot:
  match p:
    case W.Record{_,_,W.Cell{_,_,W.Cell{_,W.Header{_,data},_}}}: data
    case _: W.Unknown{}

def parameter(+p: W.Slot, +i: Nat, +id: Nat, +tag: Nat, ls: W.Locals) -> W.Locals:
  +base : W.Locals = W.SetAt{5n,W.Full32{id},W.SetAt{12n,W.Long{D.wide(i)},W.SetAt{11n,rows(p),W.SetAt{5n,header(p),ready(p,i,ls)}}}}
  +args : W.Locals = W.SetAt{8n,types(p),W.SetAt{7n,W.Flag{False{}},W.SetAt{11n,W.Long{D.wide(id)},W.SetAt{6n,p,base}}}}
  W.SetAt{11n,W.Long{tag},W.SetAt{9n,W.Long{tag},W.SetAt{12n,values(p),W.SetAt{6n,types(p),args}}}}

def element(+p: W.Slot, +id: Nat, +elem: Nat, +kind: Nat, ls: W.Locals) -> W.Locals:
  +length : W.Locals = W.SetAt{12n,W.Long{id},W.SetAt{11n,values(p),W.SetAt{6n,types(p),ls}}}
  +fetch : W.Locals = W.SetAt{11n,W.Long{elem},W.SetAt{12n,W.Long{id},W.SetAt{11n,values(p),W.SetAt{7n,types(p),W.SetAt{6n,p,length}}}}}
  +body : W.Locals = W.SetAt{12n,values(p),W.SetAt{6n,types(p),W.SetAt{7n,types(p),W.SetAt{5n,W.Flag{False{}},fetch}}}}
  W.SetAt{11n,W.Long{kind},W.SetAt{10n,W.Long{kind},body}}

def back(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +p: W.Slot, +j: Nat, ls: W.Locals, via: Bool) -> W.Locals:
  +id = L.id(xs,j)
  +elem = D.value(ys,id,1n)
  +base = parameter(p,j,D.value(xs,D.wide(j),10n),D.value(ys,id,0n),ls)
  +tail = Bool.pick(W.Locals,via,element(p,id,elem,D.value(ys,elem,0n),base),base)
  W.SetAt{4n,W.Full32{L.link(xs,j)},W.SetAt{12n,W.Long{D.wide(j)},W.SetAt{11n,rows(p),W.SetAt{5n,header(p),tail}}}}

def next(+limit: Nat, +n: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,1n+n,record(xs,ys,p,a,h,b,g),j,ls,m) ==
   one(xs,ys,j,
     run(limit,n,record(xs,ys,p,a,h,b,g),L.link(xs,j),back(xs,ys,record(xs,ys,p,a,h,b,g),j,ls,False{}),m),
     run(limit,n,record(xs,ys,p,a,h,b,g),L.link(xs,j),back(xs,ys,record(xs,ys,p,a,h,b,g),j,ls,True{}),m)) : S.Value}:
  {==}

def inside(+order: Cmp, +v: S.Value) ->
  {lookup(False{},Cmp.is_ge(order),order,v) == Bool.pick(S.Value,Cmp.is_lt(order),v,S.bit(False{})) : S.Value}:
  match order:
    case LT{}: {==}
    case EQ{}: {==}
    case GT{}: {==}

def enabled(+neg: Bool, +huge: Bool, +id: Nat, +size: Nat, +v: S.Value) ->
  {lookup(Cmp.is_lt(Z.order(neg,False{},id,0n)),Cmp.is_ge(Z.order(neg,huge,id,size)),Nat.cmp(id,size),v) ==
   Bool.pick(S.Value,K.valid(neg,huge,Nat.is_lt(id,size)),v,S.bit(False{})) : S.Value}:
  match neg huge id:
    case True{} _ _: {==}
    case False{} True{} 0n: {==}
    case False{} True{} 1n+n: {==}
    case False{} False{} 0n: inside(Nat.cmp(0n,size),v)
    case False{} False{} 1n+n: inside(Nat.cmp(1n+n,size),v)

def select(+id: Nat, +size: Nat, +v: S.Value) ->
  {read(id,size,v) == Bool.pick(S.Value,L.eligible(id,size),v,S.bit(False{})) : S.Value}:
  enabled(Z.high(63n,id),Z.high(63n,size),id,size,v)

def choice(+a: Bool, +b: Bool, +c: Bool, +yes: S.Value, +no: S.Value) ->
  {S.choose(S.bit(a),yes,S.choose(S.bit(b),yes,S.choose(S.bit(c),yes,no))) ==
   Bool.pick(S.Value,Bool.or(a,Bool.or(b,c)),yes,no) : S.Value}:
  match a b c:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} True{}: {==}
    case False{} False{} False{}: {==}

def class(+tag: Nat, +yes: S.Value, +no: S.Value) ->
  {scalar(tag,yes,no) == Bool.pick(S.Value,L.scalar(tag),yes,no) : S.Value}:
  choice(Nat.is_eq(tag,3n),Nat.is_eq(tag,4n),Nat.is_eq(tag,2n),yes,no)

def elem(+valid: Bool, +tag: Nat, +v: S.Value) ->
  {Bool.pick(S.Value,valid,scalar(tag,v,S.bit(False{})),S.bit(False{})) ==
   Bool.pick(S.Value,L.scalar(Bool.pick(Nat,valid,tag,0n)),v,S.bit(False{})) : S.Value}:
  match valid:
    case False{}: {==}
    case True{}: class(tag,v,S.bit(False{}))

def child(+ys: List<&2,List<&2,Nat>>, +id: Nat, +v: S.Value) ->
  {read(id,S.rows(ys),scalar(D.value(ys,id,0n),v,S.bit(False{}))) ==
   Bool.pick(S.Value,L.scalar(L.kind(ys,id)),v,S.bit(False{})) : S.Value}:
  +tag = D.value(ys,id,0n)
  +n = S.rows(ys)
  %elem(L.eligible(id,n),tag,v) : {read(id,n,scalar(tag,v,S.bit(False{}))) == _ : S.Value}
  select(id,n,scalar(tag,v,S.bit(False{})))

def either(+plain: Bool, +ref: Bool, +neg: Bool, +child: Bool, +v: S.Value) ->
  {Bool.pick(S.Value,plain,v,S.choose(S.bit(ref),S.choose(S.bit(Bool.not(neg)),S.bit(False{}),
    Bool.pick(S.Value,child,v,S.bit(False{}))),S.bit(False{}))) ==
   Bool.pick(S.Value,Bool.or(plain,Bool.and(ref,Bool.and(neg,child))),v,S.bit(False{})) : S.Value}:
  match plain ref neg:
    case True{} _ _: {==}
    case False{} False{} _: {==}
    case False{} True{} False{}: {==}
    case False{} True{} True{}: {==}

def direct(+tag: Nat, +neg: Bool, +elem: Nat, +v: S.Value) ->
  {param(LT{},tag,neg,Bool.pick(S.Value,L.scalar(elem),v,S.bit(False{})),v) ==
   Bool.pick(S.Value,L.accept(tag,neg,elem),v,S.bit(False{})) : S.Value}:
  +ref = Nat.is_eq(tag,7n)
  +via = Bool.pick(S.Value,L.scalar(elem),v,S.bit(False{}))
  +no = S.choose(S.bit(ref),S.choose(S.bit(Bool.not(neg)),S.bit(False{}),via),S.bit(False{}))
  %either(L.scalar(tag),ref,neg,L.scalar(elem),v) : {scalar(tag,v,no) == _ : S.Value}
  class(tag,v,no)

def allowed(+neg: Bool, +huge: Bool, +order: Cmp, +tag: Nat, +unsized: Bool, +elem: Nat, +v: S.Value) ->
  {Bool.pick(S.Value,K.valid(neg,huge,Cmp.is_lt(order)),
     param(order,tag,unsized,Bool.pick(S.Value,L.scalar(elem),v,S.bit(False{})),v),S.bit(False{})) ==
   Bool.pick(S.Value,L.accept(Bool.pick(Nat,K.valid(neg,huge,Cmp.is_lt(order)),tag,0n),unsized,elem),v,S.bit(False{})) : S.Value}:
  match neg huge order:
    case True{} _ _: {==}
    case False{} True{} _: {==}
    case False{} False{} EQ{}: {==}
    case False{} False{} GT{}: {==}
    case False{} False{} LT{}: direct(tag,unsized,elem,v)

def decide(+ys: List<&2,List<&2,Nat>>, +id: Nat, +v: S.Value) ->
  {decision(ys,id,v,v) == Bool.pick(S.Value,L.parameter(ys,id),v,S.bit(False{})) : S.Value}:
  +n = S.rows(ys)
  +elem = D.value(ys,id,1n)
  +tag = D.value(ys,id,0n)
  +neg = Cmp.is_lt(Z.compare(D.value(ys,id,11n),0n))
  +order = Nat.cmp(id,n)
  +via = Bool.pick(S.Value,L.scalar(L.kind(ys,elem)),v,S.bit(False{}))
  %Equal.sym(S.Value,read(elem,n,scalar(D.value(ys,elem,0n),v,S.bit(False{}))),via,child(ys,elem,v)) :
    {read(id,n,param(order,tag,neg,_,v)) == Bool.pick(S.Value,L.parameter(ys,id),v,S.bit(False{})) : S.Value}
  %allowed(Z.high(63n,id),Z.high(63n,n),order,tag,neg,L.kind(ys,elem),v) :
    {read(id,n,param(order,tag,neg,via,v)) == _ : S.Value}
  select(id,n,param(order,tag,neg,via,v))

def branch(+done: Bool, +order: Cmp, +ys: List<&2,List<&2,Nat>>, +id: Nat, +v: S.Value) ->
  {S.choose(S.bit(done),S.bit(True{}),Q.load(1n,order,decision(ys,id,Q.load(0n,order,v),Q.load(0n,order,v)))) ==
   L.step(done,Cmp.is_lt(order),L.parameter(ys,id),v) : S.Value}:
  match done order:
    case True{} _: {==}
    case False{} LT{}: decide(ys,id,v)
    case False{} EQ{}: {==}
    case False{} GT{}: {==}

def step(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +n: Nat, +a: S.Value, +b: S.Value,
         first: {a == L.scan(n,xs,ys,L.link(xs,j)) : S.Value}, second: {b == L.scan(n,xs,ys,L.link(xs,j)) : S.Value}) ->
  {one(xs,ys,j,a,b) == L.scan(1n+n,xs,ys,j) : S.Value}:
  +v = L.scan(n,xs,ys,L.link(xs,j))
  %Equal.sym(S.Value,a,v,first) : {one(xs,ys,j,_,b) == L.scan(1n+n,xs,ys,j) : S.Value}
  %Equal.sym(S.Value,b,v,second) : {one(xs,ys,j,v,_) == L.scan(1n+n,xs,ys,j) : S.Value}
  branch(Cmp.is_lt(Z.compare32(j,0n)),Nat.cmp(D.wide(j),S.rows(xs)),ys,L.id(xs,j),v)

def simulate(n: Nat, +limit: Nat, +xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +j: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat, +ls: W.Locals) ->
  {run(limit,n,record(xs,ys,p,a,h,b,g),j,ls,m) == L.scan(1n+n,xs,ys,j) : S.Value}:
  match n:
    case 0n:
      %step(xs,ys,j,0n,S.Fault{},S.Fault{},{==},{==}) :
        {run(limit,0n,record(xs,ys,p,a,h,b,g),j,ls,m) == _ : S.Value}
      stop(limit,xs,ys,j,p,a,h,b,g,m,ls)
    case 1n+ +k:
      +r = record(xs,ys,p,a,h,b,g)
      +direct = back(xs,ys,r,j,ls,False{})
      +via = back(xs,ys,r,j,ls,True{})
      +link = L.link(xs,j)
      +x = run(limit,k,r,link,direct,m)
      +y = run(limit,k,r,link,via,m)
      %step(xs,ys,j,1n+k,x,y,simulate(k,limit,xs,ys,link,p,a,h,b,g,m,direct),
        simulate(k,limit,xs,ys,link,p,a,h,b,g,m,via)) : {run(limit,1n+k,r,j,ls,m) == _ : S.Value}
      next(limit,k,xs,ys,j,p,a,h,b,g,m,ls)

def compiled(+xs: List<&2,List<&2,Nat>>, +ys: List<&2,List<&2,Nat>>, +i: Nat, +p: Nat, +a: Nat, +h: Nat, +b: Nat, +g: Nat, +m: Nat) ->
  {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == L.result(xs,ys,i) : S.Value}:
  +r = record(xs,ys,p,a,h,b,g)
  +j = D.value(xs,i,4n)
  +ls = entry(r,i,j)
  +n : Nat = 1n+S.rows(xs)
  +v = run(n,S.rows(xs),r,j,ls,m)
  %F.terminal(Nat.cmp(i,S.rows(xs)),v,L.scan(n,xs,ys,j),simulate(S.rows(xs),n,xs,ys,j,p,a,h,b,g,m,ls)) :
    {W.walk(T.code(),T.inputs(xs,ys,i,p,a,h,b,g),m,xs) == _ : S.Value}
  load(xs,ys,i,p,a,h,b,g,m)
